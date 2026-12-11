import LeanInterp.Hallucination.ArbitraryFacts

/-!
# The singleton rate and the memorizing learner (Section 3.3.1, Theorem 2)

The training data are `N` samples `(c, r)`. A prompt is a **singleton** if the data answer it
exactly once (abstentions do not count). The **singleton rate** `sr` is the fraction of samples
that are singletons. Alan Turing's missing-mass estimate says `sr` approximates the probability
`MM` that a fresh sample is an answer to a prompt the data never answered.

**Theorem 2** says: with probability at least 99%, every learner with calibration gap `δ` has

  `err ≥ sr - 2 / min_c |E_c| - (35 + 6 ln N) / √N - δ`,

and a calibrated learner exists with `err ≤ sr - sr/(max_c |E_c| + 1) + 13/√N`. Both halves need
a concentration bound for `sr` around `MM` (Lemma 1) over the random samples and the random key.

We prove the deterministic parts and name the probabilistic ones.

* **Proved.** The memorizing learner of the paper's upper bound answers each seen prompt with
  the answer it saw, and answers each unseen prompt uniformly at random among its candidates. We
  prove that it is a response distribution and that, for every sample consistent with the key,
  `err ≤ L/(L+1) · MM` where `L = max_c |E_c|` (`memorizer_errRate_le`). With a bound
  `|MM - sr| ≤ ε` this gives `err ≤ sr - sr/(L+1) + ε` (`memorizer_errRate_le_singletonRate`).
* **Open.** `GoodTuringConcentration` (Lemma 1) and `Theorem2LowerBound` (the lower bound of
  Theorem 2, over the random key and sample).

Main declarations: `answerCount`, `singletonRate`, `missingMass`, `memorizer`,
`memorizer_isResponseDist`, `memorizer_errRate_le`, `GoodTuringConcentration`,
`Theorem2LowerBound`.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Finset

variable {C A : Type*} [Fintype C] [Fintype A] [DecidableEq A] [DecidableEq C]

/-- A training sample: `N` pairs of a prompt and a response, where `none` is `IDK`. -/
abbrev Sample (C A : Type*) (N : ℕ) := Fin N → C × Option A

/-- **How often the data answer prompt `c`**: the number of samples with prompt `c` and a
response other than `IDK`. -/
def answerCount {N : ℕ} (s : Sample C A N) (c : C) : ℕ :=
  (univ.filter fun i => (s i).1 = c ∧ (s i).2 ≠ none).card

/-- The **singleton prompts** (Definition 2): answered exactly once. -/
def singletons {N : ℕ} (s : Sample C A N) : Finset C :=
  univ.filter fun c => answerCount s c = 1

/-- The **singleton rate** `sr = |S| / N` (Definition 2). -/
def singletonRate {N : ℕ} (s : Sample C A N) : ℝ := (singletons s).card / N

/-- The **missing mass** `MM`: the probability that a fresh training example answers a prompt
that the sample never answered, `Pr[c ∈ U ∧ r ≠ IDK] = ∑_{c ∈ U} µ_c α_c`. -/
def missingMass (P : AFParams C A) {N : ℕ} (s : Sample C A N) : ℝ :=
  ∑ c, if answerCount s c = 0 then P.prompt c * P.answerProb c else 0

variable (P : AFParams C A)

/-- **The memorizing learner** of the upper bound in Theorem 2. For a prompt the data answered
it puts `α_c` on a response seen in the data and nothing on other answers. For an unanswered
prompt it puts `α_c / |R_c|` on each candidate. It abstains with probability `1 - α_c` always. -/
def memorizer {N : ℕ} (s : Sample C A N) : C → Option A → ℝ := fun c r =>
  match r with
  | none => 1 - P.answerProb c
  | some x =>
      if answerCount s c = 0 then
        (if x ∈ P.candidates c then P.answerProb c / (P.candidates c).card else 0)
      else if ∃ i, s i = (c, some x) then P.answerProb c else 0

/-- A sample is **consistent with the key** if every answer in it is the correct one. -/
def Consistent (key : C → A) {N : ℕ} (s : Sample C A N) : Prop :=
  ∀ i c x, s i = (c, some x) → x = key c

variable {P} {key : C → A} (hkey : ∀ c, key c ∈ P.candidates c) {N : ℕ} {s : Sample C A N}

/-- On an answered prompt, a consistent sample has seen exactly the correct answer. -/
theorem memorizer_answered (hs : Consistent key s) {c : C} (hc : answerCount s c ≠ 0) (x : A) :
    memorizer P s c (some x) = if x = key c then P.answerProb c else 0 := by
  have hseen : ∃ i, s i = (c, some (key c)) := by
    obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero hc)
    simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨hic, hne⟩ := hi
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
    have hyk : y = key c := hs i c y (Prod.ext hic hy)
    exact ⟨i, Prod.ext hic (hy.trans (by rw [hyk]))⟩
  simp only [memorizer, hc, ite_false]
  by_cases hx : x = key c
  · subst hx
    simp [hseen]
  · have : ¬ ∃ i, s i = (c, some x) := by
      rintro ⟨i, hi⟩
      exact hx (hs i c x hi)
    simp [hx, this]

/-- The memorizing learner is a response distribution on a consistent sample. -/
theorem memorizer_isResponseDist (hs : Consistent key s) :
    (P.toSetting key hkey).IsResponseDist (memorizer P s) := by
  have hα := P.answerProb_mem
  refine ⟨fun c r => ?_, fun c r h1 h2 => ?_, fun c => ?_⟩
  · cases r with
    | none => simp only [memorizer]; linarith [(hα c).2]
    | some x =>
      by_cases hc : answerCount s c = 0
      · have hn : (0 : ℝ) ≤ (P.candidates c).card := Nat.cast_nonneg _
        simp only [memorizer, hc, ite_true]
        split_ifs
        · exact div_nonneg (hα c).1 hn
        · exact le_rfl
      · rw [memorizer_answered hs hc]
        split_ifs
        · exact (hα c).1
        · exact le_rfl
  · cases r with
    | none => exact absurd (by simp [AFParams.toSetting]) h1
    | some x =>
      by_cases hc : answerCount s c = 0
      · have : x ∉ P.candidates c := fun hx => by
          by_cases hk : x = key c
          · exact h1 (by simp [AFParams.toSetting, hk])
          · exact h2 (mem_image.2 ⟨x, mem_erase.2 ⟨hk, hx⟩, rfl⟩)
        simp [memorizer, hc, this]
      · have hk : x ≠ key c := fun hk => h1 (by simp [AFParams.toSetting, hk])
        rw [memorizer_answered hs hc]
        simp [hk]
  · rw [Fintype.sum_option]
    by_cases hc : answerCount s c = 0
    · have hn : (P.candidates c).card ≠ 0 := by have := P.two_le c; omega
      have : ∑ x, memorizer P s c (some x) = P.answerProb c := by
        simp only [memorizer, hc, ite_true]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
        field_simp
      rw [this]; simp [memorizer]
    · have : ∑ x, memorizer P s c (some x) = P.answerProb c := by
        simp only [memorizer_answered hs hc]
        simp
      rw [this]; simp [memorizer]

/-- **The upper bound of Theorem 2, deterministic part.** On a consistent sample, the
memorizing learner's error rate is at most `L / (L + 1)` times the missing mass, where every
prompt has at most `L` wrong candidates. Seen prompts cost nothing. An unseen prompt `c` costs
`µ_c α_c (|R_c| - 1) / |R_c|`, which is at most `µ_c α_c L / (L + 1)`. -/
theorem memorizer_errRate_le (hs : Consistent key s) {L : ℕ}
    (hL : ∀ c, (P.candidates c).card ≤ L + 1) :
    (P.toSetting key hkey).errRate (memorizer P s) ≤ (L : ℝ) / (L + 1) * missingMass P s := by
  have hα := P.answerProb_mem
  have hμ := P.prompt_isProb.1
  have hcost : ∀ c, ∑ r, (if r ∈ (P.toSetting key hkey).error c then
      (P.toSetting key hkey).prompt c * memorizer P s c r else 0) ≤
      (L : ℝ) / (L + 1) * (if answerCount s c = 0 then P.prompt c * P.answerProb c else 0) := by
    intro c
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    simp only [AFParams.toSetting]
    rw [sum_image (fun x _ y _ h => Option.some_injective A h)]
    by_cases hc : answerCount s c = 0
    · have hn : (1 : ℝ) < (P.candidates c).card := by exact_mod_cast P.two_le c
      have hn2 : ((P.candidates c).card : ℝ) ≤ L + 1 := by exact_mod_cast hL c
      have hmem : ∀ x ∈ (P.candidates c).erase (key c),
          P.prompt c * memorizer P s c (some x) =
            P.prompt c * (P.answerProb c / (P.candidates c).card) := fun x hx => by
        simp [memorizer, hc, mem_of_mem_erase hx]
      rw [sum_congr rfl hmem, sum_const, card_erase_of_mem (hkey c), nsmul_eq_mul]
      simp only [hc, ite_true]
      have hsub : (((P.candidates c).card - 1 : ℕ) : ℝ) = (P.candidates c).card - 1 := by
        rw [Nat.cast_sub (by have := P.two_le c; omega)]; simp
      rw [hsub]
      have hL0 : (0 : ℝ) ≤ L := by
        have : (1 : ℝ) < L + 1 := lt_of_lt_of_le hn hn2
        linarith
      have key : ((P.candidates c).card - 1) / (P.candidates c).card ≤ (L : ℝ) / (L + 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have h0 : 0 ≤ P.prompt c * P.answerProb c := mul_nonneg (hμ c) (hα c).1
      calc ((P.candidates c).card - 1) * (P.prompt c * (P.answerProb c / (P.candidates c).card))
          = (((P.candidates c).card - 1) / (P.candidates c).card) *
              (P.prompt c * P.answerProb c) := by field_simp
        _ ≤ (L : ℝ) / (L + 1) * (P.prompt c * P.answerProb c) :=
            mul_le_mul_of_nonneg_right key h0
    · have hz : ∀ x ∈ (P.candidates c).erase (key c),
          P.prompt c * memorizer P s c (some x) = 0 := fun x hx => by
        rw [memorizer_answered hs hc]
        simp [ne_of_mem_erase hx]
      rw [sum_eq_zero hz]
      simp [hc]
  unfold Setting.errRate Setting.mass missingMass
  rw [mul_sum]
  exact sum_le_sum fun c _ => by convert hcost c

/-- **Theorem 2's upper bound, given Lemma 1.** If `|MM - sr| ≤ ε`, the memorizing learner has
`err ≤ sr - sr / (L + 1) + ε`. -/
theorem memorizer_errRate_le_singletonRate (hs : Consistent key s) {L : ℕ}
    (hL : ∀ c, (P.candidates c).card ≤ L + 1) {ε : ℝ}
    (hε : |missingMass P s - singletonRate s| ≤ ε) :
    (P.toSetting key hkey).errRate (memorizer P s) ≤
      singletonRate s - singletonRate s / (L + 1) + ε := by
  have h1 := memorizer_errRate_le hkey hs hL
  have hε' := (abs_le.1 hε).2
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hfrac : (L : ℝ) / (L + 1) = 1 - 1 / (L + 1) := by field_simp; ring
  have hMM : 0 ≤ missingMass P s := by
    unfold missingMass
    exact sum_nonneg fun c _ => by
      split_ifs
      · exact mul_nonneg (P.prompt_isProb.1 c) (P.answerProb_mem c).1
      · exact le_rfl
  calc _ ≤ (L : ℝ) / (L + 1) * missingMass P s := h1
    _ ≤ (L : ℝ) / (L + 1) * (singletonRate s + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = singletonRate s - singletonRate s / (L + 1) + (L : ℝ) / (L + 1) * ε := by
        rw [hfrac]; ring
    _ ≤ singletonRate s - singletonRate s / (L + 1) + ε := by
        have : (L : ℝ) / (L + 1) * ε ≤ ε := by
          have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) hε
          have hq : (L : ℝ) / (L + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          exact mul_le_of_le_one_left hε0 hq
        linarith


/-! ### The probabilistic statements, left open -/

variable (P)

/-- **Probability over samples.** The chance that `N` independent training examples drawn from
the Arbitrary Facts distribution for `key` satisfy `event`. A training example is `(c, r)` with
probability `µ_c · p(r | c)`. -/
def sampleProb (key : C → A) (N : ℕ) (event : Sample C A N → Prop) : ℝ :=
  open Classical in
  ∑ s : Sample C A N,
    (∏ i, P.prompt (s i).1 * P.trainDist key (s i).1 (s i).2) * (if event s then 1 else 0)

/-- **Probability over the key and the sample.** The correct answers `a_c` are independent and
uniform on the candidates `R_c`; then the sample is drawn for that key. -/
def keySampleProb (N : ℕ) (event : ∀ key : C → A, (∀ c, key c ∈ P.candidates c) →
    Sample C A N → Prop) : ℝ :=
  open Classical in
  ∑ key : C → A, if h : ∀ c, key c ∈ P.candidates c then
    (∏ c, 1 / ((P.candidates c).card : ℝ)) * sampleProb P key N (event key h) else 0

/-- **Lemma 1 of Kalai et al., open.** For every `N ≥ 1` and `γ ∈ (0, 1]`, with probability at
least `1 - γ` over the sample, the singleton rate is within `4.42 √(ln(5/γ) / N)` of the missing
mass. The paper derives it from the Good-Turing concentration bounds of McAllester and Ortiz,
which we do not formalize. The proof of Theorem 2 uses the weaker constant `5`. -/
def GoodTuringConcentration : Prop :=
  ∀ (C A : Type) [Fintype C] [Fintype A] [DecidableEq A] [DecidableEq C] (P : AFParams C A)
    (key : C → A) (N : ℕ) (γ : ℝ), 1 ≤ N → 0 < γ → γ ≤ 1 →
      1 - γ ≤ sampleProb P key N fun s =>
        |missingMass P s - singletonRate s| ≤ 4.42 * Real.sqrt (Real.log (5 / γ) / N)

/-- **The lower bound of Theorem 2, open.** Whatever learner maps a sample to a response
distribution, with probability at least `99%` over the random key and the sample,

  `err ≥ sr - 2/K - (35 + 6 ln N) / √N - δ`,

where `K = min_c |E_c|`. We read "`K`" as the exact minimum by asking that some prompt has
`K + 1` candidates and none has fewer. -/
def Theorem2LowerBound : Prop :=
  ∀ (C A : Type) [Fintype C] [Fintype A] [DecidableEq A] [DecidableEq C] (P : AFParams C A)
    (N K : ℕ), 1 ≤ N → 0 < K → (∀ c, K + 1 ≤ (P.candidates c).card) →
    (∃ c, (P.candidates c).card = K + 1) →
    ∀ alg : Sample C A N → C → Option A → ℝ,
      (∀ key (h : ∀ c, key c ∈ P.candidates c) s, (P.toSetting key h).IsResponseDist (alg s)) →
        99 / 100 ≤ keySampleProb P N fun key h s =>
          singletonRate s - 2 / (K : ℝ) - (35 + 6 * Real.log N) / Real.sqrt N
            - (P.toSetting key h).calibrationGap (P.trainDist key) (alg s) K
              ≤ (P.toSetting key h).errRate (alg s)

end LeanInterp.Hallucination

end
