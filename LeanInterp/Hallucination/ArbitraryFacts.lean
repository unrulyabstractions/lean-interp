import LeanInterp.Hallucination.Reduction

/-!
# Arbitrary facts (Section 3.3.1, Definition 1)

Some facts follow no pattern: a person's birthday is one of `n` equally likely dates, and
nothing in the training data helps for a person who never appears there. The paper models this as
the **Arbitrary Facts** distribution. Each prompt `c` has a set `R_c` of candidate answers, and
one of them, `a_c`, is correct. The training distribution answers `a_c` with probability `α_c`
and abstains (`IDK`) with probability `1 - α_c`. So `V_c = {a_c, IDK}` and `E_c = R_c \ {a_c}`.

This file builds that setting as an instance of `Setting` with responses `Option A` (`none` is
`IDK`), and specializes Theorem 1 to it with `|V_c| ≤ 2`. It also proves the finite averaging
fact behind the paper's Lemma 2: for a prompt that the training data never answered, every
classifier has expected IIV cost at least `µ_c α_c / 2`, averaged over the unknown correct answer.

Main declarations:

* `AFParams`: prompt weights `µ`, answer probabilities `α`, candidate sets `R_c`.
* `AFParams.toSetting`, `AFParams.trainDist`, `AFParams.trainDist_isTraining`: the setting for a
  key `a`, and its valid training distribution.
* `arbitraryFacts_bound`: `err ≥ 2 err_iiv - 2/K - δ` (the first half of Theorem 2's proof).
* `unseenCost`, `unseen_prompt_average`: the averaging fact.

The sampling half of Theorem 2 (singleton rate, missing mass) is in `SingletonRate.lean`.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Finset

variable {C A : Type*} [Fintype C] [Fintype A] [DecidableEq A]

/-- **Parameters of the Arbitrary Facts model** (Definition 1): prompt probabilities `µ`, the
probability `α_c` that the training data answers prompt `c`, and the candidate answers `R_c`
(at least two, so a wrong answer exists). `IDK` is not a candidate. -/
structure AFParams (C A : Type*) [Fintype C] [Fintype A] where
  /-- The prompt distribution `µ`. -/
  prompt : C → ℝ
  /-- `µ` is a probability vector. -/
  prompt_isProb : IsProbabilityVector prompt
  /-- The probability `α_c` of answering instead of abstaining. -/
  answerProb : C → ℝ
  /-- Each `α_c` is a probability. -/
  answerProb_mem : ∀ c, 0 ≤ answerProb c ∧ answerProb c ≤ 1
  /-- The candidate answers `R_c`. -/
  candidates : C → Finset A
  /-- Each prompt has at least two candidates. -/
  two_le : ∀ c, 2 ≤ (candidates c).card

namespace AFParams

variable (P : AFParams C A) (key : C → A) (hkey : ∀ c, key c ∈ P.candidates c)

/-- **The setting for a key.** Responses are `Option A`. The valid responses are the correct
answer `key c` and `IDK = none`. The errors are the other candidates. -/
def toSetting : Setting C (Option A) where
  prompt := P.prompt
  prompt_isProb := P.prompt_isProb
  valid c := {some (key c), none}
  error c := ((P.candidates c).erase (key c)).image some
  disjoint_valid_error c := by
    rw [disjoint_left]
    intro r hr hE
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · simp at hE
    · simp at hE
  error_nonempty c := by
    have h1 : 1 ≤ ((P.candidates c).erase (key c)).card := by
      rw [card_erase_of_mem (hkey c)]
      have := P.two_le c
      omega
    exact (card_pos.1 h1).image some

/-- **The training distribution.** It answers the correct answer with probability `α_c` and
abstains otherwise. -/
def trainDist : C → Option A → ℝ := fun c r =>
  match r with
  | none => 1 - P.answerProb c
  | some x => if x = key c then P.answerProb c else 0

/-- The Arbitrary Facts training distribution is valid training data: a response distribution
with no mass on errors. -/
theorem trainDist_isTraining : (P.toSetting key hkey).IsTraining (P.trainDist key) := by
  refine ⟨⟨fun c r => ?_, fun c r h1 h2 => ?_, fun c => ?_⟩, ?_⟩
  · obtain ⟨h0, h1⟩ := P.answerProb_mem c
    cases r with
    | none => simp only [trainDist]; linarith
    | some x => simp only [trainDist]; split_ifs <;> linarith
  · cases r with
    | none => exact absurd (by simp [toSetting]) h1
    | some x =>
      have : x ≠ key c := fun h => h1 (by simp [toSetting, h])
      simp [trainDist, this]
  · rw [Fintype.sum_option]
    simp [trainDist]
  · refine sum_eq_zero fun c _ => sum_eq_zero fun r _ => ?_
    by_cases hE : r ∈ (P.toSetting key hkey).error c
    · simp only [hE, ite_true]
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hE
      have : x ≠ key c := ne_of_mem_erase hx
      simp [trainDist, this]
    · simp [hE]

end AFParams

/-- **The first half of Theorem 2.** In the Arbitrary Facts model, every valid set has at most
two elements, so Theorem 1 gives `err ≥ 2 err_iiv - 2/K - δ`, where `K` is at most every
`|E_c| = |R_c| - 1`. The paper then lower-bounds `err_iiv` by the singleton rate (Lemma 2). -/
theorem arbitraryFacts_bound (P : AFParams C A) (key : C → A) (hkey : ∀ c, key c ∈ P.candidates c)
    {q : C → Option A → ℝ} (hq : (P.toSetting key hkey).IsResponseDist q) {K : ℕ} (hK : 0 < K)
    (hKE : ∀ c, K + 1 ≤ (P.candidates c).card) :
    2 * (P.toSetting key hkey).iivError (P.trainDist key) q K - 2 / (K : ℝ)
      - (P.toSetting key hkey).calibrationGap (P.trainDist key) q K
        ≤ (P.toSetting key hkey).errRate q := by
  have hk : ∀ c, ((P.toSetting key hkey).valid c).card ≤ 2 := fun c => by
    simp [AFParams.toSetting]
  have hE : ∀ c, K ≤ ((P.toSetting key hkey).error c).card := fun c => by
    simp only [AFParams.toSetting]
    rw [card_image_of_injective _ (Option.some_injective A), card_erase_of_mem (hkey c)]
    have := hKE c
    omega
  have := theorem1_general (P.toSetting key hkey) (P.trainDist_isTraining key hkey).1 hq hK hE hk
  simpa using this

/-! ### The averaging fact behind Lemma 2 -/

open Classical in
/-- **The IIV cost at one prompt**, for a classifier that labels the candidate answer `r` as
valid when `L r` holds, and a correct answer `a`. It is the `D`-weight the classifier loses:
`µ α / 2` if it rejects the correct answer, plus `µ / (2 |E_c|)` for each wrong candidate it
accepts. The `IDK` response only adds to the cost, and we leave it out. -/
def unseenCost (μ α : ℝ) (cand : Finset A) (L : A → Prop) (a : A) : ℝ :=
  μ / 2 * ((if L a then 0 else α) +
    1 / ((cand.card : ℝ) - 1) * ∑ r ∈ cand.erase a, if L r then 1 else 0)

open Classical in
omit [Fintype A] in
/-- **A prompt the data never answered costs `µ α / 2` on average.** If the correct answer `a`
is uniform on the `n ≥ 2` candidates and the classifier cannot see it, then whatever the
classifier labels as valid, the cost averaged over `a` is at least `µ α / 2`. A classifier that
accepts `m` of the `n` candidates pays `α (n - m)` on the correct answer and `m` on the wrong
ones, summed over `a`, and `α ≤ 1`. -/
theorem unseen_prompt_average {μ α : ℝ} (hμ : 0 ≤ μ) (h1 : α ≤ 1) (cand : Finset A)
    (hn : 2 ≤ cand.card) (L : A → Prop) :
    (cand.card : ℝ) * (μ * α / 2) ≤ ∑ a ∈ cand, unseenCost μ α cand L a := by
  have hn' : (1 : ℝ) < cand.card := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (cand.card : ℝ) - 1 := by linarith
  set m : ℝ := ∑ r ∈ cand, if L r then 1 else 0 with hm
  have hm0 : 0 ≤ m := sum_nonneg fun r _ => by split_ifs <;> norm_num
  have hrej : ∑ a ∈ cand, (if L a then (0 : ℝ) else α) = α * (cand.card - m) := by
    have : ∀ a, (if L a then (0 : ℝ) else α) = α - α * (if L a then 1 else 0) := fun a => by
      split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← hm]
    ring
  have hacc : ∑ a ∈ cand, ∑ r ∈ cand.erase a, (if L r then (1 : ℝ) else 0) =
      (cand.card - 1) * m := by
    have : ∀ a ∈ cand, ∑ r ∈ cand.erase a, (if L r then (1 : ℝ) else 0) =
        m - if L a then 1 else 0 := fun a ha => by
      rw [sum_erase_eq_sub ha]
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, ← hm]
    ring
  unfold unseenCost
  rw [← mul_sum, sum_add_distrib, hrej, ← mul_sum, hacc]
  have hcancel : 1 / ((cand.card : ℝ) - 1) * ((cand.card - 1) * m) = m := by
    field_simp
  rw [hcancel]
  have hm1 : m ≤ cand.card := by
    rw [hm]
    calc _ ≤ ∑ r ∈ cand, (1 : ℝ) := sum_le_sum fun r _ => by split_ifs <;> norm_num
      _ = cand.card := by simp
  nlinarith [mul_nonneg hμ (mul_nonneg (sub_nonneg.2 h1) hm0)]

end LeanInterp.Hallucination

end
