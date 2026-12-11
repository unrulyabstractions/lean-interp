import LeanInterp.Bridges.HomogenizationTakeover
import LeanInterp.BehaviorDynamics.Examples

/-!
# Instances for the takeover bounds (Rios-Sialer, Appendix B.7)

The bounds of `HomogenizationTakeover.lean` say how likely an axis with a small share is to
become dominant later in a generation. Here we show that the takeover bound is attained, that the
strict top bound is a supremum for two axes and `0 < p < 1/2`, that the leaving bound applies with
a positive leaving probability, and that a sink can beat the general bound. Each statement lists
the hypotheses of the theorem it illustrates and proves that they hold.

Most instances live on a **one-step tree**: two finished texts that split at the first token. The
first text has probability `q` and score vector `u`, the second has probability `1 - q` and score
vector `v`. At the prompt the pull is `q u + (1 - q) v`, and after one token it is the text's own
score.

* `dominant_takeover_attained`: for `n ≥ 2` axes and any share `0 < p < 1/n`, the probability of
  ever becoming dominant is exactly `n p`. `two_axes_takeover_attained` is the case `n = 2`.
* `twoFlips_two_axes_takeover`: with one-hot scores, two fair coin flips attain `2p` at `p = 1/4`.
* `two_axes_strictTop_family`: becoming the strict top axis has probability `p / s` for every
  `s ∈ (1/2, 1]`, so for two axes and `0 < p < 1/2` the bound `2p` is a supremum that is
  not attained.
* `leaves_dominance_sanity`: the hypotheses of the leaving bound hold with a positive leaving
  probability.
* `sink_takeover_sanity`: a sink where the minority axis has share `1/6`, so the general bound is
  `1/3`, and the takeover probability is `0`.
-/

namespace LeanInterp.Bridges

open Finset LeanInterp.BehaviorDynamics LeanInterp.Homogenization

/-! ### The one-step tree -/

section OneStep

variable {n : ℕ}

/-- **The one-step tree.** At time `0` both texts share the prompt. From time `1` on, the prefix
of a text is the text itself. -/
def oneStepFiltration : PrefixFiltration (Fin 2) ℕ where
  pre t y := if t = 0 then 0 else y.val
  coarser t y z h := by
    rcases t with _ | t
    · rfl
    · have h' : y.val = z.val := by simpa using h
      simp [h']

/-- The probabilities of the two texts: `q` and `1 - q`. -/
noncomputable def oneStepProb (q : ℝ) : Fin 2 → ℝ := ![q, 1 - q]

/-- The score vectors of the two texts: `u` for the first and `v` for the second. -/
def oneStepScores (u v : Fin n → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) : BehaviorCharacterization (Fin 2) n where
  score := ![u, v]
  score_mem y i := by
    fin_cases y
    · exact hu i
    · exact hv i

variable {q : ℝ} {u v : Fin n → ℝ} {hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1}
  {hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1}

/-- Both texts share the prompt. -/
theorem oneStep_root (y z : Fin 2) : oneStepFiltration.pre 0 y = oneStepFiltration.pre 0 z := rfl

/-- For `0 < q < 1` both texts have positive probability and the probabilities add up to `1`. -/
theorem oneStepProb_isProb (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ y, 0 < oneStepProb q y) ∧ ∑ y, oneStepProb q y = 1 := by
  refine ⟨fun y => ?_, by simp [oneStepProb, Fin.sum_univ_two]⟩
  fin_cases y <;> simp [oneStepProb] <;> linarith

/-- At the prompt the pull is the mixture `q u + (1 - q) v`. -/
theorem oneStep_pull_zero (hq0 : 0 < q) (hq1 : q < 1) (y : Fin 2) :
    pullProcess oneStepFiltration (oneStepProb q) (oneStepScores u v hu hv) 0 y =
      fun i => q * u i + (1 - q) * v i := by
  rw [pullProcess_zero oneStep_root (oneStepProb_isProb hq0 hq1).2]
  funext i
  simp [promptDefault, Fin.sum_univ_two, oneStepProb, oneStepScores]

/-- After the first token the pull is the text's own score vector. -/
theorem oneStep_pull_of_one_le (hq0 : 0 < q) (hq1 : q < 1) {t : ℕ} (ht : 1 ≤ t) (y : Fin 2) :
    pullProcess oneStepFiltration (oneStepProb q) (oneStepScores u v hu hv) t y = ![u, v] y := by
  have hsep : ∀ y z : Fin 2, oneStepFiltration.pre t y = oneStepFiltration.pre t z → y = z :=
    fun y z h => by
      have ht0 : t ≠ 0 := by omega
      simp only [oneStepFiltration, ht0, ↓reduceIte] at h
      exact Fin.ext h
  funext i
  exact PrefixFiltration.condExp_of_known (oneStepProb_isProb hq0 hq1).1
    (fun y z h => by rw [hsep y z h]) y

/-- **An event along the one-step tree.** With at least one token, a property of the pull holds
at some time in `[0, N]` exactly when it holds at the prompt or at the finished text. -/
theorem oneStep_exists_iff (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N)
    (R : (Fin n → ℝ) → Prop) (y : Fin 2) :
    (∃ t, 0 ≤ t ∧ t ≤ N ∧ R (pullProcess oneStepFiltration (oneStepProb q)
      (oneStepScores u v hu hv) t y)) ↔
      R (fun i => q * u i + (1 - q) * v i) ∨ R (![u, v] y) := by
  constructor
  · rintro ⟨t, -, -, ht⟩
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [oneStep_pull_zero hq0 hq1] at ht
      exact Or.inl ht
    · rw [oneStep_pull_of_one_le hq0 hq1 hpos] at ht
      exact Or.inr ht
  · rintro (h | h)
    · exact ⟨0, le_rfl, Nat.zero_le N, by rw [oneStep_pull_zero hq0 hq1]; exact h⟩
    · exact ⟨1, Nat.zero_le 1, hN, by rw [oneStep_pull_of_one_le hq0 hq1 le_rfl]; exact h⟩

open Classical in
/-- **The probability of an event along the one-step tree.** If the property fails at the prompt,
holds on the first text and fails on the second, its indicator has expectation `q`. -/
theorem oneStep_prob_event (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N)
    (R : (Fin n → ℝ) → Prop) (h0 : ¬ R (fun i => q * u i + (1 - q) * v i)) (hu' : R u)
    (hv' : ¬ R v) :
    ∑ y, oneStepProb q y * (if ∃ t, 0 ≤ t ∧ t ≤ N ∧ R (pullProcess oneStepFiltration
      (oneStepProb q) (oneStepScores u v hu hv) t y) then 1 else 0) = q := by
  simp only [oneStep_exists_iff hq0 hq1 hN, Fin.sum_univ_two]
  simp [oneStepProb, h0, hu', hv']

end OneStep

/-! ### The takeover bound is attained -/

section Attained

variable {n : ℕ}

/-- The uniform score vector `1/n` lies in `[0, 1]`. -/
theorem uniformScore_mem (n : ℕ) (i : Fin n) : (fun _ => 1 / (n : ℝ)) i ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hn⟩

/-- A one-hot score vector lies in `[0, 1]`. -/
theorem singleScore_mem (k i : Fin n) : (Pi.single k 1 : Fin n → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : i = k <;> simp [h]

/-- **The scores of the tie instance.** The first text scores `1/n` on every axis. The second scores
`1` on axis `k` and `0` elsewhere. With probabilities `oneStepProb (n p)` this is the instance of
`dominant_takeover_attained`. -/
noncomputable def tieScores (k : Fin n) : BehaviorCharacterization (Fin 2) n :=
  oneStepScores (fun _ => 1 / (n : ℝ)) (Pi.single k 1) (uniformScore_mem n) (singleScore_mem k)

/-- **The takeover bound `n p` is attained**, for every `n ≥ 2`, every axis `j` and every share
`0 < p < 1/n`. On the tie instance all hypotheses of `dominant_takeover_le_prompt` hold (positive
probabilities adding up to `1`, one prompt, scores adding up to `1`). Axis `j` has share `p` at the
prompt, and it becomes dominant (in a tie of all axes) with probability exactly `n p`. -/
theorem dominant_takeover_attained (hn : 2 ≤ n) {j k : Fin n} (hjk : j ≠ k) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / n) {N : ℕ} (hN : 1 ≤ N) :
    (∀ y, 0 < oneStepProb (n * p) y) ∧ ∑ y, oneStepProb (n * p) y = 1 ∧
      (∀ y z, oneStepFiltration.pre 0 y = oneStepFiltration.pre 0 z) ∧
      (∀ y, ∑ i, (tieScores k).score y i = 1) ∧
      promptDefault (oneStepProb (n * p)) (tieScores k) j = p ∧
      ∑ y, oneStepProb (n * p) y *
        everDominant oneStepFiltration (oneStepProb (n * p)) (tieScores k) j 0 N y = n * p := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq0 : 0 < (n : ℝ) * p := by positivity
  have hq1 : (n : ℝ) * p < 1 := by rwa [lt_div_iff₀ hnpos, mul_comm] at hp
  have hvj : (Pi.single k 1 : Fin n → ℝ) j = 0 := Pi.single_eq_of_ne hjk 1
  refine ⟨(oneStepProb_isProb hq0 hq1).1, (oneStepProb_isProb hq0 hq1).2, oneStep_root,
    fun y => ?_, ?_, ?_⟩
  · fin_cases y
    · simp [tieScores, oneStepScores, sum_const, card_univ]
      field_simp
    · simp [tieScores, oneStepScores]
  · simp [promptDefault, Fin.sum_univ_two, oneStepProb, tieScores, oneStepScores, hvj]
    field_simp
  · unfold everDominant tieScores
    refine oneStep_prob_event hq0 hq1 hN (fun w => j ∈ dominantAxes w) ?_ ?_ ?_
    · rw [mem_dominantAxes]
      intro h
      have := h k
      simp only [hvj, Pi.single_eq_same] at this
      linarith
    · exact mem_dominantAxes.2 fun _ => le_rfl
    · rw [mem_dominantAxes]
      intro h
      have := h k
      rw [hvj, Pi.single_eq_same] at this
      linarith

/-- **The two-axis bound `2p` is attained** for every share `0 < p < 1/2`: the case `n = 2` of
`dominant_takeover_attained`, with the minority axis `0`. The hypotheses of
`two_axes_takeover_le_prompt` hold by `dominant_takeover_attained`. -/
theorem two_axes_takeover_attained {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {N : ℕ} (hN : 1 ≤ N) :
    promptDefault (oneStepProb (2 * p)) (tieScores (1 : Fin 2)) 0 = p ∧
      ∑ y, oneStepProb (2 * p) y *
        everDominant oneStepFiltration (oneStepProb (2 * p)) (tieScores (1 : Fin 2)) 0 0 N y =
          2 * p := by
  obtain ⟨-, -, -, -, h1, h2⟩ := dominant_takeover_attained (n := 2) le_rfl (j := 0) (k := 1)
    (by decide) hp0 (by simpa using hp) hN
  exact ⟨h1, by simpa using h2⟩

/-- With one-hot scores, axis `0` of "both heads" against "not both heads" is the indicator of
both heads. -/
theorem bothHeadsAxes_score_zero : (fun z => bothHeadsAxes.score z 0) = bothHeads := by
  funext z
  simp only [bothHeadsAxes, flipsWinner, bothHeads, Pi.single_apply]
  split_ifs <;> simp_all

/-- **The two-axis bound with one-hot scores** (`twoFlips_ever_reaches` read on the pull). Two fair
coin flips (`twoFlipsFiltration`, uniform weights `1/4`) with the one-hot axes "both heads" and "not
both heads" (`bothHeadsAxes`, scored by `flipsWinner`). `budgets_hypotheses` shows the standing
hypotheses: positive weights adding up to `1`, one prompt, one-hot scores. Axis `0` has share `1/4`
at the prompt, and it becomes dominant with probability `1/2 = 2 · 1/4`. -/
theorem twoFlips_two_axes_takeover :
    promptDefault (fun _ => 1 / 4) bothHeadsAxes 0 = 1 / 4 ∧
      ∑ y, (1 / 4 : ℝ) *
        everDominant twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes 0 0 2 y = 1 / 2 := by
  -- Uniform weights are positive, and the prompt's default is `(1/4, 3/4)`.
  obtain ⟨hP, -, -, -, -, hdef⟩ := budgets_hypotheses
  have hsum : ∀ y, bothHeadsAxes.score y 0 + bothHeadsAxes.score y 1 = 1 := fun y => by
    simp only [bothHeadsAxes]
    generalize flipsWinner y = w
    fin_cases w <;> simp
  refine ⟨by rw [hdef]; rfl, ?_⟩
  simp only [everDominant_two_eq_reaches hP hsum]
  have hpull : (fun t y => pullProcess twoFlipsFiltration (fun _ => 1 / 4) bothHeadsAxes t y 0) =
      twoFlipsFiltration.condExp (fun _ => 1 / 4) bothHeads := by
    funext t y
    simp only [pullProcess, bothHeadsAxes_score_zero]
  rw [hpull]
  exact twoFlips_ever_reaches.1

end Attained

/-! ### The strict top axis approaches the bound -/

section Strict

/-- A score vector `(a, b)` with both entries in `[0, 1]`. -/
theorem pairScore_mem {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 2) :
    (![a, b] : Fin 2 → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i
  · exact ha
  · exact hb

/-- The score `0` lies in `[0, 1]`. -/
theorem scoreZero_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

/-- The score `1` lies in `[0, 1]`. -/
theorem scoreOne_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- **A family approaching the strict bound.** Two axes. The first text, with probability `p / s`,
has scores `(s, 1 - s)` with `s > 1/2`. The second has scores `(0, 1)`. Axis `0` has share `p` at
the prompt and becomes the strict top axis with probability exactly `p / s`. As `s` falls to `1/2`
this tends to `2p`, so for two axes the bound of `strictTop_takeover_le` is a supremum. By
`strictTop_takeover_lt` it is never attained. -/
theorem two_axes_strictTop_family {p s : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hs : 1 / 2 < s)
    (hs1 : s ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    let B := oneStepScores ![s, 1 - s] ![0, 1]
      (pairScore_mem ⟨by linarith, hs1⟩ ⟨by linarith, by linarith⟩)
      (pairScore_mem scoreZero_mem scoreOne_mem)
    (∀ y, 0 < oneStepProb (p / s) y) ∧ ∑ y, oneStepProb (p / s) y = 1 ∧
      (∀ y, ∑ i, B.score y i = 1) ∧ promptDefault (oneStepProb (p / s)) B 0 = p ∧
      ∑ y, oneStepProb (p / s) y *
        everStrictTop oneStepFiltration (oneStepProb (p / s)) B 0 0 N y = p / s := by
  intro B
  have hspos : 0 < s := by linarith
  have hq0 : 0 < p / s := by positivity
  have hq1 : p / s < 1 := by rw [div_lt_one hspos]; linarith
  refine ⟨(oneStepProb_isProb hq0 hq1).1, (oneStepProb_isProb hq0 hq1).2, fun y => ?_, ?_, ?_⟩
  · fin_cases y <;> simp [B, oneStepScores]
  · simp [B, promptDefault, Fin.sum_univ_two, oneStepProb, oneStepScores]
    field_simp
  · unfold everStrictTop
    refine oneStep_prob_event hq0 hq1 hN (fun w => ∀ i, i ≠ 0 → w i < w 0) ?_ ?_ ?_
    · intro h
      have := h 1 (by decide)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      field_simp at this
      nlinarith
    · intro i hi
      fin_cases i
      · exact absurd rfl hi
      · change 1 - s < s
        linarith
    · intro h
      have := h 1 (by decide)
      norm_num at this

end Strict

/-! ### Leaving the dominant axis and sinks -/

section LeaveAndSink

/-- **The leaving bound in a non-degenerate case.** Two axes, the first text (probability `1/4`)
scores `(1, 0)` and the second scores `(0, 1)`. The hypotheses of `leaves_dominance_le` hold:
positive probabilities and scores adding up to `1`. Axis `1` has share `3/4 > 1/2` at the prompt,
so `leaves_dominance_le` gives at most `2 (1 - 3/4) = 1/2`. Axis `1` stops being dominant with the
positive probability `1/4`. The bound is not attained here. -/
theorem leaves_dominance_sanity {N : ℕ} (hN : 1 ≤ N) :
    let B := oneStepScores ![1, 0] ![0, 1] (pairScore_mem scoreOne_mem scoreZero_mem)
      (pairScore_mem scoreZero_mem scoreOne_mem)
    (∀ y, 0 < oneStepProb (1 / 4) y) ∧ (∀ y, ∑ i, B.score y i = 1) ∧
      promptDefault (oneStepProb (1 / 4)) B 1 = 3 / 4 ∧
      ∑ y, oneStepProb (1 / 4) y *
        everLosesDominance oneStepFiltration (oneStepProb (1 / 4)) B 1 0 N y = 1 / 4 := by
  intro B
  have hq0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hq1 : (1 : ℝ) / 4 < 1 := by norm_num
  refine ⟨(oneStepProb_isProb hq0 hq1).1, fun y => ?_, ?_, ?_⟩
  · fin_cases y <;> simp [B, oneStepScores]
  · simp [B, promptDefault, Fin.sum_univ_two, oneStepProb, oneStepScores]
    norm_num
  · unfold everLosesDominance
    refine oneStep_prob_event hq0 hq1 hN (fun w => 1 ∉ dominantAxes w) ?_ ?_ ?_ <;>
      simp only [mem_dominantAxes, Fin.forall_fin_two, not_and_or, not_le,
        Matrix.cons_val_one, Matrix.cons_val_zero] <;> norm_num

/-- The default of the sink example, on token lists over `Bool`: `(5/6, 1/6)` at the prompt,
`(1, 0)` after `true` and `(2/3, 1/3)` after `false`. -/
noncomputable def sinkDefault : List Bool → Fin 2 → ℝ
  | [] => ![5 / 6, 1 / 6]
  | true :: _ => ![1, 0]
  | false :: _ => ![2 / 3, 1 / 3]

/-- The two texts of the sink example, as token lists. -/
def sinkWord : Fin 2 → List Bool := ![[true], [false]]

/-- **A sink beats the general bound.** Two axes, two texts with probability `1/2` each, scores
`(1, 0)` after `true` and `(2/3, 1/3)` after `false`. Every hypothesis of `sink_takeover_eq_zero`
holds: the default on token lists agrees with the pull, the prompt is a sink, and axis `1` is not
dominant there. Axis `1` has share `1/6 > 0`, so the general bound is `2 · 1/6 = 1/3`. Its takeover
probability is `0`. -/
theorem sink_takeover_sanity {N : ℕ} :
    let B := oneStepScores ![1, 0] ![2 / 3, 1 / 3] (pairScore_mem scoreOne_mem scoreZero_mem)
      (pairScore_mem ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
    (∀ t y, sinkDefault ((sinkWord y).take t) =
        pullProcess oneStepFiltration (oneStepProb (1 / 2)) B t y) ∧
      IsSink sinkDefault ((sinkWord 0).take 0) ∧ (1 : Fin 2) ∉ dominantAxes (sinkDefault []) ∧
      promptDefault (oneStepProb (1 / 2)) B 1 = 1 / 6 ∧
      oneStepFiltration.condExp (oneStepProb (1 / 2))
        (everDominant oneStepFiltration (oneStepProb (1 / 2)) B 1 0 N) 0 0 = 0 := by
  intro B
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hdom : ∀ w, dominantAxes (sinkDefault w) = {0} := by
    intro w
    ext i
    rcases w with _ | ⟨_ | _, _⟩ <;> fin_cases i <;>
      norm_num [sinkDefault, mem_dominantAxes, Fin.forall_fin_two]
  have hd : ∀ t y, sinkDefault ((sinkWord y).take t) =
      pullProcess oneStepFiltration (oneStepProb (1 / 2)) B t y := by
    intro t y
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [oneStep_pull_zero hq0 hq1]
      funext i
      fin_cases y <;> fin_cases i <;> simp [sinkWord, sinkDefault] <;> norm_num
    · rw [oneStep_pull_of_one_le hq0 hq1 ht]
      obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      fin_cases y <;> simp [sinkWord, sinkDefault]
  have hsink : IsSink sinkDefault ((sinkWord 0).take 0) :=
    (isSink_iff _ _).2 fun w => by rw [hdom, hdom]
  have hj : (1 : Fin 2) ∉ dominantAxes (sinkDefault ((sinkWord 0).take 0)) := by
    rw [hdom]; decide
  refine ⟨hd, hsink, by rw [hdom]; decide, ?_, ?_⟩
  · simp [B, promptDefault, Fin.sum_univ_two, oneStepProb, oneStepScores]
    norm_num
  · exact sink_takeover_eq_zero sinkWord sinkDefault hd (fun _ _ _ => rfl) 0 hsink hj N

end LeaveAndSink

end LeanInterp.Bridges
