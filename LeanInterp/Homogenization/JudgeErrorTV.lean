import LeanInterp.Homogenization.JudgeErrorBinary
import LeanInterp.Homogenization.JudgeErrorExamples
import LeanInterp.KLChain.TwoStage

/-!
# Data processing: a judge cannot separate models more than their responses do (Section 4.2.2)

A judge only sees the response. So the judged law of a model is its response law passed through
one fixed channel, the same for every model. Two facts follow, and they point in different
directions.

* **Laws are attenuated.** The judged laws of two models are no further apart than their response
  laws, in total variation (`totalVariationDist_judgedLaw_le`) and in KL divergence
  (`klDiv_judgedLaw_le`, from `KLChain.klDiv_pushforward_le`). For scores in `[0, 1]`, the gap
  between the judged defaults of two models is at most the total variation between their response
  laws (`abs_judgedDefault_sub_le_tv`), and the gap between their judged `E[∂̃²]` is at most three
  times it (`abs_judgedMeanSqDeviance_sub_le_tv`).
* **The deviance statistic is not attenuated.** Two models with the same true `E[∂²]` can have
  judged values `0` and `1/4` (`judge_widens_deviance_gap`). The judge cannot invent a difference
  between models larger than their total variation allows. Within that allowance, it can create a
  difference in measured homogenization where there is none (`JudgeErrorExamples.lean`).

## Main declarations

* `pmfVec`, `pmfVec_bind`, `sum_pmfVec`.
* `totalVariationDist_judgedLaw_le`, `klDiv_judgedLaw_le`.
* `abs_expectation_sub_le_tv`, `abs_judgedDefault_sub_le_tv`,
  `abs_judgedMeanSqDeviance_sub_le_tv`.
* `binaryJudge_value_mem`: the binary judges of Appendix E report scores in `[0, 1]`.
* `widenJudge`, `judge_widens_deviance_gap`.
-/

namespace LeanInterp.Homogenization

open Finset

variable {Y S : Type*} [Fintype Y] [Fintype S] {n : ℕ}

/-! ### Probability vectors -/

/-- **The probability vector** `y ↦ P(y)` of a finite distribution, as real numbers. -/
noncomputable def pmfVec {α : Type*} (P : PMF α) : α → ℝ :=
  fun a => (P a).toReal

/-- The entries of a probability vector add up to `1`. -/
theorem sum_pmfVec {α : Type*} [Fintype α] (P : PMF α) : ∑ a, pmfVec P a = 1 := by
  have h := expectation_const P 1
  rw [expectation_eq_sum] at h
  simpa [pmfVec] using h

omit [Fintype S] in
/-- **The judged law is a matrix product.** `P̃(s) = ∑_y P(y) K(y, s)`. -/
theorem pmfVec_bind [Finite S] (P : PMF Y) (K : Y → PMF S) (s : S) :
    pmfVec (P.bind K) s = ∑ y, pmfVec P y * pmfVec (K y) s := by
  have := Fintype.ofFinite S
  classical
  have h := expectation_bind P K fun t => if t = s then 1 else 0
  simpa [pmfVec, expectation_eq_sum] using h

/-! ### Total variation and KL divergence shrink -/

/-- **Data processing for total variation.** Passing two response laws through the same judge
cannot increase their total variation distance. -/
theorem totalVariationDist_judgedLaw_le (P Q : PMF Y) (J : Judge Y S n) :
    totalVariationDist (pmfVec (judgedLaw P J)) (pmfVec (judgedLaw Q J)) ≤
      totalVariationDist (pmfVec P) (pmfVec Q) := by
  have hrow : ∀ y, ∑ s, pmfVec (J.kernel y) s = 1 := fun y => sum_pmfVec _
  have hpt : ∀ s, |pmfVec (judgedLaw P J) s - pmfVec (judgedLaw Q J) s| ≤
      ∑ y, |pmfVec P y - pmfVec Q y| * pmfVec (J.kernel y) s := fun s => by
    rw [judgedLaw, judgedLaw, pmfVec_bind, pmfVec_bind, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun y _ => ?_))
    rw [← sub_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ pmfVec (J.kernel y) s from ENNReal.toReal_nonneg)]
  unfold totalVariationDist
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ s, |pmfVec (judgedLaw P J) s - pmfVec (judgedLaw Q J) s|
      ≤ ∑ s, ∑ y, |pmfVec P y - pmfVec Q y| * pmfVec (J.kernel y) s := sum_le_sum fun s _ => hpt s
    _ = ∑ y, |pmfVec P y - pmfVec Q y| := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => by rw [← mul_sum, hrow, mul_one]

/-- **Data processing for KL divergence.** If `P ≪ Q`, the judged laws satisfy
`D(P̃ ‖ Q̃) ≤ D(P ‖ Q)`. This is `KLChain.klDiv_pushforward_le` for the judge's channel. -/
theorem klDiv_judgedLaw_le (P Q : PMF Y) (J : Judge Y S n)
    (hPQ : KLChain.AbsCont (pmfVec P) (pmfVec Q)) :
    klDiv (pmfVec (judgedLaw P J)) (pmfVec (judgedLaw Q J)) ≤ klDiv (pmfVec P) (pmfVec Q) := by
  have hP : pmfVec (judgedLaw P J) = fun s => ∑ y, pmfVec P y * pmfVec (J.kernel y) s :=
    funext (pmfVec_bind P J.kernel)
  have hQ : pmfVec (judgedLaw Q J) = fun s => ∑ y, pmfVec Q y * pmfVec (J.kernel y) s :=
    funext (pmfVec_bind Q J.kernel)
  rw [hP, hQ]
  exact KLChain.klDiv_pushforward_le (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg)
    (fun y => sum_pmfVec (J.kernel y)) hPQ

/-! ### Statistics of bounded scores -/

/-- **A bounded statistic moves by at most the total variation.** For `f` with values in
`[0, 1]`, `|E_P[f] − E_Q[f]| ≤ TV(P, Q)`. -/
theorem abs_expectation_sub_le_tv {α : Type*} [Fintype α] (P Q : PMF α) {f : α → ℝ}
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    |expectation P f - expectation Q f| ≤ totalVariationDist (pmfVec P) (pmfVec Q) := by
  have hcenter : expectation P f - expectation Q f =
      ∑ a, (pmfVec P a - pmfVec Q a) * (f a - 1 / 2) := by
    have h1 : ∑ a, (pmfVec P a - pmfVec Q a) * (1 / 2 : ℝ) = 0 := by
      rw [← sum_mul, sum_sub_distrib, sum_pmfVec, sum_pmfVec, sub_self, zero_mul]
    have h2 : ∑ a, (pmfVec P a - pmfVec Q a) * (f a - 1 / 2) =
        ∑ a, (pmfVec P a - pmfVec Q a) * f a - ∑ a, (pmfVec P a - pmfVec Q a) * (1 / 2) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [h2, h1, sub_zero, expectation_eq_sum, expectation_eq_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by simp only [pmfVec]; ring
  have hhalf : ∀ a, |f a - 1 / 2| ≤ 1 / 2 := fun a => by
    rw [abs_le]
    constructor <;> linarith [(hf a).1, (hf a).2]
  rw [hcenter, totalVariationDist, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  nlinarith [abs_nonneg (pmfVec P a - pmfVec Q a), hhalf a]

omit [Fintype S] in
/-- **The judged defaults of two models differ by at most their total variation**, for a judge
whose scores lie in `[0, 1]`. -/
theorem abs_judgedDefault_sub_le_tv [Finite S] (P Q : PMF Y) (J : Judge Y S n)
    (hv : ∀ s i, J.value s i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    |judgedDefault P J i - judgedDefault Q J i| ≤ totalVariationDist (pmfVec P) (pmfVec Q) :=
  have := Fintype.ofFinite S
  (abs_expectation_sub_le_tv _ _ fun s => hv s i).trans (totalVariationDist_judgedLaw_le P Q J)

/-- One axis of the variance gap: `|Var_P[f] − Var_Q[f]| ≤ 3 TV(P, Q)` for `f` in `[0, 1]`. -/
theorem abs_covariance_sub_le_tv {α : Type*} [Fintype α] (P Q : PMF α) {f : α → ℝ}
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    |covariance P f f - covariance Q f f| ≤ 3 * totalVariationDist (pmfVec P) (pmfVec Q) := by
  have hsq : ∀ a, f a ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun a =>
    ⟨sq_nonneg _, by nlinarith [(hf a).1, (hf a).2]⟩
  have h1 := abs_expectation_sub_le_tv P Q hsq
  have h2 := abs_expectation_sub_le_tv P Q hf
  have hP := expectation_mono' P fun a => (hf a).2
  have hQ := expectation_mono' Q fun a => (hf a).2
  have hP0 := expectation_nonneg' P fun a => (hf a).1
  have hQ0 := expectation_nonneg' Q fun a => (hf a).1
  rw [expectation_const] at hP hQ
  have hsum : |expectation P f + expectation Q f| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have h3 : |expectation P f ^ 2 - expectation Q f ^ 2| ≤
      2 * totalVariationDist (pmfVec P) (pmfVec Q) := by
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul hsum h2 (abs_nonneg _) zero_le_two
  rw [covariance_self_eq, covariance_self_eq]
  calc _ = |(expectation P (fun a => f a ^ 2) - expectation Q (fun a => f a ^ 2)) -
        (expectation P f ^ 2 - expectation Q f ^ 2)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

omit [Fintype S] in
/-- **The judged `E[∂̃²]` of two models differ by at most three times their total variation**,
for a judge whose scores lie in `[0, 1]`. -/
theorem abs_judgedMeanSqDeviance_sub_le_tv [Finite S] (P Q : PMF Y) (J : Judge Y S n)
    (hv : ∀ s i, J.value s i ∈ Set.Icc (0 : ℝ) 1) :
    |judgedMeanSqDeviance P J - judgedMeanSqDeviance Q J| ≤
      3 * totalVariationDist (pmfVec P) (pmfVec Q) := by
  have := Fintype.ofFinite S
  have htv := totalVariationDist_judgedLaw_le P Q J
  have hax : ∀ i, |covariance (judgedLaw P J) (fun s => J.value s i) (fun s => J.value s i) -
      covariance (judgedLaw Q J) (fun s => J.value s i) (fun s => J.value s i)| ≤
        3 * totalVariationDist (pmfVec P) (pmfVec Q) := fun i =>
    (abs_covariance_sub_le_tv _ _ fun s => hv s i).trans (by linarith)
  have h0 : 0 ≤ 3 * totalVariationDist (pmfVec P) (pmfVec Q) :=
    mul_nonneg (by norm_num) (totalVariationDist_nonneg _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [judgedMeanSqDeviance, meanSqDevianceOf_eq_sum_covariance, h0]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [judgedMeanSqDeviance, judgedMeanSqDeviance, meanSqDevianceOf_eq_sum_covariance,
    meanSqDevianceOf_eq_sum_covariance, ← sub_div, ← sum_sub_distrib, abs_div,
    abs_of_pos hnR, div_le_iff₀ hnR]
  calc _ ≤ ∑ i : Fin n, 3 * totalVariationDist (pmfVec P) (pmfVec Q) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hax i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

omit [Fintype Y] in
/-- **The binary judges report scores in `[0, 1]`**, so the bounds above apply to them. -/
theorem binaryJudge_value_mem (B : BehaviorCharacterization Y 1) (r : ErrorRates) (s : Bool)
    (i : Fin 1) : (binaryJudge B r).value s i ∈ Set.Icc (0 : ℝ) 1 :=
  evenSplit.score_mem s i

/-! ### The deviance gap can widen -/

/-- **A judge that widens a deviance gap.** It always says `1/2` to the response `true`. To the
response `false` it says `0` or `1` with equal probability. Its outputs are `none` (score `1/2`)
and `some b` (score `b`). -/
noncomputable def widenJudge : Judge Bool (Option Bool) 1 where
  kernel y := if y then PMF.pure none else (uniformResponses Bool).map some
  value s _ := match s with
    | none => 1 / 2
    | some b => if b then 1 else 0

/-- **The judge can widen the gap in measured homogenization** (counterexample). Both responses
truly score `1/2`, so the model that always answers `true` and the model that always answers
`false` both have `E[∂²] = 0`. Through `widenJudge` the first shows `E[∂̃²] = 0` and the second
`E[∂̃²] = 1/4`. Total variation between the response laws is `1`, so the bound `3 TV` allows
this. -/
theorem judge_widens_deviance_gap :
    meanSqDeviance (PMF.pure true) constHalfPair = 0 ∧
      meanSqDeviance (PMF.pure false) constHalfPair = 0 ∧
      judgedMeanSqDeviance (PMF.pure true) widenJudge = 0 ∧
      judgedMeanSqDeviance (PMF.pure false) widenJudge = 1 / 4 := by
  have hpure : ∀ (y : Bool) (s : Bool → Fin 1 → ℝ), meanSqDevianceOf (PMF.pure y) s = 0 :=
    fun y s => by simp [meanSqDevianceOf_eq_sum_covariance, covariance_pure]
  refine ⟨hpure true _, hpure false _, ?_, ?_⟩
  · simp [judgedMeanSqDeviance, judgedLaw, widenJudge, meanSqDevianceOf_eq_sum_covariance,
      covariance_pure]
  · simp only [judgedMeanSqDeviance, judgedLaw, widenJudge, PMF.pure_bind, Bool.false_eq_true,
      ↓reduceIte, meanSqDevianceOf_eq_sum_covariance, covariance_self_eq, expectation_pmf_map,
      expectation_uniformResponses, Fintype.sum_bool, Fin.sum_univ_one, Fintype.card_bool]
    norm_num

end LeanInterp.Homogenization
