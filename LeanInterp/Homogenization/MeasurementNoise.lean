import LeanInterp.Homogenization.Measurement
import LeanInterp.Homogenization.Examples

/-!
# A noisy judge inflates the measured deviance (Section 4.2.2)

In practice a judge model scores each response, and the judge is noisy. We model the noise as an
independent draw per scored response. The observed score is `B̃(y) = B(y) + ε`. The noise `ε`
is drawn independently of the response, has mean `0` on every axis, and has variance `σᵢ²` on
axis `i`. Its set of draws is finite: the theorems assume `[Finite E]`. The observed deviance
`∂̃` is measured from the observed default behavior, the mean of the observed scores.

* **Inflation.** `E[∂̃²] = E[∂²] + (1/n) ∑ᵢ σᵢ²` (`observedMeanSqDeviance_eq`). The observed
  default equals the true default (`observedDefault_eq`).
* **Clipping breaks it.** A judge whose output is clipped to `[0, 1]` violates the identity
  (`clipped_identity_fails`). The correction below fails too (`clipped_correction_fails`).
* **Correction.** Judge every response twice, independently. Half the mean squared gap between
  the two judgments is `(1/n) ∑ᵢ σᵢ²` (`expectedJudgmentGap_eq`). Subtracting it from `E[∂̃²]`
  recovers `E[∂²]` exactly (`observedMeanSqDeviance_sub_gap`). These are identities between
  expectations. A sample estimate of `E[∂̃²]` comes from the U-statistic of `Measurement.lean`
  applied to the observed scores.
* **A homogenized model looks diverse.** If `E[∂²] = 0`, the observed `E[∂̃²]` is the mean noise
  variance (`homogenized_looks_diverse`). With one axis and noise `±1/10` the observed values are
  `E[∂̃²] = 1/100` and `E[∂̃] = 1/10` (`homogenized_example`, in `MeasurementNoiseMean.lean`).

The bounds on the unsquared mean `E[∂̃]` are in `MeasurementNoiseMean.lean`.

## Main declarations

* `expectation_prodPMF`, `meanSqDevianceOf_prodPMF_add`: independent score parts add their mean
  squared deviances.
* `JudgeNoise`, `noiseVariance`, `observedScore`, `observedMeanSqDeviance`.
* `observedMeanSqDeviance_eq`, `observedDefault_eq`.
* `judgmentGap`, `expectedJudgmentGap_eq`, `observedMeanSqDeviance_sub_gap`.
* `clip`, `clippedScore`, `clipped_identity_fails`, `clipped_correction_fails`.
* `homogenized_looks_diverse`.

`prodPMF` (from `Common/DStoch.lean`) is the law of an independent pair. `uniformResponses` (from
`Examples.lean`) is the uniform distribution, and `evenSplit` scores `false` as `0` and `true` as
`1`.
-/

namespace LeanInterp.Homogenization

open Finset LeanInterp.DStoch

-- `prodPMF` needs both factors in one universe.
universe u

variable {Y E : Type u} {n : ℕ}

/-! ### Independent parts of a score -/

/-- **Expectations under an independent pair.** Draw `y` from `P` and `e` from `Q` independently.
The mean of `f(y, e)` is the mean over `y` of the mean over `e`. -/
theorem expectation_prodPMF [Finite Y] [Finite E] (P : PMF Y) (Q : PMF E) (f : Y × E → ℝ) :
    expectation (prodPMF P Q) f = expectation P fun y => expectation Q fun e => f (y, e) := by
  unfold prodPMF
  rw [expectation_bind]
  congr 1
  funext y
  rw [expectation_bind]
  simp only [expectation_pure]

/-- The mean of `c + g` is `c + E[g]`. -/
theorem expectation_const_add [Finite E] (Q : PMF E) (c : ℝ) (g : E → ℝ) :
    expectation Q (fun e => c + g e) = c + expectation Q g := by
  rw [expectation_add', expectation_const]

/-- The mean of `(c + g)²` is `c² + 2 c E[g] + E[g²]`. -/
theorem expectation_const_add_sq [Finite E] (Q : PMF E) (c : ℝ) (g : E → ℝ) :
    expectation Q (fun e => (c + g e) ^ 2) =
      c ^ 2 + 2 * c * expectation Q g + expectation Q (fun e => g e ^ 2) := by
  have h : (fun e => (c + g e) ^ 2) = fun e => (c ^ 2 + (2 * c) * g e) + g e ^ 2 :=
    funext fun e => by ring
  rw [h, expectation_add', expectation_add', expectation_const, expectation_const_mul]

/-- **Variances of independent parts add.** If `f` depends only on `y` and `g` only on `e`, and
`y` and `e` are independent, then `Var[f + g] = Var[f] + Var[g]`. -/
theorem covariance_prodPMF_add [Finite Y] [Finite E] (P : PMF Y) (Q : PMF E) (f : Y → ℝ)
    (g : E → ℝ) :
    covariance (prodPMF P Q) (fun p => f p.1 + g p.2) (fun p => f p.1 + g p.2) =
      covariance P f f + covariance Q g g := by
  have hcross : expectation P (fun y => 2 * f y * expectation Q g) =
      2 * expectation Q g * expectation P f := by
    rw [show (fun y => 2 * f y * expectation Q g) = fun y => (2 * expectation Q g) * f y from
      funext fun y => by ring, expectation_const_mul]
  have hmean : expectation P (fun y => f y + expectation Q g) =
      expectation P f + expectation Q g := by
    rw [expectation_add', expectation_const]
  simp only [covariance_self_eq, expectation_prodPMF, expectation_const_add,
    expectation_const_add_sq]
  rw [expectation_add', expectation_add', expectation_const, hcross, hmean]
  ring

/-- **Mean squared deviances of independent parts add.** The score `s(y) + t(e)` has mean
squared deviance `E[∂²(s)] + E[∂²(t)]` when `y` and `e` are independent. Each part is measured
from its own mean, so the parts need not have mean zero. -/
theorem meanSqDevianceOf_prodPMF_add [Finite Y] [Finite E] (P : PMF Y) (Q : PMF E)
    (s : Y → Fin n → ℝ) (t : E → Fin n → ℝ) :
    meanSqDevianceOf (prodPMF P Q) (fun p i => s p.1 i + t p.2 i) =
      meanSqDevianceOf P s + meanSqDevianceOf Q t := by
  simp only [meanSqDevianceOf_eq_sum_covariance]
  rw [← add_div, ← sum_add_distrib]
  exact congrArg (· / (n : ℝ)) (sum_congr rfl fun i _ =>
    covariance_prodPMF_add P Q (fun y => s y i) (fun e => t e i))

/-! ### The noise model -/

/-- **Judge noise.** A finite distribution `law` of noise draws `e`, each adding the vector
`noise e` to the scores. Every axis has mean zero. -/
structure JudgeNoise (E : Type u) (n : ℕ) where
  /-- The distribution of a noise draw. -/
  law : PMF E
  /-- The noise vector added to the scores by the draw `e`. -/
  noise : E → Fin n → ℝ
  /-- The noise has mean zero on every axis: the judge is unbiased. -/
  mean_zero : ∀ i, expectation law (fun e => noise e i) = 0

/-- **The noise variance** `σᵢ²` on axis `i`, defined as the mean square of the noise. It is the
variance because the noise has mean zero. -/
noncomputable def noiseVariance (ε : JudgeNoise E n) (i : Fin n) : ℝ :=
  expectation ε.law fun e => ε.noise e i ^ 2

/-- **The observed score** `B̃(y) = B(y) + ε.noise e` of a response `y` under the noise draw `e`.
It may leave `[0, 1]`. -/
def observedScore (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) (p : Y × E) :
    Fin n → ℝ :=
  fun i => B.score p.1 i + ε.noise p.2 i

/-- **The observed mean squared deviance** `E[∂̃²]`. Draw a response from `P` and an independent
noise draw, then measure the observed score from the observed default behavior. -/
noncomputable def observedMeanSqDeviance [Finite Y] [Finite E] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) : ℝ :=
  meanSqDevianceOf (prodPMF P ε.law) (observedScore B ε)

/-- The mean squared deviance of the noise alone is the mean noise variance. -/
theorem meanSqDevianceOf_noise [Finite E] (ε : JudgeNoise E n) :
    meanSqDevianceOf ε.law ε.noise = (∑ i, noiseVariance ε i) / n := by
  simp only [meanSqDevianceOf_eq_sum_covariance, covariance_self_eq, ε.mean_zero, noiseVariance]
  norm_num

/-- **The observed default is the true default.** Unbiased noise does not move the mean. -/
theorem observedDefault_eq [Finite Y] [Finite E] (P : PMF Y) (B : BehaviorCharacterization Y n)
    (ε : JudgeNoise E n) : meanVec (prodPMF P ε.law) (observedScore B ε) = defaultBehavior P B := by
  funext i
  simp only [meanVec, observedScore, expectation_prodPMF, expectation_const_add, ε.mean_zero,
    add_zero]
  rfl

/-- **Judge noise inflates the mean squared deviance** (our addition to Section 4.2.2).
`E[∂̃²] = E[∂²] + (1/n) ∑ᵢ σᵢ²`. -/
theorem observedMeanSqDeviance_eq [Finite Y] [Finite E] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) :
    observedMeanSqDeviance P B ε = meanSqDeviance P B + (∑ i, noiseVariance ε i) / n := by
  have h : observedMeanSqDeviance P B ε = meanSqDevianceOf (prodPMF P ε.law)
      (fun p i => B.score p.1 i + ε.noise p.2 i) := rfl
  rw [h, meanSqDevianceOf_prodPMF_add,
    meanSqDevianceOf_noise, meanSqDeviance_eq_meanSqDevianceOf]

/-! ### The correction with two judgments per response -/

/-- **The judgment gap**: half the squared `RMS` distance between two judgments of one response.
It is a squared quantity, comparable with `∂²`. A triple `(y, e₁, e₂)` holds a response and two
independent noise draws. -/
noncomputable def judgmentGap (score : Y × E → Fin n → ℝ) (p : Y × (E × E)) : ℝ :=
  rms (fun i => score (p.1, p.2.1) i - score (p.1, p.2.2) i) ^ 2 / 2

/-- **The expected judgment gap** under a response from `P` and two independent noise draws. -/
noncomputable def expectedJudgmentGap [Finite Y] [Finite E] (P : PMF Y) (Q : PMF E)
    (score : Y × E → Fin n → ℝ) : ℝ :=
  expectation (prodPMF P (prodPMF Q Q)) (judgmentGap score)

/-- **The judgment gap measures the noise.** Half the mean squared gap between two independent
judgments of the same response is `(1/n) ∑ᵢ σᵢ²`. The response cancels from the gap. -/
theorem expectedJudgmentGap_eq [Finite Y] [Finite E] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) :
    expectedJudgmentGap P ε.law (observedScore B ε) = (∑ i, noiseVariance ε i) / n := by
  have hgap : ∀ p : Y × (E × E), judgmentGap (observedScore B ε) p =
      (1 / 2) * rms (fun i => ε.noise p.2.1 i - ε.noise p.2.2 i) ^ 2 := fun p => by
    simp only [judgmentGap, observedScore, add_sub_add_left_eq_sub]
    ring
  unfold expectedJudgmentGap
  simp only [hgap, expectation_prodPMF, expectation_const_mul, expectation_const]
  rw [expectation_pair_rms_sq, meanSqDevianceOf_noise]
  ring

/-- **The correction is exact in expectation** (our addition to Section 4.2.2). Subtracting the
expected judgment gap from the observed `E[∂̃²]` gives the true `E[∂²]`. -/
theorem observedMeanSqDeviance_sub_gap [Finite Y] [Finite E] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) :
    observedMeanSqDeviance P B ε - expectedJudgmentGap P ε.law (observedScore B ε) =
      meanSqDeviance P B := by
  rw [observedMeanSqDeviance_eq, expectedJudgmentGap_eq]
  ring

/-! ### A homogenized model looks diverse -/

/-- **Noise makes a homogenized model look diverse.** If every response scores the default
(`E[∂²] = 0`), the observed `E[∂̃²]` is the mean noise variance `(1/n) ∑ᵢ σᵢ²`. It is positive as
soon as one axis has noise. -/
theorem homogenized_looks_diverse [Finite Y] [Finite E] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) (h0 : meanSqDeviance P B = 0) :
    observedMeanSqDeviance P B ε = (∑ i, noiseVariance ε i) / n ∧
      ((∃ i, 0 < noiseVariance ε i) → 0 < observedMeanSqDeviance P B ε) := by
  rw [observedMeanSqDeviance_eq, h0, zero_add]
  refine ⟨rfl, fun ⟨i, hi⟩ => ?_⟩
  have hnn : ∀ j, 0 ≤ noiseVariance ε j := fun j =>
    expectation_nonneg' ε.law fun e => sq_nonneg _
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  exact div_pos (lt_of_lt_of_le hi (single_le_sum (fun j _ => hnn j) (mem_univ i))) hn

/-! ### A clipped judge -/

/-- **Clipping to `[0, 1]`**, as a judge does when it must output a valid score. -/
noncomputable def clip (x : ℝ) : ℝ := max 0 (min 1 x)

/-- **The clipped observed score** `clip(B(y) + ε(e))`, axis by axis. -/
noncomputable def clippedScore (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n)
    (p : Y × E) : Fin n → ℝ :=
  fun i => clip (B.score p.1 i + ε.noise p.2 i)

/-- **The noise `±1/2`** on one axis, each sign with probability `1/2`. -/
noncomputable def halfNoise : JudgeNoise Bool 1 where
  law := uniformResponses Bool
  noise e _ := if e then 1 / 2 else -1 / 2
  mean_zero _ := by
    rw [expectation_uniformResponses, Fintype.sum_bool]
    norm_num

/-- The noise `±1/2` has variance `1/4`. -/
theorem halfNoise_variance : noiseVariance halfNoise 0 = 1 / 4 := by
  simp only [noiseVariance, halfNoise, expectation_uniformResponses, Fintype.sum_bool]
  norm_num

/-- The even split at `0` and `1` has `E[∂²] = 1/4`. -/
theorem split_meanSqDeviance : meanSqDeviance (uniformResponses Bool) evenSplit = 1 / 4 := by
  simp only [meanSqDeviance_eq_meanSqDevianceOf, meanSqDevianceOf_eq_sum_covariance,
    covariance_self_eq, expectation_uniformResponses, Fintype.sum_bool, Fin.sum_univ_one,
    evenSplit]
  norm_num

/-- The clipped observed scores of the even split under `halfNoise`. Reading `true` as `1` and
`false` as `0`, the clipped score of `(y, e)` is `(y + e)/2`. -/
theorem clippedScore_split (y e : Bool) :
    clippedScore evenSplit halfNoise (y, e) 0 =
      (if y then 1 else 0) / 2 + (if e then 1 else 0) / 2 := by
  cases y <;> cases e <;> norm_num [clippedScore, clip, evenSplit, halfNoise]

/-- **Clipping breaks the inflation identity** (counterexample). Score the even split at `0` and
`1` and add the noise `±1/2`, then clip to `[0, 1]`. The noise has mean zero and is independent
of the response. The identity predicts `E[∂̃²] = 1/4 + 1/4 = 1/2`. The clipped judge gives
`1/8`. -/
theorem clipped_identity_fails :
    meanSqDevianceOf (prodPMF (uniformResponses Bool) halfNoise.law)
        (clippedScore evenSplit halfNoise) = 1 / 8 ∧
      meanSqDeviance (uniformResponses Bool) evenSplit +
        (∑ i, noiseVariance halfNoise i) / (1 : ℕ) = 1 / 2 := by
  -- The second conjunct is the right side of `observedMeanSqDeviance_eq` with `n = 1`.
  refine ⟨?_, ?_⟩
  · simp only [meanSqDevianceOf_eq_sum_covariance, covariance_self_eq, Fin.sum_univ_one,
      expectation_prodPMF, clippedScore_split]
    simp only [halfNoise, expectation_uniformResponses, Fintype.sum_bool]
    norm_num
  · rw [split_meanSqDeviance, Fin.sum_univ_one, halfNoise_variance]
    norm_num

/-- **Clipping breaks the correction too** (counterexample). On the same instance the expected
judgment gap is `1/16`. The corrected estimate `1/8 − 1/16 = 1/16` misses the true `E[∂²] = 1/4`.
-/
theorem clipped_correction_fails :
    expectedJudgmentGap (uniformResponses Bool) halfNoise.law
        (clippedScore evenSplit halfNoise) = 1 / 16 ∧
      meanSqDevianceOf (prodPMF (uniformResponses Bool) halfNoise.law)
          (clippedScore evenSplit halfNoise) -
        expectedJudgmentGap (uniformResponses Bool) halfNoise.law
          (clippedScore evenSplit halfNoise) ≠
        meanSqDeviance (uniformResponses Bool) evenSplit := by
  have hgap : expectedJudgmentGap (uniformResponses Bool) halfNoise.law
      (clippedScore evenSplit halfNoise) = 1 / 16 := by
    simp only [expectedJudgmentGap, judgmentGap, expectation_prodPMF, rms_one_axis, sq_abs,
      clippedScore_split]
    simp only [halfNoise, expectation_uniformResponses, Fintype.sum_bool]
    norm_num
  refine ⟨hgap, ?_⟩
  rw [hgap, clipped_identity_fails.1, split_meanSqDeviance]
  norm_num

end LeanInterp.Homogenization
