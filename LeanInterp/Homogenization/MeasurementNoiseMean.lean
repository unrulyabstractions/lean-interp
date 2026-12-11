import LeanInterp.Homogenization.MeasurementNoise

/-!
# The unsquared mean deviance under judge noise (Section 4.2.2)

`MeasurementNoise.lean` shows that judge noise adds exactly `(1/n) ∑ᵢ σᵢ²` to the mean squared
deviance. The unsquared mean `E[∂̃]` has no exact formula of this kind. The noise enters inside a
square root, so `E[∂̃]` depends on the shape of the noise. Its variance alone does not fix
`E[∂̃]` (`observedExpectedDeviance_not_determined`). Two bounds hold instead. Write
`σ̄ = √((1/n) ∑ᵢ σᵢ²)`.

* **From above, by Jensen:** `E[∂̃] ≤ √(E[∂²] + σ̄²)` (`observedExpectedDeviance_le_sqrt`).
* **Two-sided, by the triangle inequality:** `|E[∂̃] − E[∂]| ≤ E[RMS(ε)] ≤ σ̄`
  (`abs_observedExpectedDeviance_sub_le`, `meanNoiseSize_le`). Noise moves the mean deviance by
  at most the typical size of one noise vector.

## Main declarations

* `expectedDevianceOf`, `observedExpectedDeviance`, `meanNoiseSize`.
* `expectation_le_sqrt_expectation_sq`, `expectedDevianceOf_le_sqrt`: Jensen's inequality.
* `abs_rms_add_sub_rms_le`: the triangle inequality for `RMS`.
* `observedExpectedDeviance_le_sqrt`, `abs_observedExpectedDeviance_sub_le`, `meanNoiseSize_le`,
  `observedExpectedDeviance_mem`.
* `homogenized_example`: a fully homogenized model observed through noise `±1/10`.
* `observedExpectedDeviance_not_determined`: two noises with equal variance give different
  `E[∂̃]`.
-/

namespace LeanInterp.Homogenization

open Finset LeanInterp.DStoch

universe u

/-! ### Jensen's inequality and the triangle inequality -/

section General

variable {Ω : Type*} {n : ℕ}

/-- **The expected deviance of a score function** `s` under `P`, measured from its mean. -/
noncomputable def expectedDevianceOf (P : PMF Ω) (s : Ω → Fin n → ℝ) : ℝ :=
  expectation P fun ω => rms (fun i => s ω i - meanVec P s i)

/-- For a behavior characterization the general definition is the paper's `E[∂]` (Eq. 13). -/
theorem expectedDeviance_eq_expectedDevianceOf {Y : Type*} [Finite Y] (P : PMF Y)
    (B : BehaviorCharacterization Y n) : expectedDeviance P B = expectedDevianceOf P B.score :=
  rfl

/-- **Jensen's inequality for the square root.** `E[f] ≤ √(E[f²])`, since the variance of `f` is
nonnegative. -/
theorem expectation_le_sqrt_expectation_sq [Finite Ω] (P : PMF Ω) (f : Ω → ℝ) :
    expectation P f ≤ Real.sqrt (expectation P fun ω => f ω ^ 2) := by
  have hvar : 0 ≤ covariance P f f :=
    expectation_nonneg' P fun ω => mul_self_nonneg (f ω - expectation P f)
  rw [covariance_self_eq] at hvar
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

/-- **The mean deviance is at most the root of the mean squared deviance.** -/
theorem expectedDevianceOf_le_sqrt [Finite Ω] (P : PMF Ω) (s : Ω → Fin n → ℝ) :
    expectedDevianceOf P s ≤ Real.sqrt (meanSqDevianceOf P s) :=
  expectation_le_sqrt_expectation_sq P _

/-- `RMS` is the Euclidean norm divided by `√n`. -/
theorem rms_eq_norm (v : Fin n → ℝ) :
    rms v = ‖WithLp.toLp 2 v‖ / Real.sqrt n := by
  rw [rms, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **The triangle inequality for `RMS`.** Adding `w` moves `RMS(v)` by at most `RMS(w)`. -/
theorem abs_rms_add_sub_rms_le (v w : Fin n → ℝ) :
    |rms (fun i => v i + w i) - rms v| ≤ rms w := by
  have hsum : WithLp.toLp 2 (fun i => v i + w i) = WithLp.toLp 2 v + WithLp.toLp 2 w := rfl
  rw [rms_eq_norm, rms_eq_norm, rms_eq_norm, ← sub_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _), hsum]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  simpa using abs_norm_sub_norm_le (WithLp.toLp 2 v + WithLp.toLp 2 w) (WithLp.toLp 2 v)

/-- Expectation commutes with subtraction. -/
theorem expectation_sub' [Finite Ω] (P : PMF Ω) (f g : Ω → ℝ) :
    expectation P (fun ω => f ω - g ω) = expectation P f - expectation P g := by
  have hneg : expectation P (fun ω => -g ω) = -expectation P g := by
    simpa using expectation_const_mul P (-1) g
  simp only [sub_eq_add_neg]
  rw [expectation_add', hneg]

/-- An expectation is bounded in absolute value by the expectation of a pointwise bound. -/
theorem abs_expectation_le [Finite Ω] (P : PMF Ω) {f g : Ω → ℝ} (h : ∀ ω, |f ω| ≤ g ω) :
    |expectation P f| ≤ expectation P g := by
  have hneg : expectation P (fun ω => -g ω) = -expectation P g := by
    simpa using expectation_const_mul P (-1) g
  rw [abs_le]
  constructor
  · rw [← hneg]; exact expectation_mono' P fun ω => (abs_le.1 (h ω)).1
  · exact expectation_mono' P fun ω => (abs_le.1 (h ω)).2

end General

/-! ### The unsquared mean under judge noise -/

variable {Y E : Type u} {n : ℕ}

/-- **The observed expected deviance** `E[∂̃]`: the mean of the observed deviance, measured from
the observed default behavior. -/
noncomputable def observedExpectedDeviance [Finite Y] [Finite E] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) : ℝ :=
  expectedDevianceOf (prodPMF P ε.law) (observedScore B ε)

/-- **The typical size of one noise vector**, `E[RMS(ε)]`. -/
noncomputable def meanNoiseSize [Finite E] (ε : JudgeNoise E n) : ℝ :=
  expectation ε.law fun e => rms (ε.noise e)

/-- **Jensen's bound under noise** (our addition to Section 4.2.2).
`E[∂̃] ≤ √(E[∂²] + (1/n) ∑ᵢ σᵢ²)`. -/
theorem observedExpectedDeviance_le_sqrt [Finite Y] [Finite E] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) :
    observedExpectedDeviance P B ε ≤
      Real.sqrt (meanSqDeviance P B + (∑ i, noiseVariance ε i) / n) := by
  rw [← observedMeanSqDeviance_eq]
  exact expectedDevianceOf_le_sqrt _ _

/-- **The typical noise size is at most `σ̄`**: `E[RMS(ε)] ≤ √((1/n) ∑ᵢ σᵢ²)`. -/
theorem meanNoiseSize_le [Finite E] (ε : JudgeNoise E n) :
    meanNoiseSize ε ≤ Real.sqrt ((∑ i, noiseVariance ε i) / n) := by
  have hzero : meanVec ε.law ε.noise = 0 := funext ε.mean_zero
  rw [← meanSqDevianceOf_noise, meanSqDevianceOf, hzero]
  simp only [Pi.zero_apply, sub_zero]
  exact expectation_le_sqrt_expectation_sq ε.law fun e => rms (ε.noise e)

/-- **`E[∂̃]` as a double average.** It is the mean of `RMS(θ(y) + ε.noise e)` over the response
`y` and the noise draw `e`. Here `θ(y) = B(y) − d` is the orientation (Eq. 10): the offset of `y`
from the true default `d`. -/
theorem observedExpectedDeviance_eq [Finite Y] [Finite E] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) :
    observedExpectedDeviance P B ε = expectation P fun y => expectation ε.law fun e =>
      rms (fun i => orientation B (defaultBehavior P B) y i + ε.noise e i) := by
  rw [observedExpectedDeviance, expectedDevianceOf, observedDefault_eq, expectation_prodPMF]
  congr 1
  funext y
  congr 1
  funext e
  congr 1
  funext i
  simp only [observedScore, orientation]
  ring

/-- **Noise moves the mean deviance by at most the noise size** (our addition to Section 4.2.2).
`|E[∂̃] − E[∂]| ≤ E[RMS(ε)]`. -/
theorem abs_observedExpectedDeviance_sub_le [Finite Y] [Finite E] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) :
    |observedExpectedDeviance P B ε - expectedDeviance P B| ≤ meanNoiseSize ε := by
  set θ := orientation B (defaultBehavior P B)
  have hinner : ∀ y, |(expectation ε.law fun e => rms (fun i => θ y i + ε.noise e i)) -
      rms (θ y)| ≤ meanNoiseSize ε := fun y => by
    rw [← expectation_sub_const]
    exact abs_expectation_le ε.law fun e => abs_rms_add_sub_rms_le (θ y) (ε.noise e)
  have hdiff : observedExpectedDeviance P B ε - expectedDeviance P B =
      expectation P fun y => (expectation ε.law fun e => rms (fun i => θ y i + ε.noise e i)) -
        rms (θ y) := by
    rw [observedExpectedDeviance_eq, expectation_sub']
    rfl
  rw [hdiff]
  calc _ ≤ expectation P (fun _ => meanNoiseSize ε) := abs_expectation_le P hinner
    _ = meanNoiseSize ε := expectation_const P _

/-- **The two-sided bound with `σ̄`.** `E[∂] − σ̄ ≤ E[∂̃] ≤ E[∂] + σ̄`, where
`σ̄ = √((1/n) ∑ᵢ σᵢ²)`. -/
theorem observedExpectedDeviance_mem [Finite Y] [Finite E] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (ε : JudgeNoise E n) :
    observedExpectedDeviance P B ε ∈ Set.Icc
      (expectedDeviance P B - Real.sqrt ((∑ i, noiseVariance ε i) / n))
      (expectedDeviance P B + Real.sqrt ((∑ i, noiseVariance ε i) / n)) := by
  have h := (abs_observedExpectedDeviance_sub_le P B ε).trans (meanNoiseSize_le ε)
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-! ### Examples on a fully homogenized model -/

/-- **A fully homogenized model**: a single response, scored `1/2` on one axis. -/
noncomputable def constHalf : BehaviorCharacterization Unit 1 where
  score _ _ := 1 / 2
  score_mem _ _ := by norm_num

/-- **The noise `±1/10`** on one axis, each sign with probability `1/2`. -/
noncomputable def tenthNoise : JudgeNoise Bool 1 where
  law := uniformResponses Bool
  noise e _ := if e then 1 / 10 else -1 / 10
  mean_zero _ := by
    rw [expectation_uniformResponses, Fintype.sum_bool]
    norm_num

/-- **The noise `±1/5` on one draw in four**: `−1/5` and `1/5` with probability `1/8` each, and
`0` otherwise. Its variance is `1/100`, the same as `tenthNoise`. -/
noncomputable def spikeNoise : JudgeNoise (Fin 8) 1 where
  law := uniformResponses (Fin 8)
  noise e _ := ![-1 / 5, 1 / 5, 0, 0, 0, 0, 0, 0] e
  mean_zero _ := by
    rw [expectation_uniformResponses, Fin.sum_univ_eight]
    norm_num

/-- On the homogenized model the observed deviance is the size of the noise. -/
theorem observedExpectedDeviance_constHalf {E : Type} [Finite E] (ε : JudgeNoise E 1) :
    observedExpectedDeviance (PMF.pure ()) constHalf ε =
      expectation ε.law fun e => |ε.noise e 0| := by
  rw [observedExpectedDeviance_eq, expectation_pure]
  congr 1
  funext e
  rw [rms_one_axis]
  simp [orientation, defaultBehavior, expectation_pure, constHalf]

/-- **Sanity check: noise `±1/10` on a fully homogenized model.** The true `E[∂²]` and `E[∂]` are
`0`. The observed values are `E[∂̃²] = 1/100` and `E[∂̃] = 1/10`, the size of the noise. -/
theorem homogenized_example :
    meanSqDeviance (PMF.pure ()) constHalf = 0 ∧ expectedDeviance (PMF.pure ()) constHalf = 0 ∧
      observedMeanSqDeviance (PMF.pure ()) constHalf tenthNoise = 1 / 100 ∧
      observedExpectedDeviance (PMF.pure ()) constHalf tenthNoise = 1 / 10 := by
  have hdev : ∀ y, localDeviance (PMF.pure ()) constHalf y = 0 := fun y => by
    rw [localDeviance, deviance_one_axis]
    simp [defaultBehavior, expectation_pure, constHalf]
  have hsq : meanSqDeviance (PMF.pure ()) constHalf = 0 := by
    simp [meanSqDeviance, hdev, expectation_const]
  have hmean : expectedDeviance (PMF.pure ()) constHalf = 0 := by
    rw [expectedDeviance, show localDeviance (PMF.pure ()) constHalf = fun _ => 0 from
      funext hdev, expectation_const]
  refine ⟨hsq, hmean, ?_, ?_⟩
  · rw [(homogenized_looks_diverse _ _ tenthNoise hsq).1, Fin.sum_univ_one]
    simp only [noiseVariance, tenthNoise, expectation_uniformResponses, Fintype.sum_bool]
    norm_num
  · rw [observedExpectedDeviance_constHalf]
    simp only [tenthNoise, expectation_uniformResponses, Fintype.sum_bool]
    norm_num [abs_of_pos]

/-- **No exact formula for `E[∂̃]`.** On the same homogenized
model, `tenthNoise` and `spikeNoise` have the same variance `1/100`. They give `E[∂̃] = 1/10` and
`E[∂̃] = 1/20`. So `E[∂̃]` is not a function of `E[∂]`, `E[∂²]` and the noise variances. -/
theorem observedExpectedDeviance_not_determined :
    noiseVariance tenthNoise 0 = 1 / 100 ∧ noiseVariance spikeNoise 0 = 1 / 100 ∧
      observedExpectedDeviance (PMF.pure ()) constHalf tenthNoise = 1 / 10 ∧
      observedExpectedDeviance (PMF.pure ()) constHalf spikeNoise = 1 / 20 := by
  refine ⟨?_, ?_, homogenized_example.2.2.2, ?_⟩
  · simp only [noiseVariance, tenthNoise, expectation_uniformResponses, Fintype.sum_bool]
    norm_num
  · simp only [noiseVariance, spikeNoise, expectation_uniformResponses, Fin.sum_univ_eight]
    norm_num
  · rw [observedExpectedDeviance_constHalf]
    simp only [spikeNoise, expectation_uniformResponses, Fin.sum_univ_eight]
    norm_num

end LeanInterp.Homogenization
