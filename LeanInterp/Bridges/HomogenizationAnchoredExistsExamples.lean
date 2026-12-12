import LeanInterp.Bridges.HomogenizationAnchoredOneAxis
import LeanInterp.Bridges.HomogenizationAnchoredExamples

/-!
# Bridge: worked examples for the anchored multiplier (a variant of Rios-Sialer, Appendix A)

The theorems of `HomogenizationAnchoredExists.lean` and `HomogenizationAnchoredOneAxis.lean`
assume a base of full support, and the general existence theorem also takes a second
distribution of full support whose mean is the target. This file gives worked examples where
these hypotheses hold and the conclusions are not trivial.

* `uniformThree_anchoredTilt_exists`: a target that is not the base mean. The example
  `anchorThree` of `HomogenizationAnchoredExamples.lean` has three responses scoring `0`, `1/10`
  and `1` on one axis. Under the uniform distribution the mean score is `11/30`; under the base
  `(9/20, 1/2, 1/20)` it is `1/10`. Some multiplier still anchors the tilt at `11/30`.
* `anchorThree_anchoredXeno_eq`: on the three-response example the canonical anchored model is
  the explicit model `anchorThreePMF` with multiplier `ν = −4β/5 ≠ 0`.
* `anchorThree_centered_constraint`: the centering hypothesis of `centered_meanSq_le` holds in
  that example with `ν = −4β/5`.
* `anchorFour`, `anchorFour_meanSq_monotoneOn`, `anchorFour_no_overshoot`: one axis with four
  responses scoring `0, 1/5, 1/2, 1` under the uniform base. Responses score both above and
  below the default `17/40`, and we have no closed form for the multiplier. The existence theorem
  still gives the anchored model, and it neither overshoots nor lowers `E_β[∂_β²]`.
-/

namespace LeanInterp.Bridges

open Finset Real LeanInterp LeanInterp.Homogenization

/-! ### A target away from the base mean -/

/-- The uniform distribution on three responses, as a real vector. -/
noncomputable def uniformThreeVec : Fin 3 → ℝ := fun _ => 1 / 3

/-- The uniform vector is a distribution. -/
theorem uniformThreeVec_isProbabilityVector : IsProbabilityVector uniformThreeVec :=
  ⟨fun _ => by norm_num [uniformThreeVec], by
    simp only [uniformThreeVec, Fin.sum_univ_three]; norm_num⟩

/-- The uniform mean score of `anchorThree` is `11/30`, away from the base mean `1/10`. -/
theorem uniformThree_mean :
    ∑ y, uniformThreeVec y * anchorThree.score y 0 = 11 / 30 ∧
      ∑ y, baseThreeVec y * anchorThree.score y 0 = 1 / 10 := by
  simp only [Fin.sum_univ_three, uniformThreeVec, baseThreeVec, anchorThree]
  norm_num

/-- **Sanity: a target that is not the base mean.** Every hypothesis of
`exists_isAnchored_anchoredTilt` holds with the base `(9/20, 1/2, 1/20)`, the uniform `w`, the
rewards `(1/10, 0, 9/10)` (the stray rewards of `anchorThree`) and `β = 1`. So some multiplier
anchors the tilt at the uniform mean `11/30`. -/
theorem uniformThree_anchoredTilt_exists :
    ∃ ν : Fin 1 → ℝ, IsAnchored anchorThree.score
      (fun i => ∑ y, uniformThreeVec y * anchorThree.score y i)
      (anchoredTilt baseThreeVec ![1 / 10, 0, 9 / 10] anchorThree.score 1 ν) :=
  exists_isAnchored_anchoredTilt baseThreeVec_isProbabilityVector
    (fun y => by fin_cases y <;> norm_num [baseThreeVec]) _ _ one_ne_zero
    uniformThreeVec_isProbabilityVector (fun _ => by norm_num [uniformThreeVec])

/-! ### The explicit three-response example -/

/-- **Sanity: the canonical anchored model in the explicit example.** For `β > 0` the canonical
model `anchoredXeno` on the three-response example is `anchorThreePMF β`, the anchored tilt with
multiplier `ν = −4β/5`. -/
theorem anchorThree_anchoredXeno_eq {β : ℝ} (hβ : 0 < β) :
    anchoredXeno baseThree anchorThree β = anchorThreePMF β :=
  ((anchorThree_isAnchoredXeno hβ).eq_anchoredXeno baseThree_ne_zero hβ).symm

/-- The centered scores of the three-response example, `0 − 1/10`, `1/10 − 1/10`, `1 − 1/10`. -/
noncomputable def centeredThree : Fin 3 → ℝ := ![-1 / 10, 0, 9 / 10]

/-- **Sanity: the centering hypothesis of `centered_meanSq_le`.** With the base
`(9/20, 1/2, 1/20)`, the centered scores `(−1/10, 0, 9/10)` and `ν = −4β/5`, the centered score
has mean `0` under the tilt at every `β`: both nonzero responses get the exponent `9β/50`, and
`(9/20)(1/10) = (1/20)(9/10)`. -/
theorem anchorThree_centered_constraint (β : ℝ) :
    ∑ y, baseThreeVec y * centeredThree y *
      exp (β * |centeredThree y| + (-4 * β / 5) * centeredThree y) = 0 := by
  have e₀ : β * |(-1 / 10 : ℝ)| + (-4 * β / 5) * (-1 / 10) = 9 * β / 50 := by
    rw [abs_of_neg (by norm_num)]; ring
  have e₂ : β * |(9 / 10 : ℝ)| + (-4 * β / 5) * (9 / 10) = 9 * β / 50 := by
    rw [abs_of_pos (by norm_num)]; ring
  simp only [Fin.sum_univ_three, baseThreeVec, centeredThree, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e₀, e₂]
  ring

/-! ### Four responses on one axis, no closed form -/

/-- **Four responses on one axis**, scoring `0`, `1/5`, `1/2` and `1`. -/
noncomputable def anchorFour : BehaviorCharacterization (Fin 4) 1 where
  score y _ := ![0, 1 / 5, 1 / 2, 1] y
  score_mem y _ := by fin_cases y <;> norm_num

/-- The uniform probabilities on four responses. -/
noncomputable def uniformFourVec : Fin 4 → ℝ := fun _ => 1 / 4

/-- The uniform vector on four responses is a distribution. -/
theorem uniformFourVec_isProbabilityVector : IsProbabilityVector uniformFourVec :=
  ⟨fun _ => by norm_num [uniformFourVec], by
    simp only [uniformFourVec, Fin.sum_univ_four]; norm_num⟩

/-- **The uniform base** on four responses. -/
noncomputable def uniformFour : PMF (Fin 4) := uniformFourVec_isProbabilityVector.toPMF

/-- The uniform base gives each response probability `1/4`. -/
theorem uniformFour_toReal (y : Fin 4) : (uniformFour y).toReal = 1 / 4 :=
  IsProbabilityVector.toPMF_toReal _ y

/-- The uniform base on four responses has full support. -/
theorem uniformFour_ne_zero (y : Fin 4) : uniformFour y ≠ 0 := by
  intro h
  have := uniformFour_toReal y
  rw [h, ENNReal.toReal_zero] at this
  norm_num at this

/-- Under the uniform base the default of `anchorFour` is `17/40`: responses lie on both sides. -/
theorem uniformFour_default : defaultBehavior uniformFour anchorFour 0 = 17 / 40 := by
  rw [defaultBehavior_eq_sum]
  simp only [Fin.sum_univ_four, uniformFour_toReal, anchorFour]
  norm_num

/-- **Sanity: one axis, four responses.** The model `anchoredXeno` on `anchorFour` with the
uniform base is anchored xeno-reproduction at every `β > 0`. Its mean square deviance is
nondecreasing in `β`. -/
theorem anchorFour_meanSq_monotoneOn :
    (∀ β, 0 < β → IsAnchoredXeno uniformFour anchorFour β (anchoredXeno uniformFour anchorFour β)) ∧
    MonotoneOn (fun β => meanSqDeviance (anchoredXeno uniformFour anchorFour β) anchorFour)
      (Set.Ioi 0) :=
  ⟨fun _ hβ => anchoredXeno_isAnchoredXeno _ uniformFour_ne_zero anchorFour hβ,
    anchoredXeno_meanSq_monotoneOn _ uniformFour_ne_zero anchorFour⟩

/-- **Sanity: no overshoot on four responses.** The anchored model on `anchorFour` with the
uniform base keeps the default, and its expected deviance is nondecreasing and never below the
base value. -/
theorem anchorFour_no_overshoot :
    (∀ β, 0 < β →
      disruptionScore uniformFour (anchoredXeno uniformFour anchorFour β) anchorFour = 0) ∧
    (∀ β, 0 < β → expectedDeviance uniformFour anchorFour ≤
      expectedDeviance (anchoredXeno uniformFour anchorFour β) anchorFour) ∧
    MonotoneOn (fun β => expectedDeviance (anchoredXeno uniformFour anchorFour β) anchorFour)
      (Set.Ioi 0) :=
  anchoredXeno_no_overshoot _ uniformFour_ne_zero anchorFour

end LeanInterp.Bridges
