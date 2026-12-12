import LeanInterp.Homogenization.AxisWhiteningPinv
import LeanInterp.Homogenization.AxisEffectiveBounds
import LeanInterp.Homogenization.AxisExamples
import LeanInterp.Homogenization.AxisTilt

/-!
# Effective number of axes: worked examples (Section 5)

Two examples for `AxisEffective.lean` and `AxisWhiteningPinv.lean`. In both the reference model
`P₀` is uniform, so the hypothesis `P ≪ P₀` holds for every model.

* **The even split and its duplicate.** One axis, two responses, one scoring `0` and one `1`.
  The effective number of axes is `1`, and it stays `1` when the axis is duplicated
  (`evenSplit_duplicate_effectiveAxisCount`), while `exp H` moves from `1` to `2`. The whitened
  deviance with `Σ₀⁻¹` drops to `0` on the duplicate, because Lean inverts a singular matrix to
  `0`. The pseudo-inverse version stays at `1` (`evenSplit_duplicate_pinvWhitenedDeviance`).
* **A tilt on three responses.** Two one-hot axes on responses `1` and `2`; response `0` scores
  `(0, 0)`. Tilting the uniform model toward response `0` with strength `β` gives
  `P_β = (1 − 2ε, ε, ε)` with `ε = 1/(e^β + 2)`. The covariance rank is `2` for every `β`
  (`tiltExample_covarianceRank`). The whitened variance is `6ε(2 − 3ε)`: it moves continuously
  with `β` and goes to `0` as the model concentrates. The effective number of axes is
  `2(2 − 3ε)² / ((2 − 3ε)² + (1 − 3ε)²)`: it is `2` at `β = 0`, moves continuously, and tends
  to `8/5` as `β → ∞`, but it is `0` at the limit point mass (`effectiveAxisCount_jumps`).

The last fact is a counterexample to one of the hoped-for properties. The participation ratio
is invariant under scaling the model's covariance (`participationRatio_smul`), so along the tilt
it does not shrink to `0` as the model concentrates. The whitened variance does shrink to `0`,
but it is not bounded by the number of axes (`evenSplit_axisWhitenedVariance_exceeds`). Neither
number alone does both jobs. Their minimum, the graded count of `AxisEffectiveBounds.lean`, does:
along the tilt it moves continuously from `2` to `0` (`tiltExample_gradedAxisCount`).

## Main declarations

* `evenSplit_effectiveAxisCount`, `evenSplit_duplicate_effectiveAxisCount`,
  `evenSplit_pinvWhitenedDeviance`, `evenSplit_duplicate_pinvWhitenedDeviance`,
  `evenSplit_duplicate_whitenedDeviance_eq_zero`.
* `oneHotPair`, `towardFirst`, `tiltModel`, `tiltShare`.
* `tiltExample_axisWhitenedVariance`, `tiltExample_effectiveAxisCount`,
  `tiltExample_covarianceRank`, `tiltExample_continuous`, `tiltExample_limits`,
  `effectiveAxisCount_jumps`.
* `tiltExample_gradedAxisCount`: the graded count of `AxisEffectiveBounds.lean` along the tilt.
* `evenSplit_axisWhitenedVariance_exceeds`: the whitened variance can exceed the number of axes.
-/

namespace LeanInterp.Homogenization

open Finset Matrix Filter Topology LeanInterp.Bridges

/-! ### The even split and its duplicate -/

/-- The covariance matrix of the even split under the uniform model is `[1/4]`. -/
theorem evenSplit_covMat : covMat (uniformResponses Bool) evenSplit.score = !![1 / 4] := by
  ext i j
  fin_cases i; fin_cases j
  simp [covMat, covariance_eq_sub, expectation_uniformResponses, evenSplit]
  norm_num

/-- **Sanity check: the effective number of axes of the even split is `1`.** At `P = P₀` it is
the covariance rank (`effectiveAxisCount_self_eq_covarianceRank`). -/
theorem evenSplit_effectiveAxisCount :
    effectiveAxisCount (uniformResponses Bool) (uniformResponses Bool) evenSplit.score = 1 := by
  rw [effectiveAxisCount_self_eq_covarianceRank, evenSplit_covarianceRank, Nat.cast_one]

/-- **Sanity check: duplicating the axis of the even split keeps the effective number of axes at
`1`**, while `exp H` moves from `1` to `2` (`duplicate_changes_profile_not_responses`). -/
theorem evenSplit_duplicate_effectiveAxisCount :
    effectiveAxisCount (uniformResponses Bool) (uniformResponses Bool)
      (duplicateAxisAt evenSplit 0).score = 1 := by
  rw [effectiveAxisCount_duplicateAxisAt (absCont_uniformResponses _),
    evenSplit_effectiveAxisCount]

/-- **Sanity check: the whitened variance of the even split and of its duplicate is `1`.** -/
theorem evenSplit_duplicate_axisWhitenedVariance :
    axisWhitenedVariance (uniformResponses Bool) (uniformResponses Bool)
      (duplicateAxisAt evenSplit 0).score = 1 := by
  rw [axisWhitenedVariance_duplicateAxisAt (absCont_uniformResponses _),
    axisWhitenedVariance_self, ← covarianceMatrix, ← covarianceRank, evenSplit_covarianceRank,
    Nat.cast_one]

/-- **Sanity check: the pseudo-inverse whitened deviance of the response `true` of the even split
is `1`.** The orientation is `1/2` and `Σ₀⁺ = Σ₀⁻¹ = [4]`. -/
theorem evenSplit_pinvWhitenedDeviance :
    behaviorPinvWhitenedDeviance (uniformResponses Bool) (uniformResponses Bool) evenSplit true =
      1 := by
  have hdet : IsUnit (covMat (uniformResponses Bool) evenSplit.score).det := by
    rw [evenSplit_covMat]; simp
  have hinv : (!![1 / 4] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![4] := by
    refine inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  rw [behaviorPinvWhitenedDeviance, pinvWhitenedDeviance_eq_whitenedDeviance _ _ _ hdet,
    whitenedDeviance, whitenedNorm, evenSplit_covMat, hinv]
  have hmean : meanVec (uniformResponses Bool) evenSplit.score = ![1 / 2] := by
    funext i; fin_cases i; simp [meanVec, expectation_uniformResponses, evenSplit]
  rw [hmean]
  simp [evenSplit, dotProduct, mulVec]
  norm_num

/-- **Sanity check: the duplicate keeps the pseudo-inverse whitened deviance at `1`**
(`behaviorPinvWhitenedDeviance_duplicateAxisAt`), although its reference covariance is
singular. -/
theorem evenSplit_duplicate_pinvWhitenedDeviance :
    behaviorPinvWhitenedDeviance (uniformResponses Bool) (uniformResponses Bool)
      (duplicateAxisAt evenSplit 0) true = 1 := by
  rw [behaviorPinvWhitenedDeviance_duplicateAxisAt (absCont_uniformResponses _) _ _
    (uniformResponses_bool_ne_zero true), evenSplit_pinvWhitenedDeviance]

/-- The reference covariance of the duplicated even split has every entry `1/4`. -/
theorem evenSplit_duplicate_covMat :
    covMat (uniformResponses Bool) (duplicateAxisAt evenSplit 0).score =
      !![1 / 4, 1 / 4; 1 / 4, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covMat, covariance_eq_sub, expectation_uniformResponses, duplicateAxisAt, reindexAxes,
      evenSplit] <;> norm_num

/-- **The inverse-based whitened deviance fails on the duplicate**: it is `0` at the response
`true`, which does not score the default. The reference covariance is singular and Lean sets its
inverse to `0`. This is why `AxisWhitening.lean` left duplication open. -/
theorem evenSplit_duplicate_whitenedDeviance_eq_zero :
    behaviorWhitenedDeviance (uniformResponses Bool) (uniformResponses Bool)
      (duplicateAxisAt evenSplit 0) true = 0 := by
  have hdet : ¬ IsUnit (!![1 / 4, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    simp [det_fin_two_of]
  rw [behaviorWhitenedDeviance, whitenedDeviance, whitenedNorm, evenSplit_duplicate_covMat,
    nonsing_inv_apply_not_isUnit _ hdet]
  simp

/-! ### A tilt on three responses -/

/-- Two one-hot axes on three responses: response `0` scores `(0, 0)`, response `1` scores
`(1, 0)` and response `2` scores `(0, 1)`. Under the uniform model the two axes are
affinely independent, so the reference covariance has full rank `2`. -/
noncomputable def oneHotPair : BehaviorCharacterization (Fin 3) 2 where
  score y := ![if y = 1 then 1 else 0, if y = 2 then 1 else 0]
  score_mem y i := by fin_cases i <;> fin_cases y <;> simp

/-- The reward of the tilt: `1` at response `0`, `0` elsewhere. -/
noncomputable def towardFirst (y : Fin 3) : ℝ := if y = 0 then 1 else 0

/-- **The tilted model** `P_β`: the uniform model on three responses, tilted toward response `0`
with strength `β` (`Bridges.tiltPMF`, Eq. A.8). -/
noncomputable def tiltModel (β : ℝ) : PMF (Fin 3) :=
  tiltPMF (uniformResponses (Fin 3)) towardFirst β

/-- The share `ε = 1/(e^β + 2)` that the tilted model gives to each of responses `1` and `2`. -/
noncomputable def tiltShare (β : ℝ) : ℝ := 1 / (Real.exp β + 2)

/-- The share lies strictly between `0` and `1/2`. -/
theorem tiltShare_pos_lt (β : ℝ) : 0 < tiltShare β ∧ tiltShare β < 1 / 2 := by
  have he := Real.exp_pos β
  refine ⟨by unfold tiltShare; positivity, ?_⟩
  rw [tiltShare, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Each response has probability `1/3` under the uniform model on three responses. -/
theorem uniformResponses_fin3_toReal (y : Fin 3) :
    (uniformResponses (Fin 3) y).toReal = 1 / 3 := by
  rw [uniformResponses, IsProbabilityVector.toPMF_toReal, uniformVector]
  simp

/-- **The tilted model is `(1 − 2ε, ε, ε)`.** -/
theorem tilt_towardFirst (β : ℝ) :
    tilt (fun y => (uniformResponses (Fin 3) y).toReal) towardFirst β =
      ![1 - 2 * tiltShare β, tiltShare β, tiltShare β] := by
  have hexp : ∀ y, Real.exp (β * towardFirst y) = ![Real.exp β, 1, 1] y := by
    intro y
    fin_cases y <;> simp [towardFirst]
  have hZ : tiltNorm (fun y => (uniformResponses (Fin 3) y).toReal) towardFirst β =
      (Real.exp β + 2) / 3 := by
    simp only [tiltNorm, uniformResponses_fin3_toReal, hexp, Fin.sum_univ_three]
    simp
    ring
  have hpos : 0 < Real.exp β + 2 := by positivity
  funext y
  rw [tilt_eq, hZ, uniformResponses_fin3_toReal, hexp]
  fin_cases y
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, tiltShare]
    field_simp
    ring
  all_goals
    simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val,
      tiltShare]
    field_simp

/-- **The covariance of the tilted model**: variances `ε(1 − ε)`, covariance `−ε²`. -/
theorem tiltModel_covMat (β : ℝ) :
    covMat (tiltModel β) oneHotPair.score =
      !![tiltShare β * (1 - tiltShare β), -tiltShare β ^ 2;
        -tiltShare β ^ 2, tiltShare β * (1 - tiltShare β)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covMat, covariance_eq_sub, tiltModel, expectation_tiltPMF, tilt_towardFirst,
      oneHotPair] <;> ring

/-- The reference covariance of the one-hot pair under the uniform model. -/
theorem oneHotPair_reference_covMat :
    covMat (uniformResponses (Fin 3)) oneHotPair.score = !![2 / 9, -1 / 9; -1 / 9, 2 / 9] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covMat, covariance_eq_sub, expectation_uniformResponses, oneHotPair] <;> norm_num

/-- The reference covariance is invertible. -/
theorem oneHotPair_reference_isUnit :
    IsUnit (covMat (uniformResponses (Fin 3)) oneHotPair.score).det := by
  rw [oneHotPair_reference_covMat]
  simp [det_fin_two_of]
  norm_num

/-- The inverse of the reference covariance. -/
theorem oneHotPair_reference_inv :
    (!![2 / 9, -1 / 9; -1 / 9, 2 / 9] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![6, 3; 3, 6] := by
  refine inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The positive quantity `(2 − 3ε)² + (1 − 3ε)² = 18 (ε − 1/2)² + 1/2`. -/
theorem tiltDenominator_pos (e : ℝ) : 0 < (2 - 3 * e) ^ 2 + (1 - 3 * e) ^ 2 := by
  nlinarith [sq_nonneg (e - 1 / 2)]

/-- **The whitened variance of the tilted model is `6ε(2 − 3ε)`.** -/
theorem tiltExample_axisWhitenedVariance (β : ℝ) :
    axisWhitenedVariance (uniformResponses (Fin 3)) (tiltModel β) oneHotPair.score =
      6 * tiltShare β * (2 - 3 * tiltShare β) := by
  rw [axisWhitenedVariance, whitenedVariance_of_isUnit (covMat_posSemidef _ _)
    oneHotPair_reference_isUnit, oneHotPair_reference_covMat, oneHotPair_reference_inv,
    tiltModel_covMat]
  simp [trace_fin_two]
  ring

/-- **The effective number of axes of the tilted model is
`2 (2 − 3ε)² / ((2 − 3ε)² + (1 − 3ε)²)`.** -/
theorem tiltExample_effectiveAxisCount (β : ℝ) :
    effectiveAxisCount (uniformResponses (Fin 3)) (tiltModel β) oneHotPair.score =
      2 * (2 - 3 * tiltShare β) ^ 2 / ((2 - 3 * tiltShare β) ^ 2 + (1 - 3 * tiltShare β) ^ 2) := by
  have he := (tiltShare_pos_lt β).1
  have hden := tiltDenominator_pos (tiltShare β)
  rw [effectiveAxisCount, participationRatio_of_isUnit (covMat_posSemidef _ _)
    oneHotPair_reference_isUnit, oneHotPair_reference_covMat, oneHotPair_reference_inv,
    tiltModel_covMat]
  simp only [cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, smul_cons,
    smul_eq_mul, mul_neg, Matrix.smul_empty, tail_cons, empty_vecMul, add_zero, add_cons,
    empty_add_empty, Matrix.symm_of, Matrix.empty_mul, coe_rowEquiv, row_of, trace_fin_two_of]
  rw [div_eq_div_iff (by nlinarith [mul_pos he he]) hden.ne']
  ring

/-- **The covariance rank of the tilted model is `2` for every `β`.** It cannot see how much the
model has concentrated. -/
theorem tiltExample_covarianceRank (β : ℝ) : covarianceRank (tiltModel β) oneHotPair = 2 := by
  obtain ⟨he, he2⟩ := tiltShare_pos_lt β
  have hdet : IsUnit (covMat (tiltModel β) oneHotPair.score) := by
    rw [isUnit_iff_isUnit_det, tiltModel_covMat, det_fin_two_of, isUnit_iff_ne_zero]
    have h : tiltShare β * (1 - tiltShare β) * (tiltShare β * (1 - tiltShare β)) -
        -tiltShare β ^ 2 * -tiltShare β ^ 2 = tiltShare β ^ 2 * (1 - 2 * tiltShare β) := by ring
    rw [h]
    exact mul_ne_zero (pow_ne_zero 2 he.ne') (by linarith)
  rw [covarianceRank, covarianceMatrix, rank_of_isUnit _ hdet, Fintype.card_fin]

/-- **Sanity check: at `β = 0` the tilted model is the reference, and both numbers are `2`**,
the number of axes (`axisWhitenedVariance_self`, `effectiveAxisCount_self`). -/
theorem tiltExample_at_zero :
    axisWhitenedVariance (uniformResponses (Fin 3)) (tiltModel 0) oneHotPair.score = 2 ∧
      effectiveAxisCount (uniformResponses (Fin 3)) (tiltModel 0) oneHotPair.score = 2 := by
  have h : tiltShare 0 = 1 / 3 := by norm_num [tiltShare]
  rw [tiltExample_axisWhitenedVariance, tiltExample_effectiveAxisCount, h]
  norm_num

/-- The share is continuous in `β`. -/
theorem continuous_tiltShare : Continuous tiltShare :=
  continuous_const.div (Real.continuous_exp.add continuous_const) fun β =>
    (by positivity : (0 : ℝ) < Real.exp β + 2).ne'

/-- **Both numbers move continuously with `β`.** -/
theorem tiltExample_continuous :
    Continuous (fun β =>
        axisWhitenedVariance (uniformResponses (Fin 3)) (tiltModel β) oneHotPair.score) ∧
      Continuous (fun β =>
        effectiveAxisCount (uniformResponses (Fin 3)) (tiltModel β) oneHotPair.score) := by
  have h := continuous_tiltShare
  have hlin : ∀ a : ℝ, Continuous fun β => a - 3 * tiltShare β := fun a =>
    continuous_const.sub (continuous_const.mul h)
  simp only [tiltExample_axisWhitenedVariance, tiltExample_effectiveAxisCount]
  refine ⟨(continuous_const.mul h).mul (hlin 2), ?_⟩
  exact Continuous.div (continuous_const.mul ((hlin 2).pow 2)) (((hlin 2).pow 2).add
    ((hlin 1).pow 2)) fun β => (tiltDenominator_pos _).ne'

/-- The share goes to `0` as the tilt grows. -/
theorem tendsto_tiltShare : Tendsto tiltShare atTop (𝓝 0) := by
  have h : Tendsto (fun β => Real.exp β + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ Real.tendsto_exp_atTop
  have hfun : tiltShare = (fun β => Real.exp β + 2)⁻¹ := by
    funext β
    rw [tiltShare, one_div, Pi.inv_apply]
  rw [hfun]
  exact h.inv_tendsto_atTop

/-- **As `β → ∞` the model concentrates on response `0`, the whitened variance goes to `0`, and
the effective number of axes goes to `8/5`.** -/
theorem tiltExample_limits :
    Tendsto (fun β => (tiltModel β 0).toReal) atTop (𝓝 1) ∧
      Tendsto (fun β =>
        axisWhitenedVariance (uniformResponses (Fin 3)) (tiltModel β) oneHotPair.score)
        atTop (𝓝 0) ∧
      Tendsto (fun β =>
        effectiveAxisCount (uniformResponses (Fin 3)) (tiltModel β) oneHotPair.score)
        atTop (𝓝 (8 / 5)) := by
  have h := tendsto_tiltShare
  have hprob : ∀ β, (tiltModel β 0).toReal = 1 - 2 * tiltShare β := fun β => by
    rw [tiltModel, tiltPMF, IsProbabilityVector.toPMF_toReal, tilt_towardFirst]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [hprob]
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul h) : Tendsto
      (fun β => 1 - 2 * tiltShare β) atTop (𝓝 (1 - 2 * 0)))
  · simp only [tiltExample_axisWhitenedVariance]
    simpa using ((tendsto_const_nhds.mul h).mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul h)) : Tendsto (fun β => 6 * tiltShare β * (2 - 3 * tiltShare β))
        atTop (𝓝 (6 * 0 * (2 - 3 * 0))))
  · simp only [tiltExample_effectiveAxisCount]
    have hnum : Tendsto (fun β => 2 * (2 - 3 * tiltShare β) ^ 2) atTop
        (𝓝 (2 * (2 - 3 * 0) ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h)).pow 2)
    have hden : Tendsto (fun β => (2 - 3 * tiltShare β) ^ 2 + (1 - 3 * tiltShare β) ^ 2) atTop
        (𝓝 ((2 - 3 * 0) ^ 2 + (1 - 3 * 0) ^ 2)) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h)).pow 2).add
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h)).pow 2)
    have hlim := hnum.div hden (by norm_num)
    convert hlim using 2
    norm_num

/-- **The effective number of axes jumps at homogenization** (a counterexample to asking it to
be graded). Along the tilt it tends to `8/5` while the model tends to the point mass on
response `0`. At that point mass it is `0` (`effectiveAxisCount_eq_zero_iff`). The whitened
variance has no jump: it tends to `0` (`tiltExample_limits`). -/
theorem effectiveAxisCount_jumps :
    Tendsto (fun β =>
        effectiveAxisCount (uniformResponses (Fin 3)) (tiltModel β) oneHotPair.score)
        atTop (𝓝 (8 / 5)) ∧
      effectiveAxisCount (uniformResponses (Fin 3)) (PMF.pure 0) oneHotPair.score = 0 := by
  refine ⟨tiltExample_limits.2.2, ?_⟩
  have h : covMat (PMF.pure (0 : Fin 3)) oneHotPair.score = 0 := covarianceMatrix_pure 0 _
  simp [effectiveAxisCount, h, participationRatio, whitenedVariance, whitenedSpread]

/-- **The graded count moves continuously with `β`, from `2` at `β = 0` to `0` as `β → ∞`,
while the covariance rank stays `2`.** This is the behavior asked of a graded effective number of
axes, and the effective number of axes alone does not have it (`effectiveAxisCount_jumps`). -/
theorem tiltExample_gradedAxisCount :
    gradedAxisCount (uniformResponses (Fin 3)) (tiltModel 0) oneHotPair.score = 2 ∧
      Continuous (fun β =>
        gradedAxisCount (uniformResponses (Fin 3)) (tiltModel β) oneHotPair.score) ∧
      Tendsto (fun β =>
        gradedAxisCount (uniformResponses (Fin 3)) (tiltModel β) oneHotPair.score)
        atTop (𝓝 0) ∧
      ∀ β, covarianceRank (tiltModel β) oneHotPair = 2 := by
  obtain ⟨hv0, hn0⟩ := tiltExample_at_zero
  obtain ⟨hvc, hnc⟩ := tiltExample_continuous
  obtain ⟨-, hvl, hnl⟩ := tiltExample_limits
  refine ⟨?_, hvc.min hnc, ?_, tiltExample_covarianceRank⟩
  · rw [gradedAxisCount, hv0, hn0, min_self]
  · have h := hvl.min hnl
    rwa [min_eq_left (by norm_num : (0 : ℝ) ≤ 8 / 5)] at h

/-! ### The whitened variance is not bounded by the number of axes -/

/-- The reference covariance of the even split under the model `(9/10, 1/10)` is `[9/100]`. -/
theorem evenSplit_baseTenth_covMat : covMat baseTenth evenSplit.score = !![9 / 100] := by
  ext i j
  fin_cases i; fin_cases j
  simp [covMat, covariance_eq_sub, expectation_eq_sum, baseTenth_toReal, evenSplit]
  norm_num

/-- **The whitened variance can exceed the number of axes.** Take the even split with one axis,
the reference `P₀ = (9/10, 1/10)` and the uniform model. The model is more spread than the
reference, and its whitened variance is `(1/4)/(9/100) = 25/9 > 1`. So the whitened variance
measures an amount of variance, not a count of axes. -/
theorem evenSplit_axisWhitenedVariance_exceeds :
    axisWhitenedVariance baseTenth (uniformResponses Bool) evenSplit.score = 25 / 9 := by
  have hdet : IsUnit (covMat baseTenth evenSplit.score).det := by
    rw [evenSplit_baseTenth_covMat]; simp
  have hinv : (!![9 / 100] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![100 / 9] := by
    refine inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  rw [axisWhitenedVariance, whitenedVariance_of_isUnit (covMat_posSemidef _ _) hdet,
    evenSplit_baseTenth_covMat, hinv, evenSplit_covMat]
  simp [trace_fin_one]
  norm_num

end LeanInterp.Homogenization
