import LeanInterp.Homogenization.AxisPseudoInverse
import LeanInterp.Homogenization.AxisPartitionRank

/-!
# Ideal properties of a behavior characterization: a graded effective number of axes (Section 5)

Section 5 reads `exp H` as an effective number of axes, where `H` is the entropy of the
normalized default behavior (the profile). Duplicating or negating an axis moves it
(`duplicate_changes_profile_not_responses`, `negate_changes_profile_not_responses`). The
covariance rank does not move. It counts every direction in which the scores vary, however
little. So it cannot tell a model that almost always gives one response from a balanced one
(`AxisCovariance.lean`).

We fix a **reference model** `P₀` once and for all, with covariance `Σ₀` of the scores. A model
`P` has covariance `Σ_P`. We whiten `Σ_P` by the pseudo-inverse of `Σ₀`
(`AxisPseudoInverse.lean`) and read two numbers from the whitened spread `M`.

* The **whitened variance** `tr(Σ₀⁺ Σ_P)` (`axisWhitenedVariance`): the total variance of the
  model in units of the reference. It is graded. Along a tilt toward one response it tends to
  `0` (`tiltExample_limits` in `AxisEffectiveExamples.lean`).
* The **effective number of axes** `(tr M)² / tr(M²)` (`effectiveAxisCount`), the participation
  ratio of `M`. It counts how many directions carry the variance, whatever its amount.

Both are invariant under every affine re-encoding `B ↦ A B + c` where `A` has a left inverse:
invertible maps, permutations, negations, and also duplications (`axisWhitenedVariance_affine`,
`effectiveAxisCount_affine`). Both equal the rank of `Σ₀` when `P = P₀`, so they equal the number
of axes when `Σ₀` has full rank. A model is **homogenized** when every response it can give has
the same score vector. Both numbers are `0` exactly when the model is homogenized.

Every result except the `P = P₀` case needs one hypothesis: every response that `P` can give,
`P₀` can give too (`P ≪ P₀`). It holds for every `P` when the reference has full support, for
instance the uniform distribution.

## Main declarations

* `covMat_posSemidef`, `kernelLE_covMat`: the covariance facts the matrix algebra needs.
* `axisWhitenedVariance`, `effectiveAxisCount`.
* `axisWhitenedVariance_affine`, `effectiveAxisCount_affine` and their instances for duplicating,
  negating and permuting axes.
* `axisWhitenedVariance_self`, `effectiveAxisCount_self`: the rank of `Σ₀` at `P = P₀`.
* `axisWhitenedVariance_eq_zero_iff`, `effectiveAxisCount_eq_zero_iff`: zero exactly at
  homogenization.
-/

namespace LeanInterp.Homogenization

open Finset Matrix

variable {Y : Type*} {n m : ℕ}

/-! ### Covariance matrices -/

/-- **A covariance matrix is positive semidefinite.** It is a nonnegative combination of outer
products `u uᵀ` (`covMat_eq_sum`). -/
theorem covMat_posSemidef [Finite Y] (P : PMF Y) (f : Y → Fin n → ℝ) :
    (covMat P f).PosSemidef := by
  have := Fintype.ofFinite Y
  rw [covMat_eq_sum]
  refine posSemidef_sum _ fun y _ => ?_
  have h := posSemidef_vecMulVec_self_star (f y - meanVec P f)
  rw [star_trivial] at h
  exact h.smul ENNReal.toReal_nonneg

/-- **The covariance matrix applied to `x`**: `Σ x = ∑_y P(y) ⟨u_y, x⟩ u_y`, where
`u_y = f(y) − E f` is the centered score. -/
theorem covMat_mulVec [Fintype Y] (P : PMF Y) (f : Y → Fin n → ℝ) (x : Fin n → ℝ) :
    covMat P f *ᵥ x =
      ∑ y, ((P y).toReal * ((f y - meanVec P f) ⬝ᵥ x)) • (f y - meanVec P f) := by
  rw [covMat_eq_sum, sum_mulVec]
  refine sum_congr rfl fun y _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- **The quadratic form of a covariance matrix** is the expected squared centered pairing:
`xᵀ Σ x = ∑_y P(y) ⟨u_y, x⟩²`. -/
theorem dotProduct_covMat_mulVec [Fintype Y] (P : PMF Y) (f : Y → Fin n → ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (covMat P f *ᵥ x) = ∑ y, (P y).toReal * ((f y - meanVec P f) ⬝ᵥ x) ^ 2 := by
  rw [covMat_mulVec, dotProduct_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x, mul_assoc, sq]

/-- **A vector the covariance kills is orthogonal to every centered score in the support.** -/
theorem centered_dotProduct_eq_zero [Finite Y] {P : PMF Y} {f : Y → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : covMat P f *ᵥ x = 0) {y : Y} (hy : P y ≠ 0) :
    (f y - meanVec P f) ⬝ᵥ x = 0 := by
  have := Fintype.ofFinite Y
  have hsum := dotProduct_covMat_mulVec P f x
  rw [hx, dotProduct_zero] at hsum
  have hterm := (sum_eq_zero_iff_of_nonneg fun z _ =>
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).1 hsum.symm y (mem_univ y)
  have hpos : (P y).toReal ≠ 0 := by simp [ENNReal.toReal_eq_zero_iff, P.apply_ne_top, hy]
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hterm).resolve_left hpos)

/-- Pairing the mean vector with `x` is the expectation of pairing the score with `x`. -/
theorem meanVec_dotProduct [Finite Y] (P : PMF Y) (f : Y → Fin n → ℝ) (x : Fin n → ℝ) :
    meanVec P f ⬝ᵥ x = expectation P fun y => f y ⬝ᵥ x := by
  simp only [dotProduct, meanVec]
  rw [expectation_finset_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← expectation_const_mul]
  simp only [mul_comm]

/-- **The covariance matrix vanishes exactly when the score is constant on the support**, for any
real vector score `f` (`covarianceMatrix_eq_zero_iff` is the case of a characterization). -/
theorem covMat_eq_zero_iff [Finite Y] (P : PMF Y) (f : Y → Fin n → ℝ) :
    covMat P f = 0 ↔ ∀ y, P y ≠ 0 → f y = meanVec P f := by
  have := Fintype.ofFinite Y
  refine ⟨fun h y hy => ?_, fun h => ?_⟩
  · funext i
    have hi := centered_dotProduct_eq_zero (x := Pi.single i 1) (by rw [h, zero_mulVec]) hy
    rwa [dotProduct_single_one, Pi.sub_apply, sub_eq_zero] at hi
  · rw [covMat_eq_sum]
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : P y = 0
    · simp [hy]
    · simp [h y hy]

/-- **On the support of the reference, a kernel vector of `Σ₀` pairs to a constant**:
`⟨f(y), x⟩ = ⟨E₀ f, x⟩` for every `y` with `P₀ y ≠ 0`. -/
theorem dotProduct_eq_of_covMat_mulVec_eq_zero [Finite Y] {P₀ : PMF Y} {f : Y → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : covMat P₀ f *ᵥ x = 0) {y : Y} (hy : P₀ y ≠ 0) :
    f y ⬝ᵥ x = meanVec P₀ f ⬝ᵥ x := by
  have h := centered_dotProduct_eq_zero hx hy
  rwa [sub_dotProduct, sub_eq_zero] at h

/-- **A kernel vector of `Σ₀` pairs equally with the means under `P` and `P₀`**, when
`P ≪ P₀`. -/
theorem meanVec_dotProduct_eq_of_kernel [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) {f : Y → Fin n → ℝ} {x : Fin n → ℝ}
    (hx : covMat P₀ f *ᵥ x = 0) : meanVec P f ⬝ᵥ x = meanVec P₀ f ⬝ᵥ x := by
  rw [meanVec_dotProduct]
  exact expectation_eq_of_support P fun y hy =>
    dotProduct_eq_of_covMat_mulVec_eq_zero hx (hsupp y hy)

/-- **The kernel condition holds when `P ≪ P₀`.** If every response with positive probability
under `P` has positive probability under `P₀`, every vector killed by `Σ₀` is killed by `Σ_P`.
On the support of `P₀` the pairing `⟨f(y), x⟩` is the constant `⟨E₀ f, x⟩`, so it is constant on
the support of `P` too. -/
theorem kernelLE_covMat [Finite Y] {P₀ P : PMF Y} (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0)
    (f : Y → Fin n → ℝ) : KernelLE (covMat P₀ f) (covMat P f) := by
  have := Fintype.ofFinite Y
  intro x hx
  rw [covMat_mulVec]
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : P y = 0
  · simp [hy]
  · rw [sub_dotProduct, dotProduct_eq_of_covMat_mulVec_eq_zero hx (hsupp y hy),
      meanVec_dotProduct_eq_of_kernel hsupp hx, sub_self, mul_zero, zero_smul]

/-- **A reference with full support meets the hypothesis `P ≪ P₀` for every `P`.**
The uniform distribution is such a reference. -/
theorem absCont_uniformResponses [Fintype Y] [Nonempty Y] (P : PMF Y) :
    ∀ y, P y ≠ 0 → uniformResponses Y y ≠ 0 := fun y _ => by
  have h : (uniformResponses Y y).toReal ≠ 0 := by
    rw [uniformResponses, IsProbabilityVector.toPMF_toReal, uniformVector]
    positivity
  exact fun h0 => h (by rw [h0, ENNReal.toReal_zero])

/-! ### The two numbers -/

/-- **The whitened variance** of the score `f` under the model `P`, in the units of the reference
`P₀`: `tr(Σ₀⁺ Σ_P)`. It is the rank of `Σ₀` at `P = P₀` and `0` exactly at homogenization.
Along a tilt toward one response it tends to `0` (`tiltExample_limits`). -/
noncomputable def axisWhitenedVariance (P₀ P : PMF Y) (f : Y → Fin n → ℝ) : ℝ :=
  whitenedVariance (covMat P₀ f) (covMat P f)

/-- **The effective number of axes** of the score `f` under the model `P`, with reference `P₀`:
the participation ratio `(tr M)² / tr(M²)` of the whitened spread `M = Σ₀^{+1/2} Σ_P Σ₀^{+1/2}`.
It counts the directions that carry the variance of the model, measured in the reference's
units. It is invariant under scaling `Σ_P` (`participationRatio_smul`). -/
noncomputable def effectiveAxisCount (P₀ P : PMF Y) (f : Y → Fin n → ℝ) : ℝ :=
  participationRatio (covMat P₀ f) (covMat P f)

/-! ### Invariance under re-encoding -/

/-- **The whitened variance is invariant under affine re-encoding.** Map every score to
`A f(y) + c`, where `A` has a left inverse `L` (`L A = 1`). The number of axes may grow, as when
an axis is duplicated. If `P ≪ P₀`, the whitened variance is unchanged. -/
theorem axisWhitenedVariance_affine [Finite Y] {P₀ P : PMF Y} (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0)
    (f : Y → Fin n → ℝ) {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin n) (Fin m) ℝ}
    (hLA : L * A = 1) (c : Fin m → ℝ) :
    axisWhitenedVariance P₀ P (fun y => A *ᵥ f y + c) = axisWhitenedVariance P₀ P f := by
  rw [axisWhitenedVariance, covMat_affine, covMat_affine]
  exact whitenedVariance_conj (covMat_posSemidef P₀ f) (covMat_posSemidef P f).1
    (kernelLE_covMat hsupp f) hLA

/-- **The effective number of axes is invariant under affine re-encoding**, under the hypotheses
of `axisWhitenedVariance_affine`. -/
theorem effectiveAxisCount_affine [Finite Y] {P₀ P : PMF Y} (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0)
    (f : Y → Fin n → ℝ) {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin n) (Fin m) ℝ}
    (hLA : L * A = 1) (c : Fin m → ℝ) :
    effectiveAxisCount P₀ P (fun y => A *ᵥ f y + c) = effectiveAxisCount P₀ P f := by
  rw [effectiveAxisCount, covMat_affine, covMat_affine]
  exact participationRatio_conj (covMat_posSemidef P₀ f) (covMat_posSemidef P f).1
    (kernelLE_covMat hsupp f) hLA

/-- The score of a reindexed characterization is a selection matrix applied to the old score. -/
theorem reindexAxes_score_eq (B : BehaviorCharacterization Y n) (s : Fin m → Fin n) :
    (reindexAxes B s).score = fun y => selector s *ᵥ B.score y + 0 := by
  funext y; rw [add_zero, selector_mulVec]; rfl

/-- **Duplicating axis `k` keeps the whitened variance**, when `P ≪ P₀`. The reference covariance
becomes singular, so we use the pseudo-inverse. -/
theorem axisWhitenedVariance_duplicateAxisAt [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n) (k : Fin n) :
    axisWhitenedVariance P₀ P (duplicateAxisAt B k).score = axisWhitenedVariance P₀ P B.score := by
  rw [duplicateAxisAt, reindexAxes_score_eq]
  exact axisWhitenedVariance_affine hsupp _
    (selector_mul_selector (t := Fin.castSucc) (duplicateIndex_castSucc k)) _

/-- **Duplicating axis `k` keeps the effective number of axes**, when `P ≪ P₀`. In contrast
`exp H` moves from `1` to `2` on the one-axis, two-response example `evenSplit`
(`duplicate_changes_profile_not_responses`). -/
theorem effectiveAxisCount_duplicateAxisAt [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n) (k : Fin n) :
    effectiveAxisCount P₀ P (duplicateAxisAt B k).score = effectiveAxisCount P₀ P B.score := by
  rw [duplicateAxisAt, reindexAxes_score_eq]
  exact effectiveAxisCount_affine hsupp _
    (selector_mul_selector (t := Fin.castSucc) (duplicateIndex_castSucc k)) _

/-- **Permuting the axes keeps the effective number of axes**, when `P ≪ P₀`. -/
theorem effectiveAxisCount_permuteAxes [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n)
    (σ : Equiv.Perm (Fin n)) :
    effectiveAxisCount P₀ P (permuteAxes B σ).score = effectiveAxisCount P₀ P B.score := by
  rw [permuteAxes, reindexAxes_score_eq]
  exact effectiveAxisCount_affine hsupp _ (selector_mul_selector σ.apply_symm_apply) _

/-- **Negating axis `k` keeps the effective number of axes**, when `P ≪ P₀`. -/
theorem effectiveAxisCount_negateAxisAt [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n) (k : Fin n) :
    effectiveAxisCount P₀ P (negateAxisAt B k).score = effectiveAxisCount P₀ P B.score := by
  have h : (negateAxisAt B k).score = fun y => flipSign k *ᵥ B.score y + Pi.single k 1 :=
    funext (negateAxisAt_score_eq B k)
  rw [h]
  exact effectiveAxisCount_affine hsupp _ (flipSign_mul_self k) _

/-- **Permuting the axes keeps the whitened variance**, when `P ≪ P₀`. -/
theorem axisWhitenedVariance_permuteAxes [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n)
    (σ : Equiv.Perm (Fin n)) :
    axisWhitenedVariance P₀ P (permuteAxes B σ).score = axisWhitenedVariance P₀ P B.score := by
  rw [permuteAxes, reindexAxes_score_eq]
  exact axisWhitenedVariance_affine hsupp _ (selector_mul_selector σ.apply_symm_apply) _

/-- **Negating axis `k` keeps the whitened variance**, when `P ≪ P₀`. -/
theorem axisWhitenedVariance_negateAxisAt [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n) (k : Fin n) :
    axisWhitenedVariance P₀ P (negateAxisAt B k).score = axisWhitenedVariance P₀ P B.score := by
  have h : (negateAxisAt B k).score = fun y => flipSign k *ᵥ B.score y + Pi.single k 1 :=
    funext (negateAxisAt_score_eq B k)
  rw [h]
  exact axisWhitenedVariance_affine hsupp _ (flipSign_mul_self k) _

/-! ### The reference model against itself -/

/-- **At `P = P₀` the whitened variance is the rank of `Σ₀`.** -/
theorem axisWhitenedVariance_self [Finite Y] (P₀ : PMF Y) (f : Y → Fin n → ℝ) :
    axisWhitenedVariance P₀ P₀ f = (covMat P₀ f).rank :=
  whitenedVariance_self (covMat_posSemidef P₀ f)

/-- **At `P = P₀` the effective number of axes is the rank of `Σ₀`.** -/
theorem effectiveAxisCount_self [Finite Y] (P₀ : PMF Y) (f : Y → Fin n → ℝ) :
    effectiveAxisCount P₀ P₀ f = (covMat P₀ f).rank :=
  participationRatio_self (covMat_posSemidef P₀ f)

/-- **At `P = P₀` the effective number of axes of a characterization is its covariance rank**, so
it is `n` when the axes are affinely independent on the support of `P₀`
(`affinelyIndependentAxes_support_iff_covarianceRank`). -/
theorem effectiveAxisCount_self_eq_covarianceRank [Finite Y] (P₀ : PMF Y)
    (B : BehaviorCharacterization Y n) : effectiveAxisCount P₀ P₀ B.score = covarianceRank P₀ B :=
  effectiveAxisCount_self P₀ B.score

/-! ### Zero exactly at homogenization -/

/-- **The whitened variance is zero exactly when the model is homogenized**: every response it
can give has the same score vector. We assume `P ≪ P₀`. -/
theorem axisWhitenedVariance_eq_zero_iff [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (f : Y → Fin n → ℝ) :
    axisWhitenedVariance P₀ P f = 0 ↔ ∀ y, P y ≠ 0 → f y = meanVec P f := by
  rw [axisWhitenedVariance, whitenedVariance_eq_zero_iff (covMat_posSemidef P₀ f)
    (covMat_posSemidef P f) (kernelLE_covMat hsupp f), covMat_eq_zero_iff]

/-- **The effective number of axes is zero exactly when the model is homogenized**, assuming
`P ≪ P₀`. -/
theorem effectiveAxisCount_eq_zero_iff [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (f : Y → Fin n → ℝ) :
    effectiveAxisCount P₀ P f = 0 ↔ ∀ y, P y ≠ 0 → f y = meanVec P f := by
  rw [effectiveAxisCount, participationRatio_eq_zero_iff (covMat_posSemidef P₀ f)
    (covMat_posSemidef P f) (kernelLE_covMat hsupp f), covMat_eq_zero_iff]

/-- **The effective number of axes is zero exactly when the expected deviance (Eq. 13) is
zero**, assuming `P ≪ P₀` and at least one axis. -/
theorem effectiveAxisCount_eq_zero_iff_expectedDeviance [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n) (hn : 0 < n) :
    effectiveAxisCount P₀ P B.score = 0 ↔ expectedDeviance P B = 0 := by
  rw [effectiveAxisCount_eq_zero_iff hsupp, expectedDeviance_eq_zero_iff P B hn]
  rfl

/-- The whitened variance is nonnegative. -/
theorem axisWhitenedVariance_nonneg [Finite Y] (P₀ P : PMF Y) (f : Y → Fin n → ℝ) :
    0 ≤ axisWhitenedVariance P₀ P f :=
  whitenedVariance_nonneg _ (covMat_posSemidef P f)

end LeanInterp.Homogenization
