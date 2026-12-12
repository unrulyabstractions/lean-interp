import LeanInterp.Homogenization.AxisEffective
import LeanInterp.Homogenization.AxisWhitening

/-!
# Ideal properties of a behavior characterization: whitened deviance with a pseudo-inverse
(Section 5)

`AxisWhitening.lean` measures the **orientation** `B(y) − d` of a response `y` in the metric
`Σ₀⁻¹` of a fixed reference model `P₀`. Here `d = E_P B` is the **default**, the mean score under
the model `P`. Duplicating an axis makes `Σ₀` singular, Lean sets `Σ₀⁻¹ = 0`, and that
whitened deviance becomes `0` for every response. Here we replace `Σ₀⁻¹` by the pseudo-inverse
`Σ₀⁺` (`AxisPseudoInverse.lean`):

  `∂⁺(y) = √((B(y) − d)ᵀ Σ₀⁺ (B(y) − d))`.

It agrees with the old whitened deviance whenever `Σ₀` is invertible
(`pinvWhitenedDeviance_eq_whitenedDeviance`). It is invariant under every affine re-encoding
`B ↦ A B + c` with `L A = 1`, so in particular under duplication
(`pinvWhitenedDeviance_affine`, `behaviorPinvWhitenedDeviance_duplicateAxisAt`). That closes the
duplication case left open in `AxisWhitening.lean`. It is zero exactly at the default
(`pinvWhitenedDeviance_eq_zero_iff`).

Two hypotheses appear. The response `y` has positive probability under `P₀`, and `P ≪ P₀`. Both
hold when `P₀` has full support. Under them the orientation lies in the range of `Σ₀`
(`mulVec_pseudoInverse_centered`), where every generalized inverse gives the same quadratic form.

## Main declarations

* `pinvWhitenedNorm`, `pinvWhitenedDeviance`, `behaviorPinvWhitenedDeviance`.
* `mulVec_pseudoInverse_centered`: the orientation lies in the range of `Σ₀`.
* `pinvWhitenedDeviance_affine` and its instances for duplicating, negating, permuting axes.
* `pinvWhitenedDeviance_eq_zero_iff`.
-/

namespace LeanInterp.Homogenization

open Finset Matrix

variable {Y : Type*} {n m : ℕ}

/-- **Whitened norm with a pseudo-inverse**: `√(uᵀ S⁺ u)`. For an invertible positive
semidefinite `S` it is `whitenedNorm S u` (`pinvWhitenedNorm_eq_whitenedNorm`). -/
noncomputable def pinvWhitenedNorm (S : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  Real.sqrt (u ⬝ᵥ (pseudoInverse S *ᵥ u))

/-- **Whitened deviance with a pseudo-inverse** of a response `y`. The metric is the
pseudo-inverse of the covariance of the score `f` under the reference `P₀`. The orientation is
measured from the default of the model `P`. -/
noncomputable def pinvWhitenedDeviance (P₀ P : PMF Y) (f : Y → Fin n → ℝ) (y : Y) : ℝ :=
  pinvWhitenedNorm (covMat P₀ f) (f y - meanVec P f)

/-- **Whitened deviance with a pseudo-inverse of a behavior characterization** `B`, with
reference `P₀` and model `P`. -/
noncomputable def behaviorPinvWhitenedDeviance (P₀ P : PMF Y) (B : BehaviorCharacterization Y n)
    (y : Y) : ℝ :=
  pinvWhitenedDeviance P₀ P B.score y

/-- **The pseudo-inverse norm extends the inverse norm**: they agree when `S` is positive
semidefinite and invertible. -/
theorem pinvWhitenedNorm_eq_whitenedNorm {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hdet : IsUnit S.det) (u : Fin n → ℝ) : pinvWhitenedNorm S u = whitenedNorm S u := by
  rw [pinvWhitenedNorm, whitenedNorm, pseudoInverse_eq_inv hS hdet]

/-- **With an invertible reference covariance, nothing changes**: the pseudo-inverse whitened
deviance is the whitened deviance of `AxisWhitening.lean`. -/
theorem pinvWhitenedDeviance_eq_whitenedDeviance [Finite Y] (P₀ P : PMF Y) (f : Y → Fin n → ℝ)
    (hdet : IsUnit (covMat P₀ f).det) (y : Y) :
    pinvWhitenedDeviance P₀ P f y = whitenedDeviance P₀ P f y :=
  pinvWhitenedNorm_eq_whitenedNorm (covMat_posSemidef P₀ f) hdet _

/-- The pseudo-inverse whitened deviance is nonnegative. -/
theorem pinvWhitenedDeviance_nonneg (P₀ P : PMF Y) (f : Y → Fin n → ℝ) (y : Y) :
    0 ≤ pinvWhitenedDeviance P₀ P f y :=
  Real.sqrt_nonneg _

/-! ### Quadratic forms on the range -/

/-- **On the range of `S`, every generalized inverse gives the same quadratic form.** If `S` is
symmetric and `S G S = S`, then `(S w)ᵀ G (S w) = wᵀ S w`. -/
theorem dotProduct_genInverse_mulVec {S G : Matrix (Fin n) (Fin n) ℝ} (hSt : Sᵀ = S)
    (hG : S * G * S = S) (w : Fin n → ℝ) :
    (S *ᵥ w) ⬝ᵥ (G *ᵥ (S *ᵥ w)) = w ⬝ᵥ (S *ᵥ w) := by
  have hmove : ∀ z, (S *ᵥ w) ⬝ᵥ z = w ⬝ᵥ (S *ᵥ z) := fun z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSt]
  rw [hmove, mulVec_mulVec, mulVec_mulVec, hG]

/-- Moving `Lᵀ` across a dot product: `(Lᵀ w)ᵀ z = wᵀ (L z)`. -/
theorem transpose_mulVec_dotProduct (L : Matrix (Fin n) (Fin m) ℝ) (w : Fin n → ℝ)
    (z : Fin m → ℝ) : (Lᵀ *ᵥ w) ⬝ᵥ z = w ⬝ᵥ (L *ᵥ z) := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- **The orientation lies in the range of `Σ₀`.** Let `y` have positive probability under `P₀`
and let `P ≪ P₀`. Then `u = f(y) − E_P f` satisfies `Σ₀ (Σ₀⁺ u) = u`. Each row of `1 − Σ₀ Σ₀⁺`
is a vector killed by `Σ₀`, and such a vector is orthogonal to `u`. -/
theorem mulVec_pseudoInverse_centered [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (f : Y → Fin n → ℝ) {y : Y} (hy : P₀ y ≠ 0) :
    covMat P₀ f *ᵥ (pseudoInverse (covMat P₀ f) *ᵥ (f y - meanVec P f)) = f y - meanVec P f := by
  set S := covMat P₀ f
  set G := pseudoInverse S
  set u := f y - meanVec P f
  have hS := covMat_posSemidef P₀ f
  -- Any vector killed by `S` is orthogonal to `u`.
  have horth : ∀ x, S *ᵥ x = 0 → u ⬝ᵥ x = 0 := fun x hx => by
    rw [sub_dotProduct, dotProduct_eq_of_covMat_mulVec_eq_zero hx hy,
      meanVec_dotProduct_eq_of_kernel hsupp hx, sub_self]
  -- The `i`th row of `1 − S G`, read as a vector, is killed by `S`.
  have hrow : ∀ i, S *ᵥ ((1 - S * G)ᵀ *ᵥ Pi.single i 1) = 0 := fun i => by
    rw [transpose_sub, transpose_one, transpose_mul, pseudoInverse_transpose,
      posSemidef_transpose_eq hS, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, mul_pseudoInverse_mul_self hS, sub_self, zero_mulVec]
  have hzero : (1 - S * G) *ᵥ u = 0 := funext fun i => by
    have h := horth _ (hrow i)
    rw [dotProduct_comm, transpose_mulVec_dotProduct, single_one_dotProduct] at h
    exact h
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero] at hzero
  exact hzero.symm

/-- The quadratic form at the orientation is `wᵀ Σ₀ w` with `w = Σ₀⁺ u`. -/
theorem centered_quadForm_eq [Finite Y] {P₀ P : PMF Y} (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0)
    (f : Y → Fin n → ℝ) {y : Y} (hy : P₀ y ≠ 0) :
    (f y - meanVec P f) ⬝ᵥ (pseudoInverse (covMat P₀ f) *ᵥ (f y - meanVec P f)) =
      (pseudoInverse (covMat P₀ f) *ᵥ (f y - meanVec P f)) ⬝ᵥ
        (covMat P₀ f *ᵥ (pseudoInverse (covMat P₀ f) *ᵥ (f y - meanVec P f))) := by
  have hS := covMat_posSemidef P₀ f
  have hrange := mulVec_pseudoInverse_centered hsupp f hy
  conv_lhs => rw [← hrange]
  exact dotProduct_genInverse_mulVec (posSemidef_transpose_eq hS)
    (mul_pseudoInverse_mul_self hS) _

/-! ### Invariance under re-encoding -/

/-- **The pseudo-inverse whitened deviance is invariant under affine re-encoding.** Map every
score to `A f(y) + c`, where `L A = 1`; the number of axes may grow. If `P₀ y ≠ 0` and `P ≪ P₀`,
the whitened deviance of `y` is unchanged. Write the orientation as `u = Σ₀ w`. After the
re-encoding it is `A u = (A Σ₀ Aᵀ)(Lᵀ w)`, and both quadratic forms equal `wᵀ Σ₀ w`. -/
theorem pinvWhitenedDeviance_affine [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (f : Y → Fin n → ℝ) {y : Y} (hy : P₀ y ≠ 0)
    {A : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin n) (Fin m) ℝ} (hLA : L * A = 1)
    (c : Fin m → ℝ) :
    pinvWhitenedDeviance P₀ P (fun y => A *ᵥ f y + c) y = pinvWhitenedDeviance P₀ P f y := by
  set S := covMat P₀ f
  set w := pseudoInverse S *ᵥ (f y - meanVec P f)
  have hS := covMat_posSemidef P₀ f
  have hS' := posSemidef_conj hS A
  have hAL : Aᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLA, transpose_one]
  have hrange : S *ᵥ w = f y - meanVec P f := mulVec_pseudoInverse_centered hsupp f hy
  -- The new orientation is `(A S Aᵀ)(Lᵀ w)`.
  have hnew : A *ᵥ f y + c - (A *ᵥ meanVec P f + c) = (A * S * Aᵀ) *ᵥ (Lᵀ *ᵥ w) := by
    have hpull : (A * S * Aᵀ) *ᵥ (Lᵀ *ᵥ w) = A *ᵥ (S *ᵥ w) := by
      rw [mulVec_mulVec, Matrix.mul_assoc (A * S), hAL, Matrix.mul_one, ← mulVec_mulVec]
    rw [hpull, hrange, add_sub_add_right_eq_sub, mulVec_sub]
  have hquad : (Lᵀ *ᵥ w) ⬝ᵥ ((A * S * Aᵀ) *ᵥ (Lᵀ *ᵥ w)) = w ⬝ᵥ (S *ᵥ w) := by
    rw [transpose_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec]
    congr 2
    simp only [← Matrix.mul_assoc, hLA, Matrix.one_mul]
    rw [Matrix.mul_assoc, hAL, Matrix.mul_one]
  rw [pinvWhitenedDeviance, pinvWhitenedNorm, covMat_affine, meanVec_affine, hnew,
    dotProduct_genInverse_mulVec (posSemidef_transpose_eq hS') (mul_pseudoInverse_mul_self hS'),
    hquad, pinvWhitenedDeviance, pinvWhitenedNorm, centered_quadForm_eq hsupp f hy]

/-- **Duplicating axis `k` keeps the pseudo-inverse whitened deviance** of every response in the
support of `P₀`, when `P ≪ P₀`. This closes the open duplication case of `AxisWhitening.lean`. -/
theorem behaviorPinvWhitenedDeviance_duplicateAxisAt [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n) (k : Fin n) {y : Y}
    (hy : P₀ y ≠ 0) :
    behaviorPinvWhitenedDeviance P₀ P (duplicateAxisAt B k) y =
      behaviorPinvWhitenedDeviance P₀ P B y := by
  rw [behaviorPinvWhitenedDeviance, behaviorPinvWhitenedDeviance, duplicateAxisAt,
    reindexAxes_score_eq]
  exact pinvWhitenedDeviance_affine hsupp _ hy
    (selector_mul_selector (t := Fin.castSucc) (duplicateIndex_castSucc k)) _

/-- **Negating axis `k` keeps the pseudo-inverse whitened deviance**, under the hypotheses of
`pinvWhitenedDeviance_affine`. -/
theorem behaviorPinvWhitenedDeviance_negateAxisAt [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n) (k : Fin n) {y : Y}
    (hy : P₀ y ≠ 0) :
    behaviorPinvWhitenedDeviance P₀ P (negateAxisAt B k) y =
      behaviorPinvWhitenedDeviance P₀ P B y := by
  have h : (negateAxisAt B k).score = fun y => flipSign k *ᵥ B.score y + Pi.single k 1 :=
    funext (negateAxisAt_score_eq B k)
  rw [behaviorPinvWhitenedDeviance, behaviorPinvWhitenedDeviance, h]
  exact pinvWhitenedDeviance_affine hsupp _ hy (flipSign_mul_self k) _

/-- **Permuting the axes keeps the pseudo-inverse whitened deviance**, under the hypotheses of
`pinvWhitenedDeviance_affine`. -/
theorem behaviorPinvWhitenedDeviance_permuteAxes [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (B : BehaviorCharacterization Y n)
    (σ : Equiv.Perm (Fin n)) {y : Y} (hy : P₀ y ≠ 0) :
    behaviorPinvWhitenedDeviance P₀ P (permuteAxes B σ) y =
      behaviorPinvWhitenedDeviance P₀ P B y := by
  rw [behaviorPinvWhitenedDeviance, behaviorPinvWhitenedDeviance, permuteAxes,
    reindexAxes_score_eq]
  exact pinvWhitenedDeviance_affine hsupp _ hy (selector_mul_selector σ.apply_symm_apply) _

/-! ### Zero exactly at the default -/

/-- **The pseudo-inverse whitened deviance is zero exactly at the default**, for a response in
the support of `P₀` and `P ≪ P₀`. No positive definiteness is needed: write `u = Σ₀ w`; then
`uᵀ Σ₀⁺ u = wᵀ Σ₀ w`, which vanishes only when `Σ₀ w = u = 0`. -/
theorem pinvWhitenedDeviance_eq_zero_iff [Finite Y] {P₀ P : PMF Y}
    (hsupp : ∀ y, P y ≠ 0 → P₀ y ≠ 0) (f : Y → Fin n → ℝ) {y : Y} (hy : P₀ y ≠ 0) :
    pinvWhitenedDeviance P₀ P f y = 0 ↔ f y = meanVec P f := by
  set w := pseudoInverse (covMat P₀ f) *ᵥ (f y - meanVec P f)
  have hS := covMat_posSemidef P₀ f
  have hrange : covMat P₀ f *ᵥ w = f y - meanVec P f := mulVec_pseudoInverse_centered hsupp f hy
  have hnonneg : 0 ≤ w ⬝ᵥ (covMat P₀ f *ᵥ w) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg w
  have hzero := hS.dotProduct_mulVec_zero_iff (x := w)
  simp only [star_trivial] at hzero
  rw [pinvWhitenedDeviance, pinvWhitenedNorm, centered_quadForm_eq hsupp f hy,
    Real.sqrt_eq_zero hnonneg, hzero, hrange, sub_eq_zero]

end LeanInterp.Homogenization
