import LeanInterp.Homogenization.Escort

/-!
# Escort sharpening on top of a filter: the linearization at the flat state

A linear filter across prompts never makes a model peakier. Peakiness needs a nonlinear step.
The simplest one is the **escort power** `σ_r(v)_y = v_y^r / ∑_z v_z^r` of Appendix B.5
(`escortWeight`), a temperature `1/r`. This file linearizes the map that first filters across
prompts and then sharpens each prompt:

  `G_r(p)(x) = σ_r((S p)(x))`,   `(S p)(x) = ∑_{x'} S(x, x') p(x')`.

Here `p` assigns a response vector to each prompt and `S` is a row-stochastic kernel on prompts.

* At the uniform vector `u`, the derivative of `σ_r` is `h ↦ r (h - mean(h))`. On directions
  that keep the total mass, it is `r` times the identity (`escortDeriv_uniform_of_sum_zero`).
* At the flat state `p ≡ u`, the derivative of `G_r` sends `H` to `r · S H` on such directions
  (`sharpenFilter_deriv_flat_apply`). If `φ` is an eigenvector of `S` with eigenvalue `μ` and `v`
  keeps the total mass, then `φ ⊗ v` is an eigenvector with eigenvalue `r μ`
  (`sharpenFilter_linearization_eigen`).
* The prompt-constant direction, the consensus mode, has eigenvalue `r`. No direction grows
  faster (`norm_sharpenFilter_deriv_flat_le`). So the flat state is linearly unstable exactly
  when `r > 1` (`sharpenFilter_flat_unstable_iff`).
* Every point mass is fixed by `σ_r`, and for `r > 1` the derivative there is `0`
  (`escortMap_pointMass_superattracting`). Peaks attract.

This is linear stability at two kinds of points only. We claim no global phase diagram.

## Main declarations

* `escortMap`, `escortMap_eq_escortWeight`, `escortDeriv`, `hasFDerivAt_escortMap`.
* `vecFilter`, `sharpenFilter`, `hasFDerivAt_sharpenFilter_flat`.
* `sharpenFilter_linearization_eigen`, `sharpenFilter_flat_unstable_iff`,
  `escortMap_pointMass_superattracting`.
-/

namespace LeanInterp.SpectralHomogenization

open Finset Filter Topology LeanInterp LeanInterp.Homogenization

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### The escort map on vectors -/

/-- **The escort map** `σ_r(v)_y = v_y^r / ∑_z v_z^r` on real vectors. On the shares of a
distribution it is the escort weight of Appendix B.5 (`escortMap_eq_escortWeight`). -/
noncomputable def escortMap (r : ℝ) (v : Y → ℝ) (y : Y) : ℝ := v y ^ r / ∑ z, v z ^ r

/-- On the shares of a distribution, the escort map is the escort weight (Eq. B.12). -/
theorem escortMap_eq_escortWeight (P : PMF Y) (r : ℝ) :
    escortMap r (fun y => (P y).toReal) = escortWeight P r := rfl

/-- **The derivative of the escort map**, as a linear map of the direction `h`:
`h ↦ (r v_y^{r-1} h_y S - v_y^r ∑_z r v_z^{r-1} h_z) / S²` with `S = ∑_z v_z^r`. -/
noncomputable def escortDerivLin (r : ℝ) (v : Y → ℝ) : (Y → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun h y := (r * v y ^ (r - 1) * h y * ∑ z, v z ^ r -
    v y ^ r * ∑ z, r * v z ^ (r - 1) * h z) / (∑ z, v z ^ r) ^ 2
  map_add' h k := by
    funext y
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c h := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show ∑ z, r * v z ^ (r - 1) * (c * h z) = c * ∑ z, r * v z ^ (r - 1) * h z by
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring]
    ring

/-- The derivative of the escort map as a continuous linear map. -/
noncomputable def escortDeriv (r : ℝ) (v : Y → ℝ) : (Y → ℝ) →L[ℝ] (Y → ℝ) :=
  LinearMap.toContinuousLinearMap (escortDerivLin r v)

/-- The derivative of the escort map, written out. -/
theorem escortDeriv_apply (r : ℝ) (v h : Y → ℝ) (y : Y) :
    escortDeriv r v h y = (r * v y ^ (r - 1) * h y * ∑ z, v z ^ r -
      v y ^ r * ∑ z, r * v z ^ (r - 1) * h z) / (∑ z, v z ^ r) ^ 2 := rfl

/-- **The escort map is differentiable** at every `v` where each power is differentiable
(`v_y ≠ 0` or `r ≥ 1`) and the normalizer `∑ v_z^r` is not `0`. -/
theorem hasFDerivAt_escortMap {r : ℝ} {v : Y → ℝ} (hv : ∀ y, v y ≠ 0 ∨ 1 ≤ r)
    (hS : ∑ z, v z ^ r ≠ 0) : HasFDerivAt (escortMap r) (escortDeriv r v) v := by
  rw [hasFDerivAt_pi']
  intro y
  have hN : ∀ z, HasFDerivAt (fun w : Y → ℝ => w z ^ r)
      ((r * v z ^ (r - 1)) • ContinuousLinearMap.proj z) v :=
    fun z => (hasFDerivAt_apply z v).rpow_const (hv z)
  have hsum : HasFDerivAt (fun w : Y → ℝ => ∑ z, w z ^ r)
      (∑ z, (r * v z ^ (r - 1)) • ContinuousLinearMap.proj z) v :=
    HasFDerivAt.fun_sum fun z _ => hN z
  have hinv := (hasDerivAt_inv hS).comp_hasFDerivAt v hsum
  have hprod := (hN y).mul hinv
  have hfun : (fun w : Y → ℝ => escortMap r w y) =
      (fun w : Y → ℝ => w y ^ r) * ((fun t : ℝ => t⁻¹) ∘ fun w => ∑ z, w z ^ r) := by
    funext w
    simp only [escortMap, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv]
  rw [hfun]
  convert hprod using 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, escortDeriv_apply,
    neg_smul, smul_neg, Function.comp_apply, add_apply, neg_apply, smul_apply, sum_apply,
    smul_eq_mul]
  field_simp
  ring

/-! ### At the uniform vector -/

/-- The uniform vector `u_y = 1 / |Y|`. -/
noncomputable def uniformVec (Y : Type*) [Fintype Y] : Y → ℝ := fun _ => 1 / Fintype.card Y

/-- **At the uniform vector the derivative removes the mean and scales by `r`** (target S11(i)):
`Dσ_r(u) h = r (h - (∑ h)/|Y|)`. -/
theorem escortDeriv_uniform_apply [Nonempty Y] (r : ℝ) (h : Y → ℝ) (y : Y) :
    escortDeriv r (uniformVec Y) h y = r * (h y - (∑ z, h z) / Fintype.card Y) := by
  have hN : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) < 1 / Fintype.card Y := by positivity
  have hcr : 0 < (1 / (Fintype.card Y : ℝ)) ^ r := Real.rpow_pos_of_pos hc r
  simp only [escortDeriv_apply, uniformVec, Real.rpow_sub_one hc.ne', sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum]
  field_simp

/-- **On directions that keep the total mass, the derivative at the uniform vector is `r` times
the identity** (target S11(i)). -/
theorem escortDeriv_uniform_of_sum_zero [Nonempty Y] (r : ℝ) {h : Y → ℝ}
    (hh : ∑ z, h z = 0) : escortDeriv r (uniformVec Y) h = r • h := by
  funext y
  rw [escortDeriv_uniform_apply, hh, zero_div, sub_zero, Pi.smul_apply, smul_eq_mul]

/-- The escort map is differentiable at the uniform vector, for every power `r`. -/
theorem hasFDerivAt_escortMap_uniform [Nonempty Y] (r : ℝ) :
    HasFDerivAt (escortMap r) (escortDeriv r (uniformVec Y)) (uniformVec Y) := by
  have hc : (0 : ℝ) < 1 / Fintype.card Y := by
    have : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
    positivity
  refine hasFDerivAt_escortMap (fun _ => Or.inl hc.ne') ?_
  simp only [uniformVec, sum_const, card_univ, nsmul_eq_mul]
  exact mul_ne_zero (by exact_mod_cast Fintype.card_pos.ne') (Real.rpow_pos_of_pos hc r).ne'

/-! ### At a point mass -/

section PointMass

variable [DecidableEq Y]

/-- **Every point mass is fixed by the escort map**, for `r ≠ 0`. -/
theorem escortMap_single {r : ℝ} (hr : r ≠ 0) (y : Y) :
    escortMap r (Pi.single y 1) = Pi.single y 1 := by
  have hpow : ∀ z, (Pi.single y (1 : ℝ) : Y → ℝ) z ^ r = (Pi.single y (1 : ℝ) : Y → ℝ) z :=
      fun z => by
    by_cases hz : z = y
    · subst hz; simp
    · simp [hz, Real.zero_rpow hr]
  funext z
  simp only [escortMap, hpow, sum_pi_single', mem_univ, ↓reduceIte, div_one]

/-- **For `r > 1` every point mass is superattracting** (target S11(iv)): the derivative of the
escort map at `δ_y` is `0`. The powers `v_z^r` have derivative `0` at `v_z = 0`, and at `z = y`
the numerator and the normalizer move together. -/
theorem escortMap_pointMass_superattracting {r : ℝ} (hr : 1 < r) (y : Y) :
    HasFDerivAt (escortMap r) (0 : (Y → ℝ) →L[ℝ] (Y → ℝ)) (Pi.single y 1) := by
  have hr0 : r ≠ 0 := by linarith
  have hr1 : r - 1 ≠ 0 := by linarith
  have hpow : ∀ s : ℝ, s ≠ 0 → ∀ z, (Pi.single y (1 : ℝ) : Y → ℝ) z ^ s =
      (Pi.single y (1 : ℝ) : Y → ℝ) z := fun s hs z => by
    by_cases hz : z = y
    · subst hz; simp
    · simp [hz, Real.zero_rpow hs]
  have hS : ∑ z, (Pi.single y (1 : ℝ) : Y → ℝ) z ^ r = 1 := by
    simp only [hpow r hr0, sum_pi_single', mem_univ, ↓reduceIte]
  have h := hasFDerivAt_escortMap (r := r) (v := Pi.single y 1) (fun _ => Or.inr hr.le)
    (by rw [hS]; exact one_ne_zero)
  convert h using 1
  ext h z
  simp only [zero_apply, Pi.zero_apply, escortDeriv_apply, hpow r hr0, hpow (r - 1) hr1]
  simp only [mul_assoc, ← mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ↓reduceIte]
  split_ifs with hz
  · subst hz; ring
  · ring

end PointMass

/-! ### Filter, then sharpen -/

/-- **The filter across prompts** in vector form: `(S p)(x) = ∑_{x'} S(x, x') p(x')`. Here `p`
gives a response vector at each prompt. -/
def vecFilter (S : X → X → ℝ) (p : X → Y → ℝ) : X → Y → ℝ :=
  fun x y => ∑ x', S x x' * p x' y

/-- **Filter, then sharpen**: `G_r(p)(x) = σ_r((S p)(x))`. -/
noncomputable def sharpenFilter (r : ℝ) (S : X → X → ℝ) (p : X → Y → ℝ) : X → Y → ℝ :=
  fun x => escortMap r (vecFilter S p x)

/-- The filter as a continuous linear map of the field. -/
noncomputable def vecFilterCLM (S : X → X → ℝ) : (X → Y → ℝ) →L[ℝ] (X → Y → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := vecFilter S
      map_add' := fun p q => by
        funext x y
        simp only [vecFilter, Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c p => by
        funext x y
        simp only [vecFilter, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun x' _ => by ring }

/-- The flat field: the uniform vector at every prompt. -/
noncomputable def flatField (X Y : Type*) [Fintype Y] : X → Y → ℝ := fun _ => uniformVec Y

/-- A row-stochastic filter keeps the flat field. -/
theorem vecFilter_flat {S : X → X → ℝ} (hS : ∀ x, ∑ x', S x x' = 1) :
    vecFilter S (flatField X Y) = flatField X Y := by
  funext x y
  simp only [vecFilter, flatField, uniformVec, ← sum_mul, hS, one_mul]

/-- **The derivative of filter-then-sharpen at the flat state** (target S11(ii)): it is
`H ↦ (x ↦ Dσ_r(u)((S H)(x)))`. -/
theorem hasFDerivAt_sharpenFilter_flat [Nonempty Y] (r : ℝ) {S : X → X → ℝ}
    (hS : ∀ x, ∑ x', S x x' = 1) :
    HasFDerivAt (sharpenFilter r S)
      (ContinuousLinearMap.pi fun x => (escortDeriv r (uniformVec Y)).comp
        ((ContinuousLinearMap.proj x).comp (vecFilterCLM S)))
      (flatField X Y) := by
  rw [hasFDerivAt_pi]
  intro x
  have hlin : HasFDerivAt (fun p : X → Y → ℝ => vecFilter S p x)
      ((ContinuousLinearMap.proj x).comp (vecFilterCLM S)) (flatField X Y) :=
    ((ContinuousLinearMap.proj x).comp (vecFilterCLM S)).hasFDerivAt
  have hpt : vecFilter S (flatField X Y) x = uniformVec Y := by rw [vecFilter_flat hS]; rfl
  have hesc := hasFDerivAt_escortMap_uniform (Y := Y) r
  rw [← hpt] at hesc
  rw [← hpt]
  exact hesc.comp (flatField X Y) hlin

/-- The derivative at the flat state, written out on directions that keep the total mass at
every prompt: it is `H ↦ r · S H`. -/
theorem sharpenFilter_deriv_flat_apply [Nonempty Y] (r : ℝ) (S : X → X → ℝ)
    {H : X → Y → ℝ} (hH : ∀ x, ∑ y, H x y = 0) :
    (ContinuousLinearMap.pi fun x => (escortDeriv r (uniformVec Y)).comp
        ((ContinuousLinearMap.proj x).comp (vecFilterCLM S))) H = r • vecFilter S H := by
  funext x
  have hsum : ∑ y, vecFilter S H x y = 0 := by
    simp only [vecFilter]
    rw [sum_comm]
    simp only [← mul_sum, hH, mul_zero, sum_const_zero]
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  exact escortDeriv_uniform_of_sum_zero r hsum

/-- **Eigenvectors of the linearization** (target S11(ii)). Let `S φ = μ φ` on prompts and let `v`
keep the total mass. Then the derivative at the flat state sends `φ ⊗ v` to `r μ (φ ⊗ v)`. -/
theorem sharpenFilter_linearization_eigen [Nonempty Y] (r : ℝ) (S : X → X → ℝ) {φ : X → ℝ}
    {μ : ℝ} (hφ : ∀ x, ∑ x', S x x' * φ x' = μ * φ x) {v : Y → ℝ} (hv : ∑ y, v y = 0) :
    (ContinuousLinearMap.pi fun x => (escortDeriv r (uniformVec Y)).comp
        ((ContinuousLinearMap.proj x).comp (vecFilterCLM S))) (fun x y => φ x * v y) =
      (r * μ) • fun x y => φ x * v y := by
  rw [sharpenFilter_deriv_flat_apply r S fun x => by rw [← mul_sum, hv, mul_zero]]
  funext x y
  simp only [Pi.smul_apply, smul_eq_mul, vecFilter]
  rw [show ∑ x', S x x' * (φ x' * v y) = (∑ x', S x x' * φ x') * v y by
    rw [sum_mul]; exact sum_congr rfl fun x' _ => by ring, hφ x]
  ring

/-- **No direction grows faster than the consensus mode** (target S11(iii)). For a
row-stochastic `S` with nonnegative entries, the derivative at the flat state scales the sup
norm of a mass-keeping direction by at most `|r|`. -/
theorem norm_sharpenFilter_deriv_flat_le [Nonempty Y] (r : ℝ) {S : X → X → ℝ}
    (hS0 : ∀ x x', 0 ≤ S x x') (hS : ∀ x, ∑ x', S x x' = 1) {H : X → Y → ℝ}
    (hH : ∀ x, ∑ y, H x y = 0) :
    ‖(ContinuousLinearMap.pi fun x => (escortDeriv r (uniformVec Y)).comp
        ((ContinuousLinearMap.proj x).comp (vecFilterCLM S))) H‖ ≤ |r| * ‖H‖ := by
  rw [sharpenFilter_deriv_flat_apply r S hH, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
  refine pi_norm_le_iff_of_nonneg (norm_nonneg H) |>.2 fun x => ?_
  refine pi_norm_le_iff_of_nonneg (norm_nonneg H) |>.2 fun y => ?_
  calc ‖vecFilter S H x y‖ ≤ ∑ x', ‖S x x' * H x' y‖ := norm_sum_le _ _
    _ ≤ ∑ x', S x x' * ‖H‖ := sum_le_sum fun x' _ => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hS0 x x')]
        exact mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (H x') y).trans (norm_le_pi_norm H x')) (hS0 x x')
    _ = ‖H‖ := by rw [← sum_mul, hS x, one_mul]

/-- **The consensus mode grows at rate `r`** (target S11(iii)): a direction that is the same at
every prompt is an eigenvector with eigenvalue `r`. -/
theorem sharpenFilter_consensus_eigen [Nonempty Y] (r : ℝ) {S : X → X → ℝ}
    (hS : ∀ x, ∑ x', S x x' = 1) {v : Y → ℝ} (hv : ∑ y, v y = 0) :
    (ContinuousLinearMap.pi fun x => (escortDeriv r (uniformVec Y)).comp
        ((ContinuousLinearMap.proj x).comp (vecFilterCLM S))) (fun _ y => v y) =
      r • fun _ y => v y := by
  have h := sharpenFilter_linearization_eigen r S (φ := fun _ => 1) (μ := 1)
    (fun x => by simp only [mul_one, hS x]) hv
  simpa only [one_mul, mul_one] using h

/-- **The flat state is linearly unstable exactly when `r > 1`** (target S11(iii)). Let `S` be
row-stochastic with nonnegative entries, `r > 0`, and let `Y` have two distinct responses. Some
mass-keeping direction grows under the derivative at the flat state if and only if `r > 1`. -/
theorem sharpenFilter_flat_unstable_iff [Nonempty X] {r : ℝ} (hr : 0 < r) {S : X → X → ℝ}
    (hS0 : ∀ x x', 0 ≤ S x x') (hS : ∀ x, ∑ x', S x x' = 1) {a b : Y} (hab : a ≠ b) :
    haveI : Nonempty Y := ⟨a⟩
    (∃ H : X → Y → ℝ, (∀ x, ∑ y, H x y = 0) ∧
      ‖H‖ < ‖(ContinuousLinearMap.pi fun x => (escortDeriv r (uniformVec Y)).comp
        ((ContinuousLinearMap.proj x).comp (vecFilterCLM S))) H‖) ↔ 1 < r := by
  classical
  have : Nonempty Y := ⟨a⟩
  constructor
  · rintro ⟨H, hH, hgrow⟩
    have hle := norm_sharpenFilter_deriv_flat_le r hS0 hS hH
    rw [abs_of_pos hr] at hle
    by_contra hr1
    have : r * ‖H‖ ≤ ‖H‖ := mul_le_of_le_one_left (norm_nonneg H) (not_lt.1 hr1)
    linarith
  · intro hr1
    set v : Y → ℝ := Pi.single a 1 - Pi.single b 1 with hv_def
    have hv : ∑ y, v y = 0 := by
      simp only [hv_def, Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte,
        sub_self]
    have hvne : (fun _ : X => fun y => v y) ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 (Classical.arbitrary X)) a
      simp [hv_def, hab] at this
    refine ⟨fun _ y => v y, fun _ => hv, ?_⟩
    rw [sharpenFilter_consensus_eigen r hS hv, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hpos : 0 < ‖(fun _ : X => fun y => v y)‖ := norm_pos_iff.2 hvne
    nlinarith

/-! ### Sanity check -/

/-- **Sanity check for the hypotheses**: the lazy kernel `S = [[1/2, 1/2], [1/2, 1/2]]` on two
prompts is row-stochastic with nonnegative entries, two responses are distinct, and `r = 3/2`
lies above `1`. So `sharpenFilter_flat_unstable_iff` applies with its right side true. -/
theorem escortLinearization_hypotheses :
    (∀ x x' : Fin 2, (0 : ℝ) ≤ (fun _ _ => (1 : ℝ) / 2) x x') ∧
      (∀ x : Fin 2, ∑ x' : Fin 2, (fun _ _ => (1 : ℝ) / 2) x x' = 1) ∧
      (0 : Fin 2) ≠ 1 ∧ (0 : ℝ) < 3 / 2 ∧ (1 : ℝ) < 3 / 2 := by
  refine ⟨fun _ _ => by norm_num, fun _ => by norm_num, by decide, by norm_num, by norm_num⟩

end LeanInterp.SpectralHomogenization
