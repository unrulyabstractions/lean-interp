import LeanInterp.AbstractionNetworks.Diffusion
import LeanInterp.Common.Spectral

/-!
# Spectral bias of kernel gradient descent, and the two meanings of "slow"

A learner in the kernel regime fits a target `f*` by gradient descent on the squared loss. Its
update is linear: `f_{t+1} = f_t − η T (f_t − f*)`, where `T` is the learning kernel, a
symmetric positive semidefinite operator. We start from `f_0 = 0`. We prove target S5 (a) and
(b) of the spectral design.

* **Each mode is fitted on its own clock.** Along the eigenvector `φ_k` with eigenvalue `λ_k`,
  the fit is `⟪φ_k, f_t⟫ = (1 − (1 − ηλ_k)^t) ⟪φ_k, f*⟫` (`kernelGD_mode`). The **fitted
  fraction** `1 − (1 − ηλ)^t` grows with `λ` (`fitFraction_mono`). Large-eigenvalue modes are
  learned first. This is **spectral bias**.
* **Time alone excludes nothing.** The fitted fraction tends to `1` exactly when `ηλ > 0`
  (`tendsto_fitFraction_iff`). Run to convergence, the learner fits the whole part of `f*` in the
  range of `T` (`tendsto_kernelGD`). Modes are excluded only by finite samples, a ridge or early
  stopping (see `Eigenlearning.lean`).
* **Two meanings of slow.** The residual `f* − f_t` is heat diffusion `diffusionStep T η`
  applied `t` times to `f*` (`kernelGD_residual`). On `φ_k` the residual keeps
  `(1 − ηλ_k)^t` and the fit takes the rest (`residualFactor_add_fitFraction`). So a mode that
  is slow for the residual (small `λ`) is a mode that is fitted late. Under retraining, slow
  means the opposite: the large-eigenvalue modes, which survive.

## Main declarations

* `kernelGD`, `fitFraction`, `residualFactor`.
* `kernelGD_residual`, `kernelGD_mode`, `tendsto_kernelGD`.
* `inner_diffusionStep_pow`, `inner_starProjection_ker`, `norm_diffusionStep_pow_sub_le`: heat
  diffusion mode by mode, and its rate.
* `fitFraction_mono`, `tendsto_fitFraction_iff`, `residualFactor_add_fitFraction`.
-/

namespace LeanInterp.SpectralHomogenization

open Module InnerProductSpace Filter Topology AbstractionNetworks

/-- **The fitted fraction** `1 − (1 − x)^t` of a mode with step-weighted eigenvalue `x = ηλ`,
after `t` steps of kernel gradient descent. -/
def fitFraction (x : ℝ) (t : ℕ) : ℝ := 1 - (1 - x) ^ t

/-- **The residual factor** `(1 − x)^t`: the share of a mode that is still unfitted after `t`
steps. -/
def residualFactor (x : ℝ) (t : ℕ) : ℝ := (1 - x) ^ t

/-- **S5 (b), complementarity.** The residual factor and the fitted fraction add up to one. A
mode is slow for the residual exactly when it is fitted late. -/
theorem residualFactor_add_fitFraction (x : ℝ) (t : ℕ) :
    residualFactor x t + fitFraction x t = 1 := by
  simp only [residualFactor, fitFraction]
  ring

/-- **S5 (a), spectral bias.** The fitted fraction grows with the eigenvalue. For step-weighted
eigenvalues `x ≤ y ≤ 1`, the mode with `y` is always at least as well fitted. -/
theorem fitFraction_mono {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) (t : ℕ) :
    fitFraction x t ≤ fitFraction y t := by
  have hle : (1 - y) ^ t ≤ (1 - x) ^ t :=
    pow_le_pow_left₀ (by linarith) (by linarith) t
  simp only [fitFraction]
  linarith

/-- The fitted fraction lies in `[0, 1]` for `0 ≤ x ≤ 1`. -/
theorem fitFraction_mem_Icc {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (t : ℕ) :
    fitFraction x t ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ (1 - x) ^ t := pow_nonneg (by linarith) t
  have h1 : (1 - x) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  simp only [fitFraction, Set.mem_Icc]
  constructor <;> linarith

/-- **S5 (a), time alone excludes nothing.** For `0 ≤ x ≤ 1`, the fitted fraction tends to one
exactly when `x > 0`. A mode with `λ = 0` is never fitted. Every other mode is fitted in the
limit, however small its eigenvalue. -/
theorem tendsto_fitFraction_iff {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fitFraction x) atTop (𝓝 1) ↔ 0 < x := by
  constructor
  · intro h
    by_contra hle
    have h0 : x = 0 := le_antisymm (not_lt.1 hle) hx
    have hconst : fitFraction x = fun _ => 0 := funext fun t => by simp [fitFraction, h0]
    rw [hconst] at h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
  · intro hpos
    have habs : |1 - x| < 1 := by rw [abs_lt]; constructor <;> linarith
    have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_sub 1
    have hfun : fitFraction x = fun t => 1 - (1 - x) ^ t := rfl
    rw [hfun]
    simpa using h

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Kernel gradient descent** on the squared loss, from `f_0 = 0`:
`f_{t+1} = f_t − η T (f_t − f*)`. Here `T` is the learning kernel and `f*` the target. -/
def kernelGD (T : E →ₗ[ℝ] E) (η : ℝ) (fstar : E) : ℕ → E
  | 0 => 0
  | t + 1 => kernelGD T η fstar t - η • T (kernelGD T η fstar t - fstar)

omit [FiniteDimensional ℝ E] in
/-- **S5 (b), the residual is heat diffusion.** After `t` steps the residual `f* − f_t` is
`diffusionStep T η` applied `t` times to the target. -/
theorem kernelGD_residual (T : E →ₗ[ℝ] E) (η : ℝ) (fstar : E) (t : ℕ) :
    fstar - kernelGD T η fstar t = (diffusionStep T η ^ t) fstar := by
  induction t with
  | zero => simp [kernelGD]
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ← ih]
    simp only [kernelGD, diffusionStep, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply, map_sub, smul_sub]
    abel

variable {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)

include hT in
/-- **S5 (a), the modewise fit.** Along the `k`-th eigenvector of the learning kernel,
`⟪φ_k, f_t⟫ = (1 − (1 − ηλ_k)^t) ⟪φ_k, f*⟫`. -/
theorem kernelGD_mode (η : ℝ) (fstar : E) (t : ℕ) (k : Fin n) :
    ⟪hT.eigenvectorBasis hn k, kernelGD T η fstar t⟫_ℝ =
      fitFraction (η * hT.eigenvalues hn k) t * ⟪hT.eigenvectorBasis hn k, fstar⟫_ℝ := by
  induction t with
  | zero => simp [kernelGD, fitFraction]
  | succ t ih =>
    simp only [kernelGD, inner_sub_right, inner_smul_right,
      hT.inner_eigenvectorBasis_apply hn k, ih, fitFraction, pow_succ]
    ring

include hT in
/-- **S5 (a), ridgeless gradient descent fits the whole range.** For a positive semidefinite
kernel and a step with `ηλ < 2` for every eigenvalue, the iterates converge to `f*` minus its
projection onto `ker T`. So every mode in the range of `T` is eventually fitted. -/
theorem tendsto_kernelGD (hpos : ∀ k, 0 ≤ hT.eigenvalues hn k) {η : ℝ} (hη : 0 < η)
    (hstep : ∀ k, η * hT.eigenvalues hn k < 2) (fstar : E) :
    Tendsto (kernelGD T η fstar) atTop
      (𝓝 (fstar - (LinearMap.ker T).starProjection fstar)) := by
  have h := (tendsto_diffusion hT hn hpos hη hstep fstar).const_sub fstar
  refine h.congr fun t => ?_
  rw [← kernelGD_residual]
  abel

include hT in
/-- **The residual of a mode.** Heat diffusion keeps the share `(1 − ηλ_k)^t` of the `k`-th
eigencomponent: `⟪φ_k, (I − ηT)^t x⟫ = (1 − ηλ_k)^t ⟪φ_k, x⟫`. -/
theorem inner_diffusionStep_pow (η : ℝ) (t : ℕ) (k : Fin n) (x : E) :
    ⟪hT.eigenvectorBasis hn k, (diffusionStep T η ^ t) x⟫_ℝ =
      residualFactor (η * hT.eigenvalues hn k) t * ⟪hT.eigenvectorBasis hn k, x⟫_ℝ := by
  rw [← kernelGD_residual, inner_sub_right, kernelGD_mode hT hn, residualFactor, fitFraction]
  ring

include hT in
/-- The projection onto `ker T` keeps the eigencomponents with eigenvalue `0` and drops the
others. -/
theorem inner_starProjection_ker (k : Fin n) (x : E) :
    ⟪hT.eigenvectorBasis hn k, (LinearMap.ker T).starProjection x⟫_ℝ =
      if hT.eigenvalues hn k = 0 then ⟪hT.eigenvectorBasis hn k, x⟫_ℝ else 0 := by
  rw [starProjection_ker_eq hT hn]
  exact (hT.eigenvectorBasis hn).orthonormal.inner_right_fintype _ k

include hT in
/-- **The rate of heat diffusion.** If every nonzero eigenvalue has `|1 − ηλ| ≤ ρ`, the distance
to the limit shrinks at least by `ρ` per step:
`‖(I − ηT)^t x − P x‖ ≤ ρ^t ‖x − P x‖`, with `P` the projection onto `ker T`. -/
theorem norm_diffusionStep_pow_sub_le {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ k, hT.eigenvalues hn k ≠ 0 → |1 - η * hT.eigenvalues hn k| ≤ ρ) (t : ℕ)
    (x : E) :
    ‖(diffusionStep T η ^ t) x - (LinearMap.ker T).starProjection x‖ ≤
      ρ ^ t * ‖x - (LinearMap.ker T).starProjection x‖ := by
  have hsq : ‖(diffusionStep T η ^ t) x - (LinearMap.ker T).starProjection x‖ ^ 2 ≤
      (ρ ^ t * ‖x - (LinearMap.ker T).starProjection x‖) ^ 2 := by
    rw [mul_pow, hT.norm_sq_eq_sum hn, hT.norm_sq_eq_sum hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [inner_sub_right, inner_sub_right, inner_diffusionStep_pow hT hn,
      inner_starProjection_ker hT hn]
    split_ifs with h
    · simp [h, residualFactor]
    · have hpow : |1 - η * hT.eigenvalues hn k| ^ t ≤ ρ ^ t :=
        pow_le_pow_left₀ (abs_nonneg _) (hstep k h) t
      have hsq' : (residualFactor (η * hT.eigenvalues hn k) t) ^ 2 ≤ (ρ ^ t) ^ 2 := by
        rw [residualFactor, ← sq_abs, ← pow_abs]
        exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) t) hpow 2
      rw [sub_zero, sub_zero, mul_pow]
      exact mul_le_mul_of_nonneg_right hsq' (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (pow_nonneg hρ t) (norm_nonneg _)) two_ne_zero).1 hsq

end Operator

/-! ### Sanity instance -/

/-- **Sanity: three modes are fitted in order.** With step-weighted eigenvalues `1/10`, `1/2`
and `9/10`, after two steps the fitted fractions are `19/100 < 3/4 < 99/100`. The hypotheses of
`fitFraction_mono` hold with room to spare. -/
theorem fitFraction_three_modes :
    fitFraction (1 / 10) 2 = 19 / 100 ∧ fitFraction (1 / 2) 2 = 3 / 4 ∧
      fitFraction (9 / 10) 2 = 99 / 100 := by
  simp only [fitFraction]
  norm_num

end LeanInterp.SpectralHomogenization
