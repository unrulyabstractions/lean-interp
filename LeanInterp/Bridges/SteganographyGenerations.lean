import LeanInterp.SpectralHomogenization.KernelGD

/-!
# Bridge: generational refit erases low-power codes mode by mode (steganography, result T4b)

An archive is copied from generation to generation. Each generation fits the previous one by `t`
steps of kernel gradient descent from zero, with learning kernel `T` and step `η`
(`SpectralHomogenization.kernelGD`). A code written into the first generation is a vector `f₀`.
We follow what is left of it after `g` generations (`refitGenerations`).

* **Each mode fades geometrically** (`refitGenerations_mode`). Along the `k`-th eigenvector `φ_k`
  of the kernel, with eigenvalue `λ_k`, the code keeps the fraction `(1 - (1 - ηλ_k)^t)^g` of its
  original weight. Low-eigenvalue modes fade first, because their fitted fraction is smaller
  (`SpectralHomogenization.fitFraction_mono`).
* **Every mode short of a full fit is erased in the limit** (`tendsto_refitGenerations_mode`). If
  `0 ≤ ηλ_k < 1`, the fitted fraction lies in `[0, 1)` for every finite `t ≥ 0`, so the weight on
  mode `k` tends to `0` as the generations pass. A code kept in plain sight on a low mode is lost
  to later generations.

The random-sample version (kernel ridge regression on fresh samples, with the eigenlearning
approximation `L_k^g`) is not formalized here.

## Main declarations

* `refitGenerations`, `refitGenerations_mode`, `fitFraction_lt_one`,
  `tendsto_refitGenerations_mode`.
* `id_isSymmetric`, `eigenvalues_id`, `refitGenerations_nondegenerate`: the identity kernel meets
  every hypothesis.
-/

namespace LeanInterp.Bridges.SteganographyGenerations

open Module InnerProductSpace Filter Topology LeanInterp.SpectralHomogenization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Generational refit.** Generation `0` is the original archive `f₀`. Generation `g + 1` fits
generation `g` by `t` steps of kernel gradient descent from zero. -/
def refitGenerations (T : E →ₗ[ℝ] E) (η : ℝ) (t : ℕ) (f₀ : E) : ℕ → E
  | 0 => f₀
  | g + 1 => kernelGD T η (refitGenerations T η t f₀ g) t

variable {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℝ E = n)

include hT in
/-- **Each mode fades geometrically** (T4b). After `g` generations the weight of the archive on
the `k`-th eigenvector is `(1 - (1 - ηλ_k)^t)^g` times its original weight. -/
theorem refitGenerations_mode (η : ℝ) (t : ℕ) (f₀ : E) (k : Fin n) (g : ℕ) :
    ⟪hT.eigenvectorBasis hn k, refitGenerations T η t f₀ g⟫_ℝ =
      fitFraction (η * hT.eigenvalues hn k) t ^ g * ⟪hT.eigenvectorBasis hn k, f₀⟫_ℝ := by
  induction g with
  | zero => simp [refitGenerations]
  | succ g ih =>
    rw [refitGenerations, kernelGD_mode hT hn, ih, pow_succ]
    ring

omit [FiniteDimensional ℝ E] in
/-- A mode short of a full fit keeps a fitted fraction below `1`: for `0 ≤ x < 1`,
`0 ≤ 1 - (1 - x)^t < 1`. -/
theorem fitFraction_lt_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (t : ℕ) :
    0 ≤ fitFraction x t ∧ fitFraction x t < 1 := by
  have pos : 0 < (1 - x) ^ t := pow_pos (by linarith) t
  exact ⟨(fitFraction_mem_Icc hx hx1.le t).1, by simp only [fitFraction]; linarith⟩

include hT in
/-- **Every mode short of a full fit is erased in the limit** (T4b). If `0 ≤ ηλ_k < 1`, the weight
of the archive on the `k`-th eigenvector tends to `0` as the generations pass, for every finite
number `t` of fitting steps per generation. -/
theorem tendsto_refitGenerations_mode {η : ℝ} (t : ℕ) (f₀ : E) (k : Fin n)
    (h0 : 0 ≤ η * hT.eigenvalues hn k) (h1 : η * hT.eigenvalues hn k < 1) :
    Tendsto (fun g => ⟪hT.eigenvectorBasis hn k, refitGenerations T η t f₀ g⟫_ℝ) atTop
      (𝓝 0) := by
  obtain ⟨lo, hi⟩ := fitFraction_lt_one h0 h1 t
  have fade := (tendsto_pow_atTop_nhds_zero_of_lt_one lo hi).mul_const
    ⟪hT.eigenvectorBasis hn k, f₀⟫_ℝ
  rw [zero_mul] at fade
  exact fade.congr fun g => (refitGenerations_mode hT hn η t f₀ k g).symm

omit [FiniteDimensional ℝ E] in
/-- The identity is a symmetric kernel. -/
theorem id_isSymmetric : (LinearMap.id : E →ₗ[ℝ] E).IsSymmetric := fun _ _ => rfl

/-- Every eigenvalue of the identity kernel is `1`. -/
theorem eigenvalues_id (hn : finrank ℝ E = n) (k : Fin n) :
    (id_isSymmetric (E := E)).eigenvalues hn k = 1 := by
  have eigen := (id_isSymmetric (E := E)).hasEigenvalue_eigenvalues hn k
  obtain ⟨v, hv⟩ := eigen.exists_hasEigenvector
  have fixed : v = ((id_isSymmetric (E := E)).eigenvalues hn k : ℝ) • v := hv.apply_eq_smul
  have zero : ((id_isSymmetric (E := E)).eigenvalues hn k - 1) • v = 0 := by
    rw [sub_smul, ← fixed, one_smul, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 zero).resolve_right hv.2)

/-- **Sanity check.** For the identity kernel with step `η = 1/2`, every mode meets the
hypotheses of `tendsto_refitGenerations_mode`: `ηλ_k = 1/2 ∈ [0, 1)`. With one fitting step per
generation the fitted fraction is `1/2`, so the code halves each generation. -/
theorem refitGenerations_nondegenerate (hn : finrank ℝ E = n) (k : Fin n) :
    0 ≤ 1 / 2 * (id_isSymmetric (E := E)).eigenvalues hn k ∧
      1 / 2 * (id_isSymmetric (E := E)).eigenvalues hn k < 1 ∧
      fitFraction (1 / 2 * (id_isSymmetric (E := E)).eigenvalues hn k) 1 = 1 / 2 := by
  rw [eigenvalues_id hn k]
  norm_num [fitFraction]

end LeanInterp.Bridges.SteganographyGenerations
