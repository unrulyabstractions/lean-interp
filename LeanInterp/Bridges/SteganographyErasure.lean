import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Erasure by compression, and the scan over all keys (steganography, results T4a and T5e)

Records are vectors in a real inner product space `E`. The archive's covariance is a symmetric
linear map `cov`. A **variance code** along a unit direction `v` with strength `h` changes it to
`cov + h v vᵀ` (`codedCov`). An archive **compresses** by keeping only a subspace `U` of
principal modes, invariant under `cov`, and projecting onto it.

* **Compression erases a code off the kept modes** (T4a). If `v` is orthogonal to `U`, the coded
  covariance acts on `U` exactly as `cov` does (`codedCov_apply_of_mem`), so `U` stays invariant
  (`codedCov_mapsTo`). The projection onto `U` kills `v` (`starProjection_code_eq_zero`), so a
  compressed record carries no trace of the code, whatever its strength
  (`starProjection_add_code`). No eigenvector hypothesis on `v` is needed. This is a population
  statement; sample PCA leaks a small component, which we do not treat.
* **Scanning every key is the top eigenvalue test** (T5e). The keyed statistic of `n` records for
  a key `v` is `∑_t ⟨x_t, v⟩²` (`keyedStat`), the quadratic form of the scatter map
  `S = ∑_t x_t x_tᵀ` (`scatter`, `keyedStat_eq_inner`). The scatter map is symmetric
  (`scatter_isSymmetric`). The largest value over all keys of `keyedStat / ‖v‖²` is an eigenvalue
  of `S` and bounds every eigenvalue (`scanAll_eq_topEigenvalue`). So a curator who scans every
  alignment and refers the maximum to its null law runs the blind top-eigenvalue test. Curation
  lowers the threshold only by bringing the alignment from outside the data.

## Main declarations

* `codeMap`, `codedCov`, `codedCov_apply_of_mem`, `codedCov_mapsTo`,
  `starProjection_code_eq_zero`, `starProjection_add_code`.
* `scatter`, `keyedStat`, `keyedStat_eq_inner`, `scatter_isSymmetric`,
  `scanAll_eq_topEigenvalue`.
* `erasure_nondegenerate`, `scan_nondegenerate`.
-/

namespace LeanInterp.Bridges.SteganographyErasure

open Module RealInnerProductSpace Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Compression erases a code off the kept modes -/

/-- The **rank-one code map** `x ↦ ⟨v, x⟩ v`, that is `v vᵀ`. -/
noncomputable def codeMap (v : E) : E →ₗ[ℝ] E := (innerₗ E v).smulRight v

/-- The **coded covariance** `cov + h v vᵀ`: the archive's covariance with a variance code of
strength `h` along `v`. -/
noncomputable def codedCov (cov : E →ₗ[ℝ] E) (h : ℝ) (v : E) : E →ₗ[ℝ] E := cov + h • codeMap v

/-- **The code is invisible on the kept modes.** If `v` is orthogonal to `U`, the coded covariance
agrees with `cov` on every vector of `U`. -/
theorem codedCov_apply_of_mem (cov : E →ₗ[ℝ] E) (h : ℝ) {U : Submodule ℝ E} {v : E}
    (hv : v ∈ Uᗮ) {u : E} (hu : u ∈ U) : codedCov cov h v u = cov u := by
  have zero : ⟪v, u⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hu hv
  simp [codedCov, codeMap, zero]

/-- **The kept modes stay invariant.** If `U` is invariant under `cov` and `v` is orthogonal to
`U`, then `U` is invariant under `cov + h v vᵀ`. -/
theorem codedCov_mapsTo {cov : E →ₗ[ℝ] E} (h : ℝ) {U : Submodule ℝ E}
    (hU : ∀ u ∈ U, cov u ∈ U) {v : E} (hv : v ∈ Uᗮ) : ∀ u ∈ U, codedCov cov h v u ∈ U :=
  fun u hu => by
    rw [codedCov_apply_of_mem cov h hv hu]
    exact hU u hu

/-- **Compression kills the code direction**: the projection onto `U` sends `v ∈ Uᗮ` to `0`. -/
theorem starProjection_code_eq_zero {U : Submodule ℝ E} [U.HasOrthogonalProjection] {v : E}
    (hv : v ∈ Uᗮ) : U.starProjection v = 0 :=
  (U.starProjection_apply_eq_zero_iff).2 hv

/-- **A compressed record carries no trace of the code** (T4a). Adding any multiple of the code
direction `v ∈ Uᗮ` to a record does not change its projection onto `U`. -/
theorem starProjection_add_code {U : Submodule ℝ E} [U.HasOrthogonalProjection] {v : E}
    (hv : v ∈ Uᗮ) (x : E) (t : ℝ) : U.starProjection (x + t • v) = U.starProjection x := by
  rw [map_add, map_smul, starProjection_code_eq_zero hv, smul_zero, add_zero]

/-! ### Scanning every key is the top eigenvalue test -/

/-- The **scatter map** of `n` records, `S = ∑_t x_t x_tᵀ`: `S y = ∑_t ⟨x_t, y⟩ x_t`. Divided by
`n` it is the sample covariance. -/
noncomputable def scatter {n : ℕ} (x : Fin n → E) : E →ₗ[ℝ] E := ∑ t, codeMap (x t)

/-- The scatter map applied to `y` is `∑_t ⟨x_t, y⟩ x_t`. -/
theorem scatter_apply {n : ℕ} (x : Fin n → E) (y : E) : scatter x y = ∑ t, ⟪x t, y⟫ • x t := by
  simp [scatter, codeMap, LinearMap.sum_apply]

/-- The **keyed statistic** of `n` records for the key `v`: `∑_t ⟨x_t, v⟩²`. A keyed reader who
knows the direction `v` sums the squared projections of the records on it. -/
def keyedStat {n : ℕ} (x : Fin n → E) (v : E) : ℝ := ∑ t, ⟪x t, v⟫ ^ 2

/-- The keyed statistic is the quadratic form of the scatter map: `∑_t ⟨x_t, v⟩² = ⟨S v, v⟩`. -/
theorem keyedStat_eq_inner {n : ℕ} (x : Fin n → E) (v : E) :
    keyedStat x v = ⟪scatter x v, v⟫ := by
  simp only [keyedStat, scatter_apply, sum_inner, real_inner_smul_left, sq]

/-- The scatter map is symmetric. -/
theorem scatter_isSymmetric {n : ℕ} (x : Fin n → E) : (scatter x).IsSymmetric := by
  intro y z
  simp only [scatter_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact sum_congr rfl fun t _ => by rw [real_inner_comm y (x t), mul_comm]

/-- **Scanning every key is the top eigenvalue test** (T5e). In a finite-dimensional nonzero space,
let `λ` be the largest value of `keyedStat x v / ‖v‖²` over nonzero keys `v`. Then `λ` is an
eigenvalue of the scatter map, and every eigenvalue is at most `λ`. -/
theorem scanAll_eq_topEigenvalue [FiniteDimensional ℝ E] [Nontrivial E] {n : ℕ}
    (x : Fin n → E) :
    End.HasEigenvalue (scatter x) (⨆ v : {v : E // v ≠ 0}, keyedStat x v / ‖(v : E)‖ ^ 2) ∧
      ∀ μ, End.HasEigenvalue (scatter x) μ →
        μ ≤ ⨆ v : {v : E // v ≠ 0}, keyedStat x v / ‖(v : E)‖ ^ 2 := by
  have same : (fun v : {v : E // v ≠ 0} => keyedStat x v / ‖(v : E)‖ ^ 2) =
      fun v : {v : E // v ≠ 0} => RCLike.re ⟪scatter x v, v⟫ / ‖(v : E)‖ ^ 2 := by
    funext v
    rw [keyedStat_eq_inner, RCLike.re_to_real]
  refine ⟨?_, fun μ hμ => ?_⟩
  · rw [same]
    exact (scatter_isSymmetric x).hasEigenvalue_iSup_of_finiteDimensional
  · obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hw0 : w ≠ 0 := hw.2
    have apply : scatter x w = μ • w := hw.apply_eq_smul
    have quotient : keyedStat x w / ‖w‖ ^ 2 = μ := by
      have pos : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw0)
      rw [keyedStat_eq_inner, apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
        mul_div_assoc, div_self pos, mul_one]
    let T := LinearMap.toContinuousLinearMap (scatter x)
    have bdd : BddAbove (Set.range fun v : {v : E // v ≠ 0} => keyedStat x v / ‖(v : E)‖ ^ 2) := by
      refine ⟨‖T‖, ?_⟩
      rintro _ ⟨v, rfl⟩
      have bound := T.rayleighQuotient_le_norm v
      have eq : T.rayleighQuotient v = keyedStat x v / ‖(v : E)‖ ^ 2 := by
        rw [ContinuousLinearMap.rayleighQuotient, keyedStat_eq_inner]
        rfl
      dsimp only
      rw [← eq]
      exact (le_abs_self _).trans bound
    calc μ = keyedStat x w / ‖w‖ ^ 2 := quotient.symm
      _ ≤ _ := le_ciSup bdd ⟨w, hw0⟩

/-! ### Sanity checks -/

/-- **Sanity check for erasure.** In the plane `ℝ²` with `U` the first axis and the code along the
second axis, every hypothesis holds and the code has nonzero strength `1`: `U` is invariant under
the identity covariance, the code direction is orthogonal to `U`, and adding it does not change
the compressed record. -/
theorem erasure_nondegenerate :
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    v ≠ 0 ∧ v ∈ Uᗮ ∧ (∀ u ∈ U, LinearMap.id (R := ℝ) u ∈ U) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), U.starProjection (x + (1 : ℝ) • v) = U.starProjection x := by
  intro U v
  have hv : v ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [v, EuclideanSpace.inner_single_left]
  refine ⟨by simp [v], hv, fun u hu => hu, fun x => starProjection_add_code hv x 1⟩

/-- **Sanity check for the scan.** Two records `e₀` and `e₀` in `ℝ²` give the keyed statistic `2`
on the key `e₀` and `0` on the key `e₁`, so keys matter and the scan is not trivial. -/
theorem scan_nondegenerate :
    keyedStat (fun _ : Fin 2 => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.single 0 1) = 2 ∧
      keyedStat (fun _ : Fin 2 => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.single 1 1) = 0 := by
  constructor <;> simp [keyedStat, EuclideanSpace.inner_single_left]

end LeanInterp.Bridges.SteganographyErasure
