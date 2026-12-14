import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Erasure by compression, and the scan over all keys (steganography, results T4a and T5e)

Records are vectors in a real inner product space `E`. The archive's covariance is a symmetric
linear map `cov`. A **variance code** along a unit direction `v` with strength `h` changes it to
`cov + h v vᵀ` (`codedCov`). An archive **compresses** by keeping only a subspace `U` of
principal modes, invariant under `cov`, and projecting onto it.

* **Compression erases a code off the kept modes, with a spectral-gap caveat for refit PCA**
  (T4a). If `v` is orthogonal to `U`, the coded covariance acts on `U` exactly as `cov` does
  (`codedCov_apply_of_mem`), so `U` stays invariant (`codedCov_mapsTo`). Projecting onto the
  **cover-fixed** subspace `U` kills `v` (`starProjection_code_eq_zero`), so a record projected
  onto the cover-fit subspace carries no trace of the code, whatever its strength
  (`starProjection_add_code`). However, if population top-`k` PCA is **refit** on `codedCov`,
  invariance of `U` alone does not keep `U` as the top modes: under symmetry and `U`-invariance of
  `cov`, `U` stays the top eigenspace when `lmax + max h 0 * ‖v‖² < lmin`
  (`codedCov_topEigenspace_of_invariant`; the weaker quadratic-form comparison without symmetry or
  `U`-invariance is `codedCov_spectralGap_keeps_top`), while a strong enough code overtakes `U` as
  the top principal mode (`codedCov_overtakes_principal_mode`).
  Sample PCA additionally leaks a finite-sample component, which we do not treat.
* **Scanning every key is the top eigenvalue test** (T5e). The keyed statistic of `n` records for
  a key `v` is `∑_t ⟨x_t, v⟩²` (`keyedStat`), the quadratic form of the scatter map
  `S = ∑_t x_t x_tᵀ` (`scatter`, `keyedStat_eq_inner`). The scatter map is symmetric
  (`scatter_isSymmetric`). The largest value over all keys of `keyedStat / ‖v‖²` is an eigenvalue
  of `S` and bounds every eigenvalue (`scanAll_eq_topEigenvalue`). So a curator who scans every
  alignment and refers the maximum to its null law runs the blind top-eigenvalue test. Curation
  lowers the threshold only by bringing the alignment from outside the data.

## Main declarations

* `codeMap`, `codedCov`, `codedCov_apply_of_mem`, `codedCov_mapsTo`,
  `starProjection_code_eq_zero`, `starProjection_add_code`,
  `codedCov_spectralGap_keeps_top`, `codedCov_topEigenspace_of_invariant`,
  `codedCov_overtakes_principal_mode`.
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

/-- **Quadratic-form spectral-gap comparison on `U` vs. `Uᗮ`.** If `v ∈ Uᗮ` with `‖v‖ = 1`, every
unit vector in `U` has quadratic form at least `λ_min` under `cov`, and every unit vector in `Uᗮ`
has quadratic form at most `λ_max` under `cov` with `λ_max + max h 0 < λ_min`, then under
`codedCov cov h v` every unit vector in `U` still strictly beats every unit vector in `Uᗮ`. Note:
without symmetry and `U`-invariance of `cov`, this does **not** keep `U` as an eigenspace; see
`codedCov_topEigenspace_of_invariant` for the eigenspace theorem under symmetry and `U`-invariance.
-/
theorem codedCov_spectralGap_keeps_top {cov : E →ₗ[ℝ] E} {h lmin lmax : ℝ} {U : Submodule ℝ E}
    {v : E} (hv : v ∈ Uᗮ) (hvnorm : ‖v‖ = 1)
    (hU : ∀ u ∈ U, ‖u‖ = 1 → lmin ≤ ⟪cov u, u⟫)
    (hUperp : ∀ w ∈ Uᗮ, ‖w‖ = 1 → ⟪cov w, w⟫ ≤ lmax)
    (hgap : lmax + max h 0 < lmin) :
    ∀ u ∈ U, ‖u‖ = 1 → ∀ w ∈ Uᗮ, ‖w‖ = 1 →
      ⟪codedCov cov h v w, w⟫ < ⟪codedCov cov h v u, u⟫ := by
  intro u hu hun w hw hwn
  rw [codedCov_apply_of_mem cov h hv hu]
  have hcode : ⟪codedCov cov h v w, w⟫ = ⟪cov w, w⟫ + h * ⟪v, w⟫ ^ 2 := by
    simp [codedCov, codeMap, inner_add_left, inner_smul_left, sq]
  have hcs : ⟪v, w⟫ ^ 2 ≤ 1 := by
    have h1 : |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
    rw [hvnorm, hwn, mul_one] at h1
    have h2 : |⟪v, w⟫| ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [abs_nonneg ⟪v, w⟫]) h1
    simpa [sq_abs] using h2
  have hterm : h * ⟪v, w⟫ ^ 2 ≤ max h 0 := by
    by_cases hh : 0 ≤ h
    · rw [max_eq_left hh]
      exact (mul_le_mul_of_nonneg_left hcs hh).trans_eq (mul_one h)
    · rw [max_eq_right (le_of_not_ge hh)]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) (sq_nonneg _)
  have hu' := hU u hu hun
  have hw' := hUperp w hw hwn
  linarith

/-- **Refit population PCA keeps `U` as its top eigenspace under symmetry, `U`-invariance, and the
spectral gap `lmax + max h 0 * ‖v‖² < lmin`.** If `cov` is symmetric and preserves `U`, `v ∈ Uᗮ`,
`⟪cov u, u⟫ ≥ lmin ‖u‖²` on `U`, and `⟪cov w, w⟫ ≤ lmax ‖w‖²` on `Uᗮ`, then `codedCov cov h v` is
symmetric, preserves both `U` and `Uᗮ`, every eigenvector with eigenvalue `μ ≥ lmin` lies in `U`,
and every eigenvector with eigenvalue `μ < lmin` lies in `Uᗮ`. -/
theorem codedCov_topEigenspace_of_invariant {cov : E →ₗ[ℝ] E} {h lmin lmax : ℝ}
    {U : Submodule ℝ E} [U.HasOrthogonalProjection] {v : E}
    (hsym : cov.IsSymmetric) (hUinv : ∀ u ∈ U, cov u ∈ U) (hv : v ∈ Uᗮ)
    (hU : ∀ u ∈ U, lmin * ‖u‖ ^ 2 ≤ ⟪cov u, u⟫)
    (hUperp : ∀ w ∈ Uᗮ, ⟪cov w, w⟫ ≤ lmax * ‖w‖ ^ 2)
    (hgap : lmax + max h 0 * ‖v‖ ^ 2 < lmin) :
    (codedCov cov h v).IsSymmetric ∧
    (∀ u ∈ U, codedCov cov h v u ∈ U) ∧
    (∀ w ∈ Uᗮ, codedCov cov h v w ∈ Uᗮ) ∧
    (∀ μ x, x ≠ 0 → codedCov cov h v x = μ • x → lmin ≤ μ → x ∈ U) ∧
    (∀ μ x, x ≠ 0 → codedCov cov h v x = μ • x → μ < lmin → x ∈ Uᗮ) := by
  have hcodesym : (codedCov cov h v).IsSymmetric := by
    intro x y
    simp only [codedCov, codeMap, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, innerₗ_apply_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [hsym x y, real_inner_comm x v]
    ring
  have hUmaps : ∀ u ∈ U, codedCov cov h v u ∈ U := codedCov_mapsTo h hUinv hv
  have hUperpmaps : ∀ w ∈ Uᗮ, codedCov cov h v w ∈ Uᗮ := by
    intro w hw
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm, hcodesym w u, real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (hUmaps u hu) hw
  have hquad_perp : ∀ w ∈ Uᗮ,
      ⟪codedCov cov h v w, w⟫ ≤ (lmax + max h 0 * ‖v‖ ^ 2) * ‖w‖ ^ 2 := by
    intro w hw
    have hcode : ⟪codedCov cov h v w, w⟫ = ⟪cov w, w⟫ + h * ⟪v, w⟫ ^ 2 := by
      simp [codedCov, codeMap, inner_add_left, inner_smul_left, sq]
    have hcs : ⟪v, w⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
      have h1 : |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
      have h2 : |⟪v, w⟫| ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg ⟪v, w⟫, mul_nonneg (norm_nonneg v) (norm_nonneg w)]) h1
      simpa [sq_abs, mul_pow] using h2
    have hterm : h * ⟪v, w⟫ ^ 2 ≤ max h 0 * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
      by_cases hh : 0 ≤ h
      · rw [max_eq_left hh]
        have := mul_le_mul_of_nonneg_left hcs hh
        linarith
      · rw [max_eq_right (le_of_not_ge hh), zero_mul, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) (sq_nonneg _)
    have hw' := hUperp w hw
    linarith
  have hsplit : ∀ (μ : ℝ) (x : E), codedCov cov h v x = μ • x →
      let u := (U.starProjection x : E)
      let w := x - u
      u ∈ U ∧ w ∈ Uᗮ ∧ codedCov cov h v u = μ • u ∧ codedCov cov h v w = μ • w := by
    intro μ x heig
    let u : E := U.starProjection x
    let w : E := x - u
    have hu : u ∈ U := Submodule.starProjection_apply_mem U x
    have hw : w ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hxu : u + w = x := add_sub_cancel u x
    have hdiff : codedCov cov h v u - μ • u = -(codedCov cov h v w - μ • w) := by
      have hadd : codedCov cov h v u + codedCov cov h v w = μ • u + μ • w := by
        rw [← map_add, hxu, heig, ← smul_add, hxu]
      rw [neg_sub, sub_eq_iff_eq_add]
      have : codedCov cov h v u + codedCov cov h v w - μ • w = μ • u := by
        rw [hadd]; abel
      calc codedCov cov h v u = (codedCov cov h v u + codedCov cov h v w - μ • w) -
              codedCov cov h v w + μ • w := by abel
        _ = μ • u - codedCov cov h v w + μ • w := by rw [this]
        _ = μ • w - codedCov cov h v w + μ • u := by abel
    have hmemU : codedCov cov h v u - μ • u ∈ U :=
      U.sub_mem (hUmaps u hu) (U.smul_mem μ hu)
    have hmemP : codedCov cov h v u - μ • u ∈ Uᗮ := by
      rw [hdiff]
      exact Uᗮ.neg_mem (Uᗮ.sub_mem (hUperpmaps w hw) (Uᗮ.smul_mem μ hw))
    have h0U : codedCov cov h v u - μ • u = 0 := by
      have hinner : ⟪codedCov cov h v u - μ • u, codedCov cov h v u - μ • u⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal hmemU hmemP
      exact inner_self_eq_zero.mp hinner
    have h0W : codedCov cov h v w - μ • w = 0 := by
      have : -(codedCov cov h v w - μ • w) = 0 := hdiff.symm.trans h0U
      exact neg_eq_zero.mp this
    exact ⟨hu, hw, sub_eq_zero.mp h0U, sub_eq_zero.mp h0W⟩
  refine ⟨hcodesym, hUmaps, hUperpmaps, ?_, ?_⟩
  · intro μ x _ heig hμ
    obtain ⟨hu, hw, _, heigw⟩ := hsplit μ x heig
    set u : E := U.starProjection x
    set w : E := x - u
    have hw0 : w = 0 := by
      by_contra hwne
      have hnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwne)
      have h1 : ⟪codedCov cov h v w, w⟫ = μ * ‖w‖ ^ 2 := by
        rw [heigw, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h2 := hquad_perp w hw
      nlinarith
    have hxe : x = u := sub_eq_zero.mp hw0
    rwa [hxe]
  · intro μ x _ heig hμ
    obtain ⟨hu, hw, heigu, _⟩ := hsplit μ x heig
    set u : E := U.starProjection x
    set w : E := x - u
    have hu0 : u = 0 := by
      by_contra hune
      have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hune)
      have h1 : ⟪cov u, u⟫ = μ * ‖u‖ ^ 2 := by
        rw [← codedCov_apply_of_mem cov h hv hu, heigu, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
      have h2 := hU u hu
      nlinarith
    have hxe : x = w := by simp [w, hu0]
    rwa [hxe]

/-- Diagonal covariance `diag(2, 1)` on `ℝ²` used to illustrate eigenvalue crossing under refit
PCA. -/
noncomputable def diagCov21 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![2 * x 0, x 1]
  map_add' x y := by
    ext i; fin_cases i
    · simp; ring
    · simp
  map_smul' c x := by
    ext i; fin_cases i
    · simp; ring
    · simp

/-- **Eigenvalue-crossing witness for refit PCA**: on `cov = diag(2, 1)` with `U = span{e₀}`
(top eigenvalue `2 > 1`) and orthogonal code `v = e₁` of strength `h = 2`, `U` stays invariant
(`codedCov_mapsTo`), yet `v` gains eigenvalue `3 > 2` and overtakes `U` as the top principal
mode. -/
theorem codedCov_overtakes_principal_mode :
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ EuclideanSpace.single 0 1
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    (∀ u ∈ U, diagCov21 u ∈ U) ∧ v ∈ Uᗮ ∧
      (∀ u ∈ U, codedCov diagCov21 2 v u ∈ U) ∧
      codedCov diagCov21 2 v e0 = (2 : ℝ) • e0 ∧
      codedCov diagCov21 2 v v = (3 : ℝ) • v := by
  intro U e0 v
  have hv : v ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [v, EuclideanSpace.inner_single_left]
  have he0 : diagCov21 e0 = (2 : ℝ) • e0 := by
    ext i; fin_cases i <;> simp [diagCov21, e0]
  have hU : ∀ u ∈ U, diagCov21 u ∈ U := by
    intro u hu
    rw [Submodule.mem_span_singleton] at hu ⊢
    obtain ⟨c, rfl⟩ := hu
    refine ⟨2 * c, ?_⟩
    rw [map_smul, he0, smul_smul, mul_comm]
  refine ⟨hU, hv, codedCov_mapsTo 2 hU hv, ?_, ?_⟩
  · rw [codedCov_apply_of_mem diagCov21 2 hv (Submodule.subset_span (Set.mem_singleton _)), he0]
  · ext i
    fin_cases i
    · simp [codedCov, codeMap, diagCov21, v]
    · simp [codedCov, codeMap, diagCov21, v]; norm_num

end LeanInterp.Bridges.SteganographyErasure
