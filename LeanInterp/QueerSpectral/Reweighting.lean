import LeanInterp.QueerSpectral.TwoGroup

/-!
# Reweighting an archive: what it can and cannot reach

A **weighted archive** is a finite set of records `x_k ∈ ℝ^d` with nonnegative weights `p k`. Its
second-moment matrix is `M_p = ∑_k p k x_k x_kᵀ`. A device that reweights the archive changes
`p` to `q` and so changes the operator.

**No new directions** (target T4). If `q` puts no weight where `p` puts none, the kernel of `M_p`
lies in the kernel of `M_q`. A direction that every weighted record misses stays missed. This is
the geometric twin of the fact that tilting a model never creates support
(`LeanInterp.Bridges.tilt_eq_zero_of_eq_zero`; see `ReweightingTilt.lean`).

**Reweighting rotates the eigenbasis** (target T4a). Take two unit directions `u` and `v` with
overlap `0 < |c| < 1`. The top eigenvector of `w₁ u uᵀ + w₂ v vᵀ` leans toward the heavier
group: it is closer to `v` than to `u` exactly when `w₂ > w₁`. So a reweighting that raises a
margin's mass turns the top axis toward the margin.

**Congruence invariance and swap symmetry of the two-group pencil** (target T4b). Two named
groups give two second-moment matrices `S_m` and `S_n`. The roots `μ` of `det (S_m - μ S_n) = 0`
do not change when both matrices are re-encoded by the same invertible linear map `T`, and
swapping the roles of the two groups inverts every nonzero root (`μ ↦ 1/μ`). This invariance is
not standpoint-free: it still requires naming two groups, holds only under invertible linear
re-encodings (not compressive projections), and becomes identically singular whenever `S_m` and
`S_n` do not jointly span full rank (for instance, any two rank-one groups in dimension `d ≥ 3`,
`rankOne_pencil_det_zero`; concrete `d = 3` witness `rankOne_pencil_det_zero_three`).

## Main declarations

* `weightedMoment`, `weightedMoment_mulVec_eq_zero`: no new directions (T4).
* `twoGroupMatrix_mulVec`, `topEigen_closer_iff`: the rotation toward the heavier group (T4a).
* `det_pencil_congr`, `pencil_root_congr_iff`, `pencil_root_swap_iff`, `rankOne_pencil_det_zero`,
  `rankOne_pencil_det_zero_three`: the pencil and its singular-rank caveat (T4b).
-/

namespace LeanInterp.QueerSpectral

open Matrix Finset

variable {d : ℕ}

/-! ### No new directions -/

/-- **The weighted second moment** `M_p = ∑_k p k x_k x_kᵀ` of records `x_k` with weights `p k`. -/
def weightedMoment {ι : Type*} [Fintype ι] (p : ι → ℝ) (x : ι → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ k, p k • vecMulVec (x k) (x k)

/-- `M_p v = ∑_k p k ⟨x_k, v⟩ x_k`: the weighted moment acts through the records' readings. -/
theorem weightedMoment_mulVec {ι : Type*} [Fintype ι] (p : ι → ℝ) (x : ι → Fin d → ℝ)
    (v : Fin d → ℝ) : weightedMoment p x *ᵥ v = ∑ k, (p k * (x k ⬝ᵥ v)) • x k := by
  ext i
  simp only [weightedMoment, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- **No new directions** (target T4). Let `p ≥ 0`, and let `q` vanish wherever `p` vanishes. A
vector in the kernel of `M_p` is in the kernel of `M_q`. The reason: `vᵀ M_p v = ∑ p k ⟨x_k, v⟩²`
is zero only if every record with positive weight is orthogonal to `v`. The weights `q` need not
be nonnegative. -/
theorem weightedMoment_mulVec_eq_zero {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    {x : ι → Fin d → ℝ} (hp : ∀ k, 0 ≤ p k) (hsupp : ∀ k, p k = 0 → q k = 0)
    {v : Fin d → ℝ} (hv : weightedMoment p x *ᵥ v = 0) : weightedMoment q x *ᵥ v = 0 := by
  have hquad : ∑ k, p k * (x k ⬝ᵥ v) ^ 2 = 0 := by
    have h := congrArg (v ⬝ᵥ ·) hv
    simp only [weightedMoment_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      dotProduct_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_comm]; ring
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (hp k) (sq_nonneg (x k ⬝ᵥ v))).mp hquad
  rw [weightedMoment_mulVec]
  refine Finset.sum_eq_zero fun k hk => ?_
  rcases mul_eq_zero.mp (hterm k hk) with h | h
  · rw [hsupp k h, zero_mul, zero_smul]
  · rw [pow_eq_zero_iff two_ne_zero |>.mp h, mul_zero, zero_smul]

/-- Sanity for T4: two records `e₀` and `e₁` in `ℝ²` with weights `p = (1, 0)` and
`q = (2, 0)`. The weights meet the hypotheses, and `e₁` lies in the kernel of `M_p`. -/
theorem weightedMoment_hypotheses :
    (∀ k, 0 ≤ ![(1 : ℝ), 0] k) ∧ (∀ k, ![(1 : ℝ), 0] k = 0 → ![(2 : ℝ), 0] k = 0) ∧
      weightedMoment ![(1 : ℝ), 0] ![![1, 0], ![0, 1]] *ᵥ ![0, 1] = 0 := by
  refine ⟨fun k => by fin_cases k <;> norm_num, fun k => by fin_cases k <;> norm_num, ?_⟩
  rw [weightedMoment_mulVec]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_two, dotProduct]

/-! ### Reweighting rotates the eigenbasis -/

/-- `M z = w₁ ⟨u, z⟩ u + w₂ ⟨v, z⟩ v` for the two-group moment. -/
theorem twoGroupMatrix_mulVec (w₁ w₂ : ℝ) (u v z : Fin d → ℝ) :
    twoGroupMatrix w₁ w₂ u v *ᵥ z = (w₁ * (u ⬝ᵥ z)) • u + (w₂ * (v ⬝ᵥ z)) • v := by
  simp only [twoGroupMatrix, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul]

/-- **The top eigenvalue of two groups**: `λ₊ = (w₁ + w₂ + √D) / 2` with
`D = (w₁ - w₂)² + 4 w₁ w₂ c²`, the larger root of `(λ - w₁)(λ - w₂) = w₁ w₂ c²`. -/
noncomputable def twoGroupTop (w₁ w₂ c : ℝ) : ℝ :=
  (w₁ + w₂ + √((w₁ - w₂) ^ 2 + 4 * w₁ * w₂ * c ^ 2)) / 2

/-- The top root solves `(λ₊ - w₁)(λ₊ - w₂) = w₁ w₂ c²`. -/
theorem twoGroupTop_root (w₁ w₂ c : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    (twoGroupTop w₁ w₂ c - w₁) * (twoGroupTop w₁ w₂ c - w₂) = w₁ * w₂ * c ^ 2 := by
  have hD : 0 ≤ (w₁ - w₂) ^ 2 + 4 * w₁ * w₂ * c ^ 2 := by positivity
  have hs := Real.sq_sqrt hD
  rw [twoGroupTop]
  linear_combination hs / 4

/-- With overlap `c ≠ 0` the top root lies strictly above both masses. -/
theorem lt_twoGroupTop {w₁ w₂ c : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hc : c ≠ 0) :
    w₁ < twoGroupTop w₁ w₂ c ∧ w₂ < twoGroupTop w₁ w₂ c := by
  have hgap : |w₁ - w₂| < √((w₁ - w₂) ^ 2 + 4 * w₁ * w₂ * c ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have : 0 < 4 * w₁ * w₂ * c ^ 2 := by positivity
    linarith
  have h₁ := neg_abs_le (w₁ - w₂)
  have h₂ := le_abs_self (w₁ - w₂)
  constructor <;> rw [twoGroupTop] <;> linarith

/-- Read an eigen equation of `M` along `u` and along `v`: with `a = ⟨u, x⟩`, `b = ⟨v, x⟩` and
`c = ⟨u, v⟩`, `w₁ a + w₂ c b = λ a` and `w₁ c a + w₂ b = λ b`. -/
theorem twoGroup_readings {w₁ w₂ lam : ℝ} {u v x : Fin d → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (heig : twoGroupMatrix w₁ w₂ u v *ᵥ x = lam • x) :
    w₁ * (u ⬝ᵥ x) + w₂ * (v ⬝ᵥ x) * (u ⬝ᵥ v) = lam * (u ⬝ᵥ x) ∧
      w₁ * (u ⬝ᵥ x) * (u ⬝ᵥ v) + w₂ * (v ⬝ᵥ x) = lam * (v ⬝ᵥ x) := by
  have heq := fun z => congrArg (z ⬝ᵥ ·) heig
  have hvu : v ⬝ᵥ u = u ⬝ᵥ v := dotProduct_comm v u
  constructor
  · have := heq u
    simp only [twoGroupMatrix_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hu] at this
    linarith
  · have := heq v
    simp only [twoGroupMatrix_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hv,
      hvu] at this
    linarith

/-- An eigenvector with a nonzero eigenvalue has nonzero readings along both directions, and its
eigenvalue solves `(λ - w₁)(λ - w₂) = w₁ w₂ c²`. -/
theorem twoGroup_eigen_quadratic {w₁ w₂ lam : ℝ} {u v x : Fin d → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (hc : u ⬝ᵥ v ≠ 0) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hx : x ≠ 0)
    (hlam : lam ≠ 0) (heig : twoGroupMatrix w₁ w₂ u v *ᵥ x = lam • x) :
    u ⬝ᵥ x ≠ 0 ∧ v ⬝ᵥ x ≠ 0 ∧ (lam - w₁) * (lam - w₂) = w₁ * w₂ * (u ⬝ᵥ v) ^ 2 := by
  obtain ⟨hua, hvb⟩ := twoGroup_readings hu hv heig
  set c := u ⬝ᵥ v
  set a := u ⬝ᵥ x
  set b := v ⬝ᵥ x
  have hzero : a = 0 → b = 0 → False := fun ha hb => by
    have h0 : twoGroupMatrix w₁ w₂ u v *ᵥ x = 0 := by
      rw [twoGroupMatrix_mulVec]
      simp only [a, b] at ha hb
      rw [ha, hb]
      simp
    rcases smul_eq_zero.mp (heig ▸ h0) with h | h
    · exact hlam h
    · exact hx h
  have ha : a ≠ 0 := fun ha => hzero ha <| by
    rw [ha] at hua
    have : w₂ * c * b = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hw₂.ne' hc)
  have hb : b ≠ 0 := fun hb => hzero (by
    rw [hb] at hvb
    have : w₁ * c * a = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hw₁.ne' hc)) hb
  refine ⟨ha, hb, ?_⟩
  have h1 : (lam - w₁) * a = w₂ * c * b := by linarith
  have h2 : (lam - w₂) * b = w₁ * c * a := by linarith
  apply mul_right_cancel₀ (mul_ne_zero ha hb)
  linear_combination ((lam - w₂) * b) * h1 + (w₂ * c * b) * h2

/-- **The top root is an eigenvalue**: `y = (λ₊ - w₂) u + w₂ c v` is a nonzero eigenvector of `M`
with eigenvalue `λ₊`. -/
theorem twoGroupTop_eigen {w₁ w₂ : ℝ} {u v : Fin d → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hc : u ⬝ᵥ v ≠ 0) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    let L := twoGroupTop w₁ w₂ (u ⬝ᵥ v)
    let y := (L - w₂) • u + (w₂ * (u ⬝ᵥ v)) • v
    y ≠ 0 ∧ twoGroupMatrix w₁ w₂ u v *ᵥ y = L • y := by
  intro L y
  set c := u ⬝ᵥ v with hcdef
  have hvu : v ⬝ᵥ u = c := dotProduct_comm v u
  have hL := (lt_twoGroupTop hw₁ hw₂ hc).2
  have hroot := twoGroupTop_root w₁ w₂ c hw₁ hw₂
  have hvy : v ⬝ᵥ y = L * c := by
    simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul, hv, hvu]
    ring
  have huy : u ⬝ᵥ y = L - w₂ + w₂ * c ^ 2 := by
    simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul, hu, ← hcdef]
    ring
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, dotProduct_zero] at hvy
    rcases mul_eq_zero.mp hvy.symm with h' | h'
    · linarith
    · exact hc h'
  · rw [twoGroupMatrix_mulVec, huy, hvy]
    simp only [y, smul_add, smul_smul]
    congr 1
    · congr 1
      linear_combination -hroot
    · congr 1
      ring

/-- **No eigenvalue exceeds the top root**: every eigenvalue of `M` is at most `λ₊`. -/
theorem eigenvalue_le_twoGroupTop {w₁ w₂ μ : ℝ} {u v y : Fin d → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (hc : u ⬝ᵥ v ≠ 0) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hy : y ≠ 0)
    (heig : twoGroupMatrix w₁ w₂ u v *ᵥ y = μ • y) : μ ≤ twoGroupTop w₁ w₂ (u ⬝ᵥ v) := by
  have hL := (lt_twoGroupTop hw₁ hw₂ hc).1
  rcases eq_or_ne μ 0 with h0 | h0
  · linarith
  obtain ⟨-, -, hq⟩ := twoGroup_eigen_quadratic hu hv hc hw₁ hw₂ hy h0 heig
  have hsq : (2 * μ - (w₁ + w₂)) ^ 2 = (w₁ - w₂) ^ 2 + 4 * w₁ * w₂ * (u ⬝ᵥ v) ^ 2 := by
    linear_combination 4 * hq
  have hle : 2 * μ - (w₁ + w₂) ≤ √((w₁ - w₂) ^ 2 + 4 * w₁ * w₂ * (u ⬝ᵥ v) ^ 2) := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
    exact le_abs_self _
  rw [twoGroupTop]
  linarith

/-- **The top eigenvector leans toward the heavier group** (target T4a). Let `u`, `v` be unit
vectors with overlap `c = ⟨u, v⟩`, `0 < |c| < 1`, and masses `w₁, w₂ > 0`. Let `x ≠ 0` be an
eigenvector of `M = w₁ u uᵀ + w₂ v vᵀ` whose eigenvalue `λ` is the largest. Then `x` is closer
to `v` than to `u` exactly when `w₂ > w₁`: `|⟨x, u⟩| < |⟨x, v⟩| ↔ w₁ < w₂`. -/
theorem topEigen_closer_iff {w₁ w₂ lam : ℝ} {u v x : Fin d → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (hc : u ⬝ᵥ v ≠ 0) (hc₁ : (u ⬝ᵥ v) ^ 2 < 1) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hx : x ≠ 0) (heig : twoGroupMatrix w₁ w₂ u v *ᵥ x = lam • x)
    (htop : ∀ μ y, y ≠ 0 → twoGroupMatrix w₁ w₂ u v *ᵥ y = μ • y → μ ≤ lam) :
    |u ⬝ᵥ x| < |v ⬝ᵥ x| ↔ w₁ < w₂ := by
  -- The top root is an eigenvalue, so `lam` lies above both masses.
  obtain ⟨hy, hyeig⟩ := twoGroupTop_eigen hu hv hc hw₁ hw₂
  have hLle := htop _ _ hy hyeig
  obtain ⟨hL₁, hL₂⟩ := lt_twoGroupTop hw₁ hw₂ hc
  have hlam : w₁ < lam ∧ w₂ < lam := ⟨hL₁.trans_le hLle, hL₂.trans_le hLle⟩
  obtain ⟨hua, hvb⟩ := twoGroup_readings hu hv heig
  obtain ⟨ha, -, hq⟩ := twoGroup_eigen_quadratic hu hv hc hw₁ hw₂ hx (by linarith) heig
  set a := u ⬝ᵥ x
  set b := v ⬝ᵥ x
  -- The second root is positive because `c² < 1`, so `lam` lies below `w₁ + w₂`.
  have hsum : lam < w₁ + w₂ := by
    nlinarith [mul_pos hw₁ hw₂, hlam.1, hlam.2]
  -- Compare the squared readings.
  have hkey : w₁ * (lam - w₁) * a ^ 2 = w₂ * (lam - w₂) * b ^ 2 := by
    linear_combination (-(w₁ * a)) * hua + (w₂ * b) * hvb
  rw [← sq_lt_sq]
  have ha2 : 0 < a ^ 2 := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))
  have hP₂ : 0 < w₂ * (lam - w₂) := mul_pos hw₂ (sub_pos.mpr hlam.2)
  have hdiff : w₁ * (lam - w₁) - w₂ * (lam - w₂) = (w₁ - w₂) * (lam - (w₁ + w₂)) := by ring
  constructor
  · intro h
    by_contra hge
    have hP : w₁ * (lam - w₁) ≤ w₂ * (lam - w₂) := by
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (not_lt.mp hge))
        (sub_neg.mpr hsum).le
      linarith
    have h1 := mul_le_mul_of_nonneg_right hP ha2.le
    have h2 := mul_lt_mul_of_pos_left h hP₂
    linarith
  · intro h
    have hP : w₂ * (lam - w₂) < w₁ * (lam - w₁) := by
      have := mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr hsum)
      linarith
    by_contra hge
    have h1 := mul_le_mul_of_nonneg_left (not_lt.mp hge) hP₂.le
    have h2 := mul_lt_mul_of_pos_right hP ha2
    linarith

/-- **T4a with the top root named**: the same conclusion for an eigenvector `x ≠ 0` with
eigenvalue `λ₊ = twoGroupTop w₁ w₂ c`. The hypothesis that `λ₊` is the largest eigenvalue is
discharged by `eigenvalue_le_twoGroupTop`. -/
theorem topEigen_closer_iff_of_top {w₁ w₂ : ℝ} {u v x : Fin d → ℝ} (hu : u ⬝ᵥ u = 1)
    (hv : v ⬝ᵥ v = 1) (hc : u ⬝ᵥ v ≠ 0) (hc₁ : (u ⬝ᵥ v) ^ 2 < 1) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (hx : x ≠ 0)
    (heig : twoGroupMatrix w₁ w₂ u v *ᵥ x = twoGroupTop w₁ w₂ (u ⬝ᵥ v) • x) :
    |u ⬝ᵥ x| < |v ⬝ᵥ x| ↔ w₁ < w₂ :=
  topEigen_closer_iff hu hv hc hc₁ hw₁ hw₂ hx heig fun _ _ hy h =>
    eigenvalue_le_twoGroupTop hu hv hc hw₁ hw₂ hy h

/-- Sanity for T4a: `u = (1, 0)`, `v = (4/5, 3/5)` (overlap `4/5`), masses `2` and `7`. The top
root is `42/5` and `x = (7, 4)` is its eigenvector, so every hypothesis of
`topEigen_closer_iff_of_top` holds. Indeed `|⟨x, u⟩| = 7 < 8 = |⟨x, v⟩|`. -/
theorem topEigen_hypotheses :
    let u : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := ![4 / 5, 3 / 5]
    u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v ≠ 0 ∧ (u ⬝ᵥ v) ^ 2 < 1 ∧
      twoGroupMatrix 2 7 u v *ᵥ ![7, 4] = twoGroupTop 2 7 (u ⬝ᵥ v) • ![7, 4] := by
  intro u v
  have huv : u ⬝ᵥ v = 4 / 5 := by simp [u, v, dotProduct, Fin.sum_univ_two]
  have hD : (2 - 7 : ℝ) ^ 2 + 4 * 2 * 7 * (4 / 5) ^ 2 = (39 / 5) ^ 2 := by norm_num
  have htop : twoGroupTop 2 7 (4 / 5) = 42 / 5 := by
    rw [twoGroupTop, hD, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨by simp [u, dotProduct, Fin.sum_univ_two], by norm_num [v, dotProduct,
    Fin.sum_univ_two], by rw [huv]; norm_num, by rw [huv]; norm_num, ?_⟩
  rw [huv, htop, twoGroupMatrix_mulVec]
  ext i
  fin_cases i <;> norm_num [u, v, dotProduct, Fin.sum_univ_two]

/-! ### The pencil of two groups -/

/-- **Re-encoding scales the pencil** (target T4b):
`det (T S_m Tᵀ - μ T S_n Tᵀ) = (det T)² det (S_m - μ S_n)`. -/
theorem det_pencil_congr (T Sm Sn : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) :
    (T * Sm * Tᵀ - μ • (T * Sn * Tᵀ)).det = T.det ^ 2 * (Sm - μ • Sn).det := by
  have h : T * Sm * Tᵀ - μ • (T * Sn * Tᵀ) = T * (Sm - μ • Sn) * Tᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h, det_mul, det_mul, det_transpose]
  ring

/-- **Generalized eigenvalues survive re-encoding** (target T4b): for invertible `T`, `μ` is a
root of the re-encoded pencil exactly when it is a root of the original one. -/
theorem pencil_root_congr_iff {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.det ≠ 0)
    (Sm Sn : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) :
    (T * Sm * Tᵀ - μ • (T * Sn * Tᵀ)).det = 0 ↔ (Sm - μ • Sn).det = 0 := by
  rw [det_pencil_congr, mul_eq_zero, or_iff_right (pow_ne_zero 2 hT)]

/-- **Swapping the groups inverts the roots** (target T4b): for `μ ≠ 0`, `μ` is a root of
`det (S_m - μ S_n)` exactly when `1/μ` is a root of `det (S_n - (1/μ) S_m)`. -/
theorem pencil_root_swap_iff (Sm Sn : Matrix (Fin d) (Fin d) ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    (Sn - μ⁻¹ • Sm).det = 0 ↔ (Sm - μ • Sn).det = 0 := by
  have h : Sn - μ⁻¹ • Sm = (-μ⁻¹) • (Sm - μ • Sn) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [h, det_smul, mul_eq_zero, or_iff_right]
  exact pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hμ))

/-- **General singular-pencil theorem for `d ≥ 3`**: in any dimension `d ≥ 3`, any two rank-one
second-moment matrices `u uᵀ` and `v vᵀ` share a nonzero common orthogonal vector `w`, so the
matrix pencil `u uᵀ - μ v vᵀ` is identically singular (`det = 0` for every `μ : ℝ`). Thus
generalized eigenvalue roots carry no information unless the two covariances jointly span the
ambient space. -/
theorem rankOne_pencil_det_zero {d : ℕ} (hd : 3 ≤ d) (u v : Fin d → ℝ) (μ : ℝ) :
    (vecMulVec u u - μ • vecMulVec v v).det = 0 := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w => ![u ⬝ᵥ w, v ⬝ᵥ w]
      map_add' := fun w₁ w₂ => by
        ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c w => by
        ext i; fin_cases i <;> simp [dotProduct_smul, smul_eq_mul] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hwL : L w = 0 := LinearMap.mem_ker.mp hw_mem
  have huw : u ⬝ᵥ w = 0 := congr_fun hwL 0
  have hvw : v ⬝ᵥ w = 0 := congr_fun hwL 1
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw_ne, ?_⟩
  simp only [sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, huw, hvw, zero_smul,
    smul_zero, sub_self]

/-- **Concrete `d = 3` singular-pencil witness**: `e₀ e₀ᵀ - μ e₁ e₁ᵀ` has determinant `0` for
every `μ : ℝ` (special case of `rankOne_pencil_det_zero`). -/
theorem rankOne_pencil_det_zero_three (μ : ℝ) :
    (vecMulVec (![(1 : ℝ), 0, 0]) (![1, 0, 0]) -
      μ • vecMulVec (![(0 : ℝ), 1, 0]) (![0, 1, 0])).det = 0 :=
  rankOne_pencil_det_zero (by norm_num) _ _ μ

/-- Sanity for T4b: the shear `T = [[1, 1], [0, 1]]` has `det T = 1 ≠ 0`. -/
theorem pencil_hypotheses : (!![(1 : ℝ), 1; 0, 1]).det ≠ 0 := by
  simp [det_fin_two_of]

end LeanInterp.QueerSpectral
