import LeanInterp.SpectralIdentifiability.Spectrum

/-!
# Deterministic perturbation bounds: least-squares stability and Bauer–Fike

Paper: Dhor and Chen, arXiv 2608.10172, Section 6.4 (Lemma 6.4) and Section 6.5 (the
Bauer–Fike step of Lemma 6.5).

**Least-squares stability.** The decoupled estimator is `Â = Ĉ Ĝ⁻¹`, where `Ĝ` and `Ĉ` are
empirical Gramians. Its target is `A = C G⁻¹`. If the true Gramian `G` is bounded below by
`η` (its smallest eigenvalue is at least `η`, condition (22)) and the empirical one is within
`η / 2`, then `Ĝ` is bounded below by `η / 2` (Weyl's inequality), so `‖Ĝ⁻¹‖ ≤ 2 / η`. The
identity `Ĉ Ĝ⁻¹ - A = (Ĉ - C) Ĝ⁻¹ - A (Ĝ - G) Ĝ⁻¹` (equation (45)) then gives
`‖Ĉ Ĝ⁻¹ - A‖ ≤ (2 / η) (‖Ĉ - C‖ + ‖A‖ ‖Ĝ - G‖)` (equation (46)). This is the deterministic core
of Lemma 6.4; the probability enters only through the Gramian errors.

We state "smallest eigenvalue at least `η`" as **coercivity**: `η ‖v‖² ≤ Re ⟪v, G v⟫` for every
vector `v`. For a Hermitian `G` the two are the same; coercivity needs no Hermitian hypothesis.

**Bauer–Fike.** If `A = V D V⁻¹` and `μ` is an eigenvalue of `Â`, then `μ` lies within
`κ₂(V) ‖Â - A‖` of some eigenvalue of `A`. This is the first step of Lemma 6.5. It needs no
spectral gap.

All matrix norms are the `ℓ²` operator norm. Vectors live in `EuclideanSpace ℂ n`, and
`toEuclideanCLM` turns a matrix into the operator it defines.

## Main declarations

* `IsCoercive`, `IsCoercive.of_norm_sub_le`: condition (22) and its stability (Weyl).
* `IsCoercive.isUnit_det`, `IsCoercive.norm_inv_le`: invertibility and `‖G⁻¹‖ ≤ 1 / η`.
* `leastSquares_identity`, `leastSquares_stability`: equations (45) and (46).
* `bauerFike`, `bauerFike_eigenvalueTuple`: the Bauer–Fike inclusion.
* `norm_le_of_eigenvalue`: an eigenvalue is at most the norm; so `Δ ≤ 2 ‖A‖` (used for the
  threshold check in `Identifiability`).
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The operator of a matrix on Euclidean space. -/
local notation "op" => toEuclideanCLM (n := n) (𝕜 := ℂ)

/-- The operator of a matrix is bounded by the matrix norm. -/
theorem norm_op_apply_le (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    ‖op A v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [cstar_norm_def]
  exact (op A).le_opNorm v

/-! ## Coercivity and least-squares stability (Lemma 6.4) -/

/-- **Coercivity**, the form of condition (22) we use. `G` is bounded below by `η`:
`η ‖v‖² ≤ Re ⟪v, G v⟫` for every vector. For a Hermitian `G` this says its smallest eigenvalue
is at least `η`. -/
def IsCoercive (G : Matrix n n ℂ) (η : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℂ n, η * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, op G v⟫_ℂ

/-- A coercive matrix stretches every vector by at least `η`: `η ‖v‖ ≤ ‖G v‖`. -/
theorem IsCoercive.mul_norm_le {G : Matrix n n ℂ} {η : ℝ} (hG : IsCoercive G η)
    (v : EuclideanSpace ℂ n) : η * ‖v‖ ≤ ‖op G v‖ := by
  rcases eq_or_lt_of_le (norm_nonneg v) with hv | hv
  · rw [← hv, mul_zero]; exact norm_nonneg _
  · have h1 := hG v
    have h2 : RCLike.re ⟪v, op G v⟫_ℂ ≤ ‖v‖ * ‖op G v‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith

/-- **Weyl's inequality, coercive form** (proof of Lemma 6.4). If `G` is bounded below by `η`
and `‖Ĝ - G‖ ≤ ε`, then `Ĝ` is bounded below by `η - ε`. -/
theorem IsCoercive.of_norm_sub_le {G Ghat : Matrix n n ℂ} {η ε : ℝ} (hG : IsCoercive G η)
    (h : ‖Ghat - G‖ ≤ ε) : IsCoercive Ghat (η - ε) := by
  intro v
  have hsplit : op Ghat v = op G v + op (Ghat - G) v := by simp
  have hcross : -(ε * ‖v‖ ^ 2) ≤ RCLike.re ⟪v, op (Ghat - G) v⟫_ℂ := by
    have hb : ‖⟪v, op (Ghat - G) v⟫_ℂ‖ ≤ ε * ‖v‖ ^ 2 := by
      calc ‖⟪v, op (Ghat - G) v⟫_ℂ‖ ≤ ‖v‖ * ‖op (Ghat - G) v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖Ghat - G‖ * ‖v‖) := by gcongr; exact norm_op_apply_le _ _
        _ ≤ ‖v‖ * (ε * ‖v‖) := by gcongr
        _ = ε * ‖v‖ ^ 2 := by ring
    have habs := (abs_le.1 (RCLike.abs_re_le_norm ⟪v, op (Ghat - G) v⟫_ℂ)).1
    linarith
  rw [hsplit, inner_add_right, map_add]
  nlinarith [hG v]

/-- **A coercive matrix is invertible** (for `η > 0`): it sends no non-zero vector to zero. -/
theorem IsCoercive.isUnit_det {G : Matrix n n ℂ} {η : ℝ} (hG : IsCoercive G η) (hη : 0 < η) :
    IsUnit G.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y hxy
  have hzero : op G (WithLp.toLp 2 (x - y)) = 0 := by
    simp [hxy]
  have hle := hG.mul_norm_le (WithLp.toLp 2 (x - y))
  rw [hzero, norm_zero] at hle
  have hnorm : ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℂ n)‖ ≤ 0 :=
    le_of_mul_le_mul_left (by rwa [mul_zero]) hη
  rw [norm_le_zero_iff] at hnorm
  exact sub_eq_zero.1 (by simpa using congrArg WithLp.ofLp hnorm)

/-- **The inverse of a coercive matrix has norm at most `1 / η`.** -/
theorem IsCoercive.norm_inv_le {G : Matrix n n ℂ} {η : ℝ} (hG : IsCoercive G η) (hη : 0 < η) :
    ‖G⁻¹‖ ≤ 1 / η := by
  have hdet := hG.isUnit_det hη
  rw [cstar_norm_def]
  refine (op G⁻¹).opNorm_le_bound (by positivity) fun y => ?_
  have hback : op G (op G⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv G hdet, map_one,
      one_apply_eq_self]
  have h := hG.mul_norm_le (op G⁻¹ y)
  rw [hback] at h
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hη]
  linarith

/-- **Equation (45).** If `C = A G` and `Ĝ` is invertible, then
`Ĉ Ĝ⁻¹ - A = (Ĉ - C) Ĝ⁻¹ - A (Ĝ - G) Ĝ⁻¹`. -/
theorem leastSquares_identity {A C G Chat Ghat : Matrix n n ℂ} (hC : C = A * G)
    (hdet : IsUnit Ghat.det) :
    Chat * Ghat⁻¹ - A = (Chat - C) * Ghat⁻¹ - A * (Ghat - G) * Ghat⁻¹ := by
  have hone : Ghat * Ghat⁻¹ = 1 := mul_nonsing_inv Ghat hdet
  rw [hC, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A Ghat, hone,
    Matrix.mul_one, Matrix.mul_assoc A G]
  abel

/-- **Lemma 6.4, deterministic form (equation (46)).** Let `G` be bounded below by `η > 0`
(condition (22)) and `C = A G`. If `‖Ĝ - G‖ ≤ η / 2`, then `Ĝ` is invertible and
`‖Ĉ Ĝ⁻¹ - A‖ ≤ (2 / η) (‖Ĉ - C‖ + ‖A‖ ‖Ĝ - G‖)`. -/
theorem leastSquares_stability {A C G Chat Ghat : Matrix n n ℂ} {η : ℝ} (hη : 0 < η)
    (hG : IsCoercive G η) (hC : C = A * G) (hclose : ‖Ghat - G‖ ≤ η / 2) :
    IsUnit Ghat.det ∧
      ‖Chat * Ghat⁻¹ - A‖ ≤ 2 / η * (‖Chat - C‖ + ‖A‖ * ‖Ghat - G‖) := by
  have hGhat : IsCoercive Ghat (η / 2) := by
    have := hG.of_norm_sub_le hclose
    rwa [show η - η / 2 = η / 2 by ring] at this
  have hη2 : 0 < η / 2 := by positivity
  have hdet := hGhat.isUnit_det hη2
  have hinv : ‖Ghat⁻¹‖ ≤ 2 / η := by
    have := hGhat.norm_inv_le hη2
    rwa [one_div_div] at this
  refine ⟨hdet, ?_⟩
  rw [leastSquares_identity hC hdet]
  calc ‖(Chat - C) * Ghat⁻¹ - A * (Ghat - G) * Ghat⁻¹‖
      ≤ ‖(Chat - C) * Ghat⁻¹‖ + ‖A * (Ghat - G) * Ghat⁻¹‖ := norm_sub_le _ _
    _ ≤ ‖Chat - C‖ * ‖Ghat⁻¹‖ + ‖A‖ * ‖Ghat - G‖ * ‖Ghat⁻¹‖ := by
        gcongr
        · exact norm_mul_le _ _
        · exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ = (‖Chat - C‖ + ‖A‖ * ‖Ghat - G‖) * ‖Ghat⁻¹‖ := by ring
    _ ≤ (‖Chat - C‖ + ‖A‖ * ‖Ghat - G‖) * (2 / η) := by gcongr
    _ = 2 / η * (‖Chat - C‖ + ‖A‖ * ‖Ghat - G‖) := by ring

/-! ## Bauer–Fike (the first step of Lemma 6.5) -/

/-- The operator of a diagonal matrix scales each coordinate. -/
theorem op_diagonal_apply (d : n → ℂ) (w : EuclideanSpace ℂ n) (k : n) :
    op (diagonal d) w k = d k * w k := by
  change (diagonal d *ᵥ WithLp.ofLp w) k = _
  rw [mulVec_diagonal]

/-- **A diagonal matrix stretches by at least its smallest entry.** If every `|d k| ≥ c ≥ 0`,
then `c ‖w‖ ≤ ‖D w‖`. -/
theorem le_norm_op_diagonal {d : n → ℂ} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ k, c ≤ ‖d k‖)
    (w : EuclideanSpace ℂ n) : c * ‖w‖ ≤ ‖op (diagonal d) w‖ := by
  have hsq : (c * ‖w‖) ^ 2 ≤ ‖op (diagonal d) w‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [op_diagonal_apply, norm_mul, mul_pow]
    gcongr
    exact hc k
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- The key identity of Bauer–Fike. If `A = V D V⁻¹`, `Â v = μ v` and `w = V⁻¹ v`, then
`(D - μ) w = -(V⁻¹ (Â - A) V) w`. -/
theorem bauerFike_identity {A Ahat V : Matrix n n ℂ} {a : n → ℂ} (hV : IsUnit V.det)
    (hA : A = V * diagonal a * V⁻¹) {μ : ℂ} {v : EuclideanSpace ℂ n} (hμ : op Ahat v = μ • v) :
    op (diagonal fun k => a k - μ) (op V⁻¹ v) = -(op (V⁻¹ * (Ahat - A) * V) (op V⁻¹ v)) := by
  have hVinvV : V⁻¹ * V = 1 := nonsing_inv_mul V hV
  have hVVinv : V * V⁻¹ = 1 := mul_nonsing_inv V hV
  have hleft : V⁻¹ * A = diagonal a * V⁻¹ := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVinvV, Matrix.one_mul]
  have hdiag : (diagonal fun k => a k - μ) * V⁻¹ = V⁻¹ * A - μ • V⁻¹ := by
    rw [hleft, show (diagonal fun k => a k - μ) = diagonal a - μ • 1 by
      ext i j; by_cases hij : i = j <;> simp [hij, diagonal_apply_ne]]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have hrhs : (V⁻¹ * (Ahat - A) * V) * V⁻¹ = V⁻¹ * Ahat - V⁻¹ * A := by
    rw [Matrix.mul_assoc, hVVinv, Matrix.mul_one, Matrix.mul_sub]
  rw [← mul_apply_eq_comp, ← map_mul, hdiag, ← mul_apply_eq_comp, ← map_mul, hrhs]
  simp only [map_sub, map_smul, map_mul, _root_.sub_apply,
    _root_.smul_apply, mul_apply_eq_comp, hμ, map_smul]
  abel

/-- **The Bauer–Fike theorem** (first step of Lemma 6.5). Let `A = V D V⁻¹` with eigenvalues
`a`. Every eigenvalue `μ` of `Â` lies within `κ₂(V) ‖Â - A‖` of some eigenvalue of `A`. -/
theorem bauerFike {A Ahat V : Matrix n n ℂ} {a : n → ℂ} (hV : IsUnit V.det)
    (hA : A = V * diagonal a * V⁻¹) {μ : ℂ} {v : EuclideanSpace ℂ n} (hv : v ≠ 0)
    (hμ : op Ahat v = μ • v) : ∃ k, ‖μ - a k‖ ≤ conditionNumber V * ‖Ahat - A‖ := by
  have hne : Nonempty n := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hv (Subsingleton.elim _ _)
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k => ‖μ - a k‖)
    Finset.univ_nonempty
  refine ⟨k₀, ?_⟩
  set w := op V⁻¹ v with hw
  have hVw : op V w = v := by
    rw [hw, ← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv V hV, map_one, one_apply_eq_self]
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => hv (by rw [← hVw, h0, map_zero])
  have hlow : ‖μ - a k₀‖ * ‖w‖ ≤ ‖op (diagonal fun k => a k - μ) w‖ :=
    le_norm_op_diagonal (norm_nonneg _) (fun k => by
      rw [norm_sub_rev (a k)]; exact hk₀ k (Finset.mem_univ k)) w
  have hup : ‖op (diagonal fun k => a k - μ) w‖ ≤ conditionNumber V * ‖Ahat - A‖ * ‖w‖ := by
    rw [hw, bauerFike_identity hV hA hμ, norm_neg, ← hw]
    calc ‖op (V⁻¹ * (Ahat - A) * V) w‖ ≤ ‖V⁻¹ * (Ahat - A) * V‖ * ‖w‖ := norm_op_apply_le _ _
      _ ≤ ‖V⁻¹‖ * ‖Ahat - A‖ * ‖V‖ * ‖w‖ := by
          gcongr
          exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ = conditionNumber V * ‖Ahat - A‖ * ‖w‖ := by rw [conditionNumber]; ring
  exact le_of_mul_le_mul_right (hlow.trans hup) hw0

/-- A root of the characteristic polynomial has an eigenvector. -/
theorem exists_eigenvector_of_isRoot {B : Matrix n n ℂ} {μ : ℂ} (h : B.charpoly.IsRoot μ) :
    ∃ v : EuclideanSpace ℂ n, v ≠ 0 ∧ op B v = μ • v := by
  have hdet : (scalar n μ - B).det = 0 := by rw [← eval_charpoly]; exact h
  obtain ⟨v, hv, hker⟩ := exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨WithLp.toLp 2 v, by simpa using hv, ?_⟩
  rw [sub_mulVec, scalar_apply, sub_eq_zero] at hker
  ext k
  have hk := congrFun hker k
  rw [mulVec_diagonal] at hk
  simp only [toEuclideanCLM_toLp, PiLp.smul_apply, smul_eq_mul]
  exact hk.symm

/-- **Bauer–Fike for eigenvalue lists.** Every entry of an eigenvalue list of `Â` lies within
`κ₂(V) ‖Â - A‖` of some eigenvalue of `A = V D V⁻¹`. This is the spectral-variation half of the
matching in Lemma 6.5; it needs no gap. -/
theorem bauerFike_eigenvalueTuple {N : ℕ} {A Ahat V : Matrix (Fin N) (Fin N) ℂ} {a : Fin N → ℂ}
    (hV : IsUnit V.det) (hA : A = V * diagonal a * V⁻¹) {ahat : Fin N → ℂ}
    (hahat : IsEigenvalueTuple Ahat ahat) (j : Fin N) :
    ∃ k, ‖ahat j - a k‖ ≤ conditionNumber V * ‖Ahat - A‖ := by
  obtain ⟨v, hv, hμ⟩ := exists_eigenvector_of_isRoot (hahat.isRoot j)
  exact bauerFike hV hA hv hμ

/-- **An eigenvalue is at most the norm.** If `A v = μ v` with `v ≠ 0`, then `|μ| ≤ ‖A‖`. -/
theorem norm_le_of_eigenvalue {A : Matrix n n ℂ} {μ : ℂ} {v : EuclideanSpace ℂ n} (hv : v ≠ 0)
    (hμ : op A v = μ • v) : ‖μ‖ ≤ ‖A‖ := by
  have h := norm_op_apply_le A v
  rw [hμ, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 hv)

end LeanInterp.SpectralIdentifiability
