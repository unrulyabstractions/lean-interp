import LeanInterp.SpectralIdentifiability.MatchingCounterexample

/-!
# Lemma 6.5 fails even when the eigenvalues of `Â` are distinct

Paper: Dhor and Chen, arXiv 2608.10172, Lemma 6.5, equations (21) and (47).

**The claim.** Let `A = V D V⁻¹` with `D` diagonal. The condition number of `V` is
`κ₂(V) = ‖V‖ ‖V⁻¹‖`, and `κ₀` is an upper bound on it. Norms of matrices are the operator
2-norm; for a diagonal matrix this is the largest modulus of a diagonal entry. Assume (21): any
two eigenvalues of `A` are at least `Δ` apart. Let `Â` be a second matrix, the estimate of `A`,
with `‖Â - A‖ ≤ Δ/(2κ₀)`. Lemma 6.5 says that exactly one bijection `π` satisfies (47): each
eigenvalue `λ_k(Â)` lies within `κ₀ ‖Â - A‖` of its partner `λ_{π(k)}(A)`.

**Why a second counterexample.** The counterexample of `MatchingCounterexample.lean` uses
`Â = I/2`, whose eigenvalue `1/2` is repeated. A reader could rescue Lemma 6.5 by reading
"unique" as "unique up to relabelling equal eigenvalues of `Â`". Here the eigenvalues of `Â` are
pairwise distinct, and the bijection is still not unique. So that reading is false too.

**The example.** Let `ω = e^{iπ/3} = 1/2 + i√3/2`. The points `0`, `1` and `ω` are the corners
of an equilateral triangle with side `1`. Number the corners `0, 1, 2`. Edge `k` joins corner
`k` to corner `k + 1 (mod 3)`, and midpoint `k` lies on edge `k`. Take `A = diag(0, 1, ω)`.
Take `V = I`, whose condition number is `1`, so `κ₀ = 1`. Take `Δ = 1`: every two corners are
exactly `1` apart, so (21) holds. Take `Â = diag(1/2, (1 + ω)/2, ω/2)`, the three midpoints.
Each diagonal entry of `Â - A` has modulus `1/2`, so `‖Â - A‖ = 1/2 = Δ/(2κ₀)`.

Midpoint `k` is at distance `1/2` from corners `k` and `k + 1`, and `√3/2` from corner `k + 2`.
So the bound (47), here `|λ_k(Â) - λ_{π(k)}(A)| ≤ 1/2`, allows each midpoint two partners.
Exactly two bijections respect it. The identity pairs midpoint `k` with corner `k`. The
rotation `k ↦ k + 1 (mod 3)` pairs it with corner `k + 1`.

## Main declarations

* `MatchingUnderGapUniqueSimple`: Lemma 6.5 as printed, restricted to `Â` with distinct
  eigenvalues. The printed lemma implies it (`MatchingUnderGapUnique.toSimple`).
* `triangleA`, `triangleAhat`: the example.
* `triangle_hypotheses`: the example meets every hypothesis, and `Â` has distinct eigenvalues.
* `triangle_matching_iff`: exactly the identity and the rotation satisfy (47).
* `not_matchingUnderGapUniqueSimple`: the restricted lemma is false.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix
open scoped Matrix.Norms.L2Operator

/-- **Lemma 6.5 for an estimate with distinct eigenvalues.** The statement of
`MatchingUnderGapUnique` with one more hypothesis: the eigenvalue list `ahat` of `Â` has no
repeated entry (`Function.Injective ahat`). We show it is false
(`not_matchingUnderGapUniqueSimple`). -/
def MatchingUnderGapUniqueSimple : Prop :=
  ∀ (N : ℕ) (A Ahat V : Matrix (Fin N) (Fin N) ℂ) (a ahat : Fin N → ℂ) (Δ κ₀ : ℝ),
    IsUnit V.det → A = V * diagonal a * V⁻¹ → conditionNumber V ≤ κ₀ → 0 < Δ →
    IsSeparated a Δ → ‖Ahat - A‖ ≤ Δ / (2 * κ₀) → IsEigenvalueTuple Ahat ahat →
    Function.Injective ahat →
    ∃! π : Equiv.Perm (Fin N), ∀ k, ‖ahat k - a (π k)‖ ≤ κ₀ * ‖Ahat - A‖

/-- **The printed lemma implies the restricted one.** The restricted lemma only adds a
hypothesis. So a counterexample to it also refutes the printed lemma, even under the reading
"unique up to relabelling equal eigenvalues of `Â`". -/
theorem MatchingUnderGapUnique.toSimple (h : MatchingUnderGapUnique) :
    MatchingUnderGapUniqueSimple :=
  fun N A Ahat V a ahat Δ κ₀ hV hA hκ hΔ hsep hgap hahat _ =>
    h N A Ahat V a ahat Δ κ₀ hV hA hκ hΔ hsep hgap hahat

/-! ## Exact arithmetic with `ω = 1/2 + i√3/2` -/

/-- The square of `√3` is `3`. Every distance below reduces to this fact. -/
theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

/-- **The sixth root of unity** `ω = e^{iπ/3} = 1/2 + i√3/2`, written by its real and imaginary
parts. -/
noncomputable def omega : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- A complex number has modulus `r ≥ 0` when the squares of its parts sum to `r²`. -/
theorem norm_eq_of_re_im {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z.re ^ 2 + z.im ^ 2 = r ^ 2) :
    ‖z‖ = r := by
  have hsq : ‖z‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← h]
    ring
  exact (pow_left_inj₀ (norm_nonneg z) hr two_ne_zero).1 hsq

/-- The eigenvalues of `A`: the corners `0`, `1`, `ω` of the triangle. -/
noncomputable def triangleCorners : Fin 3 → ℂ := ![0, 1, omega]

/-- The eigenvalues of `Â`: midpoint `k` lies on edge `k`, so the list holds the midpoints of
`[0, 1]`, `[1, ω]` and `[ω, 0]`. -/
noncomputable def triangleMidpoints : Fin 3 → ℂ := ![1 / 2, (1 + omega) / 2, omega / 2]

/-- The matrix `A = diag(0, 1, ω)` (the paper's true realisation). -/
noncomputable def triangleA : Matrix (Fin 3) (Fin 3) ℂ := diagonal triangleCorners

/-- The perturbed matrix `Â = diag(1/2, (1 + ω)/2, ω/2)` (the paper's estimate). -/
noncomputable def triangleAhat : Matrix (Fin 3) (Fin 3) ℂ := diagonal triangleMidpoints

/-- **The real and imaginary parts of the corners.** `0 = (0, 0)`, `1 = (1, 0)`,
`ω = (1/2, √3/2)`. -/
theorem triangleCorners_re_im :
    (triangleCorners 0).re = 0 ∧ (triangleCorners 0).im = 0 ∧
      (triangleCorners 1).re = 1 ∧ (triangleCorners 1).im = 0 ∧
      (triangleCorners 2).re = 1 / 2 ∧ (triangleCorners 2).im = Real.sqrt 3 / 2 := by
  simp [triangleCorners, omega]

/-- **The real and imaginary parts of the midpoints.** `1/2 = (1/2, 0)`,
`(1 + ω)/2 = (3/4, √3/4)`, `ω/2 = (1/4, √3/4)`. -/
theorem triangleMidpoints_re_im :
    (triangleMidpoints 0).re = 1 / 2 ∧ (triangleMidpoints 0).im = 0 ∧
      (triangleMidpoints 1).re = 3 / 4 ∧ (triangleMidpoints 1).im = Real.sqrt 3 / 4 ∧
      (triangleMidpoints 2).re = 1 / 4 ∧ (triangleMidpoints 2).im = Real.sqrt 3 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [triangleMidpoints, omega] <;> ring

/-- **All twelve distances, computed from real and imaginary parts.** This table feeds the three
named lemmas below; use those instead. -/
private theorem triangle_distance_table :
    ‖triangleCorners 0 - triangleCorners 1‖ = 1 ∧ ‖triangleCorners 0 - triangleCorners 2‖ = 1 ∧
      ‖triangleCorners 1 - triangleCorners 2‖ = 1 ∧
      ‖triangleMidpoints 0 - triangleCorners 0‖ = 1 / 2 ∧
      ‖triangleMidpoints 0 - triangleCorners 1‖ = 1 / 2 ∧
      ‖triangleMidpoints 1 - triangleCorners 1‖ = 1 / 2 ∧
      ‖triangleMidpoints 1 - triangleCorners 2‖ = 1 / 2 ∧
      ‖triangleMidpoints 2 - triangleCorners 2‖ = 1 / 2 ∧
      ‖triangleMidpoints 2 - triangleCorners 0‖ = 1 / 2 ∧
      ‖triangleMidpoints 0 - triangleCorners 2‖ = Real.sqrt 3 / 2 ∧
      ‖triangleMidpoints 1 - triangleCorners 0‖ = Real.sqrt 3 / 2 ∧
      ‖triangleMidpoints 2 - triangleCorners 1‖ = Real.sqrt 3 / 2 := by
  obtain ⟨c0r, c0i, c1r, c1i, c2r, c2i⟩ := triangleCorners_re_im
  obtain ⟨m0r, m0i, m1r, m1i, m2r, m2i⟩ := triangleMidpoints_re_im
  have h3 := sqrt_three_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine norm_eq_of_re_im (by positivity) ?_
  all_goals
    simp only [Complex.sub_re, Complex.sub_im, c0r, c0i, c1r, c1i, c2r, c2i, m0r, m0i, m1r, m1i,
      m2r, m2i]
    nlinarith

/-- **Two different corners are `1` apart.** The triangle is equilateral with side `1`. -/
theorem triangleCorners_dist {i j : Fin 3} (hij : i ≠ j) :
    ‖triangleCorners i - triangleCorners j‖ = 1 := by
  obtain ⟨h01, h02, h12, -⟩ := triangle_distance_table
  have h10 := (norm_sub_rev _ _).trans h01
  have h20 := (norm_sub_rev _ _).trans h02
  have h21 := (norm_sub_rev _ _).trans h12
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij ⊢ <;>
    assumption

/-- **Midpoint `k` is `1/2` from both ends of edge `k`**, the corners `k` and `k + 1`. -/
theorem triangleMidpoints_dist_near (k : Fin 3) :
    ‖triangleMidpoints k - triangleCorners k‖ = 1 / 2 ∧
      ‖triangleMidpoints k - triangleCorners (k + 1)‖ = 1 / 2 := by
  obtain ⟨-, -, -, h00, h01, h11, h12, h22, h20, -⟩ := triangle_distance_table
  fin_cases k
  · exact ⟨h00, h01⟩
  · exact ⟨h11, h12⟩
  · exact ⟨h22, h20⟩

/-- **Midpoint `k` is `√3/2` from the opposite corner `k + 2`.** This is the height of the
triangle. -/
theorem triangleMidpoints_dist_far (k : Fin 3) :
    ‖triangleMidpoints k - triangleCorners (k + 2)‖ = Real.sqrt 3 / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, f02, f10, f21⟩ := triangle_distance_table
  fin_cases k
  · exact f02
  · exact f10
  · exact f21

/-- **The opposite corner is too far.** `√3/2 > 1/2`, because `√3 > 1`. -/
theorem half_lt_sqrt_three_div_two : 1 / 2 < Real.sqrt 3 / 2 := by
  nlinarith [sqrt_three_sq, Real.sqrt_nonneg 3]

/-- **The error has operator norm exactly `1/2`.** `Â - A` is diagonal, and its operator norm
is the largest modulus of a diagonal entry. Entry `k` is midpoint `k` minus corner `k`, of
modulus `1/2`. -/
theorem norm_triangle_error : ‖triangleAhat - triangleA‖ = 1 / 2 := by
  rw [triangleAhat, triangleA, diagonal_sub, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k => ?_) ?_
  · exact (triangleMidpoints_dist_near k).1.le
  · exact (triangleMidpoints_dist_near 0).1.symm.le.trans
      (norm_le_pi_norm (triangleMidpoints - triangleCorners) 0)

/-- **The midpoints are pairwise distinct.** Their real parts `1/2`, `3/4` and `1/4` differ. -/
theorem triangleMidpoints_injective : Function.Injective triangleMidpoints := by
  obtain ⟨m0r, -, m1r, -, m2r, -⟩ := triangleMidpoints_re_im
  intro i j h
  have hre := congrArg Complex.re h
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, m0r, m1r, m2r] at hre ⊢ <;>
    norm_num at hre

/-- **The example meets every hypothesis of Lemma 6.5, and `Â` has distinct eigenvalues.** The
eight conjuncts are the eight hypotheses of `MatchingUnderGapUniqueSimple`, in order, with
`N = 3`, `V = I`, `κ₀ = 1` and `Δ = 1`. They say: `V` is invertible, `A = V D V⁻¹` with
`D = diag(0, 1, ω)`, `κ₂(V) ≤ κ₀`, `0 < Δ`, the corners are separated by `Δ` (21),
`‖Â - A‖ ≤ Δ/(2κ₀)` (with equality), the midpoints list the eigenvalues of `Â`, and no midpoint
is repeated. In the statement the literal `1` stands for `V = I`, for `κ₀` and for `Δ`. -/
theorem triangle_hypotheses :
    IsUnit (1 : Matrix (Fin 3) (Fin 3) ℂ).det ∧ triangleA = 1 * diagonal triangleCorners * 1⁻¹ ∧
      conditionNumber (1 : Matrix (Fin 3) (Fin 3) ℂ) ≤ 1 ∧ (0 : ℝ) < 1 ∧
      IsSeparated triangleCorners 1 ∧ ‖triangleAhat - triangleA‖ ≤ 1 / (2 * 1) ∧
      IsEigenvalueTuple triangleAhat triangleMidpoints ∧ Function.Injective triangleMidpoints := by
  refine ⟨by simp, by simp [triangleA], conditionNumber_one_le, one_pos,
    fun i j hij => (triangleCorners_dist hij).ge, ?_, isEigenvalueTuple_diagonal _,
    triangleMidpoints_injective⟩
  rw [norm_triangle_error]
  norm_num

/-- **The rotation of the triangle**, `k ↦ k + 1 (mod 3)`. It pairs midpoint `k` with the
second end `k + 1` of its edge. -/
def triangleRotation : Equiv.Perm (Fin 3) := finRotate 3

/-- The rotation adds `1` modulo `3`. -/
theorem triangleRotation_apply (k : Fin 3) : triangleRotation k = k + 1 := by
  fin_cases k <;> rfl

/-- **Only two bijections avoid the opposite corners.** Of the six bijections of three indices,
only the identity and the rotation never send `k` to `k + 2`. `decide` checks all six. -/
theorem eq_one_or_rotation_of_avoid (σ : Equiv.Perm (Fin 3)) (hσ : ∀ k, σ k ≠ k + 2) :
    σ = 1 ∨ σ = triangleRotation := by
  revert σ
  decide

/-- **Exactly two bijections satisfy the bound (47).** A bijection `π` pairs each midpoint with
a corner at distance at most `κ₀ ‖Â - A‖ = 1/2` exactly when it is the identity or the rotation.
The factor `1` in the statement is `κ₀`. The opposite corner is too far, and only these two
bijections avoid it for all three midpoints. -/
theorem triangle_matching_iff (π : Equiv.Perm (Fin 3)) :
    (∀ k, ‖triangleMidpoints k - triangleCorners (π k)‖ ≤ 1 * ‖triangleAhat - triangleA‖) ↔
      π = 1 ∨ π = triangleRotation := by
  rw [norm_triangle_error, one_mul]
  constructor
  · intro h
    refine eq_one_or_rotation_of_avoid π fun k hk => ?_
    have hfar := triangleMidpoints_dist_far k
    rw [← hk] at hfar
    exact absurd (h k) (not_le.2 (hfar ▸ half_lt_sqrt_three_div_two))
  · rintro (rfl | rfl) k
    · exact (triangleMidpoints_dist_near k).1.le
    · rw [triangleRotation_apply]
      exact (triangleMidpoints_dist_near k).2.le

/-- **Lemma 6.5 is false even for an estimate with distinct eigenvalues.** On `triangleA` and
`triangleAhat`, both the identity and the rotation satisfy (47), so the bijection is not
unique. -/
theorem not_matchingUnderGapUniqueSimple : ¬ MatchingUnderGapUniqueSimple := by
  intro h
  obtain ⟨hV, hA, hκ, hΔ, hsep, hgap, hahat, hinj⟩ := triangle_hypotheses
  -- The arguments are `N = 3`, `A`, `Â`, `V = I`, the two eigenvalue lists, `Δ = 1`, `κ₀ = 1`.
  obtain ⟨τ, -, huniq⟩ := h 3 triangleA triangleAhat 1 triangleCorners triangleMidpoints 1 1 hV hA
    hκ hΔ hsep hgap hahat hinj
  have hid := huniq 1 ((triangle_matching_iff 1).2 (Or.inl rfl))
  have hrot := huniq triangleRotation ((triangle_matching_iff _).2 (Or.inr rfl))
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ triangleRotation := by decide
  exact hne (hid.trans hrot.symm)

end LeanInterp.SpectralIdentifiability
