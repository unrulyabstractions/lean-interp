import LeanInterp.Homogenization.AxisProperties

/-!
# Ideal properties of a behavior characterization: covariance and its rank (Section 5)

Should the axes of a characterization be uncorrelated? Correlation is a property of the axes
together with a distribution over responses. This file defines the covariance of two axes and the
covariance matrix of a characterization, and proves the general facts. The concrete
counterexamples are in `AxisExamples.lean` and `AxisTilt.lean`.

* **Under a point mass every covariance is `0`** (`covarianceMatrix_pure`). A fully homogenized
  model, which always gives the same response, has uncorrelated axes whatever they ask.
* **Independent axes are uncorrelated** (`covariance_eq_zero_of_axesIndependent`), and a
  symmetric axis is uncorrelated with its centered square (`covariance_centered_square`), which
  is not independent of it in general (`centeredSquare_not_independent`).
* **The rank of the covariance matrix is an effective number of axes.** It does not move when we
  duplicate, negate or permute axes (`covarianceRank_duplicateAxisAt`,
  `covarianceRank_negateAxisAt`, `covarianceRank_permuteAxes`). It is `0` exactly when every
  response in the support scores the default. With at least one axis, this is when the expected
  deviance is `0` (`covarianceRank_eq_zero_iff`, `covarianceRank_eq_zero_iff_expectedDeviance`).

## Main declarations

* `covariance`, `AxesIndependent`, `meanVec`, `covMat`, `covarianceMatrix`, `covarianceRank`.
* `covMat_affine`: the covariance of `A f + c` is `A Σ Aᵀ`.
* `rank_conj_of_leftInverse`: `A Σ Aᵀ` has the rank of `Σ` when `A` has a left inverse.
-/

namespace LeanInterp.Homogenization

open Finset Matrix

variable {Y : Type*} {n m : ℕ}

/-! ### Covariance of two axes -/

/-- **Covariance** of two real functions of the response under `P`,
`E[(f − E f)(g − E g)]`. -/
noncomputable def covariance (P : PMF Y) (f g : Y → ℝ) : ℝ :=
  expectation P fun y => (f y - expectation P f) * (g y - expectation P g)

/-- **Independence of two axes** under `P`: for all real functions `φ, ψ`,
`E[φ(f) ψ(g)] = E[φ(f)] E[ψ(g)]`. Taking indicator functions for `φ` and `ψ` gives the product
rule `P(f = u, g = v) = P(f = u) P(g = v)`. We use it on a finite set of responses. -/
def AxesIndependent (P : PMF Y) (f g : Y → ℝ) : Prop :=
  ∀ φ ψ : ℝ → ℝ, expectation P (fun y => φ (f y) * ψ (g y)) =
    expectation P (fun y => φ (f y)) * expectation P (fun y => ψ (g y))

/-- **Independent axes are uncorrelated.** Take `φ` and `ψ` to be the centering maps. -/
theorem covariance_eq_zero_of_axesIndependent [Finite Y] {P : PMF Y} {f g : Y → ℝ}
    (h : AxesIndependent P f g) : covariance P f g = 0 := by
  rw [covariance, h (fun u => u - expectation P f) (fun v => v - expectation P g),
    expectation_sub_const, sub_self, zero_mul]

/-- **The covariance is `E[fg] − E[f] E[g]`.** -/
theorem covariance_eq_sub [Finite Y] (P : PMF Y) (f g : Y → ℝ) :
    covariance P f g = expectation P (fun y => f y * g y) -
      expectation P f * expectation P g := by
  have h : (fun y => (f y - expectation P f) * (g y - expectation P g)) =
      fun y => (f y * g y + (-expectation P g) * f y) + ((-expectation P f) * g y +
        expectation P f * expectation P g) := by
    funext y; ring
  rw [covariance, h, expectation_add', expectation_add', expectation_add', expectation_const_mul,
    expectation_const_mul, expectation_const]
  ring

/-- Under a point mass the expectation is the value at the point. -/
theorem expectation_pure (y₀ : Y) (f : Y → ℝ) : expectation (PMF.pure y₀) f = f y₀ := by
  classical
  have h : ∀ y, ((PMF.pure y₀ y).toReal * f y) = if y = y₀ then f y₀ else 0 := by
    intro y
    by_cases hy : y = y₀
    · simp [hy]
    · simp [PMF.pure_apply, hy]
  rw [expectation, tsum_congr h, tsum_ite_eq]

/-- **Under a point mass every covariance is `0`.** A fully homogenized model always gives the
same response, so any two functions of the response are uncorrelated. -/
theorem covariance_pure (y₀ : Y) (f g : Y → ℝ) : covariance (PMF.pure y₀) f g = 0 := by
  simp [covariance, expectation_pure]

/-- **A symmetric axis is uncorrelated with its centered square.** Let
the distribution of the axis `b` be symmetric about `1/2`: `b` and `1 − b` have the same
expectations of every function. Then `b` and `4 (b − 1/2)²` have covariance `0`. The second axis
is a function of the first, so they are not independent in general
(`AxisExamples.centeredSquare_not_independent`). -/
theorem covariance_centered_square [Finite Y] (P : PMF Y) (b : Y → ℝ)
    (hsym : ∀ h : ℝ → ℝ, expectation P (fun y => h (b y)) =
      expectation P (fun y => h (1 - b y))) :
    covariance P b (fun y => 4 * (b y - 1 / 2) ^ 2) = 0 := by
  have hmean : expectation P b = 1 / 2 := by
    have := hsym id
    simp only [id, expectation_one_sub] at this
    linarith
  -- The odd moment `E[(b − 1/2)³]` vanishes by symmetry.
  have hodd : expectation P (fun y => 4 * (b y - 1 / 2) ^ 3) = 0 := by
    have h := hsym fun u => 4 * (u - 1 / 2) ^ 3
    have hneg : (fun y => 4 * (1 - b y - 1 / 2) ^ 3) =
        fun y => (-1) * (4 * (b y - 1 / 2) ^ 3) := by
      funext y; ring
    rw [hneg, expectation_const_mul P (-1) fun y => 4 * (b y - 1 / 2) ^ 3] at h
    linarith
  have hsplit : (fun y => b y * (4 * (b y - 1 / 2) ^ 2)) =
      fun y => 4 * (b y - 1 / 2) ^ 3 + (1 / 2) * (4 * (b y - 1 / 2) ^ 2) := by
    funext y; ring
  rw [covariance_eq_sub, hsplit, expectation_add', hodd, expectation_const_mul, hmean]
  ring

/-! ### The covariance matrix -/

/-- The mean vector of a vector-valued function `f` of the response. For `f = B.score` it is the
default behavior (Eq. 6). -/
noncomputable def meanVec (P : PMF Y) (f : Y → Fin n → ℝ) : Fin n → ℝ :=
  fun i => expectation P fun y => f y i

/-- **The covariance matrix** of a vector-valued function `f` of the response under `P`. Entry
`(i, j)` is the covariance of coordinates `i` and `j`. -/
noncomputable def covMat (P : PMF Y) (f : Y → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => covariance P (fun y => f y i) (fun y => f y j)

/-- **The covariance matrix of a behavior characterization** `B` under the response distribution
`P`. Entry `(i, j)` is the covariance of axes `i` and `j`. -/
noncomputable def covarianceMatrix (P : PMF Y) (B : BehaviorCharacterization Y n) :
    Matrix (Fin n) (Fin n) ℝ :=
  covMat P B.score

/-- **The covariance rank of `B` under `P`**: the rank of its covariance matrix. It counts the
directions in which the behavior vector actually varies, an effective number of axes. -/
noncomputable def covarianceRank (P : PMF Y) (B : BehaviorCharacterization Y n) : ℕ :=
  (covarianceMatrix P B).rank

/-- **Under a point mass the covariance matrix is zero.** Under a fully homogenized model every
pair of axes is uncorrelated, whatever the axes ask. -/
theorem covarianceMatrix_pure (y₀ : Y) (B : BehaviorCharacterization Y n) :
    covarianceMatrix (PMF.pure y₀) B = 0 := by
  ext i j
  exact covariance_pure y₀ _ _

/-- An expectation of a finite sum is the sum of the expectations. -/
theorem expectation_finset_sum [Finite Y] {ι : Type*} (P : PMF Y) (s : Finset ι)
    (g : ι → Y → ℝ) :
    expectation P (fun y => ∑ j ∈ s, g j y) = ∑ j ∈ s, expectation P (g j) := by
  have := Fintype.ofFinite Y
  simp only [expectation_eq_sum, mul_sum]
  exact sum_comm

/-- The mean of an affine re-encoding `A f + c` is `A (E f) + c`. -/
theorem meanVec_affine [Finite Y] (P : PMF Y) (f : Y → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) : meanVec P (fun y => A *ᵥ f y + c) = A *ᵥ meanVec P f + c := by
  funext i
  simp only [meanVec, Pi.add_apply, mulVec, dotProduct]
  rw [expectation_add' P (fun y => ∑ j, A i j * f y j) (fun _ => c i), expectation_const,
    expectation_finset_sum]
  simp only [expectation_const_mul]

/-- The covariance matrix as a weighted sum of outer products of centered vectors. -/
theorem covMat_eq_sum [Fintype Y] (P : PMF Y) (f : Y → Fin n → ℝ) :
    covMat P f = ∑ y, (P y).toReal • vecMulVec (f y - meanVec P f) (f y - meanVec P f) := by
  ext i j
  simp only [covMat, covariance, expectation_eq_sum, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.sub_apply, meanVec, smul_eq_mul]

/-- The outer product of `A u` with itself is `A (u uᵀ) Aᵀ`. -/
theorem vecMulVec_mulVec_self (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) :
    vecMulVec (A *ᵥ u) (A *ᵥ u) = A * vecMulVec u u * Aᵀ := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- **The covariance of an affine re-encoding.** If every vector `f(y)` is mapped to `A f(y) + c`,
the covariance matrix `Σ = covMat P f` becomes `A Σ Aᵀ`. The shift `c` does not matter. -/
theorem covMat_affine [Finite Y] (P : PMF Y) (f : Y → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin m → ℝ) : covMat P (fun y => A *ᵥ f y + c) = A * covMat P f * Aᵀ := by
  have := Fintype.ofFinite Y
  have hc : ∀ y, A *ᵥ f y + c - (A *ᵥ meanVec P f + c) = A *ᵥ (f y - meanVec P f) := fun y => by
    rw [add_sub_add_right_eq_sub, mulVec_sub]
  rw [covMat_eq_sum, covMat_eq_sum, meanVec_affine]
  simp only [hc, vecMulVec_mulVec_self, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-! ### Rank under re-encodings -/

/-- **Conjugating by a map with a left inverse keeps the rank.** If `L A = 1` then `A Σ Aᵀ` and
`S` have the same rank: `A S Aᵀ` has rank at most `rank S`, and `S = L (A S Aᵀ) Lᵀ`. -/
theorem rank_conj_of_leftInverse (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin m) ℝ)
    (hLA : L * A = 1) (S : Matrix (Fin n) (Fin n) ℝ) : (A * S * Aᵀ).rank = S.rank := by
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  have hS : S = L * (A * S * Aᵀ) * Lᵀ := by
    have hT : Aᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLA, transpose_one]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLA, Matrix.one_mul, Matrix.mul_assoc, hT,
      Matrix.mul_one]
  calc S.rank = (L * (A * S * Aᵀ) * Lᵀ).rank := by rw [← hS]
    _ ≤ (L * (A * S * Aᵀ)).rank := rank_mul_le_left _ _
    _ ≤ (A * S * Aᵀ).rank := rank_mul_le_right _ _

/-- The **selection matrix** of an index map `s`: row `i` picks coordinate `s i`. -/
def selector (s : Fin m → Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).submatrix s id

/-- The selection matrix reindexes a vector. -/
theorem selector_mulVec (s : Fin m → Fin n) (v : Fin n → ℝ) :
    selector s *ᵥ v = fun i => v (s i) := by
  funext i
  simp [selector, mulVec, dotProduct, submatrix_apply, Matrix.one_apply]

/-- A map `t` with `s (t j) = j` for every `j` gives a left inverse of the selection matrix of
`s`. -/
theorem selector_mul_selector {s : Fin m → Fin n} {t : Fin n → Fin m} (hst : ∀ j, s (t j) = j) :
    selector t * selector s = 1 := by
  ext j j'
  simp only [selector, Matrix.mul_apply, submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true, hst]

/-- The covariance matrix of a reindexed characterization is `S Σ Sᵀ` for the selection
matrix `S`. -/
theorem covarianceMatrix_reindexAxes [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n)
    (s : Fin m → Fin n) :
    covarianceMatrix P (reindexAxes B s) = selector s * covarianceMatrix P B * (selector s)ᵀ := by
  have h : (reindexAxes B s).score = fun y => selector s *ᵥ B.score y + 0 := by
    funext y; rw [add_zero, selector_mulVec]; rfl
  rw [covarianceMatrix, h, covMat_affine, covarianceMatrix]

/-- **If every old axis appears among the new axes, the covariance rank is unchanged.** We ask
for a map `t` with `s (t j) = j` for every old axis `j`. -/
theorem covarianceRank_reindexAxes [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n)
    {s : Fin m → Fin n} {t : Fin n → Fin m} (hst : ∀ j, s (t j) = j) :
    covarianceRank P (reindexAxes B s) = covarianceRank P B := by
  rw [covarianceRank, covarianceMatrix_reindexAxes,
    rank_conj_of_leftInverse _ _ (selector_mul_selector hst), covarianceRank]

/-- **Duplicating an axis keeps the covariance rank.** In contrast the profile entropy moves
(`duplicate_changes_profile_not_responses`). -/
theorem covarianceRank_duplicateAxisAt [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n)
    (k : Fin n) : covarianceRank P (duplicateAxisAt B k) = covarianceRank P B :=
  covarianceRank_reindexAxes P B (t := Fin.castSucc) (duplicateIndex_castSucc k)

/-- **Permuting the axes keeps the covariance rank.** -/
theorem covarianceRank_permuteAxes [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n)
    (σ : Equiv.Perm (Fin n)) : covarianceRank P (permuteAxes B σ) = covarianceRank P B :=
  covarianceRank_reindexAxes P B (t := σ.symm) σ.apply_symm_apply

/-- The diagonal sign matrix that flips coordinate `k`. -/
def flipSign (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => if i = k then -1 else 1

/-- Flipping a sign twice is the identity. -/
theorem flipSign_mul_self (k : Fin n) : flipSign k * flipSign k = 1 := by
  rw [flipSign, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

/-- **Negating axis `k` is an affine re-encoding**: `B'(y) = D B(y) + e_k`, where `D` flips the
sign of coordinate `k` and `e_k` is the `k`th unit vector. -/
theorem negateAxisAt_score_eq (B : BehaviorCharacterization Y n) (k : Fin n) (y : Y) :
    (negateAxisAt B k).score y = flipSign k *ᵥ B.score y + Pi.single k 1 := by
  funext i
  by_cases h : i = k
  · subst h; simp [negateAxisAt, flipSign, mulVec_diagonal]; ring
  · simp [negateAxisAt, flipSign, mulVec_diagonal, h]

/-- **Negating an axis keeps the covariance rank.** In contrast the profile entropy moves
(`negate_changes_profile_not_responses`). -/
theorem covarianceRank_negateAxisAt [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n)
    (k : Fin n) : covarianceRank P (negateAxisAt B k) = covarianceRank P B := by
  have h : (negateAxisAt B k).score = fun y => flipSign k *ᵥ B.score y + Pi.single k 1 :=
    funext (negateAxisAt_score_eq B k)
  rw [covarianceRank, covarianceMatrix, h, covMat_affine,
    rank_conj_of_leftInverse _ _ (flipSign_mul_self k), covarianceRank, covarianceMatrix]

/-! ### Covariance rank zero -/

/-- A real square matrix has rank `0` exactly when it is zero. -/
theorem rank_eq_zero_iff_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) : A.rank = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ rank_zero⟩
  rw [← finrank_span_range_col, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at h
  ext i j
  exact congrFun (h _ ⟨j, rfl⟩) i

/-- **Zero variances force a constant behavior on the support.** If the covariance matrix is zero,
every response with positive probability scores the default behavior. -/
theorem score_eq_default_of_covarianceMatrix_eq_zero [Finite Y] {P : PMF Y}
    {B : BehaviorCharacterization Y n} (h : covarianceMatrix P B = 0) {y : Y} (hy : P y ≠ 0) :
    B.score y = defaultBehavior P B := by
  have := Fintype.ofFinite Y
  have hpos : (P y).toReal ≠ 0 := by simp [ENNReal.toReal_eq_zero_iff, P.apply_ne_top, hy]
  funext i
  -- The variance of axis `i` is a sum of nonnegative terms that adds up to `0`.
  have hii : ∑ z, (P z).toReal * (B.score z i - defaultBehavior P B i) ^ 2 = 0 := by
    have := congrFun (congrFun h i) i
    simpa [covarianceMatrix, covMat, covariance, expectation_eq_sum, sq,
      defaultBehavior] using this
  have hterm := (sum_eq_zero_iff_of_nonneg fun z _ =>
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).1 hii y (mem_univ y)
  have := (mul_eq_zero.1 hterm).resolve_left hpos
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- **A behavior constant on the support has zero covariance matrix.** Every centered product
vanishes on the support, and the rest has probability `0`. -/
theorem covarianceMatrix_eq_zero_of_score_eq_default [Finite Y] {P : PMF Y}
    {B : BehaviorCharacterization Y n} (h : ∀ y, P y ≠ 0 → B.score y = defaultBehavior P B) :
    covarianceMatrix P B = 0 := by
  have := Fintype.ofFinite Y
  ext i j
  simp only [covarianceMatrix, covMat, covariance, Matrix.zero_apply]
  rw [expectation_eq_sum]
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : P y = 0
  · simp [hy]
  · have hi : B.score y i = defaultBehavior P B i := congrFun (h y hy) i
    simp only [defaultBehavior] at hi
    rw [hi, sub_self, zero_mul, mul_zero]

/-- **The covariance matrix vanishes exactly when `B` is constant on the support.** Every
response with positive probability scores the default behavior. -/
theorem covarianceMatrix_eq_zero_iff [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n) :
    covarianceMatrix P B = 0 ↔ ∀ y, P y ≠ 0 → B.score y = defaultBehavior P B :=
  ⟨fun h _ hy => score_eq_default_of_covarianceMatrix_eq_zero h hy,
    covarianceMatrix_eq_zero_of_score_eq_default⟩

/-- **Covariance rank zero means the behavior is constant on the support.** -/
theorem covarianceRank_eq_zero_iff [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n) :
    covarianceRank P B = 0 ↔ ∀ y, P y ≠ 0 → B.score y = defaultBehavior P B := by
  rw [covarianceRank, rank_eq_zero_iff_eq_zero, covarianceMatrix_eq_zero_iff]

/-- **Covariance rank zero is zero expected deviance.** With at least one axis, the covariance
rank is `0` exactly when the expected deviance is `0` (Eq. 15 at its limit,
`expectedDeviance_eq_zero_iff`): every response scores the default. -/
theorem covarianceRank_eq_zero_iff_expectedDeviance [Finite Y] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (hn : 0 < n) :
    covarianceRank P B = 0 ↔ expectedDeviance P B = 0 := by
  rw [covarianceRank_eq_zero_iff, expectedDeviance_eq_zero_iff P B hn]

end LeanInterp.Homogenization
