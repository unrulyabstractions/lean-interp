import LeanInterp.Homogenization.AxisPartitions
import LeanInterp.Homogenization.AxisCovariance

/-!
# Covariance rank and declared partitions (Section 5)

The covariance rank of `AxisCovariance.lean` counts the directions in which the behavior vector
varies under a model `P`. The **support** of `P` is the set of responses with positive
probability. Each linearly independent affine relation among the axes on the support of `P`
removes one direction. This file makes that count exact and applies it to declared partitions.

* **Rank plus relations is the number of axes.** For any `P` and `B` with `n` axes, the covariance
  rank plus the dimension of the space of affine relations on the support of `P` is `n`
  (`covarianceRank_add_finrank_affineRelations`). So the axes are affinely independent on the
  support exactly when the covariance rank is `n`
  (`affinelyIndependentAxes_support_iff_covarianceRank`).
* **With declared partitions.** Suppose the axes are affinely independent modulo a declared
  partition `D` on the support. Then the covariance rank is `n` minus the dimension of the declared
  relations that hold on the support (`covarianceRank_add_finrank_active`). It is at least `n − m`
  for `m` blocks (`le_covarianceRank_add_numBlocks`). It equals `n − m` when every block sums to
  one on the support (`covarianceRank_add_numBlocks_of_active`).

The rank is not `n` minus the number of blocks that sum to one on the support. A combination of
block relations can hold while no single block relation does (`activeBlockCount_counterexample`
in `AxisPartitionExamples.lean`).

## Main declarations

* `centeredPairing`, `covarianceMatrix_mulVec`, `covarianceMatrix_mulVec_eq_zero_iff`.
* `covarianceRank_add_finrank_affineRelations` and the corollaries above.
-/

namespace LeanInterp.Homogenization

open Finset Matrix Module

variable {Y : Type*} {n m : ℕ}

/-! ### The kernel of the covariance matrix -/

/-- The expectation of a variable that equals `c` on the support is `c`. -/
theorem expectation_eq_of_support [Finite Y] (P : PMF Y) {f : Y → ℝ} {c : ℝ}
    (h : ∀ y, P y ≠ 0 → f y = c) : expectation P f = c := by
  have := Fintype.ofFinite Y
  rw [← expectation_const P c, expectation_eq_sum, expectation_eq_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : P y = 0
  · simp [hy]
  · rw [h y hy]

/-- **The centered pairing** of a coefficient vector `a` with the response `y`:
`∑ⱼ aⱼ (bⱼ(y) − dⱼ)`, where `dⱼ` is the mean score of axis `j` under `P` (the default behavior,
`defaultBehavior`). -/
noncomputable def centeredPairing (P : PMF Y) (B : BehaviorCharacterization Y n)
    (a : Fin n → ℝ) (y : Y) : ℝ :=
  ∑ j, a j * (B.score y j - defaultBehavior P B j)

/-- Pairing the default behavior with `a` is the expectation of pairing the score with `a`. -/
theorem sum_mul_defaultBehavior [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n)
    (a : Fin n → ℝ) :
    ∑ j, a j * defaultBehavior P B j = expectation P fun y => ∑ j, a j * B.score y j := by
  rw [expectation_finset_sum]
  simp only [defaultBehavior, expectation_const_mul]

/-- **The covariance matrix applied to `a`.** Coordinate `i` is
`∑_y P(y) (bᵢ(y) − dᵢ) ⟨a, B(y) − d⟩`. -/
theorem covarianceMatrix_mulVec [Fintype Y] (P : PMF Y) (B : BehaviorCharacterization Y n)
    (a : Fin n → ℝ) (i : Fin n) :
    (covarianceMatrix P B *ᵥ a) i =
      ∑ y, (P y).toReal * ((B.score y i - defaultBehavior P B i) * centeredPairing P B a y) := by
  simp only [mulVec, dotProduct, covarianceMatrix, covMat, covariance, centeredPairing,
    defaultBehavior, expectation_eq_sum, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun j _ => ?_
  ring

/-- **The quadratic form of the covariance matrix** is the expected squared centered pairing. -/
theorem dotProduct_covarianceMatrix_mulVec [Fintype Y] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (a : Fin n → ℝ) :
    a ⬝ᵥ (covarianceMatrix P B *ᵥ a) = ∑ y, (P y).toReal * centeredPairing P B a y ^ 2 := by
  simp only [dotProduct, covarianceMatrix_mulVec, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have h : ∀ i, a i * ((P y).toReal * ((B.score y i - defaultBehavior P B i) *
      centeredPairing P B a y)) = (P y).toReal * centeredPairing P B a y *
        (a i * (B.score y i - defaultBehavior P B i)) := fun i => by ring
  simp only [h, ← mul_sum]
  rw [← centeredPairing]
  ring

/-- **The kernel of the covariance matrix.** Write `Σ` for the covariance matrix and
`⟨a, B(y)⟩ = ∑ⱼ aⱼ bⱼ(y)`. Then `Σ a = 0` exactly when the centered pairing with `a` vanishes on
the support. In other words, `⟨a, B⟩` is constant on the support. -/
theorem covarianceMatrix_mulVec_eq_zero_iff [Finite Y] (P : PMF Y)
    (B : BehaviorCharacterization Y n) (a : Fin n → ℝ) :
    covarianceMatrix P B *ᵥ a = 0 ↔ ∀ y, P y ≠ 0 → centeredPairing P B a y = 0 := by
  have := Fintype.ofFinite Y
  constructor
  · intro h y hy
    have hq : ∑ z, (P z).toReal * centeredPairing P B a z ^ 2 = 0 := by
      rw [← dotProduct_covarianceMatrix_mulVec, h, dotProduct_zero]
    have hterm := (sum_eq_zero_iff_of_nonneg fun z _ =>
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).1 hq y (mem_univ y)
    have hpos : (P y).toReal ≠ 0 := by simp [ENNReal.toReal_eq_zero_iff, P.apply_ne_top, hy]
    exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hterm).resolve_left hpos)
  · intro h
    funext i
    rw [covarianceMatrix_mulVec, Pi.zero_apply]
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : P y = 0
    · simp [hy]
    · rw [h y hy, mul_zero, mul_zero]

/-! ### Rank plus relations -/

/-- The centered pairing is the plain pairing minus the paired default behavior. -/
theorem centeredPairing_eq_sub (P : PMF Y) (B : BehaviorCharacterization Y n) (a : Fin n → ℝ)
    (y : Y) : centeredPairing P B a y =
      ∑ j, a j * B.score y j - ∑ j, a j * defaultBehavior P B j := by
  simp only [centeredPairing, mul_sub, sum_sub_distrib]

/-- **The axis part of a relation on the support lies in the kernel of the covariance matrix.**
If `g₀ + ⟨a, B⟩ = 0` on the support, then `⟨a, d⟩ = −g₀` too, so the centered pairing is `0`. -/
theorem covarianceMatrix_mulVec_tail_eq_zero [Finite Y] {P : PMF Y}
    {B : BehaviorCharacterization Y n} {g : Fin (n + 1) → ℝ}
    (hg : g ∈ affineRelations P.support B) :
    covarianceMatrix P B *ᵥ (fun j : Fin n => g j.succ) = 0 := by
  rw [mem_affineRelations_iff] at hg
  have hval : ∀ y, P y ≠ 0 → ∑ j, g j.succ * B.score y j = -g 0 := fun y hy => by
    linarith [hg y ((PMF.mem_support_iff P y).2 hy)]
  have hd : ∑ j, g j.succ * defaultBehavior P B j = -g 0 := by
    rw [sum_mul_defaultBehavior]
    exact expectation_eq_of_support P hval
  refine (covarianceMatrix_mulVec_eq_zero_iff P B _).2 fun y hy => ?_
  rw [centeredPairing_eq_sub, hval y hy, hd, sub_self]

/-- **A kernel vector gives a relation on the support.** If `Σ a = 0`, then
`−⟨a, d⟩ + ⟨a, B⟩ = 0` on the support. -/
theorem cons_mem_affineRelations_of_mulVec_eq_zero [Finite Y] {P : PMF Y}
    {B : BehaviorCharacterization Y n} {a : Fin n → ℝ} (ha : covarianceMatrix P B *ᵥ a = 0) :
    (Fin.cons (-∑ j, a j * defaultBehavior P B j) a : Fin (n + 1) → ℝ) ∈
      affineRelations P.support B := by
  refine mem_affineRelations_iff.2 fun y hy => ?_
  have h := (covarianceMatrix_mulVec_eq_zero_iff P B a).1 ha y ((PMF.mem_support_iff P y).1 hy)
  rw [centeredPairing_eq_sub] at h
  simp only [Fin.cons_zero, Fin.cons_succ]
  linarith

/-- **Rank plus relations is the number of axes.** Under any model `P` on a finite set of
responses, the covariance rank of `B` plus the dimension of the affine relations among its axes on
the support of `P` is `n`. Each linearly independent relation on the support removes one
direction of variation. -/
theorem covarianceRank_add_finrank_affineRelations [Finite Y] (P : PMF Y)
    (B : BehaviorCharacterization Y n) :
    covarianceRank P B + finrank ℝ (affineRelations P.support B) = n := by
  let K := LinearMap.ker (covarianceMatrix P B).mulVecLin
  have hrank : covarianceRank P B + finrank ℝ K = n := by
    rw [covarianceRank, ← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_fin_fun]
  -- The map that forgets the constant coefficient.
  let T := (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin n → Fin (n + 1))).domRestrict
    (affineRelations P.support B)
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun ⟨g, hg⟩ hT => ?_
    have htail : ∀ j : Fin n, g j.succ = 0 := fun j => congrFun hT j
    obtain ⟨y, hy⟩ := P.support_nonempty
    have h0 : g 0 = 0 := by simpa [htail] using mem_affineRelations_iff.1 hg y hy
    refine Subtype.ext (funext fun l => ?_)
    cases l using Fin.cases with
    | zero => exact h0
    | succ j => exact htail j
  have hrange : LinearMap.range T = K := by
    ext a
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact covarianceMatrix_mulVec_tail_eq_zero hg
    · intro ha
      exact ⟨⟨_, cons_mem_affineRelations_of_mulVec_eq_zero ha⟩, funext fun j => by
        simp [T, LinearMap.funLeft_apply]⟩
  have hdim : finrank ℝ (affineRelations P.support B) = finrank ℝ K := by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hrange)
  rw [hdim]
  exact hrank

/-- **Affine independence on the support is full covariance rank.** -/
theorem affinelyIndependentAxes_support_iff_covarianceRank [Finite Y] (P : PMF Y)
    (B : BehaviorCharacterization Y n) :
    AffinelyIndependentAxes P.support B ↔ covarianceRank P B = n := by
  have h := covarianceRank_add_finrank_affineRelations P B
  rw [affinelyIndependentAxes_iff_affineRelations_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-! ### Covariance rank under a declared partition -/

/-- **The rank under a declared partition.** If the axes are affinely independent modulo `D` on the
support of `P`, the covariance rank is `n` minus the dimension of the declared relations that hold
on the support. -/
theorem covarianceRank_add_finrank_active [Finite Y] {P : PMF Y}
    {B : BehaviorCharacterization Y n} {D : DeclaredPartition n m}
    (h : AffinelyIndependentModuloPartitions P.support B D) :
    covarianceRank P B +
      finrank ℝ ↥(affineRelations P.support B ⊓ declaredRelations D) = n := by
  rw [inf_eq_left.2 h]
  exact covarianceRank_add_finrank_affineRelations P B

/-- **At most one direction lost per block.** If the axes are affinely independent modulo `D` on
the support of `P`, the covariance rank is at least `n − m`. -/
theorem le_covarianceRank_add_numBlocks [Finite Y] {P : PMF Y}
    {B : BehaviorCharacterization Y n} {D : DeclaredPartition n m}
    (h : AffinelyIndependentModuloPartitions P.support B D) : n ≤ covarianceRank P B + m := by
  have h1 := covarianceRank_add_finrank_affineRelations P B
  have h2 := Submodule.finrank_mono h
  rw [finrank_declaredRelations] at h2
  omega

/-- **Every block active: rank `n − m`.** If the axes are affinely independent modulo `D` on the
support of `P`, and every block sums to one on the support, the covariance rank is `n − m`. -/
theorem covarianceRank_add_numBlocks_of_active [Finite Y] {P : PMF Y}
    {B : BehaviorCharacterization Y n} {D : DeclaredPartition n m}
    (h : AffinelyIndependentModuloPartitions P.support B D)
    (hact : ∀ β, BlockSumsToOne P.support B D β) : covarianceRank P B + m = n := by
  have heq : affineRelations P.support B = declaredRelations D :=
    le_antisymm h (Submodule.span_le.2 (Set.range_subset_iff.2 fun β =>
      blockRelation_mem_affineRelations_iff.2 (hact β)))
  have h1 := covarianceRank_add_finrank_affineRelations P B
  rwa [LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ heq), finrank_declaredRelations] at h1

end LeanInterp.Homogenization
