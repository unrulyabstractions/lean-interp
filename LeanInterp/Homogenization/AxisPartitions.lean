import LeanInterp.Homogenization.AxisProperties

/-!
# Affine independence up to declared partitions (Section 5)

Section 5 of the paper (Rios-Sialer) measures diversity with the profile entropy
(`Profile.lean`), read on axes that partition a category. The **stakeholder** is whoever chooses
the axes. The nurse axes "the nurse is male" and "the nurse is female" sum to `1` on every story
that states the nurse's gender. On those stories the second axis is `1` minus the first. So the
axes are not affinely independent there: some axis is an affine function of the others
(`AxisProperties.lean`). The stakeholder intends that relation and declares it. A duplicated or
negated axis that nobody declared is still an error.

We therefore weaken affine independence by the relations the stakeholder declares.

* A **declared partition** is a family of disjoint, nonempty blocks of axes. It need not cover
  every axis.
* The **block relation** of a block `β` says that the axes of `β` sum to `1`. In coefficients it
  is `−1 + ∑_{j ∈ β} bⱼ = 0`. It holds on a set `S` of responses exactly when the block sums to
  one at every response of `S` (`blockRelation_mem_affineRelations_iff`). We then call the block
  **active** on `S`. On a story that leaves the gender unstated the nurse axes sum to `0`, and
  the relation fails there.
* The axes are **affinely independent modulo the partition** on `S` when every affine relation
  among the constant `1` and the axes on `S` is a linear combination of the block relations. We
  call this **the requirement**. It permits the block relations. It does not require them to hold
  on `S`.

Indexing. Lean numbers the axes `0, …, n − 1`. A relation is a vector `g` with `n + 1` entries.
Entry `0` is the constant coefficient, and entry `j.succ` is the coefficient of axis `j`.

## Main declarations

* `affineRelations`, `DeclaredPartition`, `blockRelation`, `declaredRelations`,
  `BlockSumsToOne`, `AffinelyIndependentModuloPartitions`.
* `affinelyIndependentModuloPartitions_none_iff`: with no declared block the requirement is
  affine independence.
* `affinelyIndependentModuloPartitions_of_witnesses`: a characterization made of declared blocks
  meets the requirement when `S` contains enough responses.
* `not_affinelyIndependentModuloPartitions_of_affine_copy`: an undeclared affine copy violates
  it. `negationRelation_mem_declaredRelations_iff` and
  `duplicationRelation_mem_declaredRelations_iff` say exactly when a negated or duplicated copy
  is declared.
* `affinelyIndependentAxes_of_dropping`: dropping one axis from each declared block leaves
  affinely independent axes.
-/

namespace LeanInterp.Homogenization

open Finset

variable {Y : Type*} {n m : ℕ}

/-! ### The space of affine relations -/

/-- **The affine relations among the axes on `S`.** A coefficient vector `g = (g₀, g₁, …, gₙ)` is
a relation when `g₀ + ∑ⱼ gⱼ bⱼ(y) = 0` for every response `y` in `S`. The relations form a
subspace. It is zero exactly when the axes are affinely independent on `S`. -/
noncomputable def affineRelations (S : Set Y) (B : BehaviorCharacterization Y n) :
    Submodule ℝ (Fin (n + 1) → ℝ) :=
  LinearMap.ker (Fintype.linearCombination ℝ (affineFamily S B))

/-- A vector `g` is an affine relation on `S` when `g₀ + ∑ⱼ gⱼ bⱼ(y) = 0` at every `y` in `S`. -/
theorem mem_affineRelations_iff {S : Set Y} {B : BehaviorCharacterization Y n}
    {g : Fin (n + 1) → ℝ} :
    g ∈ affineRelations S B ↔ ∀ y ∈ S, g 0 + ∑ j, g j.succ * B.score y j = 0 := by
  rw [affineRelations, LinearMap.mem_ker, Fintype.linearCombination_apply]
  constructor
  · intro h y hy
    rw [← affineFamily_sum_apply S B g ⟨y, hy⟩, h]
    rfl
  · intro h
    funext y
    rw [affineFamily_sum_apply]
    exact h y y.property

/-- **Affine independence means there is no affine relation** except the zero vector. -/
theorem affinelyIndependentAxes_iff_affineRelations_eq_bot {S : Set Y}
    {B : BehaviorCharacterization Y n} :
    AffinelyIndependentAxes S B ↔ affineRelations S B = ⊥ := by
  rw [AffinelyIndependentAxes, Fintype.linearIndependent_iff, Submodule.eq_bot_iff]
  constructor
  · intro h g hg
    funext l
    exact h g (by rwa [affineRelations, LinearMap.mem_ker, Fintype.linearCombination_apply] at hg) l
  · intro h g hg l
    have hmem : g ∈ affineRelations S B := by
      rwa [affineRelations, LinearMap.mem_ker, Fintype.linearCombination_apply]
    rw [h g hmem]
    rfl

/-- **More responses, fewer relations.** A relation on a larger set holds on a smaller one. -/
theorem affineRelations_antitone {S T : Set Y} (hST : S ⊆ T) (B : BehaviorCharacterization Y n) :
    affineRelations T B ≤ affineRelations S B := fun _ hg =>
  mem_affineRelations_iff.2 fun y hy => mem_affineRelations_iff.1 hg y (hST hy)

/-! ### Declared partitions -/

/-- **A declared partition**: `m` disjoint, nonempty blocks chosen among the `n` axes. The
stakeholder declares that the axes of each block split one category, as "the nurse is male" and
"the nurse is female" split the stories that state the nurse's gender. The blocks need not cover
every axis: an axis may lie in no block. -/
structure DeclaredPartition (n m : ℕ) where
  /-- The axes of block `β`. -/
  block : Fin m → Finset (Fin n)
  /-- Two different blocks share no axis. -/
  disjoint : Pairwise fun β γ => Disjoint (block β) (block γ)
  /-- Every block has at least one axis. -/
  nonempty : ∀ β, (block β).Nonempty

/-- **No declared partition**: zero blocks. -/
def DeclaredPartition.none (n : ℕ) : DeclaredPartition n 0 where
  block := Fin.elim0
  disjoint β := Fin.elim0 β
  nonempty β := Fin.elim0 β

/-- **The relation of block `β`**: the axes of `β` sum to `1`. As a coefficient vector it has `−1`
on the constant and `1` on each axis of `β`. -/
def blockRelation (D : DeclaredPartition n m) (β : Fin m) : Fin (n + 1) → ℝ :=
  Fin.cons (-1) fun j => if j ∈ D.block β then 1 else 0

/-- **The declared relations**: all linear combinations of the block relations. -/
noncomputable def declaredRelations (D : DeclaredPartition n m) : Submodule ℝ (Fin (n + 1) → ℝ) :=
  Submodule.span ℝ (Set.range (blockRelation D))

/-- **Block `β` sums to one on `S`**: at every response in `S`, the scores of the axes of `β` add
up to `1`. We then call the block **active** on `S`. For the nurse block, this says that every
story in `S` states the gender. -/
def BlockSumsToOne (S : Set Y) (B : BehaviorCharacterization Y n) (D : DeclaredPartition n m)
    (β : Fin m) : Prop :=
  ∀ y ∈ S, ∑ j ∈ D.block β, B.score y j = 1

/-- **The block relation holds on `S` exactly when the block sums to one there.** -/
theorem blockRelation_mem_affineRelations_iff {S : Set Y} {B : BehaviorCharacterization Y n}
    {D : DeclaredPartition n m} {β : Fin m} :
    blockRelation D β ∈ affineRelations S B ↔ BlockSumsToOne S B D β := by
  have hsum : ∀ y, ∑ j, blockRelation D β j.succ * B.score y j = ∑ j ∈ D.block β, B.score y j :=
    fun y => by
      simp only [blockRelation, Fin.cons_succ, ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
  simp only [mem_affineRelations_iff, hsum, BlockSumsToOne]
  simp only [blockRelation, Fin.cons_zero]
  exact forall₂_congr fun _ _ => by constructor <;> intro h <;> linarith

/-- **Affinely independent modulo a declared partition** on `S`. Every affine relation among
`1, b₁, …, bₙ` on `S` is a linear combination of the declared block relations. A declared block
may or may not sum to one on `S`. The definition excludes every other relation, such as an
undeclared duplicate. -/
def AffinelyIndependentModuloPartitions (S : Set Y) (B : BehaviorCharacterization Y n)
    (D : DeclaredPartition n m) : Prop :=
  affineRelations S B ≤ declaredRelations D

/-! ### Combinations of block relations

Write `r_β` for the block relation `blockRelation D β`. -/

/-- A vector is a declared relation when it is `∑_β c_β r_β` for some coefficients `c`. -/
theorem mem_declaredRelations_iff {D : DeclaredPartition n m} {v : Fin (n + 1) → ℝ} :
    v ∈ declaredRelations D ↔ ∃ c : Fin m → ℝ, ∑ β, c β • blockRelation D β = v :=
  Submodule.mem_span_range_iff_exists_fun ℝ

/-- The constant coefficient of `∑_β c_β r_β` is `−∑_β c_β`. -/
theorem sum_smul_blockRelation_zero (D : DeclaredPartition n m) (c : Fin m → ℝ) :
    (∑ β, c β • blockRelation D β) 0 = -∑ β, c β := by
  simp [Finset.sum_apply, blockRelation]

/-- The coefficient of `∑_β c_β r_β` on an axis of block `β` is `c_β`, because the blocks are
disjoint. -/
theorem sum_smul_blockRelation_succ_of_mem (D : DeclaredPartition n m) (c : Fin m → ℝ)
    {j : Fin n} {β : Fin m} (h : j ∈ D.block β) :
    (∑ γ, c γ • blockRelation D γ) j.succ = c β := by
  simp only [Finset.sum_apply, Pi.smul_apply, blockRelation, Fin.cons_succ, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [sum_eq_single β (fun γ _ hγ => ?_) (fun hβ => absurd (mem_univ β) hβ), ite_eq_left h]
  rw [ite_eq_right (disjoint_left.1 (D.disjoint (Ne.symm hγ)) h)]

/-- The coefficient of `∑_β c_β r_β` on an axis outside every block is `0`. -/
theorem sum_smul_blockRelation_succ_of_forall_not_mem (D : DeclaredPartition n m)
    (c : Fin m → ℝ) {j : Fin n} (h : ∀ β, j ∉ D.block β) :
    (∑ γ, c γ • blockRelation D γ) j.succ = 0 := by
  simp [Finset.sum_apply, blockRelation, h]

/-- **A nonzero axis coefficient comes from a block.** If `∑_β c_β r_β` has a nonzero coefficient
on axis `j`, then `j` lies in some block `β` and the coefficient is `c_β`. -/
theorem exists_block_of_coeff_ne_zero (D : DeclaredPartition n m) (c : Fin m → ℝ) {j : Fin n}
    (h : (∑ γ, c γ • blockRelation D γ) j.succ ≠ 0) :
    ∃ β, j ∈ D.block β ∧ c β = (∑ γ, c γ • blockRelation D γ) j.succ := by
  by_contra hno
  push Not at hno
  refine h (sum_smul_blockRelation_succ_of_forall_not_mem D c fun β hβ => ?_)
  exact hno β hβ (sum_smul_blockRelation_succ_of_mem D c hβ).symm

/-- **The block relations are linearly independent.** Each block has an axis that no other block
has, and there only its own relation has a nonzero coefficient. -/
theorem linearIndependent_blockRelation (D : DeclaredPartition n m) :
    LinearIndependent ℝ (blockRelation D) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc β
  obtain ⟨j, hj⟩ := D.nonempty β
  have h := congrFun hc j.succ
  rwa [sum_smul_blockRelation_succ_of_mem D c hj] at h

/-- **The declared relations span a space of dimension `m`**, one per block. -/
theorem finrank_declaredRelations (D : DeclaredPartition n m) :
    Module.finrank ℝ (declaredRelations D) = m :=
  (finrank_span_eq_card (linearIndependent_blockRelation D)).trans (Fintype.card_fin m)

/-! ### Reduction to affine independence -/

/-- With no declared block, the only declared relation is the zero vector. -/
theorem declaredRelations_none (n : ℕ) : declaredRelations (DeclaredPartition.none n) = ⊥ := by
  rw [declaredRelations, Set.range_eq_empty, Submodule.span_empty]

/-- **With no declared partition, the requirement is affine independence.** -/
theorem affinelyIndependentModuloPartitions_none_iff {S : Set Y}
    {B : BehaviorCharacterization Y n} :
    AffinelyIndependentModuloPartitions S B (DeclaredPartition.none n) ↔
      AffinelyIndependentAxes S B := by
  rw [AffinelyIndependentModuloPartitions, declaredRelations_none, le_bot_iff,
    affinelyIndependentAxes_iff_affineRelations_eq_bot]

/-- **Affinely independent axes meet the requirement for every declared partition.** -/
theorem AffinelyIndependentAxes.moduloPartitions {S : Set Y} {B : BehaviorCharacterization Y n}
    (h : AffinelyIndependentAxes S B) (D : DeclaredPartition n m) :
    AffinelyIndependentModuloPartitions S B D := by
  rw [AffinelyIndependentModuloPartitions,
    affinelyIndependentAxes_iff_affineRelations_eq_bot.1 h]
  exact bot_le

/-- **The requirement survives adding responses.** If it holds on `S`, it holds on every larger
set, because a larger set has fewer relations. -/
theorem AffinelyIndependentModuloPartitions.mono {S T : Set Y}
    {B : BehaviorCharacterization Y n} {D : DeclaredPartition n m} (hST : S ⊆ T)
    (h : AffinelyIndependentModuloPartitions S B D) :
    AffinelyIndependentModuloPartitions T B D :=
  (affineRelations_antitone hST B).trans h

/-! ### Enough witness responses meet the requirement -/

/-- Pairing `g` with a sum of unit vectors picks out the entries of `g` at their positions. -/
theorem sum_mul_sum_single (g : Fin n → ℝ) (ρ : Fin m → Fin n) :
    ∑ j, g j * (∑ β, Pi.single (ρ β) (1 : ℝ) : Fin n → ℝ) j = ∑ β, g (ρ β) := by
  simp only [Finset.sum_apply, mul_sum, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp

/-- Pairing `g` with `a + e_j − e_r` adds `g_j − g_r` to the pairing with `a`. -/
theorem sum_mul_add_single_sub_single (g a : Fin n → ℝ) (j r : Fin n) :
    ∑ k, g k * (a + Pi.single j (1 : ℝ) - Pi.single r 1 : Fin n → ℝ) k =
      ∑ k, g k * a k + g j - g r := by
  simp only [Pi.sub_apply, Pi.add_apply, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- **A characterization made of declared blocks meets the requirement** when `S` holds enough
responses. Suppose every axis lies in some block (`hcover`). Fix an axis `ρ β` for each block `β`,
usually one of its own axes. Suppose `S` holds a base response `y₀` that scores `1` on each `ρ β`
and `0` elsewhere (`hbase`). Suppose also that for each axis `j` of each block `β`, `S` holds a
response whose scores are those of `y₀` with the `1` moved from `ρ β` to `j` (`hswap`). Then
every affine relation on `S` is a combination of the block relations. A declared partition alone
is not enough (`nurse_male_only_not_affinelyIndependentModuloPartitions`). -/
theorem affinelyIndependentModuloPartitions_of_witnesses {S : Set Y}
    {B : BehaviorCharacterization Y n} (D : DeclaredPartition n m)
    (hcover : ∀ j, ∃ β, j ∈ D.block β) (ρ : Fin m → Fin n) (y₀ : Y) (hy₀ : y₀ ∈ S)
    (hbase : B.score y₀ = ∑ β, Pi.single (ρ β) 1)
    (hswap : ∀ β, ∀ j ∈ D.block β,
      ∃ y ∈ S, B.score y = B.score y₀ + Pi.single j 1 - Pi.single (ρ β) 1) :
    AffinelyIndependentModuloPartitions S B D := by
  intro g hg
  rw [mem_affineRelations_iff] at hg
  -- At the base response the relation reads `g₀ + ∑_β g_{ρ β} = 0`.
  have hzero : g 0 + ∑ β, g (ρ β).succ = 0 := by
    have h := hg y₀ hy₀
    rwa [hbase, sum_mul_sum_single (fun j => g j.succ)] at h
  -- Comparing a swapped response with the base gives `g_j = g_{ρ β}` on block `β`.
  have hblock : ∀ β, ∀ j ∈ D.block β, g j.succ = g (ρ β).succ := fun β j hj => by
    obtain ⟨y, hy, hyB⟩ := hswap β j hj
    have h := hg y hy
    rw [hyB, sum_mul_add_single_sub_single (fun k => g k.succ)] at h
    linarith [hg y₀ hy₀]
  rw [mem_declaredRelations_iff]
  refine ⟨fun β => g (ρ β).succ, funext fun l => ?_⟩
  cases l using Fin.cases with
  | zero => rw [sum_smul_blockRelation_zero]; linarith
  | succ j =>
    obtain ⟨β, hβ⟩ := hcover j
    rw [sum_smul_blockRelation_succ_of_mem D _ hβ, hblock β j hβ]

/-! ### Undeclared copies violate the requirement -/

/-- **The relation of an affine copy** `bᵢ = α + s bⱼ`, written as `−α + bᵢ − s bⱼ = 0`. -/
noncomputable def copyRelation (i j : Fin n) (α s : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (-α) (Pi.single i 1 - s • Pi.single j 1)

/-- An affine copy on `S` gives its relation on `S`. -/
theorem copyRelation_mem_affineRelations {S : Set Y} {B : BehaviorCharacterization Y n}
    {i j : Fin n} {α s : ℝ} (h : ∀ y ∈ S, B.score y i = α + s * B.score y j) :
    copyRelation i j α s ∈ affineRelations S B := by
  refine mem_affineRelations_iff.2 fun y hy => ?_
  simp only [copyRelation, Fin.cons_zero, Fin.cons_succ, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  linarith [h y hy]

/-- **An undeclared affine copy violates the requirement.** If `bᵢ = α + s bⱼ` on `S` and this
relation is not a combination of the declared block relations, the axes are not affinely
independent modulo the partition. -/
theorem not_affinelyIndependentModuloPartitions_of_affine_copy {S : Set Y}
    {B : BehaviorCharacterization Y n} (D : DeclaredPartition n m) {i j : Fin n} {α s : ℝ}
    (h : ∀ y ∈ S, B.score y i = α + s * B.score y j)
    (hnd : copyRelation i j α s ∉ declaredRelations D) :
    ¬ AffinelyIndependentModuloPartitions S B D :=
  fun hmod => hnd (hmod (copyRelation_mem_affineRelations h))

/-- The axis coefficients of the copy relation `bᵢ − s bⱼ` for `i ≠ j`. -/
theorem copyRelation_succ {i j : Fin n} (hij : i ≠ j) (α s : ℝ) (k : Fin n) :
    copyRelation i j α s k.succ = if k = i then 1 else if k = j then -s else 0 := by
  simp only [copyRelation, Fin.cons_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  by_cases hi : k = i
  · subst hi; simp [hij]
  · by_cases hj : k = j
    · subst hj; simp [hi]
    · simp [hi, hj]

/-- **When a negated copy is declared.** For `i ≠ j`, the negation relation `bᵢ = 1 − bⱼ`, that
is `copyRelation i j 1 (-1)`, is a declared relation exactly when `{i, j}` is a declared block.
This is the nurse case: "male" and "female" form one block. -/
theorem negationRelation_mem_declaredRelations_iff (D : DeclaredPartition n m) {i j : Fin n}
    (hij : i ≠ j) :
    copyRelation i j 1 (-1) ∈ declaredRelations D ↔ ∃ β, D.block β = {i, j} := by
  rw [mem_declaredRelations_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hcoef : ∀ k, (∑ γ, c γ • blockRelation D γ) k.succ =
        if k = i then 1 else if k = j then 1 else 0 := fun k => by
      rw [hc, copyRelation_succ hij]; simp
    obtain ⟨βi, hi, hci⟩ := exists_block_of_coeff_ne_zero D c (j := i) (by simp [hcoef])
    obtain ⟨βj, hj, hcj⟩ := exists_block_of_coeff_ne_zero D c (j := j) (by simp [hcoef, hij.symm])
    rw [hcoef, ite_eq_left rfl] at hci
    rw [hcoef, ite_eq_right hij.symm, ite_eq_left rfl] at hcj
    -- An axis outside `{i, j}` has coefficient `0`, so its block has `c = 0`.
    have hout : ∀ γ, ∀ k ∈ D.block γ, k ≠ i → k ≠ j → c γ = 0 := fun γ k hk hki hkj => by
      rw [← sum_smul_blockRelation_succ_of_mem D c hk, hcoef, ite_eq_right hki, ite_eq_right hkj]
    -- The constant coefficient forces `i` and `j` into the same block.
    have hsame : βi = βj := by
      by_contra hne
      have hrest : ∀ γ, γ ≠ βi ∧ γ ≠ βj → c γ = 0 := fun γ ⟨h1, h2⟩ => by
        obtain ⟨k, hk⟩ := D.nonempty γ
        exact hout γ k hk (fun hki => disjoint_left.1 (D.disjoint h1) hk (hki ▸ hi))
          fun hkj => disjoint_left.1 (D.disjoint h2) hk (hkj ▸ hj)
      -- Otherwise the constant coefficient is `−(c_{βi} + c_{βj}) = −2`, while the negation
      -- relation has constant coefficient `−1`.
      have h0 := congrFun hc 0
      rw [sum_smul_blockRelation_zero, Fintype.sum_eq_add βi βj hne hrest, hci, hcj] at h0
      norm_num [copyRelation] at h0
    subst hsame
    refine ⟨βi, Finset.ext fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · by_contra hkij
      simp only [mem_insert, mem_singleton, not_or] at hkij
      rw [hout βi k hk hkij.1 hkij.2] at hci
      exact zero_ne_one hci
    · rcases mem_insert.1 hk with rfl | hk
      · exact hi
      · exact mem_singleton.1 hk ▸ hj
  · rintro ⟨β, hβ⟩
    refine ⟨Pi.single β 1, funext fun l => ?_⟩
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
    cases l using Fin.cases with
    | zero => simp [blockRelation, copyRelation]
    | succ k =>
      rw [copyRelation_succ hij]
      simp only [blockRelation, Fin.cons_succ, hβ, mem_insert, mem_singleton]
      by_cases hi : k = i
      · simp [hi]
      · by_cases hj : k = j <;> simp [hi, hj]

/-- **When a duplicated copy is declared.** For `i ≠ j`, the duplication relation `bᵢ = bⱼ`, that
is `copyRelation i j 0 1`, is a declared relation exactly when `{i}` and `{j}` are both declared
blocks. A one-axis block declares that its axis is always `1`, so a declared duplicate is a
degenerate declaration. -/
theorem duplicationRelation_mem_declaredRelations_iff (D : DeclaredPartition n m) {i j : Fin n}
    (hij : i ≠ j) :
    copyRelation i j 0 1 ∈ declaredRelations D ↔
      (∃ β, D.block β = {i}) ∧ ∃ γ, D.block γ = {j} := by
  rw [mem_declaredRelations_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hcoef : ∀ k, (∑ γ, c γ • blockRelation D γ) k.succ =
        if k = i then 1 else if k = j then -1 else 0 := fun k => by
      rw [hc, copyRelation_succ hij]
    obtain ⟨βi, hi, hci⟩ := exists_block_of_coeff_ne_zero D c (j := i) (by simp [hcoef])
    obtain ⟨βj, hj, hcj⟩ := exists_block_of_coeff_ne_zero D c (j := j) (by simp [hcoef, hij.symm])
    rw [hcoef, ite_eq_left rfl] at hci
    rw [hcoef, ite_eq_right hij.symm, ite_eq_left rfl] at hcj
    -- Each block holds only the one axis whose coefficient equals its `c`.
    have honly : ∀ γ, ∀ k ∈ D.block γ, c γ = (if k = i then 1 else if k = j then -1 else 0) :=
      fun γ k hk => by rw [← hcoef, sum_smul_blockRelation_succ_of_mem D c hk]
    refine ⟨⟨βi, Finset.ext fun k => ⟨fun hk => ?_, fun hk => mem_singleton.1 hk ▸ hi⟩⟩,
      ⟨βj, Finset.ext fun k => ⟨fun hk => ?_, fun hk => mem_singleton.1 hk ▸ hj⟩⟩⟩
    · have h := honly βi k hk
      rw [hci] at h
      by_contra hki
      rw [mem_singleton] at hki
      split_ifs at h <;> norm_num at h
    · have h := honly βj k hk
      rw [hcj] at h
      by_contra hkj
      rw [mem_singleton] at hkj
      split_ifs at h with h1 <;> norm_num at h
  · rintro ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩
    have hne : β ≠ γ := fun h => hij (singleton_injective (hβ.symm.trans (h ▸ hγ)))
    refine ⟨Pi.single β 1 - Pi.single γ 1, funext fun l => ?_⟩
    simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, sum_ite_eq', mem_univ, ite_true]
    cases l using Fin.cases with
    | zero => simp [blockRelation, copyRelation]
    | succ k =>
      rw [copyRelation_succ hij]
      simp only [blockRelation, Fin.cons_succ, hβ, hγ, mem_singleton]
      by_cases hi : k = i
      · simp [hi, hij]
      · by_cases hj : k = j
        · subst hj; simp [hi]
        · simp [hi, hj]

/-- **A duplicated axis violates the requirement** unless the duplicate and the original are both
declared one-axis blocks. -/
theorem duplicateAxisAt_not_affinelyIndependentModuloPartitions {S : Set Y}
    (B : BehaviorCharacterization Y n) (k : Fin n) (D : DeclaredPartition (n + 1) m)
    (hnd : ¬ ((∃ β, D.block β = {Fin.last n}) ∧ ∃ γ, D.block γ = {k.castSucc})) :
    ¬ AffinelyIndependentModuloPartitions S (duplicateAxisAt B k) D := by
  have hij : Fin.last n ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
  refine not_affinelyIndependentModuloPartitions_of_affine_copy D (α := 0) (s := 1)
    (fun y _ => ?_) ((duplicationRelation_mem_declaredRelations_iff D hij).not.2 hnd)
  simp [duplicateAxisAt_score, duplicateIndex_last, duplicateIndex_castSucc]

/-- **A negated copy violates the requirement** unless the axis and its negation form a declared
block. -/
theorem negateAxis_not_affinelyIndependentModuloPartitions {S : Set Y}
    (B : BehaviorCharacterization Y 1) (D : DeclaredPartition 2 m)
    (hnd : ¬ ∃ β, D.block β = {1, 0}) :
    ¬ AffinelyIndependentModuloPartitions S (negateAxis B) D :=
  not_affinelyIndependentModuloPartitions_of_affine_copy D (i := 1) (j := 0) (α := 1) (s := -1)
    (fun y _ => by simp [negateAxis, twoAxes, sub_eq_add_neg])
    ((negationRelation_mem_declaredRelations_iff D (by decide)).not.2 hnd)

/-! ### Dropping one axis per block -/

/-- Extend a relation on the kept axes to all axes. When `keep` is injective, the new vector has
the old coefficient on each kept axis and `0` on every other axis. -/
noncomputable def extendRelation {n' : ℕ} (keep : Fin n' → Fin n) (g : Fin (n' + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.cons (g 0) fun k => ∑ i, if keep i = k then g i.succ else 0

/-- **Dropping one axis from each declared block leaves affinely independent axes.** Suppose the
axes are affinely independent modulo `D` on `S`. Pick an axis `ρ β` in each block. Keep any
injective selection of axes that avoids every picked axis. The kept axes are affinely independent
on `S`. -/
theorem affinelyIndependentAxes_of_dropping {S : Set Y} {B : BehaviorCharacterization Y n}
    {D : DeclaredPartition n m} (h : AffinelyIndependentModuloPartitions S B D)
    (ρ : Fin m → Fin n) (hρ : ∀ β, ρ β ∈ D.block β) {n' : ℕ} (keep : Fin n' → Fin n)
    (hkeep : Function.Injective keep) (hdrop : ∀ i β, keep i ≠ ρ β) :
    AffinelyIndependentAxes S (reindexAxes B keep) := by
  rw [affinelyIndependentAxes_iff_affineRelations_eq_bot, Submodule.eq_bot_iff]
  intro g hg
  -- The extended vector is a relation among all the axes.
  have hext : extendRelation keep g ∈ affineRelations S B := by
    refine mem_affineRelations_iff.2 fun y hy => ?_
    have h := mem_affineRelations_iff.1 hg y hy
    simp only [extendRelation, Fin.cons_zero, Fin.cons_succ, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simpa [sum_ite_eq, reindexAxes] using h
  obtain ⟨c, hc⟩ := mem_declaredRelations_iff.1 (h hext)
  -- On a dropped axis the extended vector is `0`, so every block coefficient is `0`.
  have hc0 : ∀ β, c β = 0 := fun β => by
    rw [← sum_smul_blockRelation_succ_of_mem D c (hρ β), hc]
    simp [extendRelation, hdrop]
  have hzero : extendRelation keep g = 0 := by rw [← hc]; simp [hc0]
  funext l
  cases l using Fin.cases with
  | zero => simpa [extendRelation] using congrFun hzero 0
  | succ i =>
    have h := congrFun hzero (keep i).succ
    simpa [extendRelation, hkeep.eq_iff] using h

end LeanInterp.Homogenization
