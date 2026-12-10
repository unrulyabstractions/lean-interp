import LeanInterp.TextMagnitude.Homology.Degree0
import Mathlib.Data.Fin.VecNotation

/-!
# Magnitude homology in degree 1 (Remark 3.15, item 2)

The paper states that `H_{1,ℓ}(M)` is the free abelian group on the ordered pairs `(x, y)`
with `x ≠ y`, `d(x, y) = ℓ`, and no point strictly between `x` and `y` in `L` (citing
Leinster and Shulman, Theorem 4.3). We prove this directly for `M`.

A generator of degree `1` is a pair `(x, y)` with `x < y` and `d(x, y) = ℓ`. Every chain of
degree `1` is a cycle, because a pair has no inner entry. The boundary of a triple
`(x, m, y)` is `-(x, y)`. So a pair is a boundary exactly when some text `m` lies strictly
between `x` and `y`. The pairs with nothing in between are the **covering pairs** `x ⋖ y`:
`y` is `x` with one more symbol. Their classes form a basis of `H_{1,ℓ}`.

Main declarations:

* `LanguageModel.CoveringPair`: the pairs `x ⋖ y` with `d(x, y) = ℓ`.
* `LanguageModel.covBy_and_dist_eq_iff`: these are the paper's pairs (`x ≠ y`, `d(x, y) = ℓ`,
  nothing strictly between).
* `LanguageModel.homologyOneEquiv`, `LanguageModel.basisHomologyOne`: `H_{1,ℓ}` is free on the
  covering pairs.
* `LanguageModel.finrank_homology_one`: `rank H_{1,ℓ}` is the number of covering pairs.
-/

namespace TextMagnitude

open scoped ENNReal NNReal

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-! ### Pairs and triples -/

/-- A pair `(x, y)` is a generator of degree `1` and length `ℓ` exactly when `x < y` and
`d(x, y) = ℓ`. -/
theorem isGenerator_pair_iff {ℓ : ℝ≥0} {x y : Text A N} :
    p.IsGenerator 1 ℓ ![x, y] ↔ x < y ∧ p.dist x y = ℓ := by
  rw [isGenerator_iff, Fin.strictMono_iff_lt_succ]
  simp

/-- A triple `(x, m, y)` is a generator of degree `2` and length `ℓ` exactly when
`x < m < y` and `d(x, y) = ℓ`. -/
theorem isGenerator_triple_iff {ℓ : ℝ≥0} {x m y : Text A N} :
    p.IsGenerator 2 ℓ ![x, m, y] ↔ (x < m ∧ m < y) ∧ p.dist x y = ℓ := by
  rw [isGenerator_iff, Fin.strictMono_iff_lt_succ, Fin.forall_fin_two]
  simp

omit [Fintype A] in
/-- Every tuple of length two is `![y 0, y 1]`. -/
theorem eq_pair (y : Fin 2 → Text A N) : y = ![y 0, y 1] := by
  funext i
  fin_cases i <;> rfl

omit [Fintype A] in
/-- Every tuple of length three is `![y 0, y 1, y 2]`. -/
theorem eq_triple (y : Fin 3 → Text A N) : y = ![y 0, y 1, y 2] := by
  funext i
  fin_cases i <;> rfl

/-- **The differential of a triple**: `∂_2 (x, m, y) = -(x, y)`. Only the middle entry is
inner, and deleting it carries the sign `(-1)^1`. -/
theorem boundary_triple {ℓ : ℝ≥0} {x m y : Text A N} (h : p.IsGenerator 2 ℓ ![x, m, y]) :
    p.boundary N 1 ℓ (p.tupleChain ℓ ![x, m, y]) = -p.tupleChain ℓ ![x, y] := by
  rw [p.boundary_tupleChain h, Fin.sum_univ_three]
  have hdel : (1 : Fin 3).removeNth ![x, m, y] = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  simp [isInnerIndex_iff, hdel]

/-! ### Covering pairs -/

variable (N) in
/-- **The covering pairs of length `ℓ`**: pairs of texts `(x, y)` with `x ⋖ y` (`y` is `x`
followed by one symbol) and `d(x, y) = ℓ`. They index a basis of `H_{1,ℓ}`. -/
abbrev CoveringPair (ℓ : ℝ≥0) : Type _ :=
  {xy : Text A N × Text A N // xy.1 ⋖ xy.2 ∧ p.dist xy.1 xy.2 = ℓ}

/-- **The covering pairs are the paper's pairs** (Remark 3.15, item 2): `x ⋖ y` and
`d(x, y) = ℓ` exactly when `x ≠ y`, `d(x, y) = ℓ`, and no text lies strictly between `x` and
`y` in `L`. The finite distance forces `x ≤ y`. -/
theorem covBy_and_dist_eq_iff {ℓ : ℝ≥0} {x y : Text A N} :
    (x ⋖ y ∧ p.dist x y = ℓ) ↔
      x ≠ y ∧ p.dist x y = ℓ ∧ ¬ ∃ z, x < z ∧ z < y := by
  constructor
  · rintro ⟨hcov, hd⟩
    exact ⟨hcov.lt.ne, hd, fun ⟨z, hxz, hzy⟩ => hcov.2 hxz hzy⟩
  · rintro ⟨hne, hd, hnone⟩
    have hle : x ≤ y := p.le_of_dist_ne_top (by rw [hd]; exact ENNReal.coe_ne_top)
    exact ⟨⟨lt_of_le_of_ne hle hne, fun z hxz hzy => hnone ⟨z, hxz, hzy⟩⟩, hd⟩

/-- The generator `(x, y)` of a covering pair. -/
def CoveringPair.toGenerator {ℓ : ℝ≥0} (q : p.CoveringPair N ℓ) : p.Generator N 1 ℓ :=
  ⟨![q.val.1, q.val.2], p.isGenerator_pair_iff.2 ⟨q.property.1.lt, q.property.2⟩⟩

/-- Different covering pairs give different generators. -/
theorem CoveringPair.toGenerator_injective {ℓ : ℝ≥0} :
    Function.Injective (CoveringPair.toGenerator (p := p) (N := N) (ℓ := ℓ)) := by
  intro q q' h
  have h0 := congrFun (congrArg Subtype.val h) 0
  have h1 := congrFun (congrArg Subtype.val h) 1
  simp only [CoveringPair.toGenerator, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Subtype.ext (Prod.ext h0 h1)

/-- A generator of degree `1` whose ends form a covering pair comes from that pair. -/
theorem exists_toGenerator_of_covBy {ℓ : ℝ≥0} (y : p.Generator N 1 ℓ)
    (h : y.val 0 ⋖ y.val 1) : ∃ q : p.CoveringPair N ℓ, q.toGenerator = y :=
  ⟨⟨(y.val 0, y.val 1), h, y.dist_eq⟩, Subtype.ext (eq_pair y.val).symm⟩

/-- **A pair with a text in between is a boundary.** If `y₀ < m < y₁`, then `(y₀, y₁)` is
`∂_2` of `-(y₀, m, y₁)`. -/
theorem single_mem_boundaries {ℓ : ℝ≥0} (y : p.Generator N 1 ℓ) {m : Text A N}
    (h₀ : y.val 0 < m) (h₁ : m < y.val 1) : Finsupp.single y 1 ∈ p.boundaries N 1 ℓ := by
  have htriple : p.IsGenerator 2 ℓ ![y.val 0, m, y.val 1] :=
    p.isGenerator_triple_iff.2 ⟨⟨h₀, h₁⟩, y.dist_eq⟩
  refine ⟨-p.tupleChain ℓ ![y.val 0, m, y.val 1], ?_⟩
  rw [map_neg, p.boundary_triple htriple, neg_neg, ← eq_pair, tupleChain_val]

/-! ### Homology in degree 1 -/

variable (N) in
/-- **Reading off the covering pairs.** This map keeps the coefficients of a chain on the
covering pairs and forgets the rest. Its kernel is the group of boundaries. -/
noncomputable def restrictToCoveringPairs (ℓ : ℝ≥0) :
    p.Chains N 1 ℓ →ₗ[ℤ] (p.CoveringPair N ℓ →₀ ℤ) :=
  Finsupp.lcomapDomain _ (CoveringPair.toGenerator_injective p)

/-- The coefficient of a covering pair `q` after restriction is the coefficient of the
generator `q` in the chain. -/
theorem restrictToCoveringPairs_apply {ℓ : ℝ≥0} (c : p.Chains N 1 ℓ) (q : p.CoveringPair N ℓ) :
    p.restrictToCoveringPairs N ℓ c q = c q.toGenerator := rfl

/-- A pair `(x, y)` with a text in between is not a covering pair, so restricting it to the
covering pairs gives `0`. This kills every boundary. -/
theorem restrictToCoveringPairs_boundary {ℓ : ℝ≥0} (c : p.Chains N 2 ℓ) :
    p.restrictToCoveringPairs N ℓ (p.boundary N 1 ℓ c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', add_zero]
  | single z n =>
    classical
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul]
    refine smul_eq_zero_of_right n ?_
    obtain ⟨y, hy⟩ := z
    obtain ⟨a, m, b, rfl⟩ : ∃ a m b, y = ![a, m, b] := ⟨y 0, y 1, y 2, eq_triple y⟩
    have hamb := p.isGenerator_triple_iff.1 hy
    rw [← tupleChain_val, p.boundary_triple hy, map_neg, neg_eq_zero]
    ext q
    rw [restrictToCoveringPairs_apply, Finsupp.coe_zero, Pi.zero_apply,
      p.tupleChain_of_isGenerator (p.isGenerator_pair_iff.2 ⟨hamb.1.1.trans hamb.1.2, hamb.2⟩),
      Finsupp.single_apply, ite_eq_right_iff]
    intro heq
    have h0 := congrFun (congrArg Subtype.val heq) 0
    have h1 := congrFun (congrArg Subtype.val heq) 1
    simp only [CoveringPair.toGenerator, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact absurd ((h0 ▸ h1 ▸ q.property.1).2 hamb.1.1 hamb.1.2) not_false

/-- **The boundaries in degree 1 are the chains with no covering pair.** -/
theorem ker_restrictToCoveringPairs (ℓ : ℝ≥0) :
    LinearMap.ker (p.restrictToCoveringPairs N ℓ) = p.boundaries N 1 ℓ := by
  apply le_antisymm
  · intro c hc
    rw [LinearMap.mem_ker] at hc
    rw [← c.sum_single]
    refine Submodule.finsuppSum_mem _ _ _ _ fun y _ => ?_
    have hlt : y.val 0 < y.val 1 := y.strictMono (by decide)
    by_cases hcov : y.val 0 ⋖ y.val 1
    · obtain ⟨q, rfl⟩ := p.exists_toGenerator_of_covBy y hcov
      have hzero : c q.toGenerator = 0 := by
        rw [← restrictToCoveringPairs_apply, hc, Finsupp.coe_zero, Pi.zero_apply]
      rw [hzero, Finsupp.single_zero]
      exact Submodule.zero_mem _
    · obtain ⟨m, h₀, h₁⟩ := (not_covBy_iff hlt).1 hcov
      rw [← mul_one (c y), ← smul_eq_mul, ← Finsupp.smul_single]
      exact Submodule.smul_mem _ _ (p.single_mem_boundaries y h₀ h₁)
  · rintro _ ⟨c, rfl⟩
    exact p.restrictToCoveringPairs_boundary c

/-- Every function on the covering pairs comes from a chain: extend it by `0`. -/
theorem restrictToCoveringPairs_surjective (ℓ : ℝ≥0) :
    Function.Surjective (p.restrictToCoveringPairs N ℓ) :=
  (Finsupp.leftInverse_lcomapDomain_mapDomain _ (CoveringPair.toGenerator_injective p)).surjective

/-- **`H_{1,ℓ}(M) ≅ ℤ[covering pairs of length ℓ]`** (Remark 3.15, item 2). Every chain
of degree `1` is a cycle, and the boundaries are the chains that vanish on the covering pairs.
So reading off the covering pairs identifies `H_{1,ℓ}` with the free group on them. -/
noncomputable def homologyOneEquiv (ℓ : ℝ≥0) :
    p.Homology N 1 ℓ ≃ₗ[ℤ] (p.CoveringPair N ℓ →₀ ℤ) :=
  p.homologyEquivOfKerEq (p.restrictToCoveringPairs N ℓ)
    (p.restrictToCoveringPairs_surjective ℓ) (p.cycles_one ℓ) (p.ker_restrictToCoveringPairs ℓ)

/-- **The basis of `H_{1,ℓ}(M)` indexed by the covering pairs** (Remark 3.15,
item 2). -/
noncomputable def basisHomologyOne (ℓ : ℝ≥0) :
    Module.Basis (p.CoveringPair N ℓ) ℤ (p.Homology N 1 ℓ) :=
  Finsupp.basisSingleOne.map (p.homologyOneEquiv ℓ).symm

/-- The basis vector of `H_{1,ℓ}` for a covering pair `(x, y)` is the class of the pair
`(x, y)` itself, a cycle that is not a boundary. -/
theorem basisHomologyOne_apply {ℓ : ℝ≥0} (q : p.CoveringPair N ℓ) :
    p.basisHomologyOne ℓ q = Submodule.Quotient.mk
      ⟨Finsupp.single q.toGenerator 1, (p.cycles_one ℓ).symm ▸ Submodule.mem_top⟩ := by
  rw [basisHomologyOne, Module.Basis.map_apply, LinearEquiv.symm_apply_eq, homologyOneEquiv,
    homologyEquivOfKerEq_mk, Finsupp.coe_basisSingleOne]
  exact (Finsupp.comapDomain_single _ _ _ _).symm

/-- **`rank H_{1,ℓ}(M)` is the number of covering pairs of length `ℓ`**: the pairs `x ⋖ y`
with `d(x, y) = ℓ`. -/
theorem finrank_homology_one (ℓ : ℝ≥0) :
    Module.finrank ℤ (p.Homology N 1 ℓ) = Nat.card (p.CoveringPair N ℓ) := by
  have : Fintype (p.CoveringPair N ℓ) := Fintype.ofFinite _
  rw [(p.homologyOneEquiv ℓ).finrank_eq, Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

end LanguageModel

end TextMagnitude
