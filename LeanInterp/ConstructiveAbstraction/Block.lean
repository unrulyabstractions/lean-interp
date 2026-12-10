import LeanInterp.ConstructiveAbstraction.WellDefined

/-!
# Block-decomposable aggregation and block interventions (Section 3, Assumption 2)

In the paper the micro state is a product `X = ∏ₖ Xₖ` over micro variables `k`, and the macro
state is a product `X̄ = ∏_k̄ X̄_k̄` over macro variables `k̄`. An index map `υ : K → K̄` says which
macro variable each micro variable contributes to. **Assumption 2** asks that the aggregation map
decompose block by block: the macro variable `k̄` is computed from the micro variables of its block
`υ⁻¹(k̄)` alone.

An intervention on the variables of a block (Definition 2) is a map on the block's states.
Definition 3 asks an implementation of the macro intervention `ī_k̄` to be such a block map with
`p_k̄ ∘ i = ī_k̄ ∘ p_k̄`. `WellDefined.lean` works with interventions on the whole state space. This
file connects the two in one direction: extend the block map by the identity on the other blocks,
extend `ī_k̄` by the identity on the other macro variables, and the global macro target follows
from the block one (`macroTarget_extend`, `isImplementation_of_block`). We do not prove the
converse, that every global implementation comes from a block map.

## Main declarations

* `BlockState`, `restrictBlock`: the state of the micro variables of one block.
* `BlockAggregation`: Assumption 2.
* `extendBlock`, `extendMacro`: a block intervention and a single macro intervention, extended by
  the identity.
* `macroTarget_extend`: criterion 1 of Definition 3 on a block gives the global macro target.
* `isImplementation_of_block`: a block implementation is an implementation in the sense of
  `IsImplementation`.
-/

namespace ConstructiveAbstraction

namespace Block

universe u v w x

variable {K : Type u} {Kbar : Type v} (υ : K → Kbar) {Xs : K → Type w} {Xbars : Kbar → Type x}

/-- The state of the micro variables of the block `υ⁻¹(k̄)`. -/
abbrev BlockState (Xs : K → Type w) (kbar : Kbar) : Type (max u w) :=
  ∀ k : {k // υ k = kbar}, Xs k

/-- Read the state of the block `υ⁻¹(k̄)` off a full micro state. -/
def restrictBlock (state : ∀ k, Xs k) (kbar : Kbar) : BlockState υ Xs kbar :=
  fun k ↦ state k

/-- **Assumption 2 (block-decomposable aggregation).** For each macro variable `k̄`, a map
`p_k̄ : X_{υ⁻¹(k̄)} → X̄_k̄` from the states of its block. -/
structure BlockAggregation (Xs : K → Type w) (Xbars : Kbar → Type x) where
  /-- The block map `p_k̄`. -/
  block : ∀ kbar, BlockState υ Xs kbar → Xbars kbar

variable {υ}

/-- The aggregation map `p = (p_k̄)_k̄` on full micro states. -/
def BlockAggregation.toMap (P : BlockAggregation υ Xs Xbars) (state : ∀ k, Xs k) :
    ∀ kbar, Xbars kbar :=
  fun kbar ↦ P.block kbar (restrictBlock υ state kbar)

variable [DecidableEq Kbar]

/-- **Definition 2 on a block.** The block intervention `i : X_{υ⁻¹(k̄)} → X_{υ⁻¹(k̄)}`, extended
by the identity on the other micro variables. -/
def extendBlock (kbar : Kbar) (i : BlockState υ Xs kbar → BlockState υ Xs kbar)
    (state : ∀ k, Xs k) : ∀ k, Xs k :=
  fun k ↦ if h : υ k = kbar then i (restrictBlock υ state kbar) ⟨k, h⟩ else state k

/-- A single macro intervention `ī_k̄ : X̄_k̄ → X̄_k̄`, extended by the identity on the other macro
variables. -/
def extendMacro (kbar : Kbar) (ibar : Xbars kbar → Xbars kbar) (xbar : ∀ kbar, Xbars kbar) :
    ∀ kbar, Xbars kbar :=
  Function.update xbar kbar (ibar (xbar kbar))

/-- The extended block intervention acts on its own block as the block map. -/
theorem restrictBlock_extendBlock_self (kbar : Kbar)
    (i : BlockState υ Xs kbar → BlockState υ Xs kbar) (state : ∀ k, Xs k) :
    restrictBlock υ (extendBlock kbar i state) kbar = i (restrictBlock υ state kbar) := by
  funext ⟨k, hk⟩
  simp [restrictBlock, extendBlock, hk]

/-- The extended block intervention leaves every other block alone. -/
theorem restrictBlock_extendBlock_of_ne {kbar kbar' : Kbar} (hne : kbar' ≠ kbar)
    (i : BlockState υ Xs kbar → BlockState υ Xs kbar) (state : ∀ k, Xs k) :
    restrictBlock υ (extendBlock kbar i state) kbar' = restrictBlock υ state kbar' := by
  funext ⟨k, hk⟩
  have : υ k ≠ kbar := hk ▸ hne
  simp [restrictBlock, extendBlock, this]

/-- **Criterion 1 of Definition 3, from the block to the whole state.** If the block intervention
attains the macro target on its block, `p_k̄ ∘ i = ī_k̄ ∘ p_k̄`, then its extension attains the
extended macro intervention globally: `p ∘ i = ī ∘ p`. This uses Assumption 2: the other macro
variables read only their own blocks, which `i` does not touch. -/
theorem macroTarget_extend (P : BlockAggregation υ Xs Xbars) {kbar : Kbar}
    {i : BlockState υ Xs kbar → BlockState υ Xs kbar} {ibar : Xbars kbar → Xbars kbar}
    (hblock : ∀ y, P.block kbar (i y) = ibar (P.block kbar y)) (state : ∀ k, Xs k) :
    P.toMap (extendBlock kbar i state) = extendMacro kbar ibar (P.toMap state) := by
  funext kbar'
  by_cases h : kbar' = kbar
  · subst h
    simp [BlockAggregation.toMap, extendMacro, restrictBlock_extendBlock_self, hblock]
  · simp [BlockAggregation.toMap, extendMacro, restrictBlock_extendBlock_of_ne h, h]

/-- **A block implementation is an implementation.** Let the block intervention `i` attain the
macro target on its block, let the intervened micro model satisfy Assumption 1, and let the macro
noise be preserved. Then the extended intervention implements the extended macro intervention in
the sense of `IsImplementation`. -/
theorem isImplementation_of_block {N Nbar : Type*} [Nonempty (∀ k, Xs k)]
    {M : SCM (∀ k, Xs k) N} (P : BlockAggregation υ Xs Xbars) {q : (∀ k, Xs k) → N → Nbar}
    {kbar : Kbar} {i : BlockState υ Xs kbar → BlockState υ Xs kbar}
    {ibar : Xbars kbar → Xbars kbar} (hblock : ∀ y, P.block kbar (i y) = ibar (P.block kbar y))
    (hsolv : (M.intervene (extendBlock kbar i)).UniquelySolvable)
    (hnoise : ∀ n, q ((M.intervene (extendBlock kbar i)).solution n) n = q (M.solution n) n) :
    IsImplementation M P.toMap q (extendMacro kbar ibar) (extendBlock kbar i) :=
  ⟨hsolv, macroTarget_extend P hblock, hnoise⟩

end Block

end ConstructiveAbstraction
