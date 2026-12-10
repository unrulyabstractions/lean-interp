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
from the block one (`macroTarget_extend`, `isImplementation_of_block`). Conversely, the global
macro target of an extended block map gives the block one (`block_macroTarget_iff`). A global
implementation that touches several blocks need not come from a block map; we say nothing about
those.

## Main declarations

* `BlockState`, `restrictBlock`: the state of the micro variables of one block.
* `BlockAggregation`: Assumption 2.
* `extendBlock`, `extendMacro`: a block intervention and a single macro intervention, extended by
  the identity.
* `macroTarget_extend`: criterion 1 of Definition 3 on a block gives the global macro target.
* `isImplementation_of_block`: a block implementation is an implementation in the sense of
  `IsImplementation`.
* `block_macroTarget_iff`: for a block map, the block criterion and the global criterion agree.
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

/-- Extend a block state to a full micro state, filling the other micro variables with arbitrary
values. Its restriction to the block is the block state (`restrictBlock_fillBlock`). -/
noncomputable def fillBlock [∀ k, Nonempty (Xs k)] (kbar : Kbar) (y : BlockState υ Xs kbar) :
    ∀ k, Xs k :=
  fun k ↦ if h : υ k = kbar then y ⟨k, h⟩ else Classical.arbitrary _

/-- Filling a block state and restricting back gives the block state. -/
theorem restrictBlock_fillBlock [∀ k, Nonempty (Xs k)] (kbar : Kbar) (y : BlockState υ Xs kbar) :
    restrictBlock υ (fillBlock kbar y) kbar = y := by
  funext ⟨k, hk⟩
  simp only [restrictBlock, fillBlock, hk, dite_true]

/-- **Criterion 1 of Definition 3, from the whole state back to the block.** If the extended block
intervention attains the extended macro intervention globally, then the block intervention attains
it on its block. This needs every micro variable to have some value, so that each block state
extends to a full state. -/
theorem block_macroTarget_of_extend [∀ k, Nonempty (Xs k)] (P : BlockAggregation υ Xs Xbars)
    {kbar : Kbar} {i : BlockState υ Xs kbar → BlockState υ Xs kbar}
    {ibar : Xbars kbar → Xbars kbar}
    (hglobal : ∀ state, P.toMap (extendBlock kbar i state) = extendMacro kbar ibar (P.toMap state))
    (y : BlockState υ Xs kbar) : P.block kbar (i y) = ibar (P.block kbar y) := by
  have h := congr_fun (hglobal (fillBlock kbar y)) kbar
  simpa only [BlockAggregation.toMap, restrictBlock_extendBlock_self, restrictBlock_fillBlock,
    extendMacro, Function.update_self] using h

/-- For a block intervention, the block criterion and the global criterion of Definition 3 are
equivalent. -/
theorem block_macroTarget_iff [∀ k, Nonempty (Xs k)] (P : BlockAggregation υ Xs Xbars)
    {kbar : Kbar} {i : BlockState υ Xs kbar → BlockState υ Xs kbar}
    {ibar : Xbars kbar → Xbars kbar} :
    (∀ y, P.block kbar (i y) = ibar (P.block kbar y)) ↔
      ∀ state, P.toMap (extendBlock kbar i state) = extendMacro kbar ibar (P.toMap state) :=
  ⟨macroTarget_extend P, block_macroTarget_of_extend P⟩

/-- The index map of the example: micro variables `0` and `1` form the block of macro variable
`false`, and micro variable `2` forms the block of macro variable `true`. -/
def twoBlocks (k : Fin 3) : Bool := decide (k = 2)

/-- The aggregation of the example: macro variable `false` is `x₀ + x₁`, and macro variable `true`
is `x₂`. -/
def sumAggregation : BlockAggregation twoBlocks (fun _ ↦ ℤ) (fun _ ↦ ℤ) :=
  ⟨fun kbar y ↦ if h : kbar = true then y ⟨2, by simp [twoBlocks, h]⟩
    else y ⟨0, by simp [twoBlocks, Bool.eq_false_iff.mpr h]⟩ +
      y ⟨1, by simp [twoBlocks, Bool.eq_false_iff.mpr h]⟩⟩

/-- The block intervention of the example: raise `x₀` by `2` and leave `x₁` alone. -/
def raiseFirst (y : BlockState twoBlocks (fun _ ↦ ℤ) false) :
    BlockState twoBlocks (fun _ ↦ ℤ) false :=
  fun k ↦ if (k : Fin 3) = 0 then y k + 2 else y k

/-- **Sanity check.** The hypothesis of `block_macroTarget_of_extend` holds in a non-degenerate
case with two macro variables. Raising `x₀` by `2` attains the macro shift `x̄_false ↦ x̄_false + 2`
globally, and the other macro variable `x̄_true = x₂` is left alone. -/
theorem block_macroTarget_sanity :
    ∀ state : Fin 3 → ℤ, sumAggregation.toMap (extendBlock false raiseFirst state) =
      extendMacro false (· + 2) (sumAggregation.toMap state) :=
  macroTarget_extend sumAggregation fun y ↦ by
    simp only [sumAggregation, raiseFirst, Bool.false_eq_true, dite_false, Fin.reduceEq,
      ite_true, ite_false]
    ring

end Block

end ConstructiveAbstraction
