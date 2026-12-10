import LeanInterp.CompositionalAbstraction.Free.Theorem51
import Mathlib.Tactic.DeriveFintype

/-!
# A constructive abstraction that is not simple (Example 55)

Example 55 of Lorenz and Tull gives a constructive abstraction that does not extend to the
mechanisms. The paper draws both models as string diagrams. We read them as follows, which is the
reading under which the paper's claims hold.

* High level: an input `X`, and two variables `Y = a` and `Z = b` given by states (mechanisms with
  no parents).
* Low level: the same input `X`, the states `Y = a` and `Z = b`, and two further variables
  `Y₁ = c(X)` and `Z₁ = d(X)`.
* The partition is `X ↦ {X}`, `Y ↦ {Y, Y₁}`, `Z ↦ {Z, Z₁}`. The map `τ` is the identity on `X`
  and keeps the first wire of each cell: `τ_Y(y, y₁) = y`, `τ_Z(z₁, z) = z`.

The paper claims that this is a constructive abstraction, that it is not simple since
`X ∈ π(X) ∩ α(Y)`, and that `π^S(a)` cannot be defined, since it would be a state of `Y ⊗ Y₁`
"but no such state exists". We prove all three (`isConstructive`, `not_isSimple`, `no_state`).
The third holds for every diagram, normalised or not: a diagram into `Y₁` with no inputs would
need a box for the input `X`. So there are no box images at all (`isEmpty_boxMap`), and the
abstraction is not mechanism-level for any choice of structure category (`not_mechanismLevel`).
This shows that the hypothesis of Theorem 51 cannot be dropped.
-/

namespace CompositionalAbstraction.Free.Examples.NotSimple

open Relation

/-- The high-level variables. -/
inductive HV
  /-- The input `X`. -/
  | x
  /-- The state `Y = a`. -/
  | y
  /-- The state `Z = b`. -/
  | z
  deriving DecidableEq, Fintype

/-- The low-level variables. -/
inductive LV
  /-- The input `X`. -/
  | x
  /-- The state `Y = a`. -/
  | y
  /-- The variable `Y₁ = c(X)`. -/
  | y₁
  /-- The variable `Z₁ = d(X)`. -/
  | z₁
  /-- The state `Z = b`. -/
  | z
  deriving DecidableEq, Fintype

/-- The low-level parents: only `Y₁` and `Z₁` read `X`. -/
def LV.parents : LV → List LV
  | .y₁ | .z₁ => [.x]
  | _ => []

/-- An evaluation order of the low-level variables. -/
def LV.rank : LV → ℕ
  | .x => 0
  | _ => 1

/-- The high-level signature: `X` is the input, and `Y`, `Z` have no parents. Every variable is
an output. -/
abbrev high : OpenSignature where
  toCausalSignature := ⟨HV, fun _ ↦ [], fun V ↦ V = .x⟩
  acyclic := Subrelation.wf (r := fun _ _ ↦ False) (fun h ↦ absurd h.1 (List.not_mem_nil))
    ⟨fun _ ↦ ⟨_, fun _ h ↦ h.elim⟩⟩
  parents_input _ _ := rfl
  IsOutput _ := True

/-- The low-level signature, with every variable an output. -/
abbrev low : OpenSignature where
  toCausalSignature := ⟨LV, LV.parents, fun V ↦ V = .x⟩
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) LV.rank) ?_ (InvImage.wf _ wellFounded_lt)
    rintro Y X ⟨h, -⟩
    cases X <;> cases Y <;> simp_all [LV.parents, LV.rank, InvImage]
  parents_input := by rintro V rfl; rfl
  IsOutput _ := True

/-- The owner of each low-level variable. -/
def cell : LV → Option HV
  | .x => some .x
  | .y | .y₁ => some .y
  | .z | .z₁ => some .z

/-- The partition `X ↦ {X}`, `Y ↦ {Y, Y₁}`, `Z ↦ {Z, Z₁}`. -/
def part : Partition low high where
  cell := cell
  input_iff v := by cases v <;> simp [cell]
  output_of _ _ _ _ := trivial

/-! ## The partition is not simple, and `π^S(a)` does not exist -/

/-- **`X ∈ α(Y)`**: the input `X` reaches `Y₁ ∈ π(Y)`, and `π(Pa(Y))` is empty. -/
theorem x_mem_alpha_y : LV.x ∈ part.alpha .y := by
  refine ⟨.y₁, mem_cellSet_singleton.2 rfl, ReflTransGen.single ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨_, h, -⟩; exact List.not_mem_nil h
  · exact ⟨List.mem_singleton_self _, by simp⟩
  · rintro ⟨_, h, -⟩; exact List.not_mem_nil h

/-- **The partition is not simple** (Example 55): `X ∈ π(X) ∩ α(Y)`. -/
theorem not_isSimple : ¬ part.IsSimple := fun hs ↦
  Set.disjoint_left.1 (hs .y .x (by simp)) x_mem_alpha_y (mem_cellSet_singleton.2 rfl)

/-- The box `a` of `Y` has no inputs: `π(Pa(Y))` is empty, so `π^S(a)` would be a state. -/
theorem cells_parentSet_y : part.cells (high.parentSet .y) = ∅ := by
  ext v
  simp [cellSet, CausalSignature.parentSet]

/-- **Example 55: no state of `Y ⊗ Y₁` exists.** There is no diagram at all from
`π(Pa(Y)) = ∅` to `π(Y) = {Y, Y₁}` in the low-level signature, normalised or not. The input `X`
reaches `Y₁` while avoiding the empty set, and a diagram cannot compute an input (Lemma 66 (2),
`Diagram.isEmpty_of_input_reaches`). This is the paper's claim in full. -/
theorem no_state :
    IsEmpty (Diagram low.toCausalSignature (part.cells (high.parentSet .y)) (part.cells {.y})) :=
  Diagram.isEmpty_of_input_reaches (V := LV.x) rfl x_mem_alpha_y

/-- **`π^S(a)` cannot be defined** (Example 55, Remark 56): in particular there is no normalised
network diagram `π(Pa(Y)) → π(Y)`. -/
theorem no_boxImage :
    ¬ ∃ D : Diagram low.toCausalSignature (part.cells (high.parentSet .y)) (part.cells {.y}),
      D.IsNetwork ∧ D.IsNormalised := fun ⟨D, _⟩ ↦ no_state.false D

/-- **There are no box images at all**: a box map would send `a` to a state of `Y ⊗ Y₁`. -/
theorem isEmpty_boxMap : IsEmpty (BoxMap low.toCausalSignature high.toCausalSignature part.cell) :=
  ⟨fun F ↦ no_state.false (F .y (by simp))⟩

/-- No box images are normalised network diagrams, so no functor `π^S` is structurally
well-behaved (Definition 50), for any structure category. -/
theorem not_isNormalisedNetworkMap
    (F : BoxMap low.toCausalSignature high.toCausalSignature part.cell) :
    ¬ part.IsNormalisedNetworkMap F :=
  (isEmpty_boxMap.false F).elim

/-! ## The abstraction is constructive -/

section Models

variable (a b : ℕ) (c d : ℕ → ℕ)

/-- The low-level mechanisms: `Y = a`, `Z = b`, `Y₁ = c(X)`, `Z₁ = d(X)`. -/
def lowMech : ∀ V : LV, ¬ V = .x → (∀ _ : Fin (LV.parents V).length, ℕ) → ℕ
  | .y, _, _ => a
  | .z, _, _ => b
  | .y₁, _, p => c (p ⟨0, by simp [LV.parents]⟩)
  | .z₁, _, p => d (p ⟨0, by simp [LV.parents]⟩)
  | .x, h, _ => absurd rfl h

/-- The low-level model in `Type`, with values in `ℕ`. -/
abbrev ML : FreeCart.TypeModel low.toCausalSignature where
  Val _ := ℕ
  mech := lowMech a b c d

/-- The high-level mechanisms: `Y = a`, `Z = b`. -/
def highMech : ∀ V : HV, ¬ V = .x → (∀ _ : Fin 0, ℕ) → ℕ
  | .y, _, _ => a
  | .z, _, _ => b
  | .x, h, _ => absurd rfl h

/-- The high-level model in `Type`, with values in `ℕ`. -/
abbrev MH : FreeCart.TypeModel high.toCausalSignature where
  Val _ := ℕ
  mech := highMech a b

end Models

variable {a b : ℕ} {c d : ℕ → ℕ}

/-- The map `τ`: the identity on `X`, and the first wire of the cells of `Y` and `Z`. -/
def τ : Partition.TauMap part (ML a b c d) (MH a b)
  | .x, v => v ⟨.x, mem_cellSet_singleton.2 rfl⟩
  | .y, v => v ⟨.y, mem_cellSet_singleton.2 rfl⟩
  | .z, v => v ⟨.z, mem_cellSet_singleton.2 rfl⟩

/-- **The abstraction is constructive** (Example 55). If `Y` is not intervened on, neither is its
cell, so the low-level `Y` takes the value `a`, which is the high-level value of `Y`. -/
theorem isConstructive : part.IsConstructive (τ (a := a) (b := b) (c := c) (d := d)) := by
  intro T r hr X hX hXT
  cases X with
  | x => exact absurd rfl hX
  | y => exact hr .y (by simp) fun ⟨_, h, h'⟩ ↦ hXT (by cases h'; exact h)
  | z => exact hr .z (by simp) fun ⟨_, h, h'⟩ ↦ hXT (by cases h'; exact h)

/-- **The abstraction is not mechanism-level** in `Cart(S)`, `Markov(S)` or `CD(S)`: there are no
box images at all. -/
theorem not_mechanismLevel (k : Partition.StructureKind) :
    ¬ ∃ F, part.IsMechanismLevel k F (τ (a := a) (b := b) (c := c) (d := d)) :=
  fun ⟨F, _⟩ ↦ isEmpty_boxMap.false F

end CompositionalAbstraction.Free.Examples.NotSimple
