import LeanInterp.CompositionalAbstraction.Abstraction

/-!
# A toy downward abstraction in the category of functions

This file illustrates Definitions 8, 14 and 15 on the smallest interesting example. It is a sanity
check, not a result of the paper.

Both models answer a single query `io : in → out`.

* The **low-level** model reads two bits and counts how many are `true` (a value in `Fin 3`).
* The **high-level** model reads two bits and returns their conjunction (a `Bool`).

The abstraction keeps the inputs as they are (`τ_in = id`) and reads a count as "both bits are on"
(`τ_out c = (c = 2)`). Consistency (Equation (15)) says that counting and then asking "is the
count 2?" is the same as taking the conjunction. Both `τ` maps are surjective, so they are epic in
`Type`.
-/

namespace CompositionalAbstraction.Examples.Toy

open CategoryTheory

/-- The two query types of an input-output signature. -/
inductive IOType
  /-- The inputs of the model. -/
  | input
  /-- The outputs of the model. -/
  | output

/-- The **input-output signature**: one query `io : in → out` and nothing else. -/
def ioSignature : QuerySignature where
  Ty := IOType
  Query X Y := match X, Y with
    | .input, .output => Unit
    | _, _ => Empty

/-- Count how many of two bits are `true`. -/
def countTrue (b : Bool × Bool) : Fin 3 :=
  ⟨b.1.toNat + b.2.toNat, by cases b.1 <;> cases b.2 <;> decide⟩

/-- The low-level model: inputs are two bits, outputs are counts, and `io` counts. -/
def lowModel : QueryModel ioSignature (Type) where
  obj
    | .input => Bool × Bool
    | .output => Fin 3
  sem {X Y} q := match X, Y, q with
    | .input, .output, _ => TypeCat.ofHom countTrue

/-- The high-level model: inputs are two bits, outputs are bits, and `io` is conjunction. -/
def highModel : QueryModel ioSignature (Type) where
  obj
    | .input => Bool × Bool
    | .output => Bool
  sem {X Y} q := match X, Y, q with
    | .input, .output, _ => TypeCat.ofHom fun b ↦ b.1 && b.2

/-- The abstraction maps: identity on inputs, "is the count 2?" on outputs. -/
def tauMap : ∀ X : IOType, lowModel.obj X ⟶ highModel.obj X
  | .input => 𝟙 _
  | .output => TypeCat.ofHom fun c : Fin 3 ↦ decide (c = 2)

/-- Both abstraction maps are surjective, hence epic. -/
theorem tauMap_epi (X : IOType) : Epi (tauMap X) := by
  rw [types_epi_iff]
  cases X with
  | input => exact Function.surjective_id
  | output =>
    intro b
    cases b
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩

/-- **A downward abstraction (Definition 15).** The type alignment is `tauMap`, the query map
sends `io` to `io`, and consistency is the identity `(count = 2) ↔ (b₁ ∧ b₂)`. -/
def countAbstractsAnd : DownwardAbstraction lowModel highModel where
  typeMap X := X
  tau := tauMap
  tau_epi := tauMap_epi
  tau_deterministic _ := inferInstance
  queryMap {X Y} q := match X, Y, q with
    | .input, .output, _ => ()
  consistent {X Y} q := by
    match X, Y, q with
    | .input, .output, _ =>
      ext ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> rfl

/-- The same data as a natural transformation `⟦π -⟧_L ⟶ ⟦-⟧_H` out of the free category of
queries. Its component at the output type is "is the count 2?". -/
example : countAbstractsAnd.natTrans.app IOType.output = tauMap .output := rfl

/-- A non-example: reading a count as "at least one bit is on" (`c ≠ 0`) is **not** consistent
with conjunction, since one bit on gives count `1`, read as `true`, while the conjunction is
`false`. -/
example : ¬ (TypeCat.ofHom countTrue ≫ TypeCat.ofHom (fun c : Fin 3 ↦ decide (c ≠ 0)) =
    (𝟙 (Bool × Bool) ≫ TypeCat.ofHom (fun b : Bool × Bool ↦ b.1 && b.2))) := by
  intro h
  have := congrArg (fun f ↦ f (true, false)) h
  simp [countTrue] at this

end CompositionalAbstraction.Examples.Toy
