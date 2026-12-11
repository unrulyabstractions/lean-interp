import LeanInterp.FunctorialDynamics.Convergence

/-!
# Subobjects in `Type`

Wang, *Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes*
(arXiv 2607.17455), supporting lemmas for Example 3.18.

In the category of types a subobject of `Y` is a subset, and a morphism `A ⟶ Y` factors through
it exactly when every value lies in the subset. This file proves that dictionary for Mathlib's
`Subobject`, so that the categorical convergence of `Convergence.lean` can be read pointwise.

* `Mem P y`: the point `y` lies in the subobject `P`, meaning that the point `PUnit ⟶ Y` at `y`
  factors through `P`.
* `factors_iff_forall_mem`: a morphism factors through `P` when each of its values lies in `P`.
* `setSub T`: the subobject of a subset `T`, and `mem_setSub`, `setSub_le_iff`.
-/

namespace LeanInterp.FunctorialDynamics

open CategoryTheory

universe u

namespace TypeSubobject

variable {Y : Type u}

/-- The point `y : Y` as a morphism out of the one-point type. -/
def pt (y : Y) : PUnit.{u + 1} ⟶ Y := TypeCat.ofHom fun _ => y

/-- **Membership in a subobject of a type.** The point `y` lies in `P` when the point `y`
factors through `P`. -/
def Mem (P : Subobject Y) (y : Y) : Prop := P.Factors (pt y)

/-- **A morphism factors through a subobject exactly when all its values lie in it.** -/
theorem factors_iff_forall_mem {A : Type u} (P : Subobject Y) (g : A ⟶ Y) :
    P.Factors g ↔ ∀ a, Mem P (g a) := by
  constructor
  · intro h a
    have := Subobject.factors_of_factors_right (pt a) h
    exact this
  · intro h
    let u : A ⟶ (P : Type u) :=
      TypeCat.ofHom fun a => (P.factorThru (pt (g a)) (h a)) PUnit.unit
    have hu : u ≫ P.arrow = g := by
      ext a
      exact ConcreteCategory.congr_hom (P.factorThru_arrow (pt (g a)) (h a)) PUnit.unit
    exact hu ▸ Subobject.factors_comp_arrow u

/-- Membership is monotone in the subobject. -/
theorem Mem.mono {P Q : Subobject Y} (h : P ≤ Q) {y : Y} (hy : Mem P y) : Mem Q y :=
  Subobject.factors_of_le _ h hy

/-- **Membership in `Subobject.mk f`** for an injective `f : T → Y`: the points in the image. -/
theorem mem_mk_iff {T : Type u} (f : T ⟶ Y) [Mono f] (y : Y) :
    Mem (Subobject.mk f) y ↔ ∃ t, f t = y := by
  rw [Mem, Subobject.mk_factors_iff]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h PUnit.unit, ConcreteCategory.congr_hom hh PUnit.unit⟩
  · rintro ⟨t, rfl⟩
    exact ⟨pt t, rfl⟩

/-- The inclusion of a subset is a monomorphism of types. -/
instance mono_subtypeVal (T : Set Y) : Mono (TypeCat.ofHom (Subtype.val : T → Y)) :=
  (mono_iff_injective _).2 Subtype.val_injective

/-- **The subobject of a subset** `T ⊆ Y`: the inclusion `T ↪ Y`. -/
def setSub (T : Set Y) : Subobject Y :=
  Subobject.mk (TypeCat.ofHom (Subtype.val : T → Y))

/-- A point lies in the subobject of a subset exactly when it lies in the subset. -/
theorem mem_setSub (T : Set Y) (y : Y) : Mem (setSub T) y ↔ y ∈ T := by
  rw [setSub, mem_mk_iff]
  exact ⟨fun ⟨t, ht⟩ => ht ▸ t.property, fun h => ⟨⟨y, h⟩, rfl⟩⟩

/-- **Order of subset subobjects.** A subobject `setSub T` lies below `P` exactly when every point
of `T` lies in `P`. -/
theorem setSub_le_iff (T : Set Y) (P : Subobject Y) :
    setSub T ≤ P ↔ ∀ y ∈ T, Mem P y := by
  constructor
  · intro h y hy
    exact Mem.mono h ((mem_setSub T y).2 hy)
  · intro h
    refine Subobject.le_of_factors ?_
    refine (factors_iff_forall_mem P _).2 fun a => h _ ?_
    exact (mem_setSub T _).1
      ((factors_iff_forall_mem (setSub T) (setSub T).arrow).1 (Subobject.factors_self _) a)

end TypeSubobject

/-- **An invariant state in `Type` from a compatible family of points.** If the points `ξ s`
satisfy `X α (ξ s) = ξ t` for every evolution, they form an invariant subsystem on the one-point
type. This is the trajectory of a state when `S` has an initial object (Example 3.4 of
Wang). -/
def pointInvariant {S : Type*} [Category S] {X : S ⥤ Type u} (ξ : ∀ s, X.obj s)
    (h : ∀ {s t : S} (α : s ⟶ t), X.map α (ξ s) = ξ t) : InvariantSubsystem X where
  obj := PUnit.{u + 1}
  incl :=
    { app := fun s => TypeSubobject.pt (ξ s)
      naturality := fun _ _ α => by
        ext
        exact (h α).symm }
  mono := fun _ => (mono_iff_injective _).2 fun (a b : PUnit) _ => by cases a; cases b; rfl

end LeanInterp.FunctorialDynamics
