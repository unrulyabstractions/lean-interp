import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Lenses (Cruttwell, Gavranović, Ghani, Wilson and Zanasi, Section 2.2)

A **lens** is a map with a forward part and a backward part. The forward part `get : A → B`
computes a value. The backward part `put : A × B' → A'` takes the input `A` and a change `B'` of
the output, and returns a change `A'` of the input. Information flows both ways, as in
backpropagation.

* `Lens C`: the objects, pairs `(A, A')` of objects of a cartesian category `C`.
* `Lens.Hom`: a lens `(get, put)` (Definition 2.4).
* `Lens.instCategory`: `Lens C` is a category. Composition runs the forward parts in order and
  the backward parts in the opposite order.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace LeanInterp.GradientLearning

universe v u

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- **Objects of `Lens C`** (Definition 2.4): a pair `(A, A')`. We call `A` the forward object
and `A'` the backward object. -/
structure Lens where
  /-- The forward object `A`. -/
  fwd : C
  /-- The backward object `A'`. -/
  bwd : C

namespace Lens

variable {C}

/-- **Morphism of lenses** from `(A, A')` to `(B, B')` (Definition 2.4). -/
@[ext]
structure Hom (X Y : Lens C) where
  /-- The forward part `get : A → B`. -/
  get : X.fwd ⟶ Y.fwd
  /-- The backward part `put : A × B' → A'`. -/
  put : X.fwd ⊗ Y.bwd ⟶ X.bwd

/-- The identity lens `(1_A, π₁)`. -/
def Hom.id (X : Lens C) : Hom X X where
  get := 𝟙 _
  put := snd _ _

/-- **Composition of lenses** (Definition 2.4): `get = f ; g` and
`put = ⟨π₀, ⟨π₀ ; f, π₁⟩ ; g*⟩ ; f*`. -/
def Hom.comp {X Y Z : Lens C} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  get := f.get ≫ g.get
  put := lift (fst _ _) (lift (fst _ _ ≫ f.get) (snd _ _) ≫ g.put) ≫ f.put

/-- **`Lens C` is a category** (Definition 2.4). -/
instance instCategory : Category (Lens C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by
    ext
    · simp [Hom.id, Hom.comp]
    · simp [Hom.id, Hom.comp, lift_fst_snd]
  comp_id f := by
    ext
    · simp [Hom.id, Hom.comp]
    · simp [Hom.id, Hom.comp, lift_fst_snd]
  assoc f g h := by
    ext
    · simp [Hom.comp]
    · simp only [Hom.comp, Category.assoc]
      rw [← Category.assoc]
      refine congrArg (· ≫ f.put) ?_
      ext
      · simp
      · simp only [comp_lift, lift_fst, lift_snd]
        simp only [← Category.assoc]
        refine congrArg (· ≫ g.put) ?_
        ext
        · simp
        · simp only [comp_lift, lift_snd, ← Category.assoc, lift_fst]

/-- Two lenses are equal when their forward and backward parts are. -/
@[ext] theorem hom_ext {X Y : Lens C} {f g : X ⟶ Y} (h₁ : f.get = g.get) (h₂ : f.put = g.put) :
    f = g := Hom.ext h₁ h₂

/-- The forward part of the identity lens is the identity. -/
@[simp] theorem id_get (X : Lens C) : (𝟙 X : X ⟶ X).get = 𝟙 _ := rfl

/-- The backward part of the identity lens forgets the forward input and returns the cotangent. -/
@[simp] theorem id_put (X : Lens C) : (𝟙 X : X ⟶ X).put = snd _ _ := rfl

/-- The forward part of a composite is the composite of the forward parts. -/
@[simp] theorem comp_get {X Y Z : Lens C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).get = f.get ≫ g.get := rfl

/-- The backward part of a composite (Cruttwell et al., Definition 2.4): run the first lens
forward, apply the second lens's backward part, then the first lens's. -/
theorem comp_put {X Y Z : Lens C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).put = lift (fst _ _) (lift (fst _ _ ≫ f.get) (snd _ _) ≫ g.put) ≫ f.put := rfl

/-- **An isomorphism of lenses from two isomorphisms** of the forward and backward objects. The
forward part is `e₁` and the backward part forgets `A` and applies `e₂⁻¹`. -/
def isoOfIsos {A A' B B' : C} (e₁ : A ≅ B) (e₂ : A' ≅ B') :
    (⟨A, A'⟩ : Lens C) ≅ ⟨B, B'⟩ where
  hom := ⟨e₁.hom, snd _ _ ≫ e₂.inv⟩
  inv := ⟨e₁.inv, snd _ _ ≫ e₂.hom⟩
  hom_inv_id := by
    ext
    · simp
    · simp [comp_put]
  inv_hom_id := by
    ext
    · simp
    · simp [comp_put]

end Lens

end LeanInterp.GradientLearning
