import Mathlib

/-!
# Relations form a compact closed copy-discard category (Lorenz and Tull, Appendix D)

Appendix D of Lorenz and Tull, "Causal and Compositional Abstraction", works in the category
`Rel` of sets and relations. Lemma 75 uses it as a **compact closed cd-category**: a copy-discard
category in which every object is its own dual. This file builds that structure on Mathlib's
`CategoryTheory.RelCat`, which has no monoidal structure of its own.

**Plain intuition.** A relation from `X` to `Y` says which outputs a process may give on each
input. It may give several outputs, or none. Composing relations chains the possible steps.
Two relations side by side relate pairs componentwise. Copying relates `x` to the pair `(x, x)`.
Discarding relates every value to the single point of the unit. The cup relates the point to
every pair `(x, x)`. The cap relates every pair `(x, x)` to the point.

## Main declarations

* `MonoidalCategory`, `SymmetricCategory` and `CopyDiscardCategory` instances on `RelCat`.
* An `ExactPairing X X` instance on every object: each object is its own dual.
* `@[simp]` lemmas for the underlying relation of every structure map.
* `rel_cap_symm`, `rel_cup_symm`, `rel_copy_cap`, `rel_frobenius`: the cup and the cap are
  symmetric and fit with copying.
* `rel_sharp_iff`: a deterministic, normalised state relates the point to exactly one value.
* `rel_point`, `rel_ext_of_points`: each value gives such a state, and these states tell
  morphisms apart.
* `rel_point_orthogonal`, `rel_point_orthogonal_eq`, `rel_point_inner_self`: distinct points
  are orthogonal, and a point paired with itself gives the identity scalar.
* `graphFunctor_deterministic`, `graphFunctor_map_discard`: a function gives a deterministic,
  normalised relation.

## Implementation notes

Objects of `RelCat` are types, but `RelCat` is a plain definition. Lean's newer definitional
equality checks then reject terms such as `X × Y` for `X : RelCat`. We follow Mathlib's own
`RelCat` file and turn off `backward.isDefEq.respectTransparency.types` here.

We write tensor objects used as types with the ascription `(X ⊗ Y : RelCat)`. Without it Lean
may read `⊗` in the cartesian monoidal structure of `Type u`. Every simp lemma speaks about an
arbitrary pair `p` through its projections `p.1` and `p.2`. We prove equalities of morphisms
with `hom_ext'`, which keeps the goals in that same form.
-/

set_option backward.isDefEq.respectTransparency.types false

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory ComonObj SetRel

universe u

namespace RelCat

open CategoryTheory.RelCat

/-! ## The monoidal structure -/

/-- The data of the monoidal structure. The product of `X` and `Y` is the type of pairs. Two
relations side by side relate pairs componentwise. The unit is a one-point type. The associator
and the unitors relate a tuple to its rebracketing. -/
instance instMonoidalStruct : MonoidalCategoryStruct RelCat.{u} where
  tensorObj X Y := X × Y
  whiskerLeft _ _ _ g := .ofRel {(p, q) | p.1 = q.1 ∧ p.2 ~[g.rel] q.2}
  whiskerRight f _ := .ofRel {(p, q) | p.1 ~[f.rel] q.1 ∧ p.2 = q.2}
  tensorHom f g := .ofRel {(p, q) | p.1 ~[f.rel] q.1 ∧ p.2 ~[g.rel] q.2}
  tensorUnit := PUnit
  associator X Y Z :=
    { hom := .ofRel {(p, q) | p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2}
      inv := .ofRel {(p, q) | p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2}
      hom_inv_id := by ext ⟨p, q⟩; simp [Prod.ext_iff, and_assoc]
      inv_hom_id := by ext ⟨p, q⟩; simp [Prod.ext_iff] }
  leftUnitor X :=
    { hom := .ofRel {(p, x) | p.2 = x}
      inv := .ofRel {(x, p) | x = p.2}
      hom_inv_id := by ext ⟨p, q⟩; simp [Prod.ext_iff]
      inv_hom_id := by ext ⟨p, q⟩; simp }
  rightUnitor X :=
    { hom := .ofRel {(p, x) | p.1 = x}
      inv := .ofRel {(x, p) | x = p.1}
      hom_inv_id := by ext ⟨p, q⟩; simp [Prod.ext_iff]
      inv_hom_id := by ext ⟨p, q⟩; simp }

variable {X Y Z X₁ X₂ Y₁ Y₂ : RelCat.{u}}

/-- Two morphisms are equal when they relate the same pairs. -/
theorem hom_ext' {f g : X ⟶ Y} (h : ∀ x y, x ~[f.rel] y ↔ x ~[g.rel] y) : f = g :=
  Hom.ext _ _ (Set.ext fun ⟨x, y⟩ ↦ h x y)

/-- Equal morphisms relate the same pairs. -/
theorem rel_iff_of_eq {f g : X ⟶ Y} (h : f = g) (x : X) (y : Y) :
    x ~[f.rel] y ↔ x ~[g.rel] y := by
  rw [h]

/-- The identity relates each value to itself. -/
@[simp] theorem id_rel (x y : X) : x ~[(𝟙 X : X ⟶ X).rel] y ↔ x = y := .rfl

/-- A composite relates `x` to `z` when some middle value links them. -/
@[simp] theorem comp_rel (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (z : Z) :
    x ~[(f ≫ g).rel] z ↔ ∃ y, x ~[f.rel] y ∧ y ~[g.rel] z := .rfl

/-- Two relations side by side relate pairs componentwise. -/
@[simp] theorem tensorHom_rel (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (p : (X₁ ⊗ X₂ : RelCat))
    (q : (Y₁ ⊗ Y₂ : RelCat)) : p ~[(f ⊗ₘ g).rel] q ↔ p.1 ~[f.rel] q.1 ∧ p.2 ~[g.rel] q.2 :=
  .rfl

/-- Whiskering on the left keeps the first value and relates the second. -/
@[simp] theorem whiskerLeft_rel (g : Y₁ ⟶ Y₂) (p : (X ⊗ Y₁ : RelCat)) (q : (X ⊗ Y₂ : RelCat)) :
    p ~[(X ◁ g).rel] q ↔ p.1 = q.1 ∧ p.2 ~[g.rel] q.2 := .rfl

/-- Whiskering on the right relates the first value and keeps the second. -/
@[simp] theorem whiskerRight_rel (f : X₁ ⟶ X₂) (p : (X₁ ⊗ Y : RelCat))
    (q : (X₂ ⊗ Y : RelCat)) : p ~[(f ▷ Y).rel] q ↔ p.1 ~[f.rel] q.1 ∧ p.2 = q.2 := .rfl

/-- The associator relates a triple to its rebracketing. -/
@[simp] theorem associator_hom_rel (p : ((X ⊗ Y) ⊗ Z : RelCat)) (q : (X ⊗ Y ⊗ Z : RelCat)) :
    p ~[(α_ X Y Z).hom.rel] q ↔ p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2 := .rfl

/-- The inverse associator relates a triple to its rebracketing the other way. -/
@[simp] theorem associator_inv_rel (p : (X ⊗ Y ⊗ Z : RelCat)) (q : ((X ⊗ Y) ⊗ Z : RelCat)) :
    p ~[(α_ X Y Z).inv.rel] q ↔ p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2 := .rfl

/-- The left unitor drops the point. -/
@[simp] theorem leftUnitor_hom_rel (p : (𝟙_ RelCat ⊗ X : RelCat)) (x : X) :
    p ~[(λ_ X).hom.rel] x ↔ p.2 = x := .rfl

/-- The inverse left unitor pairs a value with the point. -/
@[simp] theorem leftUnitor_inv_rel (x : X) (p : (𝟙_ RelCat ⊗ X : RelCat)) :
    x ~[(λ_ X).inv.rel] p ↔ x = p.2 := .rfl

/-- The right unitor drops the point. -/
@[simp] theorem rightUnitor_hom_rel (p : (X ⊗ 𝟙_ RelCat : RelCat)) (x : X) :
    p ~[(ρ_ X).hom.rel] x ↔ p.1 = x := .rfl

/-- The inverse right unitor pairs a value with the point. -/
@[simp] theorem rightUnitor_inv_rel (x : X) (p : (X ⊗ 𝟙_ RelCat : RelCat)) :
    x ~[(ρ_ X).inv.rel] p ↔ x = p.1 := .rfl

/-- Two pairs are equal when their components are equal. -/
@[simp] theorem tensor_eq_iff (p q : (X ⊗ Y : RelCat)) : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 :=
  Prod.ext_iff

/-- A pair exists when its two components exist. -/
@[simp] theorem exists_tensor {P : (X ⊗ Y : RelCat) → Prop} :
    (∃ p : (X ⊗ Y : RelCat), P p) ↔ ∃ (a : X) (b : Y), P (a, b) :=
  Prod.exists

/-- **Relations form a monoidal category.** Each coherence law holds because both sides relate
the same tuples. -/
instance instMonoidal : MonoidalCategory RelCat.{u} where
  tensorHom_def f g := hom_ext' fun p q ↦ by simp
  id_tensorHom_id X Y := hom_ext' fun p q ↦ by simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext' fun p q ↦ by simp; aesop
  whiskerLeft_id X Y := hom_ext' fun p q ↦ by simp
  id_whiskerRight X Y := hom_ext' fun p q ↦ by simp
  associator_naturality f₁ f₂ f₃ := hom_ext' fun p q ↦ by simp; aesop
  leftUnitor_naturality f := hom_ext' fun p q ↦ by simp
  rightUnitor_naturality f := hom_ext' fun p q ↦ by simp
  pentagon W X Y Z := hom_ext' fun p q ↦ by simp
  triangle X Y := hom_ext' fun p q ↦ by simp

/-- Any two values of the unit are equal. -/
@[simp] theorem unit_eq (a b : 𝟙_ RelCat.{u}) : a = b ↔ True := iff_true_intro rfl

/-- A value of the unit exists exactly when the point does the job. -/
@[simp] theorem exists_unit {P : 𝟙_ RelCat.{u} → Prop} :
    (∃ a : 𝟙_ RelCat.{u}, P a) ↔ P PUnit.unit :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨_, h⟩⟩

/-! ## Swapping wires -/

/-- The swap of a pair, as an isomorphism of relations. It relates `(x, y)` to `(y, x)`. -/
def braidIso (X Y : RelCat.{u}) : (X ⊗ Y : RelCat) ≅ Y ⊗ X where
  hom := .ofRel {(p, q) | p.1 = q.2 ∧ p.2 = q.1}
  inv := .ofRel {(p, q) | p.1 = q.2 ∧ p.2 = q.1}
  hom_inv_id := hom_ext' fun p q ↦ by simp
  inv_hom_id := hom_ext' fun p q ↦ by simp

/-- The swap relates a pair to its swapped pair. -/
@[simp] theorem braidIso_hom_rel (p : (X ⊗ Y : RelCat)) (q : (Y ⊗ X : RelCat)) :
    p ~[(braidIso X Y).hom.rel] q ↔ p.1 = q.2 ∧ p.2 = q.1 := .rfl

/-- The inverse swap relates a pair to its swapped pair. -/
@[simp] theorem braidIso_inv_rel (p : (Y ⊗ X : RelCat)) (q : (X ⊗ Y : RelCat)) :
    p ~[(braidIso X Y).inv.rel] q ↔ p.1 = q.2 ∧ p.2 = q.1 := .rfl

/-- **Relations form a symmetric monoidal category.** The braiding swaps the two values of a
pair, and swapping twice changes nothing. -/
instance instSymmetric : SymmetricCategory RelCat.{u} where
  braiding := braidIso
  braiding_naturality_right X _ _ f := hom_ext' fun p q ↦ by simp
  braiding_naturality_left f Z := hom_ext' fun p q ↦ by simp; aesop
  hexagon_forward X Y Z := hom_ext' fun p q ↦ by simp; aesop
  hexagon_reverse X Y Z := hom_ext' fun p q ↦ by simp; aesop
  symmetry X Y := hom_ext' fun p q ↦ by simp

/-- The braiding relates a pair to its swapped pair. -/
@[simp] theorem braiding_hom_rel (p : (X ⊗ Y : RelCat)) (q : (Y ⊗ X : RelCat)) :
    p ~[(β_ X Y).hom.rel] q ↔ p.1 = q.2 ∧ p.2 = q.1 := .rfl

/-- The inverse braiding relates a pair to its swapped pair. -/
@[simp] theorem braiding_inv_rel (p : (Y ⊗ X : RelCat)) (q : (X ⊗ Y : RelCat)) :
    p ~[(β_ X Y).inv.rel] q ↔ p.1 = q.2 ∧ p.2 = q.1 := .rfl

/-! ## Copying and discarding -/

/-- The copy relation: `x` goes to the pair `(x, x)`. -/
def copyRel (X : RelCat.{u}) : X ⟶ (X ⊗ X : RelCat) := .ofRel {(x, p) | p.1 = x ∧ p.2 = x}

/-- The discard relation: every value goes to the point. -/
def discardRel (X : RelCat.{u}) : X ⟶ 𝟙_ RelCat := .ofRel Set.univ

/-- Copying relates `x` exactly to the pair `(x, x)`. -/
@[simp] theorem copyRel_rel (x : X) (p : (X ⊗ X : RelCat)) :
    x ~[(copyRel X).rel] p ↔ p.1 = x ∧ p.2 = x := .rfl

/-- Discarding relates every value to the point. -/
@[simp] theorem discardRel_rel (x : X) (a : 𝟙_ RelCat) : x ~[(discardRel X).rel] a ↔ True :=
  .rfl

/-- **Copying and discarding** make every object a comonoid. We give this structure only through
the copy-discard instance below, so that instance search finds one path to it. -/
abbrev copyDiscardComon (X : RelCat.{u}) : ComonObj X where
  counit := discardRel X
  comul := copyRel X
  counit_comul := hom_ext' fun x p ↦ by simp [eq_comm]
  comul_counit := hom_ext' fun x p ↦ by simp [eq_comm]
  comul_assoc := hom_ext' fun x p ↦ by simp [eq_comm]

section

attribute [local instance] copyDiscardComon

/-- Copying through the comonoid structure, before the copy-discard instance exists. -/
theorem copy_rel_aux (x : X) (p : (X ⊗ X : RelCat)) :
    x ~[Δ[X].rel] p ↔ p.1 = x ∧ p.2 = x := .rfl

/-- Discarding through the comonoid structure, before the copy-discard instance exists. -/
theorem discard_rel_aux (x : X) (a : 𝟙_ RelCat) : x ~[ε[X].rel] a ↔ True := .rfl

/-- **Relations form a copy-discard category.** Copying is commutative. Copying or discarding a
pair copies or discards each part. -/
instance instCopyDiscard : CopyDiscardCategory RelCat.{u} where
  comonObj := copyDiscardComon
  isCommComonObj X := ⟨hom_ext' fun x p ↦ by simp [copy_rel_aux]; aesop⟩
  copy_tensor X Y := hom_ext' fun x p ↦ by simp [copy_rel_aux, tensorμ]; aesop
  discard_tensor X Y := hom_ext' fun x p ↦ by simp [discard_rel_aux]
  copy_unit := hom_ext' fun x p ↦ by simp [copy_rel_aux]
  discard_unit := hom_ext' fun x p ↦ by simp [discard_rel_aux]

end

/-- Copying relates `x` exactly to the pair `(x, x)`. -/
@[simp] theorem copy_rel (x : X) (p : (X ⊗ X : RelCat)) :
    x ~[Δ[X].rel] p ↔ p.1 = x ∧ p.2 = x := .rfl

/-- Discarding relates every value to the point. -/
@[simp] theorem discard_rel (x : X) (a : 𝟙_ RelCat) : x ~[ε[X].rel] a ↔ True := .rfl

/-! ## Cups and caps -/

/-- **Every object is its own dual.** The cup `η_ X X` relates the point to every pair `(x, x)`.
The cap `ε_ X X` relates every pair `(x, x)` to the point. The snake equations hold because
both sides relate `x` only to itself. -/
instance instExactPairing (X : RelCat.{u}) : ExactPairing X X where
  coevaluation' := .ofRel {(_, p) | p.1 = p.2}
  evaluation' := .ofRel {(p, _) | p.1 = p.2}
  coevaluation_evaluation' := hom_ext' fun x y ↦ by simp
  evaluation_coevaluation' := hom_ext' fun x y ↦ by simp

/-- The cup relates the point to every pair `(x, x)`. -/
@[simp] theorem coevaluation_rel (a : 𝟙_ RelCat) (p : (X ⊗ X : RelCat)) :
    a ~[(η_ X X).rel] p ↔ p.1 = p.2 := .rfl

/-- The cap relates every pair `(x, x)` to the point. -/
@[simp] theorem evaluation_rel (p : (X ⊗ X : RelCat)) (a : 𝟙_ RelCat) :
    p ~[(ε_ X X).rel] a ↔ p.1 = p.2 := .rfl

/-- A function, sent into relations by `graphFunctor`, relates `a` exactly to `f a`. -/
@[simp] theorem graphFunctor_map_rel_iff {A B : Type u} (f : A ⟶ B) (a : graphFunctor.obj A)
    (b : graphFunctor.obj B) : a ~[(graphFunctor.map f).rel] b ↔ f a = b := .rfl

end RelCat

open RelCat

/-! ## Cups, caps and copying -/

/-- The cap does not care about the order of its two inputs. -/
theorem rel_cap_symm (X : RelCat.{u}) : (β_ X X).hom ≫ ε_ X X = ε_ X X :=
  hom_ext' fun p a ↦ by simp [eq_comm]

/-- The cup does not care about the order of its two outputs. -/
theorem rel_cup_symm (X : RelCat.{u}) : η_ X X ≫ (β_ X X).hom = η_ X X :=
  hom_ext' fun a p ↦ by simp [eq_comm]

/-- Copying and then applying the cap is discarding. -/
theorem rel_copy_cap (X : RelCat.{u}) : Δ[X] ≫ ε_ X X = ε[X] :=
  hom_ext' fun x a ↦ by simp

/-- The Frobenius law for the cap and copying: capping the first two of three copies, or the
last two, gives the same relation. -/
theorem rel_frobenius (X : RelCat.{u}) :
    (X ◁ Δ[X]) ≫ (α_ X X X).inv ≫ (ε_ X X ▷ X) ≫ (λ_ X).hom =
      (Δ[X] ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ ε_ X X) ≫ (ρ_ X).hom :=
  hom_ext' fun p x ↦ by simp; aesop

/-! ## Sharp states are points -/

/-- **Sharp states of `Rel`.** A state is deterministic and normalised exactly when it relates
the point to one value and no other. -/
theorem rel_sharp_iff {X : RelCat.{u}} (s : 𝟙_ RelCat.{u} ⟶ X) :
    (Deterministic s ∧ s ≫ ε[X] = 𝟙 _) ↔
      ∃ x, ∀ y, (PUnit.unit : 𝟙_ RelCat.{u}) ~[s.rel] y ↔ y = x := by
  constructor
  · rintro ⟨hdet, hnorm⟩
    have hex := rel_iff_of_eq hnorm PUnit.unit PUnit.unit
    simp only [comp_rel, discard_rel, id_rel, and_true, iff_true] at hex
    obtain ⟨x, hx⟩ := hex
    refine ⟨x, fun y ↦ ⟨fun hy ↦ ?_, fun h ↦ h ▸ hx⟩⟩
    have hcopy := rel_iff_of_eq (IsComonHom.hom_comul s) PUnit.unit (y, x)
    simp only [comp_rel, copy_rel, tensorHom_rel, exists_tensor, exists_unit, unit_eq,
      true_and] at hcopy
    obtain ⟨z, -, rfl, rfl⟩ := hcopy.2 ⟨hy, hx⟩
    rfl
  · rintro ⟨x, hx⟩
    have hx' : ∀ (a : 𝟙_ RelCat.{u}) y, a ~[s.rel] y ↔ y = x := fun _ y ↦ hx y
    refine ⟨⟨hom_ext' fun a b ↦ ?_, hom_ext' fun a p ↦ ?_⟩, hom_ext' fun a b ↦ ?_⟩
    · simp [hx']
    · simp [hx']
    · simp [hx']

/-- The **point state** at `x`: it relates the point to `x` and to nothing else. -/
def rel_point {X : RelCat.{u}} (x : X) : 𝟙_ RelCat.{u} ⟶ X :=
  .ofRel {(_, y) | y = x}

/-- The point state at `x` relates the point exactly to `x`. -/
@[simp] theorem rel_point_rel {X : RelCat.{u}} (x : X)
    (a : 𝟙_ RelCat.{u}) (y : X) : a ~[(rel_point x).rel] y ↔ y = x := .rfl

/-- A point state is deterministic and normalised, by `rel_sharp_iff`. -/
theorem rel_point_sharp {X : RelCat.{u}} (x : X) :
    Deterministic (rel_point x) ∧ rel_point x ≫ ε[X] = 𝟙 _ :=
  (rel_sharp_iff _).2 ⟨x, fun _ ↦ .rfl⟩

/-- A point state is deterministic. -/
instance rel_point_deterministic {X : RelCat.{u}} (x : X) :
    Deterministic (rel_point x) :=
  (rel_point_sharp x).1

/-- A point state is normalised: discarding it leaves the empty diagram. -/
theorem rel_point_discard {X : RelCat.{u}} (x : X) :
    rel_point x ≫ ε[X] = 𝟙 _ :=
  (rel_point_sharp x).2

/-- **Enough points.** Two morphisms that agree on every point state are equal. -/
theorem rel_ext_of_points {X Y : RelCat.{u}} (f g : X ⟶ Y)
    (h : ∀ x : X, rel_point x ≫ f = rel_point x ≫ g) : f = g :=
  hom_ext' fun x y ↦ by simpa using rel_iff_of_eq (h x) PUnit.unit y

/-! ## Distinct points are orthogonal -/

/-- Pairing the points `y` and `x` and then capping gives the empty relation when `x ≠ y`. -/
theorem rel_point_orthogonal {X : RelCat.{u}} {x y : X} (h : x ≠ y) :
    (rel_point y ≫ (ρ_ X).inv ≫ (X ◁ rel_point x) ≫ ε_ X X).rel = ∅ := by
  have hempty : rel_point y ≫ (ρ_ X).inv ≫ (X ◁ rel_point x) ≫ ε_ X X = .ofRel ∅ :=
    hom_ext' fun a b ↦ by simp [Ne.symm h]
  exact congrArg Hom.rel hempty

/-- Any two such scalars with distinct arguments are equal: both are the empty relation. -/
theorem rel_point_orthogonal_eq {X X' : RelCat.{u}} {x y : X} {x' y' : X'}
    (h : x ≠ y) (h' : x' ≠ y') :
    rel_point y ≫ (ρ_ X).inv ≫ (X ◁ rel_point x) ≫ ε_ X X =
      rel_point y' ≫ (ρ_ X').inv ≫ (X' ◁ rel_point x') ≫ ε_ X' X' :=
  Hom.ext _ _ ((rel_point_orthogonal h).trans (rel_point_orthogonal h').symm)

/-- Pairing a point with itself and then capping gives the identity scalar. -/
theorem rel_point_inner_self {X : RelCat.{u}} (x : X) :
    rel_point x ≫ (ρ_ X).inv ≫ (X ◁ rel_point x) ≫ ε_ X X = 𝟙 (𝟙_ RelCat) :=
  hom_ext' fun a b ↦ by simp

/-! ## Functions are deterministic -/

/-- The graph of a function is a deterministic relation. -/
instance graphFunctor_deterministic {A B : Type u} (f : A ⟶ B) :
    Deterministic (graphFunctor.map f) where
  hom_counit := hom_ext' fun a b ↦ by simp [-CategoryTheory.RelCat.rel_graphFunctor_map]
  hom_comul := hom_ext' fun a p ↦ by simp [-CategoryTheory.RelCat.rel_graphFunctor_map]; aesop

/-- The graph of a function is normalised: discarding its output is discarding its input. -/
theorem graphFunctor_map_discard {A B : Type u} (f : A ⟶ B) :
    graphFunctor.map f ≫ ε[_] = ε[_] :=
  Deterministic.discard_natural _

end CompositionalAbstraction
