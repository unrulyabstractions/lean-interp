import LeanInterp.CategoricalCybernetics.Para

/-!
# The laws of `Para`, and its 1-categorical quotient
(Capucci, Gavranović, Hedges and Rischel, Section 2, Definition 2 and Remark 3)

For a non-strict monoidal category `M`, composition in `Para(C)` is associative and unital only up
to an isomorphism of parameters. Such an isomorphism is an invertible 2-cell. We prove the
laws up to this relation, and form the quotient, a genuine category.

* `ParaHom.Equiv`: equality up to an isomorphism of parameters (an invertible 2-cell).
* `ParaHom.comp_assoc`, `ParaHom.id_comp`, `ParaHom.comp_id`: the category laws up to `Equiv`.
* `ParaHom.comp_congr`: composition respects `Equiv`.
* `ParaHom.reparam_comp`: reparametrising two cells and composing equals composing and then
  reparametrising by the tensor of the two maps of parameters.
* `Para M C`: the category with the objects of `C` and the `Equiv`-classes as morphisms.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace LeanInterp.CategoricalCybernetics

universe v₁ v₂ u₁ u₂

namespace ParaHom

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  {C : Type u₂} [Category.{v₂} C] [MonoidalLeftAction M C] {X Y Z W : C}

/-- **Equation (3) of Cruttwell et al., in the paper's Remark 3**: reparametrising two cells and
then composing equals composing and then reparametrising along `s ⊗ r`. -/
theorem reparam_comp (φ : ParaHom M X Y) (ψ : ParaHom M Y Z) {Q R : M}
    (r : Q ⟶ φ.param) (s : R ⟶ ψ.param) :
    (φ.reparam r).comp (ψ.reparam s) = (φ.comp ψ).reparam (s ⊗ₘ r) := by
  simp only [comp, reparam]
  congr 1
  rw [assoc_naturality_assoc, ← action_exchange_assoc, ← actionHomRight_comp_assoc]

/-- **Equality up to isomorphism of parameters**: `φ ≈ φ'` when an isomorphism `e` of parameters
satisfies `(e • X) ; φ' = φ`. This is an invertible 2-cell of `Para(C)`. -/
def Equiv (φ φ' : ParaHom M X Y) : Prop :=
  ∃ e : φ.param ≅ φ'.param, e.hom ⊵ₗ X ≫ φ'.map = φ.map

/-- Every cell is equivalent to itself. -/
theorem Equiv.refl (φ : ParaHom M X Y) : φ.Equiv φ := ⟨Iso.refl _, by simp⟩

/-- Equivalence of cells is symmetric. -/
theorem Equiv.symm {φ φ' : ParaHom M X Y} (h : φ.Equiv φ') : φ'.Equiv φ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← he, ← Category.assoc, ← comp_actionHomLeft, Iso.symm_hom, Iso.inv_hom_id,
    id_actionHomLeft, Category.id_comp]

/-- Equivalence of cells is transitive. -/
theorem Equiv.trans {φ φ' φ'' : ParaHom M X Y} (h₁ : φ.Equiv φ') (h₂ : φ'.Equiv φ'') :
    φ.Equiv φ'' := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨e', he'⟩ := h₂
  refine ⟨e ≪≫ e', ?_⟩
  rw [← he, ← he', Iso.trans_hom, comp_actionHomLeft, Category.assoc]

/-- **Left unit law**: `id ; φ ≈ φ`, by the right unitor of `M`. -/
theorem id_comp (φ : ParaHom M X Y) : ((id X).comp φ).Equiv φ := by
  refine ⟨ρ_ φ.param, ?_⟩
  simp only [comp, id, rightUnitor_actionHom, Category.assoc]

/-- **Right unit law**: `φ ; id ≈ φ`, by the left unitor of `M`. -/
theorem comp_id (φ : ParaHom M X Y) : (φ.comp (id Y)).Equiv φ := by
  refine ⟨λ_ φ.param, ?_⟩
  simp only [comp, id, leftUnitor_actionHom, Category.assoc,
    actionUnitIso_hom_naturality]

/-- **Associativity** of 1-composition, up to the inverse associator of `M` on the parameters
(the pentagon axiom of the action). -/
theorem comp_assoc (φ : ParaHom M X Y) (ψ : ParaHom M Y Z) (χ : ParaHom M Z W) :
    ((φ.comp ψ).comp χ).Equiv (φ.comp (ψ.comp χ)) := by
  refine ⟨(α_ χ.param ψ.param φ.param).symm, ?_⟩
  simp only [comp, Iso.symm_hom, actionHomRight_comp, Category.assoc]
  have h := associator_actionHom χ.param ψ.param φ.param X
  have h' : (αₗ χ.param (ψ.param ⊗ φ.param) X).hom ≫ χ.param ⊴ₗ (αₗ ψ.param φ.param X).hom =
      (α_ χ.param ψ.param φ.param).inv ⊵ₗ X ≫ (αₗ (χ.param ⊗ ψ.param) φ.param X).hom ≫
        (αₗ χ.param ψ.param (φ.param ⊙ₗ X)).hom := by
    rw [← h, ← Category.assoc, ← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft,
      Category.id_comp]
  rw [reassoc_of% h', tensor_actionHomRight]
  simp

/-- **Composition respects equivalence.** -/
theorem comp_congr {φ φ' : ParaHom M X Y} {ψ ψ' : ParaHom M Y Z} (hφ : φ.Equiv φ')
    (hψ : ψ.Equiv ψ') : (φ.comp ψ).Equiv (φ'.comp ψ') := by
  obtain ⟨e, he⟩ := hφ
  obtain ⟨e', he'⟩ := hψ
  refine ⟨e' ⊗ᵢ e, ?_⟩
  simp only [comp, tensorIso_hom]
  rw [assoc_naturality_assoc, ← action_exchange_assoc, ← actionHomRight_comp_assoc, he, he']

/-! ### The category obtained by identifying equivalent cells -/

variable (M C)

/-- The setoid on parametrised morphisms: equality up to isomorphism of parameters. -/
def setoid (X Y : C) : Setoid (ParaHom M X Y) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end ParaHom

/-- **The objects of `Para(C)`** (Definition 2, item 1): the objects of `C`. The wrapper keeps
the category structure of `Para` apart from that of `C`. -/
structure Para (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M] (C : Type u₂)
    [Category.{v₂} C] [MonoidalLeftAction M C] where
  /-- The underlying object of `C`. -/
  obj : C

namespace Para

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  {C : Type u₂} [Category.{v₂} C] [MonoidalLeftAction M C]

/-- **Morphisms of `Para(C)`**: parametrised morphisms up to isomorphism of parameters. -/
abbrev Hom (X Y : Para M C) : Type (max u₁ v₂) := Quotient (ParaHom.setoid M C X.obj Y.obj)

/-- **Composition** in `Para(C)`, well defined by `ParaHom.comp_congr`. -/
def comp {X Y Z : Para M C} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.map₂ ParaHom.comp (fun _ _ hφ _ _ hψ ↦ ParaHom.comp_congr hφ hψ) f g

/-- **The 1-categorical quotient of `Para(C)`** (Definition 2). The associativity and unit laws
hold in the quotient, because they hold up to an isomorphism of parameters. -/
instance instCategory : Category (Para M C) where
  Hom := Hom
  id X := Quotient.mk _ (ParaHom.id X.obj)
  comp f g := comp f g
  id_comp f := by
    induction f using Quotient.inductionOn with | _ φ =>
    exact Quotient.sound (ParaHom.id_comp φ)
  comp_id f := by
    induction f using Quotient.inductionOn with | _ φ =>
    exact Quotient.sound (ParaHom.comp_id φ)
  assoc f g h := by
    induction f using Quotient.inductionOn with | _ φ =>
    induction g using Quotient.inductionOn with | _ ψ =>
    induction h using Quotient.inductionOn with | _ χ =>
    exact Quotient.sound (ParaHom.comp_assoc φ ψ χ)

/-- The morphism of `Para(C)` represented by a parametrised morphism. -/
def ofHom {X Y : C} (φ : ParaHom M X Y) : (⟨X⟩ : Para M C) ⟶ ⟨Y⟩ := Quotient.mk _ φ

/-- Equivalent cells represent the same morphism. -/
theorem ofHom_eq {X Y : C} {φ φ' : ParaHom M X Y} (h : φ.Equiv φ') :
    (ofHom φ : (⟨X⟩ : Para M C) ⟶ ⟨Y⟩) = ofHom φ' := Quotient.sound h

/-- Composition of representatives represents the composite. -/
theorem ofHom_comp {X Y Z : C} (φ : ParaHom M X Y) (ψ : ParaHom M Y Z) :
    (ofHom φ : (⟨X⟩ : Para M C) ⟶ ⟨Y⟩) ≫ ofHom ψ = ofHom (φ.comp ψ) := rfl

/-- Every morphism of `Para(C)` is represented by a parametrised morphism. -/
theorem exists_ofHom {X Y : C} (f : (⟨X⟩ : Para M C) ⟶ ⟨Y⟩) : ∃ φ : ParaHom M X Y, ofHom φ = f :=
  Quotient.inductionOn f fun φ ↦ ⟨φ, rfl⟩

end Para

end LeanInterp.CategoricalCybernetics
