import Mathlib

/-!
# Duals of vector spaces and adjunctions (Definitions 2.1 and 2.2)

Bradley, *What is applied category theory?*, Section 2.1. A finite-dimensional vector space `V`
has a dual `V* = hom(V, K)`, with two linear maps:

* the **unit** `η : K → V ⊗ V*`, `η(1) = ∑ᵢ eᵢ ⊗ eᵢ*`;
* the **counit** `e : V* ⊗ V → K`, `e(f ⊗ v) = f(v)`.

They satisfy the **yanking equations** (3): passing through `V ⊗ V* ⊗ V` and back is the
identity of `V`, and passing through `V* ⊗ V ⊗ V*` and back is the identity of `V*`. Mathlib
calls `η` `coevaluation` and `e` `contractLeft`, and proves both equations. We restate them
with the paper's names, and record that finite-dimensional spaces form a compact closed
(rigid) category.

The paper prints (3) as `(e ⊗ id_V) ∘ (id_V ⊗ η) = id_V`. With the types of `η` and `e` given
on its page 17 this composite does not typecheck. It does typecheck with the types of page 27,
`η : K → V* ⊗ V` and `e : V ⊗ V* → K`. The two conventions differ by a swap of the factors.
With the page 17 types, the correct equations are `(id_V ⊗ e) ∘ (η ⊗ id_V) = id_V` and
`(e ⊗ id_{V*}) ∘ (id_{V*} ⊗ η) = id_{V*}`, which we prove.

Definition 2.2 defines an adjunction by a unit, a counit and the two triangle identities (4).
Mathlib's `Adjunction` is the same data. We give a short bridge: a structure with exactly the
paper's equations (4), as equations of natural transformations, and a bijection with Mathlib's
`Adjunction` (`TriangleAdjunction.equivAdjunction`).

Main declarations:

* `paperUnit`, `paperCounit`: `η` and `e` of page 17.
* `yanking_V`, `yanking_dual`: the yanking equations (3), with page 17 types.
* `kroneckerDelta_snake`: the coordinate form in `Mat(K)` (page 23).
* `fvectRigid`: finite-dimensional vector spaces form a compact closed category.
* `TriangleAdjunction`, `TriangleAdjunction.equivAdjunction`: Definition 2.2.
-/

open CategoryTheory MonoidalCategory TensorProduct Module

universe u

namespace VectorDuals

variable (K : Type u) [Field K] (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **The unit `η : K → V ⊗ V*`** (page 17). Mathlib's `coevaluation`, built from any basis as
`η(1) = ∑ᵢ eᵢ ⊗ eᵢ*`. -/
noncomputable def paperUnit : K →ₗ[K] V ⊗[K] Dual K V := coevaluation K V

/-- **The counit `e : V* ⊗ V → K`**, evaluation `f ⊗ v ↦ f(v)` (page 17). -/
noncomputable def paperCounit : Dual K V ⊗[K] V →ₗ[K] K := contractLeft K V

omit [FiniteDimensional K V] in
/-- The counit evaluates: `e(f ⊗ v) = f(v)`. -/
theorem paperCounit_tmul (f : Dual K V) (v : V) : paperCounit K V (f ⊗ₜ v) = f v :=
  contractLeft_apply f v

/-- **Yanking equation on `V`** (3), with the types of page 17:
`V ≅ K ⊗ V → (V ⊗ V*) ⊗ V ≅ V ⊗ (V* ⊗ V) → V ⊗ K ≅ V` is the identity. -/
theorem yanking_V :
    (TensorProduct.rid K V).toLinearMap ∘ₗ (paperCounit K V).lTensor V ∘ₗ
        (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ (paperUnit K V).rTensor V ∘ₗ
          (TensorProduct.lid K V).symm.toLinearMap = LinearMap.id := by
  have h := contractLeft_assoc_coevaluation' K V
  simp only [paperCounit, paperUnit]
  calc _ = (TensorProduct.rid K V).toLinearMap ∘ₗ ((contractLeft K V).lTensor V ∘ₗ
        (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ (coevaluation K V).rTensor V) ∘ₗ
          (TensorProduct.lid K V).symm.toLinearMap := by simp only [LinearMap.comp_assoc]
    _ = LinearMap.id := by
      rw [h]
      ext v
      simp

/-- **Yanking equation on `V*`** (3), with the types of page 17:
`V* ≅ V* ⊗ K → V* ⊗ (V ⊗ V*) ≅ (V* ⊗ V) ⊗ V* → K ⊗ V* ≅ V*` is the identity. -/
theorem yanking_dual :
    (TensorProduct.lid K (Dual K V)).toLinearMap ∘ₗ (paperCounit K V).rTensor (Dual K V) ∘ₗ
        (TensorProduct.assoc K _ _ _).symm.toLinearMap ∘ₗ (paperUnit K V).lTensor (Dual K V) ∘ₗ
          (TensorProduct.rid K (Dual K V)).symm.toLinearMap = LinearMap.id := by
  have h := contractLeft_assoc_coevaluation K V
  simp only [paperCounit, paperUnit]
  calc _ = (TensorProduct.lid K (Dual K V)).toLinearMap ∘ₗ ((contractLeft K V).rTensor _ ∘ₗ
        (TensorProduct.assoc K _ _ _).symm.toLinearMap ∘ₗ (coevaluation K V).lTensor _) ∘ₗ
          (TensorProduct.rid K (Dual K V)).symm.toLinearMap := by simp only [LinearMap.comp_assoc]
    _ = LinearMap.id := by
      rw [h]
      ext f
      simp

/-- **The yanking equation in coordinates** (page 23). In `Mat(K)` the unit `ηₙ` is the
Kronecker delta `δᵢⱼ` and the counit is its transpose. Yanking says `∑ⱼ δᵢⱼ δⱼₖ = δᵢₖ`. -/
theorem kroneckerDelta_snake (n : ℕ) (i k : Fin n) :
    ∑ j, (if i = j then (1 : K) else 0) * (if j = k then 1 else 0) = if i = k then 1 else 0 := by
  simp

/-- **Finite-dimensional vector spaces form a compact closed category** (Section 2.1). Mathlib
gives every object of `FGModuleCat K` a right dual (`FGModuleCat.exactPairing`); the symmetry
of `⊗` then gives left duals. Mathlib's right dual of `V` is the paper's `Vˡ`, and its left
dual is the paper's `Vʳ`; both are `V*` here. -/
@[instance_reducible]
noncomputable def fvectRigid : RigidCategory (FGModuleCat.{u} K) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The counit of Mathlib's exact pairing in `FGModuleCat` is evaluation, as on page 17. -/
theorem fgModuleCat_evaluation (W : FGModuleCat.{u} K) (f : FGModuleCat.FGModuleCatDual K W)
    (w : W) : (FGModuleCat.FGModuleCatEvaluation K W).hom (f ⊗ₜ w) = f.toFun w :=
  FGModuleCat.FGModuleCatEvaluation_apply K W f w

end VectorDuals

/-! ### Definition 2.2: adjunctions -/

namespace VectorDuals

variable {C D : Type*} [Category C] [Category D]

/-- **An adjunction by triangle identities** (Definition 2.2). A unit `η : id_C ⇒ R L`, a counit
`e : L R ⇒ id_D`, and the two triangle identities (4): `(e L) (L η) = id_L` and
`(R e) (η R) = id_R`, written with Mathlib's whiskering, associators and unitors. -/
structure TriangleAdjunction (L : C ⥤ D) (R : D ⥤ C) where
  /-- The unit `η : id_C ⇒ R ∘ L`. -/
  unit : 𝟭 C ⟶ L ⋙ R
  /-- The counit `e : L ∘ R ⇒ id_D`. -/
  counit : R ⋙ L ⟶ 𝟭 D
  /-- The first triangle identity: `(e ∘ L) ⋆ (L ∘ η) = id_L`. -/
  triangle_left : Functor.whiskerRight unit L ≫ (Functor.associator L R L).hom ≫
    Functor.whiskerLeft L counit = L.leftUnitor.hom ≫ L.rightUnitor.inv
  /-- The second triangle identity: `(R ∘ e) ⋆ (η ∘ R) = id_R`. -/
  triangle_right : Functor.whiskerLeft R unit ≫ (Functor.associator R L R).inv ≫
    Functor.whiskerRight counit R = R.rightUnitor.hom ≫ R.leftUnitor.inv

variable {L : C ⥤ D} {R : D ⥤ C}

/-- A triangle adjunction gives a Mathlib adjunction: evaluate the triangle identities at each
object. -/
def TriangleAdjunction.toAdjunction (t : TriangleAdjunction L R) : L ⊣ R where
  unit := t.unit
  counit := t.counit
  left_triangle_components X := by
    have h := NatTrans.congr_app t.triangle_left X
    simpa using h
  right_triangle_components Y := by
    have h := NatTrans.congr_app t.triangle_right Y
    simpa using h

/-- A Mathlib adjunction satisfies the paper's triangle identities (4). -/
def TriangleAdjunction.ofAdjunction (adj : L ⊣ R) : TriangleAdjunction L R where
  unit := adj.unit
  counit := adj.counit
  triangle_left := adj.left_triangle
  triangle_right := adj.right_triangle

/-- **Definition 2.2 is Mathlib's `Adjunction`**: the two notions are in bijection, with the
same unit and counit. -/
def TriangleAdjunction.equivAdjunction : TriangleAdjunction L R ≃ (L ⊣ R) where
  toFun := TriangleAdjunction.toAdjunction
  invFun := TriangleAdjunction.ofAdjunction
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection keeps the unit. -/
theorem TriangleAdjunction.toAdjunction_unit (t : TriangleAdjunction L R) :
    t.toAdjunction.unit = t.unit := rfl

/-- The bijection keeps the counit. -/
theorem TriangleAdjunction.toAdjunction_counit (t : TriangleAdjunction L R) :
    t.toAdjunction.counit = t.counit := rfl

end VectorDuals
