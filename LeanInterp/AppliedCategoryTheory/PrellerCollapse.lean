import LeanInterp.AppliedCategoryTheory.PregroupCategory

/-!
# Preller's collapse: pregroup semantics in vector spaces is at most one-dimensional

Bradley, *What is applied category theory?*, closing remarks of Section 3.2, citing Preller
(*From logical to distributional models*, QPL 2013, EPTCS 171, 2014, Fact 1). The paper says:
"the only functors from a pregroup `P` freely generated on a finite set of basic types to
`FVect` are those mapping to one-dimensional spaces". Its sketch: in a poset every endomorphism
is the identity, so the composite `(1_a · ηʳ) ∘ (eʳ · 1_a)` on `a aʳ a` is the identity. Its
image `f` in `FVect` must then be invertible. If `dim A ≥ 2`, take orthogonal `e₁, e₂`; then
`f (e₁ ⊗ e₂* ⊗ e₁) = 0`, so `f` is not injective.

**The exact statement.** Let `C` be a thin monoidal category (a free pregroup is one, see
`PregroupCategory`). Let `X` have a dual `Y` (an `ExactPairing Y X`: a unit `𝟙 → Y ⊗ X` and a
counit `X ⊗ Y → 𝟙`). Let `F : C ⥤ FGModuleCat K` be a **strong monoidal** functor into
finite-dimensional vector spaces over any field. Then `dim F X = 0`, or `dim F X = 1` and
`dim F Y = 1` (`finrank_eq_zero_or_one`). Preller's own Fact 1 says "dimension at most one"; it
assumes monoidal structure, as we do.

**Proof.** In a thin category the two composites `X → (X ⊗ Y) ⊗ X → X` and back are identities,
so `X ≅ (X ⊗ Y) ⊗ X` (`thinSnakeIso`). A functor keeps isomorphisms, and a strong monoidal
functor turns `⊗` into `⊗`. So `F X ≅ (F X ⊗ F Y) ⊗ F X`, and `a = a · b · a` for the dimensions
`a, b`. Hence `a = 0` or `a = b = 1`.

**What the paper's sketch leaves out, and what it uses.**

1. *Zero-dimensional spaces.* The argument gives `dim ≤ 1`, not `= 1`. The zero space passes:
   `PrellerZero` builds a strong monoidal functor from the free pregroup on `{n, s}` that sends
   both basic types to the zero space.
2. *Monoidality is used, not omitted.* The closing remark says only "functors", but the
   functor of pages 42 and 43 is strong monoidal and preserves the compact closed structure, and
   the sketch uses that `F` turns `a aʳ a` into `A ⊗ A* ⊗ A` and `η, e` into the unit and counit
   of `FVect`. We record that this hypothesis does work: the constant functor at a
   two-dimensional space is a functor out of every category (`constFunctor_finrank`).
3. *Inner products and orthogonality* are not needed. Any unit and counit work, because the
   dimension count above uses only that `F` is strong monoidal.

We also prove the linear-algebra core of the sketch on its own: a linear map that factors
through a space of smaller dimension is not injective (`not_injective_of_factor`). The
paper's map `A ⊗ A* ⊗ A → A → A ⊗ A* ⊗ A` factors through `A`, of dimension `n < n³` when
`n ≥ 2` (`snake_not_injective`).

Main declarations:

* `thin_endo_eq_id`, `thinSnakeIso`: the thin-category facts.
* `finrank_eq_zero_or_one`: Preller's collapse, exact form.
* `finrank_le_one`: the corollary `dim F X ≤ 1`.
* `not_injective_of_factor`, `snake_not_injective`: the finite-dimensional core.
* `constFunctor_finrank`: monoidality cannot be dropped.
-/

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

universe u

namespace PrellerCollapse

variable {C : Type*} [Category C] [MonoidalCategory C] [Quiver.IsThin C]

omit [MonoidalCategory C] in
/-- **In a thin category every endomorphism is the identity.** This is the key fact of the
paper's sketch, applied to `(1_a · ηʳ) ∘ (eʳ · 1_a)`. -/
theorem thin_endo_eq_id {Z : C} (f : Z ⟶ Z) : f = 𝟙 Z := Subsingleton.elim _ _

/-- **The snake isomorphism in a thin category.** For an exact pairing of `Y` and `X`, the
counit and unit give arrows `(X ⊗ Y) ⊗ X → X` and `X → (X ⊗ Y) ⊗ X`. In a thin category both
composites are identities, so they form an isomorphism. In a pregroup this is `a aʳ a = a`. -/
def thinSnakeIso (X Y : C) [ExactPairing Y X] : X ≅ (X ⊗ Y) ⊗ X where
  hom := (ρ_ X).inv ≫ X ◁ η_ Y X ≫ (α_ X Y X).inv
  inv := ε_ Y X ▷ X ≫ (λ_ X).hom
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- **The paper's composite is the identity.** The endomorphism `(1 · η) ∘ (e · 1)` of
`(X ⊗ Y) ⊗ X`, written with Mathlib's associators and unitors. -/
theorem snake_endo_eq_id (X Y : C) [ExactPairing Y X] :
    ε_ Y X ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ η_ Y X ≫ (α_ X Y X).inv = 𝟙 _ :=
  thin_endo_eq_id _

/-- Dimension count: `a = a · b · a` forces `a = 0`, or `a = 1` and `b = 1`. -/
theorem eq_zero_or_one_of_eq_mul {a b : ℕ} (h : a = a * b * a) : a = 0 ∨ (a = 1 ∧ b = 1) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · exact Or.inl ha
  · right
    have h1 : a * (b * a) = a * 1 := by rw [mul_one, ← mul_assoc, ← h]
    have hba : b * a = 1 := Nat.eq_of_mul_eq_mul_left ha h1
    exact ⟨Nat.eq_one_of_mul_eq_one_left hba, Nat.eq_one_of_mul_eq_one_right hba⟩

variable {K : Type u} [Field K]

/-- The dimension of a tensor product in `FGModuleCat` is the product of the dimensions. -/
theorem finrank_tensorObj (V W : FGModuleCat.{u} K) :
    finrank K (V ⊗ W : FGModuleCat.{u} K) = finrank K V * finrank K W :=
  Module.finrank_tensorProduct

/-- Isomorphic objects of `FGModuleCat` have the same dimension. -/
theorem finrank_eq_of_iso {V W : FGModuleCat.{u} K} (i : V ≅ W) : finrank K V = finrank K W :=
  (FGModuleCat.isoToLinearEquiv i).finrank_eq

/-- **Preller's collapse, exact form.** A strong monoidal functor `F` from a thin monoidal
category into finite-dimensional vector spaces sends an object `X` with a dual `Y` to a space of
dimension `0`, or of dimension `1` with `F Y` of dimension `1` as well. -/
theorem finrank_eq_zero_or_one (F : C ⥤ FGModuleCat.{u} K) [F.Monoidal] (X Y : C)
    [ExactPairing Y X] :
    finrank K (F.obj X) = 0 ∨ (finrank K (F.obj X) = 1 ∧ finrank K (F.obj Y) = 1) := by
  have iso : F.obj X ≅ (F.obj X ⊗ F.obj Y) ⊗ F.obj X :=
    F.mapIso (thinSnakeIso X Y) ≪≫ (Functor.Monoidal.μIso F (X ⊗ Y) X).symm ≪≫
      whiskerRightIso (Functor.Monoidal.μIso F X Y).symm (F.obj X)
  have h := finrank_eq_of_iso iso
  rw [finrank_tensorObj, finrank_tensorObj] at h
  exact eq_zero_or_one_of_eq_mul h

/-- **Corollary: dimension at most one**, Preller's Fact 1. -/
theorem finrank_le_one (F : C ⥤ FGModuleCat.{u} K) [F.Monoidal] (X Y : C) [ExactPairing Y X] :
    finrank K (F.obj X) ≤ 1 := by
  rcases finrank_eq_zero_or_one F X Y with h | h <;> omega

/-! ### The linear-algebra core of the sketch -/

/-- **A map that factors through a smaller space is not injective.** If `h : W → A` and
`g : A → W` with `dim A < dim W`, then `g ∘ h` is not injective. -/
theorem not_injective_of_factor {A W : Type*} [AddCommGroup A] [Module K A] [AddCommGroup W]
    [Module K W] [FiniteDimensional K A] [FiniteDimensional K W] (h : W →ₗ[K] A) (g : A →ₗ[K] W)
    (hdim : finrank K A < finrank K W) : ¬ Function.Injective (g ∘ₗ h) := fun hinj => by
  have hh : Function.Injective h := Function.Injective.of_comp hinj
  exact absurd (LinearMap.finrank_le_finrank_of_injective hh) (not_le.2 hdim)

/-- **The paper's map on `A ⊗ A* ⊗ A` is not injective when `dim A ≥ 2`.** Any map that first
goes to `A` and then back to `(A ⊗ A*) ⊗ A` (as `(1 · η) ∘ (e · 1)` does) loses information,
because `dim A = n < n³`. No inner product or basis is needed. -/
theorem snake_not_injective {A : Type u} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (hA : 2 ≤ finrank K A) (h : (A ⊗[K] Module.Dual K A) ⊗[K] A →ₗ[K] A)
    (g : A →ₗ[K] (A ⊗[K] Module.Dual K A) ⊗[K] A) : ¬ Function.Injective (g ∘ₗ h) := by
  refine not_injective_of_factor h g ?_
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Subspace.dual_finrank_eq]
  set n := finrank K A
  have hnn : 2 * n ≤ n * n := Nat.mul_le_mul_right n hA
  nlinarith

/-! ### Monoidality cannot be dropped -/

/-- **A plain functor need not collapse.** The constant functor at `K²`, from any category,
sends every object to a two-dimensional space. So Preller's collapse uses that `F` is monoidal,
as the functors of pages 42 and 43 are. -/
theorem constFunctor_finrank (D : Type*) [Category D] (Z : D) :
    finrank K (((Functor.const D).obj (FGModuleCat.of K (Fin 2 → K))).obj Z) = 2 := by
  simp

end PrellerCollapse
