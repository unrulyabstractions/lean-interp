import LeanInterp.CategoricalLyapunov.Coalgebra

/-!
# Monoidal settings for dynamic stability

Ames, Mattenet, Moeller, *Categorical Lyapunov Theory II: Stability of Systems*
(arXiv 2505.22968), Section 5 (Definitions 5.1, 5.7, 5.9, 6.1 and Theorem 5.10).

The minimal setting of `Coalgebra.lean` tests a curve `t ↦ ϕ(t, x₀)` one point at a time. This
needs a notion of point, so it leans on a concrete category. The **monoidal setting** replaces
points by generalized elements `A ⟶ E`, and so works in any cartesian monoidal category. It
asks for three more structures on the endofunctor `F`.

* A **laxator** `ψ : F A ⊗ F B ⟶ F (A ⊗ B)` (D5): two systems run side by side form one
  system on the product. Think of two vector fields forming a vector field on the product.
* A **stationary system** `0_A : A ⟶ F A` (D6) on every object: "stand still".
* The **generalized comparison lemma** (D4'): a family `γ(t, a)` with `γ̇ ≤ 0` satisfies
  `γ(t, a) ≤ γ(0, a)`.

With these, the clock on `T` and the stationary system on `A` form the system
`L_A = 1_T ⊗ 0_A` on `T ⊗ A`: time moves at rate one, the state `a` stands still. A
**solution** `ϕ : T ⊗ A ⟶ E` of the system `f` is a morphism of systems `L_A ⟶ f`. This is
"`∂ϕ/∂t = f(ϕ)`" without derivatives.

**Theorem 5.10.** If `V` is positive definite and `FV ∘ f ≤ 0_R ∘ V`, then `V` is a Lyapunov
morphism for every solution flow of `f`.

Main declarations:

* `MonoidalDynamicSetting`: Definition 5.1 (axioms D5, D6, D4').
* `MonoidalDynamicSetting.L`: Definition 5.7, the system `L_A`.
* `MonoidalDynamicSetting.IsSolution`: Definition 5.9.
* `MonoidalDynamicSetting.lyapunov_of_system`: **Theorem 5.10**.
* `MonoidalDynamicSetting.derivative`: Definition 6.1, with `derivative_eq_of_isSolution`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace LeanInterp.CategoricalLyapunov

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- **Monoidal setting for dynamic stability** (Paper II, Definition 5.1). A setting for dynamic
stability together with a laxator `ψ` (D5, associative and natural), stationary systems `0_A`
(D6, natural, and `0_{A ⊗ B} = 0_A ⊗ 0_B` followed by `ψ`), the stable system `σ = 0_R`, and the
generalized comparison lemma (D4'). -/
structure MonoidalDynamicSetting (F : C ⥤ C) (T E R : C) [MonObj T] [PosetalObject R]
    [PosetalObject (F.obj R)] extends DynamicSetting F T E R where
  /-- The laxator `ψ_{A,B} : F A × F B ⟶ F (A × B)` (D5). -/
  laxator : ∀ A B : C, F.obj A ⊗ F.obj B ⟶ F.obj (A ⊗ B)
  /-- Naturality of the laxator. -/
  laxator_natural : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
    (F.map f ⊗ₘ F.map g) ≫ laxator A' B' = laxator A B ≫ F.map (f ⊗ₘ g)
  /-- Associativity of the laxator (the diagram of D5). -/
  laxator_assoc : ∀ X Y Z : C,
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ (𝟙 (F.obj X) ⊗ₘ laxator Y Z) ≫
        laxator X (Y ⊗ Z) =
      (laxator X Y ⊗ₘ 𝟙 (F.obj Z)) ≫ laxator (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom
  /-- The stationary system `0_A : A ⟶ F A` (D6). -/
  zeroSys : ∀ A : C, A ⟶ F.obj A
  /-- Every morphism of `C` is a morphism of stationary systems. -/
  zeroSys_natural : ∀ {A B : C} (f : A ⟶ B), f ≫ zeroSys B = zeroSys A ≫ F.map f
  /-- The stationary system on a product is the product of stationary systems (D6). -/
  zeroSys_tensor : ∀ A B : C, zeroSys (A ⊗ B) = (zeroSys A ⊗ₘ zeroSys B) ≫ laxator A B
  /-- The stable system is the stationary system on `R` (D4'). -/
  stable_eq : stable = zeroSys R
  /-- **Generalized comparison lemma** (D4'): `γ : T ⊗ A ⟶ R` with `L_A ≫ F γ ≤ γ ≫ 0_R`
  satisfies `γ(t, a) ≤ γ(0, a)`. -/
  comparison' : ∀ {A : C} (γ : T ⊗ A ⟶ R),
    ((clock ⊗ₘ zeroSys A) ≫ laxator T A) ≫ F.map γ ≤ γ ≫ zeroSys R →
      γ ≤ snd T A ≫ lift (toUnit A ≫ MonObj.one (X := T)) (𝟙 A) ≫ γ

namespace MonoidalDynamicSetting

variable {F : C ⥤ C} {T E R : C} [MonObj T] [PosetalObject R] [PosetalObject (F.obj R)]
  (D : MonoidalDynamicSetting F T E R)

/-- **The system `L_A`** (Paper II, Definition 5.7, Equation 9) on `T ⊗ A`: the unit clock on
`T` and the stationary system on `A`, combined by the laxator. -/
def L (A : C) : T ⊗ A ⟶ F.obj (T ⊗ A) := (D.clock ⊗ₘ D.zeroSys A) ≫ D.laxator T A

/-- **Solution** (Paper II, Definition 5.9). A morphism `φ : T ⊗ A ⟶ E` is a solution of the
system `f` if it is a morphism of systems `L_A ⟶ f`: `L_A ≫ F φ = φ ≫ f`. -/
def IsSolution {A X : C} (f : X ⟶ F.obj X) (φ : T ⊗ A ⟶ X) : Prop :=
  D.L A ≫ F.map φ = φ ≫ f

/-- **Theorem 5.10, Lyapunov's theorem for systems.** Let `V` be positive definite at `x*` with
`F V ∘ f ≤ 0_R ∘ V`. Then `V` is a Lyapunov morphism for every flow `φ` that solves `f`.
Stability of `x*` for the solution flows then follows from `LyapunovMorphism.isStable`. -/
def lyapunov_of_system {f : E ⟶ F.obj E} {x : 𝟙_ C ⟶ E} {V : E ⟶ R}
    (hV : D.toStabilitySetting.PosDef x V) (hdec : f ≫ F.map V ≤ V ≫ D.zeroSys R)
    {φ : Flow T E} (hφ : D.IsSolution f φ.act) : D.toStabilitySetting.LyapunovMorphism φ x V where
  posDef := hV
  decrescent := by
    have hlax : D.L E ≫ F.map (φ.act ≫ V) ≤ (φ.act ≫ V) ≫ D.zeroSys R := by
      have h1 : D.L E ≫ F.map (φ.act ≫ V) = φ.act ≫ f ≫ F.map V := by
        rw [Functor.map_comp, ← Category.assoc, hφ, Category.assoc]
      rw [h1, Category.assoc]
      exact PosetalObject.precomp_mono _ hdec
    have h := D.comparison' (φ.act ≫ V) hlax
    rw [← Category.assoc _ φ.act V, Flow.zero_act, Category.id_comp] at h
    exact h

/-- **Derivative** of a flow (Paper II, Definition 6.1): the system `A ⟶ F A` given by following
`ϕ` for an infinitesimal time from `0`. -/
def derivative {A : C} (φ : Flow T A) : A ⟶ F.obj A :=
  lift (toUnit A ≫ MonObj.one (X := T)) (𝟙 A) ≫ D.L A ≫ F.map φ.act

/-- A flow that solves `f` has derivative `f`: `Dϕ = f` (the remark after Paper II, Lemma 6.9). -/
theorem derivative_eq_of_isSolution {A : C} {f : A ⟶ F.obj A} {φ : Flow T A}
    (hφ : D.IsSolution f φ.act) : D.derivative φ = f := by
  rw [derivative, hφ, ← Category.assoc, Flow.zero_act, Category.id_comp]

end MonoidalDynamicSetting

end LeanInterp.CategoricalLyapunov
