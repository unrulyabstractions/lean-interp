import LeanInterp.CategoricalLyapunov.Stability
import Mathlib.CategoryTheory.Endofunctor.Algebra

/-!
# Settings for dynamic stability: the minimal setting

Ames, Mattenet, Moeller, *Categorical Lyapunov Theory II: Stability of Systems*
(arXiv 2505.22968), Sections 3 and 4 (Definitions 3.1, 4.1, 4.3, 4.4 and Theorem 4.5).

Paper I studies the flow of a system: where every state goes after time `t`. A Lyapunov
function, though, is checked on the **dynamics** (the vector field, the update rule), without
solving for the flow. Paper II models the dynamics as a coalgebra `f : E ⟶ F E` of an
endofunctor `F`. Mathlib's `Endofunctor.Coalgebra F` is exactly this. Examples:

* `F = 𝟭` gives a discrete-time system `x ↦ f x`.
* `F = ` the tangent bundle gives a vector field.
* `F = 𝒫(A × -)` gives a labeled transition system.

The **minimal setting for dynamic stability** adds to a setting for stability three things.
The time object `T` carries a coalgebra `clock : T ⟶ F T` (the unit clock `ṫ = 1`), the stable
object `R` carries a coalgebra `stable : R ⟶ F R` (the comparison system `ẏ ≤ 0`), and the
comparison lemma holds: a curve `γ` with `γ̇ ≤ σ(γ)` satisfies `γ(t) ≤ γ(0)`.

**Theorem 4.5.** If the flow `ϕ` solves the system `f` (each trajectory `ϕ(·, x₀)` is a
coalgebra morphism from the clock to `f`), `V` is positive definite, and `FV ∘ f ≤ σ ∘ V`, then
`V` is a Lyapunov morphism for the flow. The check is on the dynamics `f` only.

Main declarations:

* `DynamicSetting`: Definition 4.1 (axioms D0 to D4), with `Endofunctor.Coalgebra` for systems.
* `IsTrajectoryFlow`: Definition 4.3.
* `DynamicSetting.lyapunov_of_dynamics`: **Theorem 4.5**.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Endofunctor

namespace LeanInterp.CategoricalLyapunov

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- **Setting for dynamic stability** (Paper II, Definition 4.1). On top of a setting for
stability (D0) it has a unit clock `clock : T ⟶ F T` (D1), a stable system `stable : R ⟶ F R`
(D2), a posetal object `F R` (the instance argument, D3), and the comparison lemma (D4): if
`γ : T ⟶ R` has `γ̇ ≤ σ ∘ γ`, that is `clock ≫ F γ ≤ γ ≫ σ`, then `γ(t) ≤ γ(0)`. -/
structure DynamicSetting (F : C ⥤ C) (T E R : C) [MonObj T] [PosetalObject R]
    [PosetalObject (F.obj R)] extends StabilitySetting T E R where
  /-- The unit clock `1_T : T ⟶ F T` (D1). -/
  clock : T ⟶ F.obj T
  /-- The stable system `σ : R ⟶ F R` (D2). -/
  stable : R ⟶ F.obj R
  /-- The comparison lemma (D4): `γ̇ ≤ σ(γ)` implies `γ(t) ≤ γ(0)`. -/
  comparison : ∀ γ : T ⟶ R, clock ≫ F.map γ ≤ γ ≫ stable →
    γ ≤ toUnit T ≫ MonObj.one (X := T) ≫ γ

/-- **Trajectory flow** (Paper II, Definition 4.3). The flow `φ` solves the system `f` if for each
initial condition `x₀ : 1 ⟶ E`, the curve `t ↦ ϕ(t, x₀)` is a morphism of coalgebras from the
unit clock `(T, clock)` to `(E, f)`. -/
def IsTrajectoryFlow {F : C ⥤ C} {T E R : C} [MonObj T] [PosetalObject R]
    [PosetalObject (F.obj R)] (D : DynamicSetting F T E R) (φ : Flow T E) (f : E ⟶ F.obj E) :
    Prop :=
  ∀ x₀ : 𝟙_ C ⟶ E,
    ∃ c : Coalgebra.Hom (⟨T, D.clock⟩ : Coalgebra F) ⟨E, f⟩,
      c.f = lift (𝟙 T) (toUnit T ≫ x₀) ≫ φ.act

/-- **Pointwise order** (Paper II, Definition 4.4): morphisms into `R` are compared by comparing
all their values at points `1 ⟶ A`. -/
def PointwiseOrder (R : C) [PosetalObject R] : Prop :=
  ∀ {A : C} (f g : A ⟶ R), (∀ x : 𝟙_ C ⟶ A, x ≫ f ≤ x ≫ g) → f ≤ g

namespace DynamicSetting

variable {F : C ⥤ C} {T E R : C} [MonObj T] [PosetalObject R] [PosetalObject (F.obj R)]

omit [MonObj T] [PosetalObject R] [PosetalObject (F.obj R)] in
/-- A point `p : 1 ⟶ T ⊗ E` is a pair `(t, x₀)`. -/
theorem point_eq_lift (p : 𝟙_ C ⟶ T ⊗ E) : p = lift (p ≫ fst T E) (p ≫ snd T E) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- **Theorem 4.5, Lyapunov's theorem on trajectories.** Let the flow `φ` solve the system
`f`, let the order of `R` be pointwise, and let `V` be positive definite with
`F V ∘ f ≤ σ ∘ V`. Then `V` is a Lyapunov morphism for `φ`, so `x*` is stable (Paper I,
Theorem 1). -/
def lyapunov_of_dynamics (D : DynamicSetting F T E R) (hpt : PointwiseOrder R)
    {φ : Flow T E} {f : E ⟶ F.obj E} (hφ : IsTrajectoryFlow D φ f) {x : 𝟙_ C ⟶ E}
    {V : E ⟶ R} (hV : D.toStabilitySetting.PosDef x V)
    (hdec : f ≫ F.map V ≤ V ≫ D.stable) : D.toStabilitySetting.LyapunovMorphism φ x V where
  posDef := hV
  decrescent := by
    refine hpt _ _ fun p => ?_
    rw [point_eq_lift p]
    set t := p ≫ fst T E
    set x₀ := p ≫ snd T E
    obtain ⟨c, hc⟩ := hφ x₀
    set γ : T ⟶ R := lift (𝟙 T) (toUnit T ≫ x₀) ≫ φ.act ≫ V with hγ
    have hγc : γ = c.f ≫ V := by rw [hc, Category.assoc]
    have hlax : D.clock ≫ F.map γ ≤ γ ≫ D.stable := by
      have h1 : D.clock ≫ F.map γ = c.f ≫ f ≫ F.map V := by
        have hh : D.clock ≫ F.map c.f = c.f ≫ f := c.h
        rw [hγc, Functor.map_comp, ← Category.assoc, hh, Category.assoc]
      rw [h1, hγc, Category.assoc]
      exact PosetalObject.precomp_mono _ hdec
    have h2 := PosetalObject.precomp_mono t (D.comparison γ hlax)
    have hunit : ∀ y : 𝟙_ C ⟶ T, y ≫ toUnit T = 𝟙 (𝟙_ C) := fun y => by
      rw [comp_toUnit, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _)]
    have hpt1 : ∀ (y : 𝟙_ C ⟶ T) (z : 𝟙_ C ⟶ E), y ≫ toUnit T ≫ z = z := fun y z => by
      rw [← Category.assoc, hunit, Category.id_comp]
    have e1 : t ≫ γ = lift t x₀ ≫ φ.act ≫ V := by
      rw [hγ, ← Category.assoc, comp_lift, Category.comp_id, hpt1]
    have e2 : t ≫ toUnit T ≫ MonObj.one (X := T) ≫ γ = x₀ ≫ V := by
      have h0 : x₀ ≫ lift (toUnit E ≫ MonObj.one (X := T)) (𝟙 E) = lift MonObj.one x₀ := by
        rw [comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit,
          toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp]
      have h1 : MonObj.one (X := T) ≫ γ = x₀ ≫ V := by
        have hz : lift MonObj.one x₀ ≫ φ.act = x₀ := by
          rw [← h0, Category.assoc, Flow.zero_act, Category.comp_id]
        rw [hγ, ← Category.assoc, comp_lift, Category.comp_id, hpt1, Category.assoc,
          ← Category.assoc (lift _ _) φ.act V, hz]
        exact Category.assoc _ _ _
      rw [← Category.assoc t, hunit, Category.id_comp, h1]
    rw [e1, e2] at h2
    rw [← Category.assoc _ (snd T E), lift_snd]
    exact h2

end DynamicSetting

end LeanInterp.CategoricalLyapunov
