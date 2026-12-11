import LeanInterp.CategoricalLyapunov.Converse
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Order.Monoid.Basic

/-!
# The setting for stability in sets

Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I: Stability of Flows*
(arXiv 2502.15276), Section 4.1 and 4.2 (classical and discrete-time stability).

In the category `Type` of sets, take the time monoid `T` to be `ℕ` (discrete time) or `ℝ≥0`
(continuous time), the stable object `R = ℝ≥0` with the pointwise order, and the distance of a
metric space `E`. This is the setting that recovers textbook Lyapunov theory.

Main declarations:

* `timeMonObj`: an additive monoid as a monoid object of `Type`.
* `nnrealPosetal`: `ℝ≥0` is posetal. `classKOfOrderIso`: an order isomorphism of `ℝ≥0` is a
  class K morphism, and `classK_apply_le` reads a class K morphism back as a monotone function.
* `metricSetting`: the setting of a metric space (Section 4.1, axioms S0 to S4).
* `flowOfAction`: a monoid action as a `Flow`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits NNReal

namespace LeanInterp.CategoricalLyapunov

namespace TypeSetting

attribute [local simp] types_tensorObj_def types_tensorUnit_def

/-- An additive monoid `T` is a monoid object of `Type`, with unit `0` and multiplication `+`.
Time is `ℕ` or `ℝ≥0` in the examples. -/
@[instance_reducible]
def timeMonObj (T : Type) [AddMonoid T] : MonObj T where
  one := ↾fun _ => 0
  mul := ↾fun p => p.1 + p.2
  one_mul := by ext ⟨⟨⟩, x⟩; simp
  mul_one := by ext ⟨x, ⟨⟩⟩; simp
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; simp [add_assoc]

/-- `ℝ≥0` is a posetal object of `Type`: morphisms into it are ordered pointwise. -/
instance nnrealPosetal : PosetalObject (NNReal : Type) where
  homOrder X := PartialOrder.lift (fun f : X ⟶ NNReal => (f : X → ℝ≥0))
    fun _ _ h => ConcreteCategory.hom_ext _ _ (congrFun h)
  precomp_mono f _ _ h := fun x => h (f x)

/-- The distinguished point `0 : 1 ⟶ ℝ≥0` of the stable object. -/
def nnZero : 𝟙_ Type ⟶ (NNReal : Type) := ↾fun _ => 0

/-- An order isomorphism of `ℝ≥0` is a class K morphism: it preserves order, has an
order-preserving inverse, and fixes `0` since `0` is the least element. -/
def classKOfOrderIso (e : ℝ≥0 ≃o ℝ≥0) : ClassK (NNReal : Type) nnZero where
  toHom := ↾e
  invHom := ↾e.symm
  toHom_invHom := by ext x; simp
  invHom_toHom := by ext x; simp
  mono := fun h x => e.monotone (h x)
  inv_mono := fun h x => e.symm.monotone (h x)
  zero_toHom := by
    ext x
    simpa [nnZero] using e.map_bot

/-- A class K morphism of `ℝ≥0` is a monotone function. -/
theorem classK_monotone (α : ClassK (NNReal : Type) nnZero) : Monotone (α.toHom : ℝ≥0 → ℝ≥0) :=
  fun a b hab => α.mono (X := PUnit) (f := ↾fun _ => a) (g := ↾fun _ => b) (fun _ => hab) PUnit.unit

/-- Applying `α⁻¹` after `α` is the identity, pointwise. -/
theorem classK_inv_apply (α : ClassK (NNReal : Type) nnZero) (y : ℝ≥0) :
    α.invHom (α.toHom y) = y :=
  congrFun (congrArg (fun f : (NNReal : Type) ⟶ NNReal => (f : ℝ≥0 → ℝ≥0)) α.toHom_invHom) y

/-- Applying `α` after `α⁻¹` is the identity, pointwise. -/
theorem classK_apply_inv (α : ClassK (NNReal : Type) nnZero) (y : ℝ≥0) :
    α.toHom (α.invHom y) = y :=
  congrFun (congrArg (fun f : (NNReal : Type) ⟶ NNReal => (f : ℝ≥0 → ℝ≥0)) α.invHom_toHom) y

/-- A class K morphism of `ℝ≥0` read as an order isomorphism. -/
def classKToOrderIso (α : ClassK (NNReal : Type) nnZero) : ℝ≥0 ≃o ℝ≥0 where
  toFun := α.toHom
  invFun := α.invHom
  left_inv := classK_inv_apply α
  right_inv := classK_apply_inv α
  map_rel_iff' := by
    intro a b
    refine ⟨fun h => ?_, fun h => classK_monotone α h⟩
    have h' := classK_monotone α.symm h
    simpa [ClassK.symm, classK_inv_apply] using h'

/-- **Setting for stability of a metric space** (Paper I, Section 4.1 and 4.2). The space is a
metric space `E`, the stable object is `ℝ≥0` with the pointwise order, and the distance is
`d(x, y) = ‖x - y‖`. The kernel of the distance is the diagonal because the metric separates
points. -/
def metricSetting (T : Type) [MonObj T] (E : Type) [MetricSpace E] :
    StabilitySetting T E (NNReal : Type) where
  zero := nnZero
  dist := ↾fun p => nnDist p.1 p.2
  dist_nonneg := fun _ => zero_le
  dist_diag := by ext x; simp [diag, nnZero]
  dist_ker := by
    refine Fork.IsLimit.mk _ (fun s => ↾fun a => (s.ι a).1) ?_ ?_
    · intro s
      have key : ∀ a, (s.ι a).1 = (s.ι a).2 := fun a => by
        have h := congrArg (fun f : s.pt ⟶ NNReal => f a) s.condition
        exact nnDist_eq_zero.1 (by simpa [nnZero] using h)
      ext a
      · simp [diag]; rfl
      · simp [diag, key a]; rfl
    · intro s m hm
      ext a
      have := congrArg (fun f : s.pt ⟶ E ⊗ E => (f a).1) hm
      simpa [diag] using this

/-- The norm in the metric setting is the distance to `x*`. -/
theorem metricSetting_norm_apply (T : Type) [MonObj T] (E : Type) [MetricSpace E]
    (x : 𝟙_ Type ⟶ E) (y : E) : (metricSetting T E).norm x y = nnDist y (x PUnit.unit) := rfl

/-- A monoid action `φ : T → E → E` is a `Flow` in `Type`. The hypotheses say the unit acts
trivially and the multiplication of the monoid object acts as composition. -/
def flowOfAction (T : Type) [MonObj T] (E : Type) (φ : T → E → E)
    (h0 : ∀ x, φ (MonObj.one (X := T) PUnit.unit) x = x)
    (hmul : ∀ s t x, φ (MonObj.mul (X := T) (s, t)) x = φ s (φ t x)) : Flow T E where
  act := ↾fun p => φ p.1 p.2
  one_act := by ext ⟨⟨⟩, x⟩; simpa using h0 x
  mul_act := by ext ⟨⟨s, t⟩, x⟩; simpa using hmul s t x

/-- **Local suprema in `ℝ≥0`** (Paper I, Section 4.1, "Converse Lyapunov Theorem"). The supremum of
`f(a, b)` over `a` exists as a number whenever `f(·, b)` is bounded, and renaming `b` commutes
with taking it. -/
noncomputable def nnrealLocalSuprema : LocalSuprema (NNReal : Type) where
  sup {A B} f h := ↾fun b => ⨆ a : A, f (a, b)
  isUpperBound_sup {A B} f h := fun p => by
    obtain ⟨β, hβ⟩ := h
    exact le_ciSup (f := fun a : A => f (a, p.2)) ⟨β p.2, by rintro _ ⟨a, rfl⟩; exact hβ (a, p.2)⟩
      p.1
  sup_le {A B} f h β hβ := fun b => ciSup_le' fun a => hβ (a, b)
  sup_whisker {A B D} f h r h' := rfl

end TypeSetting

end LeanInterp.CategoricalLyapunov
