import LeanInterp.CategoricalLyapunov.Setting

/-!
# Flows, stability and the categorical Lyapunov theorem

Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I: Stability of Flows*
(arXiv 2502.15276), Sections 2.3 and 3 (Definitions 9 to 13, Proposition 1, Theorem 1).

A **flow** is an action of the time monoid `T` on the space `E`: it tells us where every state
ends up after every amount of time. A point `x*` is an **equilibrium** if the flow leaves it
fixed. It is **stable** if trajectories that start near `x*` stay near `x*`: the distance at
every later time is at most `α` of the starting distance, for one class K morphism `α`.

A **Lyapunov morphism** is a positive definite `V : E ⟶ R` that does not increase along the
flow. **Theorem 1** says a Lyapunov morphism makes the equilibrium stable.

All inequalities are between morphisms out of `T ⊗ E`, the pairs (time, state). A morphism
`A ⟶ E` is a generalized point of `E`, so the statements below hold for all points at once and
need no underlying sets.

Main declarations:

* `Flow`: Definition 9, an action of `T` on `E`.
* `Flow.IsEquilibrium`, `StabilitySetting.IsStable`: Definitions 10 and 11.
* `StabilitySetting.IsWeaklyContracting`, `weakly_contracting_stable`: Definition 12, Proposition 1.
* `StabilitySetting.LyapunovMorphism`: Definition 13.
* `LyapunovMorphism.isStable`: **Theorem 1**.
* `LyapunovMorphism.isEquilibrium`: a Lyapunov morphism forces `x*` to be an equilibrium.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace LeanInterp.CategoricalLyapunov

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- **Flow** (Paper I, Definition 9): an action `T ⊗ E ⟶ E` of the monoid `T` on `E`. At time
`0` it is the identity, and acting for `t₁ ⊕ t₂` is acting for `t₂` and then for `t₁`. This is
Mathlib's `ModObj T E` written out. -/
structure Flow (T E : C) [MonObj T] where
  /-- The action `ϕ : T × E ⟶ E`. -/
  act : T ⊗ E ⟶ E
  /-- Initialization: `ϕ(0, x) = x`. -/
  one_act : MonObj.one (X := T) ▷ E ≫ act = (λ_ E).hom
  /-- Composition: `ϕ(t₁ ⊕ t₂, x) = ϕ(t₁, ϕ(t₂, x))`. -/
  mul_act : MonObj.mul (X := T) ▷ E ≫ act = (α_ T T E).hom ≫ (T ◁ act) ≫ act

namespace Flow

variable {T E : C} [MonObj T]

/-- **Equilibrium point** (Paper I, Definition 10): `ϕ(t, x*) = x*` for every time `t`. -/
def IsEquilibrium (φ : Flow T E) (x : 𝟙_ C ⟶ E) : Prop :=
  lift (𝟙 T) (toUnit T ≫ x) ≫ φ.act = toUnit T ≫ x

/-- At time `0` the flow does nothing: `ϕ(0, x) = x`. -/
theorem zero_act (φ : Flow T E) :
    lift (toUnit E ≫ MonObj.one (X := T)) (𝟙 E) ≫ φ.act = 𝟙 E := by
  have h : lift (toUnit E ≫ MonObj.one (X := T)) (𝟙 E)
      = (λ_ E).inv ≫ MonObj.one (X := T) ▷ E := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, Category.assoc, φ.one_act]
  simp

/-- `ϕ(s, ϕ(t, x)) = ϕ(s ⊕ t, x)`, as morphisms out of `T ⊗ (T ⊗ E)`. -/
theorem act_act (φ : Flow T E) :
    T ◁ φ.act ≫ φ.act = (α_ T T E).inv ≫ MonObj.mul (X := T) ▷ E ≫ φ.act := by
  rw [φ.mul_act, Iso.inv_hom_id_assoc]

end Flow

namespace StabilitySetting

variable {T E R : C} [MonObj T] [PosetalObject R] (S : StabilitySetting T E R)

/-- **Stable equilibrium** (Paper I, Definition 11). The point `x*` is an equilibrium, and some
class K morphism `α` bounds the distance at every time: `‖ϕ(t, x)‖ ≤ α(‖x‖)`. -/
def IsStable (φ : Flow T E) (x : 𝟙_ C ⟶ E) : Prop :=
  φ.IsEquilibrium x ∧
    ∃ α : ClassK R S.zero, φ.act ≫ S.norm x ≤ snd T E ≫ S.norm x ≫ α.toHom

/-- **Weakly contracting flow** (Paper I, Definition 12): `d(ϕ(t, x), ϕ(t, y)) ≤ d(x, y)`.
It is stated for generalized elements `t : A ⟶ T` and `g, h : A ⟶ E`, which is the same as the
paper's diagram. -/
def IsWeaklyContracting (φ : Flow T E) : Prop :=
  ∀ {A : C} (t : A ⟶ T) (g h : A ⟶ E),
    lift (lift t g ≫ φ.act) (lift t h ≫ φ.act) ≫ S.dist ≤ lift g h ≫ S.dist

/-- **Proposition 1.** In a weakly contracting flow every equilibrium is stable, with
`α = id`. -/
theorem weakly_contracting_stable {φ : Flow T E} (hφ : S.IsWeaklyContracting φ)
    {x : 𝟙_ C ⟶ E} (hx : φ.IsEquilibrium x) : S.IsStable φ x := by
  refine ⟨hx, ClassK.id R S.zero, ?_⟩
  have h := hφ (fst T E) (snd T E) (toUnit (T ⊗ E) ≫ x)
  have hfix : lift (fst T E) (toUnit (T ⊗ E) ≫ x) ≫ φ.act = toUnit (T ⊗ E) ≫ x := by
    have : lift (fst T E) (toUnit (T ⊗ E) ≫ x) = fst T E ≫ lift (𝟙 T) (toUnit T ≫ x) := by
      rw [comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit]
    rw [this, Category.assoc, hx, ← Category.assoc, comp_toUnit]
  rw [lift_fst_snd, Category.id_comp, hfix, ← S.comp_norm, ← S.comp_norm] at h
  simpa [ClassK.id] using h

/-- **Lyapunov morphism** (Paper I, Definition 13) for the flow `φ` at the equilibrium `x*`:
a positive definite `V` (Definition 8) that does not increase along the flow,
`V(ϕ(t, x)) ≤ V(x)`. -/
structure LyapunovMorphism (φ : Flow T E) (x : 𝟙_ C ⟶ E) (V : E ⟶ R) where
  /-- `V` is positive definite with respect to `x*`. -/
  posDef : S.PosDef x V
  /-- `V` is decrescent: `V ∘ ϕ ≤ V ∘ π`. -/
  decrescent : φ.act ≫ V ≤ snd T E ≫ V

variable {S}

namespace LyapunovMorphism

variable {φ : Flow T E} {x : 𝟙_ C ⟶ E} {V : E ⟶ R}

/-- **Theorem 1, categorical Lyapunov theorem.** A Lyapunov morphism makes the equilibrium
stable. The class K morphism is `α_up` followed by the inverse of `α_low`. -/
theorem isStable (hV : S.LyapunovMorphism φ x V) (hx : φ.IsEquilibrium x) :
    S.IsStable φ x := by
  obtain ⟨lo, up, hlo, hup⟩ := hV.posDef
  refine ⟨hx, up.comp lo.symm, ?_⟩
  have h1 : φ.act ≫ S.norm x ≫ lo.toHom ≤ φ.act ≫ V := PosetalObject.precomp_mono _ hlo
  have h3 : snd T E ≫ V ≤ snd T E ≫ S.norm x ≫ up.toHom := PosetalObject.precomp_mono _ hup
  have h4 := lo.inv_mono ((h1.trans hV.decrescent).trans h3)
  have e : φ.act ≫ S.norm x = (φ.act ≫ S.norm x ≫ lo.toHom) ≫ lo.invHom := by
    rw [Category.assoc, Category.assoc, lo.toHom_invHom, Category.comp_id]
  rw [e]
  simpa [ClassK.comp, ClassK.symm, Category.assoc] using h4

/-- A Lyapunov morphism forces `x*` to be an equilibrium: since `V(x*) = 0` and `V` does not
increase, `V(ϕ(t, x*)) = 0`, so `ϕ(t, x*) = x*`. Paper I assumes the equilibrium; it is
not needed as a separate hypothesis. -/
theorem isEquilibrium (hV : S.LyapunovMorphism φ x V) : φ.IsEquilibrium x := by
  set g := lift (𝟙 T) (toUnit T ≫ x) ≫ φ.act with hg
  have hxV : x ≫ V ≤ toUnit (𝟙_ C) ≫ S.zero := by
    have h := hV.posDef.le_upper
    have h' := PosetalObject.precomp_mono x h
    have hn : x ≫ S.norm x = toUnit (𝟙_ C) ≫ S.zero :=
      (S.norm_eq_zero_iff x x).2 (by simp [toUnit_unique (toUnit (𝟙_ C)) (𝟙 _)])
    rw [← Category.assoc, hn, Category.assoc, hV.posDef.upper.zero_toHom] at h'
    simpa using h'
  have hle : g ≫ V ≤ toUnit T ≫ S.zero := by
    have h := PosetalObject.precomp_mono (lift (𝟙 T) (toUnit T ≫ x)) hV.decrescent
    rw [← Category.assoc, ← Category.assoc, lift_snd] at h
    have h2 := PosetalObject.precomp_mono (toUnit T) hxV
    rw [← Category.assoc, ← Category.assoc, comp_toUnit] at h2
    simpa [hg, Category.assoc] using h.trans h2
  have hge : toUnit T ≫ S.zero ≤ g ≫ V := by
    have h := PosetalObject.precomp_mono g hV.posDef.nonneg
    rwa [← Category.assoc, comp_toUnit] at h
  exact hV.posDef.eq_of_eq_zero (le_antisymm hle hge)

end LyapunovMorphism

end StabilitySetting

end LeanInterp.CategoricalLyapunov
