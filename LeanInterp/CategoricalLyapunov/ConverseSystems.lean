import LeanInterp.CategoricalLyapunov.MonoidalSetting
import LeanInterp.CategoricalLyapunov.Converse

/-!
# The converse Lyapunov theorem for systems

Ames, Mattenet, Moeller, *Categorical Lyapunov Theory II: Stability of Systems*
(arXiv 2505.22968), Sections 6.2 and 7 (Definitions 6.2, 7.1, Lemmas 7.3, 7.6, Theorem 7.7).

Theorem 5.10 says a Lyapunov function on the dynamics `f` certifies stability. The converse
says a stable equilibrium has such a certificate. Paper I already builds a Lyapunov morphism for
the flow, `V = sup_t ‖ϕ(t, ·)‖`. What remains is to move the decrescent condition from the flow
to the system: `V ∘ ϕ ≤ V ∘ π` must give `F V ∘ f ≤ 0_R ∘ V`. This needs three more axioms.

* **D7**: the stationary system `0_1` on the terminal object is a unit for the laxator.
* **D8**: `0_1` is **`T`-complete**: every map into `1` extends to a unique solution.
* **D9**: `F` preserves the order on maps into `R`.

Under them, the projection `π : T ⊗ X ⟶ X` is a morphism of systems `L_X ⟶ 0_X` (Lemma 7.3).
Differentiating `V ∘ ϕ ≤ V ∘ π` at time `0` gives the system condition (Lemma 7.6).

Scope of the formalization. Paper II obtains the flow of a `T`-complete system as its integral
(Definition 6.3, Lemma 6.6). That construction is not formalized (see `OpenResults.lean`).
Theorem 7.7 is stated for any flow `φ` that solves `f`, which is what the integral supplies.

Main declarations:

* `MonoidalDynamicSetting.IsComplete`: Definition 6.2.
* `ConverseSetting`: Definition 7.1 (axioms D7, D8, D9).
* `ConverseSetting.projection_isSolution`: Lemma 7.3.
* `ConverseSetting.systemDecrescent_of_flowDecrescent`: Lemma 7.6.
* `ConverseSetting.exists_lyapunov_system`: **Theorem 7.7**.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace LeanInterp.CategoricalLyapunov

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

namespace MonoidalDynamicSetting

variable {F : C ⥤ C} {T E R : C} [MonObj T] [PosetalObject R] [PosetalObject (F.obj R)]
  (D : MonoidalDynamicSetting F T E R)

/-- **`T`-complete system** (Paper II, Definition 6.2). Every initial condition `g : B ⟶ A` has
exactly one solution `γ : T ⊗ B ⟶ A` of `f` with `γ(0, b) = g(b)`. -/
def IsComplete {A : C} (f : A ⟶ F.obj A) : Prop :=
  ∀ {B : C} (g : B ⟶ A), ∃! γ : T ⊗ B ⟶ A,
    D.IsSolution f γ ∧ lift (toUnit B ≫ MonObj.one (X := T)) (𝟙 B) ≫ γ = g

end MonoidalDynamicSetting

/-- **Converse setting for stability** (Paper II, Definition 7.1): a monoidal setting with the
axioms D7 (the stationary system `0_1` is a unit for the laxator, on both sides), D8 (`0_1` is
`T`-complete) and D9 (`F` preserves the order of maps into `R`). -/
structure ConverseSetting (F : C ⥤ C) (T E R : C) [MonObj T] [PosetalObject R]
    [PosetalObject (F.obj R)] extends MonoidalDynamicSetting F T E R where
  /-- D7, left unit: `(0_1 × id) ≫ ψ_{1,X} ≫ F λ_X = λ_{F X}`. -/
  laxator_left_unit : ∀ X : C,
    (zeroSys (𝟙_ C) ⊗ₘ 𝟙 (F.obj X)) ≫ laxator (𝟙_ C) X ≫ F.map (λ_ X).hom = (λ_ (F.obj X)).hom
  /-- D7, right unit: `(id × 0_1) ≫ ψ_{X,1} ≫ F ρ_X = ρ_{F X}`. -/
  laxator_right_unit : ∀ X : C,
    (𝟙 (F.obj X) ⊗ₘ zeroSys (𝟙_ C)) ≫ laxator X (𝟙_ C) ≫ F.map (ρ_ X).hom = (ρ_ (F.obj X)).hom
  /-- D8: the stationary system on the terminal object is `T`-complete. -/
  zero_unit_complete : toMonoidalDynamicSetting.IsComplete (zeroSys (𝟙_ C))
  /-- D9: `F` preserves the order of maps into `R`. -/
  map_mono : ∀ {A : C} {f g : A ⟶ R}, f ≤ g → F.map f ≤ F.map g

namespace ConverseSetting

variable {F : C ⥤ C} {T E R : C} [MonObj T] [PosetalObject R] [PosetalObject (F.obj R)]
  (D : ConverseSetting F T E R)

/-- From D8: `1_T ≫ F ! = ! ≫ 0_1`, the unit clock followed by `F` of the unique map to `1`. -/
theorem clock_comp_toUnit : D.clock ≫ F.map (toUnit T) = toUnit T ≫ D.zeroSys (𝟙_ C) := by
  obtain ⟨γ, ⟨hsol, -⟩, -⟩ := D.zero_unit_complete (𝟙 (𝟙_ C))
  have hγ : γ = toUnit (T ⊗ 𝟙_ C) := toUnit_unique _ _
  subst hγ
  have h : lift (𝟙 T) (toUnit T) ≫ D.L (𝟙_ C) ≫ F.map (toUnit (T ⊗ 𝟙_ C)) =
      lift (𝟙 T) (toUnit T) ≫ toUnit (T ⊗ 𝟙_ C) ≫ D.zeroSys (𝟙_ C) :=
    congrArg (lift (𝟙 T) (toUnit T) ≫ ·) hsol
  have hι : lift (𝟙 T) (toUnit T) ≫ (D.clock ⊗ₘ D.zeroSys (𝟙_ C)) =
      D.clock ≫ lift (𝟙 (F.obj T)) (toUnit (F.obj T)) ≫ (𝟙 (F.obj T) ⊗ₘ D.zeroSys (𝟙_ C)) := by
    simp only [lift_map, Category.id_comp, comp_lift, Category.comp_id]
    rw [← Category.assoc, comp_toUnit]
  have hρ : toUnit (T ⊗ 𝟙_ C) = (ρ_ T).hom ≫ toUnit T := toUnit_unique _ _
  rw [← Category.assoc _ (toUnit _) _, comp_toUnit] at h
  have h7 := D.laxator_right_unit T
  have e1 : lift (𝟙 (F.obj T)) (toUnit (F.obj T)) ≫ (ρ_ (F.obj T)).hom = 𝟙 (F.obj T) := by
    rw [rightUnitor_hom, lift_fst]
  rw [MonoidalDynamicSetting.L, hρ, Functor.map_comp] at h
  calc D.clock ≫ F.map (toUnit T)
      = D.clock ≫ (lift (𝟙 (F.obj T)) (toUnit (F.obj T)) ≫ (ρ_ (F.obj T)).hom) ≫
          F.map (toUnit T) := by rw [e1, Category.id_comp]
    _ = lift (𝟙 T) (toUnit T) ≫ (D.clock ⊗ₘ D.zeroSys (𝟙_ C)) ≫ D.laxator T (𝟙_ C) ≫
          F.map (ρ_ T).hom ≫ F.map (toUnit T) := by
      rw [← h7]
      simp only [Category.assoc]
      rw [← Category.assoc (lift (𝟙 T) (toUnit T)), hι]
      simp only [Category.assoc]
    _ = toUnit T ≫ D.zeroSys (𝟙_ C) := by simpa only [Category.assoc] using h

/-- **Lemma 7.3.** The projection `π : T ⊗ X ⟶ X` is a morphism of systems `L_X ⟶ 0_X`. -/
theorem projection_isSolution (X : C) :
    D.L X ≫ F.map (snd T X) = snd T X ≫ D.zeroSys X := by
  have hsnd : snd T X = (toUnit T ⊗ₘ 𝟙 X) ≫ (λ_ X).hom := by
    rw [leftUnitor_hom, tensorHom_snd]; simp
  have hnat := D.laxator_natural (toUnit T) (𝟙 X)
  have h7 := D.laxator_left_unit X
  calc D.L X ≫ F.map (snd T X)
      = (D.clock ⊗ₘ D.zeroSys X) ≫ (F.map (toUnit T) ⊗ₘ F.map (𝟙 X)) ≫
          D.laxator (𝟙_ C) X ≫ F.map (λ_ X).hom := by
        rw [MonoidalDynamicSetting.L, hsnd, Functor.map_comp]
        simp only [Category.assoc]
        rw [← Category.assoc (D.laxator T X), ← hnat]
        simp only [Category.assoc]
    _ = ((toUnit T ≫ D.zeroSys (𝟙_ C)) ⊗ₘ (𝟙 X ≫ D.zeroSys X)) ≫
          D.laxator (𝟙_ C) X ≫ F.map (λ_ X).hom := by
        rw [← Category.assoc, tensorHom_comp_tensorHom, D.clock_comp_toUnit]
        simp
    _ = (toUnit T ⊗ₘ 𝟙 X) ≫ (𝟙 (𝟙_ C) ⊗ₘ D.zeroSys X) ≫ (D.zeroSys (𝟙_ C) ⊗ₘ 𝟙 (F.obj X)) ≫
          D.laxator (𝟙_ C) X ≫ F.map (λ_ X).hom := by
        simp only [← Category.assoc]
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
        simp only [Category.assoc, Category.comp_id, Category.id_comp]
    _ = snd T X ≫ D.zeroSys X := by
      rw [h7, hsnd]
      simp

/-- **Lemma 7.6.** If `ϕ` solves `f` and `V` is decrescent along the flow, then `V` is decrescent
for the system: `F V ∘ f ≤ 0_R ∘ V`. The flow condition is differentiated at time `0` using
Lemma 7.3 and the order-preservation axiom D9. -/
theorem systemDecrescent_of_flowDecrescent {f : E ⟶ F.obj E} {φ : Flow T E}
    (hφ : D.IsSolution f φ.act) {V : E ⟶ R} (hV : φ.act ≫ V ≤ snd T E ≫ V) :
    f ≫ F.map V ≤ V ≫ D.zeroSys R := by
  have hf : f = lift (toUnit E ≫ MonObj.one (X := T)) (𝟙 E) ≫ D.L E ≫ F.map φ.act :=
    (D.derivative_eq_of_isSolution hφ).symm
  have h1 : f ≫ F.map V =
      lift (toUnit E ≫ MonObj.one (X := T)) (𝟙 E) ≫ D.L E ≫ F.map (φ.act ≫ V) := by
    rw [Functor.map_comp, ← Category.assoc _ _ (F.map V)]
    conv_lhs => rw [hf]
    simp only [Category.assoc]
  have h2 := PosetalObject.precomp_mono
    (lift (toUnit E ≫ MonObj.one (X := T)) (𝟙 E) ≫ D.L E) (D.map_mono hV)
  have h3 : lift (toUnit E ≫ MonObj.one (X := T)) (𝟙 E) ≫ D.L E ≫ F.map (snd T E ≫ V) =
      V ≫ D.zeroSys R := by
    rw [Functor.map_comp, ← Category.assoc (D.L E), D.projection_isSolution E,
      D.zeroSys_natural V]
    simp only [Category.assoc]
    rw [← Category.assoc (lift _ _) (snd T E), lift_snd, Category.id_comp]
  rw [h1, ← h3]
  simpa only [Category.assoc] using h2

/-- **Theorem 7.7, converse Lyapunov theorem for systems.** In a converse setting where `R` has
local suprema commuting with whiskering, let `ϕ` be a flow that solves the system `f`. If `x*` is
a stable equilibrium of `ϕ`, there is a positive definite `V` with `F V ∘ f ≤ 0_R ∘ V`.
Together with Theorem 5.10 this characterizes stability by Lyapunov morphisms on the dynamics. -/
theorem exists_lyapunov_system (hR : LocalSuprema R) {f : E ⟶ F.obj E} {φ : Flow T E}
    (hφ : D.IsSolution f φ.act) {x : 𝟙_ C ⟶ E}
    (hst : D.toStabilitySetting.IsStable φ x) :
    ∃ V : E ⟶ R, Nonempty (D.toStabilitySetting.PosDef x V) ∧
      f ≫ F.map V ≤ V ≫ D.zeroSys R := by
  obtain ⟨V, ⟨hV⟩⟩ := StabilitySetting.exists_lyapunov hR hst
  exact ⟨V, ⟨hV.posDef⟩, D.systemDecrescent_of_flowDecrescent hφ hV.decrescent⟩

end ConverseSetting

end LeanInterp.CategoricalLyapunov
