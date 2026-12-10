import LeanInterp.Wanderings.Observational

/-!
# Composing interpretations (Section 7, Equation 7.15; Section 5, Equation 5.9)

"Finally, interpretations can be composed" (Equation 7.15). Section 7 chains five mechanism
interpretations, from the target model to the local attribution graph. For the chain to
mean one thing, composition must be associative, and there must be an identity.

We prove this for the two kinds of interpretation the paper uses in Sections 6 and 7.

* **Mechanism interpretations** `𝕀𝕄 = (𝘐𝕏, 𝘐ℤ, φ𝕄)` (Equation 5.9). Composition pastes the two
  squares side by side.
* **Basic interpretations** `(𝘐𝕐, φ𝕄)` (Equation 5.16). Composition transports twice and
  stacks the gaps.

We also bound the residual of a composite: errors add up, the first one stretched by the
Lipschitz constant of the second transport. The paper does not state this; it is the
quantitative content of chaining interpretations.

Main declarations:

* `MechanismInterpretation.id`, `.comp`, `.id_comp`, `.comp_id`, `.comp_assoc`.
* `BasicInterpretation.id`, `.comp`, `.id_comp`, `.comp_id`, `.comp_assoc`.
* `BasicInterpretation.observationalResidual_comp_le`: the residual of a composite.
* `BasicInterpretation.comp_observationGap_restrict`: composing commutes with restricting
  the evaluation, so `𝕀(ι) ∘ …` in Equation 7.15 can be read as "compose, then restrict".
-/

noncomputable section

namespace Wanderings

open CategoryTheory Functor
open scoped ENNReal

/-- Composing with identities written as `eqToHom` does nothing. Used to compare gaps whose
types agree only up to unfolding functor composition. -/
private lemma eqToHom_sandwich {C : Type*} [Category C] {a c : C} (g : a ⟶ c) (h₁ : a = a)
    (h₂ : c = c) : g = eqToHom h₁ ≫ g ≫ eqToHom h₂ := by
  simp

/-- Precomposing with an identity written as `eqToHom` does nothing. -/
private lemma eqToHom_comp_self {C : Type*} [Category C] {a c : C} (g : a ⟶ c) (h : a = a) :
    g = eqToHom h ≫ g := by
  simp

/-! ### Mechanism interpretations -/

namespace MechanismInterpretation

variable {X₁ X₂ X₃ X₄ Z₁ Z₂ Z₃ Z₄ : Type*} [Category X₁] [Category X₂] [Category X₃]
  [Category X₄] [Category Z₁] [Category Z₂] [Category Z₃] [Category Z₄]
  {M₁ : X₁ ⥤ Z₁} {M₂ : X₂ ⥤ Z₂} {M₃ : X₃ ⥤ Z₃} {M₄ : X₄ ⥤ Z₄}

/-- Two mechanism interpretations are equal when their transports are equal and their gaps
agree component by component. -/
@[ext (iff := false)]
theorem ext {A B : MechanismInterpretation M₁ M₂} (hX : A.inputTransport = B.inputTransport)
    (hZ : A.predictionTransport = B.predictionTransport)
    (hGap : ∀ x, A.mechanismGap.app x =
      eqToHom (by rw [hZ]) ≫ B.mechanismGap.app x ≫ eqToHom (by rw [hX])) : A = B := by
  obtain ⟨iX, iZ, gap⟩ := A
  obtain ⟨iX', iZ', gap'⟩ := B
  dsimp only at hX hZ hGap
  subst hX hZ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hGap
  congr
  ext x
  exact hGap x

/-- The identity mechanism interpretation: nothing is transported and there is no gap. -/
def id (M : X₁ ⥤ Z₁) : MechanismInterpretation M M where
  inputTransport := 𝟭 X₁
  predictionTransport := 𝟭 Z₁
  mechanismGap := 𝟙 M

/-- **Composition of mechanism interpretations** (Equation 7.15). Transport inputs twice and
predictions twice. The gap pastes the first square, whiskered by the second prediction
transport, with the second square, whiskered by the first input transport. -/
def comp (A : MechanismInterpretation M₁ M₂) (B : MechanismInterpretation M₂ M₃) :
    MechanismInterpretation M₁ M₃ where
  inputTransport := A.inputTransport ⋙ B.inputTransport
  predictionTransport := A.predictionTransport ⋙ B.predictionTransport
  mechanismGap :=
    whiskerRight A.mechanismGap B.predictionTransport ≫
      whiskerLeft A.inputTransport B.mechanismGap

/-- The component of a composite mechanism gap at `x`: the first gap pushed through the second
prediction transport, followed by the second gap at the transported input. -/
@[simp] lemma comp_mechanismGap_app (A : MechanismInterpretation M₁ M₂)
    (B : MechanismInterpretation M₂ M₃) (x : X₁) :
    (A.comp B).mechanismGap.app x =
      B.predictionTransport.map (A.mechanismGap.app x) ≫
        B.mechanismGap.app (A.inputTransport.obj x) := rfl

/-- Composing with the identity interpretation on the left changes nothing. -/
theorem id_comp (A : MechanismInterpretation M₁ M₂) : (id M₁).comp A = A :=
  ext rfl rfl fun x => by
    simp only [id, comp, comp_obj, id_obj, NatTrans.comp_app, whiskerRight_app, NatTrans.id_app,
      CategoryTheory.Functor.map_id, whiskerLeft_app, Category.id_comp]
    exact eqToHom_sandwich _ _ _

/-- Composing with the identity interpretation on the right changes nothing. -/
theorem comp_id (A : MechanismInterpretation M₁ M₂) : A.comp (id M₂) = A :=
  ext rfl rfl fun x => by
    simp only [id, comp, comp_obj, id_obj, NatTrans.comp_app, whiskerRight_app, Functor.id_map,
      whiskerLeft_app, NatTrans.id_app, Category.comp_id]
    exact eqToHom_sandwich _ _ _

/-- **Composition is associative**, so a chain like Equation 7.15 has one meaning, whatever
the bracketing. -/
theorem comp_assoc (A : MechanismInterpretation M₁ M₂) (B : MechanismInterpretation M₂ M₃)
    (C : MechanismInterpretation M₃ M₄) : (A.comp B).comp C = A.comp (B.comp C) :=
  ext rfl rfl fun x => by
    simp only [comp, comp_obj, whiskerRight_comp, whiskerRight_twice, Category.assoc,
      NatTrans.comp_app, associator_hom_app, whiskerRight_app, Functor.comp_map,
      associator_inv_app, whiskerLeft_app, Category.id_comp, whiskerLeft_comp,
      whiskerLeft_twice, Category.comp_id]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

end MechanismInterpretation

/-! ### Basic interpretations -/

namespace BasicInterpretation

variable {Input : Type*} [Category Input] {Y₁ Y₂ Y₃ Y₄ : Type*} [Category Y₁] [Category Y₂]
  [Category Y₃] [Category Y₄]
  {M₁ : Input ⥤ Y₁} {M₂ : Input ⥤ Y₂} {M₃ : Input ⥤ Y₃} {M₄ : Input ⥤ Y₄}

/-- Two basic interpretations are equal when their transports are equal and their gaps agree
component by component. -/
@[ext (iff := false)]
theorem ext {A B : BasicInterpretation M₁ M₂}
    (hT : A.observationTransport = B.observationTransport)
    (hGap : ∀ x, A.mechanismGap.app x = eqToHom (by rw [hT]) ≫ B.mechanismGap.app x) :
    A = B := by
  obtain ⟨t, gap⟩ := A
  obtain ⟨t', gap'⟩ := B
  dsimp only at hT hGap
  subst hT
  simp only [eqToHom_refl, Category.id_comp] at hGap
  congr
  ext x
  exact hGap x

/-- The identity interpretation of a mechanism. -/
def id (M : Input ⥤ Y₁) : BasicInterpretation M M where
  observationTransport := 𝟭 Y₁
  mechanismGap := 𝟙 M

/-- **Composition of basic interpretations** (Equation 7.15 under the Basic Approximation).
Transport observations twice. The gap first transports the first gap, then applies the
second. -/
def comp (A : BasicInterpretation M₁ M₂) (B : BasicInterpretation M₂ M₃) :
    BasicInterpretation M₁ M₃ where
  observationTransport := A.observationTransport ⋙ B.observationTransport
  mechanismGap := whiskerRight A.mechanismGap B.observationTransport ≫ B.mechanismGap

/-- Composing with the identity basic interpretation on the left changes nothing. -/
theorem id_comp (A : BasicInterpretation M₁ M₂) : (id M₁).comp A = A :=
  ext rfl fun x => by
    simp only [id, comp, comp_obj, id_obj, NatTrans.comp_app, whiskerRight_app, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact eqToHom_comp_self _ _

/-- Composing with the identity basic interpretation on the right changes nothing. -/
theorem comp_id (A : BasicInterpretation M₁ M₂) : A.comp (id M₂) = A :=
  ext rfl fun x => by
    simp only [id, comp, comp_obj, id_obj, NatTrans.comp_app, whiskerRight_app, Functor.id_map,
      NatTrans.id_app, Category.comp_id]
    exact eqToHom_comp_self _ _

/-- **Composition of basic interpretations is associative**, so the chain of Equation 7.15
has one meaning, whatever the bracketing. -/
theorem comp_assoc (A : BasicInterpretation M₁ M₂) (B : BasicInterpretation M₂ M₃)
    (C : BasicInterpretation M₃ M₄) : (A.comp B).comp C = A.comp (B.comp C) :=
  ext rfl fun x => by
    simp only [comp, comp_obj, whiskerRight_comp, whiskerRight_twice, Category.assoc,
      NatTrans.comp_app, associator_hom_app, whiskerRight_app, Functor.comp_map,
      associator_inv_app, Category.id_comp]
    exact eqToHom_comp_self _ _

/-- **Errors accumulate along a chain** (not in the paper). If the second transport is
`L`-Lipschitz, the residual of the composite is at most `L` times the first residual plus
the second residual: `r_o(B ∘ A) ≤ L · r_o(A) + r_o(B)`. -/
theorem observationalResidual_comp_le {Index : Type*} [Category Index]
    (A : BasicInterpretation M₁ M₂) (B : BasicInterpretation M₂ M₃)
    (d₂ : LawvereMetric Y₂) (d₃ : LawvereMetric Y₃) {L : ℝ≥0∞}
    (lipschitz : LawvereMetric.IsLipschitz d₂ d₃ L B.observationTransport.obj)
    (evaluation : Index ⥤ Input) :
    (A.comp B).observationalResidual d₃ evaluation ≤
      L * A.observationalResidual d₂ evaluation + B.observationalResidual d₃ evaluation := by
  have middle := d₃.gapSize_triangle
    ((evaluation ⋙ M₁) ⋙ A.observationTransport ⋙ B.observationTransport)
    ((evaluation ⋙ M₂) ⋙ B.observationTransport) (evaluation ⋙ M₃)
  have stretch := d₂.gapSize_comp_le B.observationTransport lipschitz
    ((evaluation ⋙ M₁) ⋙ A.observationTransport) (evaluation ⋙ M₂)
  exact middle.trans (add_le_add stretch le_rfl)

/-- Composing does not involve the evaluation, so it commutes with restricting the
evaluation along `ι` (Section 6, Locality). This lets us read the reindexing `𝕀(ι)` at the
end of Equation 7.15 as "compose the interpretations, then restrict". -/
theorem comp_observationGap_restrict {Index K : Type*} [Category Index] [Category K]
    (A : BasicInterpretation M₁ M₂) (B : BasicInterpretation M₂ M₃)
    (evaluation : Index ⥤ Input) (ι : K ⥤ Index) :
    whiskerLeft ι ((A.comp B).observationGap evaluation) =
      (A.comp B).observationGap (ι ⋙ evaluation) := rfl

end BasicInterpretation

end Wanderings
