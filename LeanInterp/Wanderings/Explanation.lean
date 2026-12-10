import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Basic.Real.Basic

/-!
# Explanations (Section 5, "What's an explanation?"; Equations 5.2 and 5.3)

An explanation connects *evaluations* (inputs we choose to look at) to *observations*
(what we see) through a *mechanism* (what produces a prediction from an input).
The paper draws this as Figure 6 and writes `𝔼 = (𝕄, 𝕏, 𝕐)`.

Everything lives in ordinary categories. There are four of them:

* the **index category** `ℐ`, which lists the cases we look at;
* the **input category** `𝒳`, of possible evaluations;
* the **observation category** `𝒴`;
* the **prediction category** `𝒵`.

There are five functors:

* the **evaluation** `𝕏 : ℐ ⥤ 𝒳` picks the input of each case;
* the **observation** `𝕐 : ℐ ⥤ 𝒴` picks what we observe in each case;
* the **mechanism** `𝕄 : 𝒳 ⥤ 𝒵` turns an input into a prediction;
* the **analysis** `Δ : 𝒴 ⥤ 𝒵` reads an observation as a prediction;
* the **synthesis** `Σ : 𝒵 ⥤ 𝒴` reads a prediction as an observation.

A note on notation. Mathlib writes composition of functors left to right:
`F ⋙ G` means "first `F`, then `G`", which the paper writes `G ∘ F`.

Main declarations:

* `Explanation`: the five functors of Figure 6.
* `Explanation.prediction`: the prediction functor `ℤ = 𝕄 ∘ 𝕏`.
* `Explanation.PrecisionPair`, `Explanation.ResolutionPair`: the units and counits that
  measure the error of going back and forth between observations and predictions.
* `Explanation.PrecisionPair.toAdjunction`: with the triangle identities, analysis is left
  adjoint to synthesis, `Δ ⊣ Σ`.
* `Explanation.PrecisionPair.toEquivalence`: if the unit and counit are isomorphisms,
  observations and predictions are equivalent, `𝒴 ≃ 𝒵`.
* `Explanation.InfiniteFidelity`: Equation 5.2.
* `Explanation.IdealPrediction`, `Explanation.ofMechanism`: Equation 5.3.
-/

namespace Wanderings

open CategoryTheory

universe vI vX vY vZ uI uX uY uZ

/-- **An explanation** (Section 5, Figure 6). It is the triple `𝔼 = (𝕄, 𝕏, 𝕐)` together with
the analysis and synthesis functors that relate observations and predictions.

The four categories are parameters: `Index` is `ℐ`, `Input` is `𝒳`, `Obs` is `𝒴` and `Pred`
is `𝒵`. The paper calls `𝒳`, `𝒴`, `𝒵` the *data categories*. -/
structure Explanation (Index : Type uI) [Category.{vI} Index] (Input : Type uX)
    [Category.{vX} Input] (Obs : Type uY) [Category.{vY} Obs] (Pred : Type uZ)
    [Category.{vZ} Pred] where
  /-- The mechanism `𝕄 : 𝒳 → 𝒵`: it produces a prediction from an input. -/
  mechanism : Input ⥤ Pred
  /-- The evaluation `𝕏 : ℐ → 𝒳`: it selects the input of each case. -/
  evaluation : Index ⥤ Input
  /-- The observation `𝕐 : ℐ → 𝒴`: it selects what we observe in each case. -/
  observation : Index ⥤ Obs
  /-- The analysis `Δ : 𝒴 → 𝒵`: it reads an observation as a prediction. -/
  analysis : Obs ⥤ Pred
  /-- The synthesis `Σ : 𝒵 → 𝒴`: it reads a prediction as an observation. -/
  synthesis : Pred ⥤ Obs

namespace Explanation

variable {Index : Type uI} [Category.{vI} Index] {Input : Type uX} [Category.{vX} Input]
  {Obs : Type uY} [Category.{vY} Obs] {Pred : Type uZ} [Category.{vZ} Pred]
  (E : Explanation Index Input Obs Pred)

/-- **The prediction functor** `ℤ = 𝕄 ∘ 𝕏` (Section 5). For each case, run the mechanism on
the selected input. It is defined from the other data, not chosen. -/
def prediction : Index ⥤ Pred := E.evaluation ⋙ E.mechanism

/-- The prediction of case `i` is the mechanism applied to the evaluated input: `ℤ(i) = 𝕄(𝕏(i))`. -/
@[simp] lemma prediction_obj (i : Index) :
    E.prediction.obj i = E.mechanism.obj (E.evaluation.obj i) := rfl

/-! ### Precision and resolution -/

/-- **The precision pair** (Section 5). A unit `ω : id_𝒴 ⇒ Σ ∘ Δ` and a counit
`σ : Δ ∘ Σ ⇒ id_𝒵`. They measure the error of turning an observation into a prediction and
back (`ω`), and a prediction into an observation and back (`σ`). -/
structure PrecisionPair where
  /-- The precision unit `ω : id_𝒴 ⇒ Σ ∘ Δ`. -/
  unit : 𝟭 Obs ⟶ E.analysis ⋙ E.synthesis
  /-- The precision counit `σ : Δ ∘ Σ ⇒ id_𝒵`. -/
  counit : E.synthesis ⋙ E.analysis ⟶ 𝟭 Pred

/-- **The resolution pair** (Section 5). A unit `σ* : id_𝒵 ⇒ Δ ∘ Σ` and a counit
`ω* : Σ ∘ Δ ⇒ id_𝒴`. These go the other way round from the precision pair. -/
structure ResolutionPair where
  /-- The resolution unit `σ* : id_𝒵 ⇒ Δ ∘ Σ`. -/
  unit : 𝟭 Pred ⟶ E.synthesis ⋙ E.analysis
  /-- The resolution counit `ω* : Σ ∘ Δ ⇒ id_𝒴`. -/
  counit : E.analysis ⋙ E.synthesis ⟶ 𝟭 Obs

variable {E}

/-- The two **triangle identities** for the precision pair (the side quest in the appendix).
Analysing an observation, then going round the unit and counit, gives back the same
analysis; and likewise for synthesis. -/
structure PrecisionPair.TriangleIdentities (P : E.PrecisionPair) : Prop where
  /-- `Δ(ω_y) ≫ σ_{Δ y} = id` for every observation `y`. -/
  analysis_triangle : ∀ y : Obs,
    E.analysis.map (P.unit.app y) ≫ P.counit.app (E.analysis.obj y) = 𝟙 _
  /-- `ω_{Σ z} ≫ Σ(σ_z) = id` for every prediction `z`. -/
  synthesis_triangle : ∀ z : Pred,
    P.unit.app (E.synthesis.obj z) ≫ E.synthesis.map (P.counit.app z) = 𝟙 _

/-- **Section 5 claim.** "With the triangle identities of the side quest, the precision pair
makes analysis left adjoint to synthesis: `Δ ⊣ Σ`." We build that adjunction with Mathlib's
`Adjunction.mkOfUnitCounit`. -/
def PrecisionPair.toAdjunction (P : E.PrecisionPair) (h : P.TriangleIdentities) :
    E.analysis ⊣ E.synthesis :=
  Adjunction.mkOfUnitCounit
    { unit := P.unit
      counit := P.counit
      left_triangle := by
        ext y
        simpa using h.analysis_triangle y
      right_triangle := by
        ext z
        simpa using h.synthesis_triangle z }

/-- The unit of the adjunction built from a precision pair is the precision unit `ω`. -/
@[simp] lemma PrecisionPair.toAdjunction_unit (P : E.PrecisionPair) (h : P.TriangleIdentities) :
    (P.toAdjunction h).unit = P.unit := rfl

/-- The counit of the adjunction built from a precision pair is the precision counit `σ`. -/
@[simp] lemma PrecisionPair.toAdjunction_counit (P : E.PrecisionPair)
    (h : P.TriangleIdentities) : (P.toAdjunction h).counit = P.counit := rfl

/-- **Section 5 claim.** "If these units and counits exist and are isomorphisms, there is an
equivalence `𝒴 ≃ 𝒵`." The precision pair alone is enough. Mathlib's `Equivalence.mk`
even repairs the unit so that the triangle identities hold, so we do not need to assume
them. -/
noncomputable def PrecisionPair.toEquivalence (P : E.PrecisionPair) [IsIso P.unit]
    [IsIso P.counit] : Obs ≌ Pred :=
  CategoryTheory.Equivalence.mk E.analysis E.synthesis (asIso P.unit) (asIso P.counit)

/-- The forward functor of the equivalence built from a precision pair is the analysis `Δ`. -/
@[simp] lemma PrecisionPair.toEquivalence_functor (P : E.PrecisionPair) [IsIso P.unit]
    [IsIso P.counit] : P.toEquivalence.functor = E.analysis := rfl

/-- The resolution pair is the mirror image: with its triangle identities, synthesis is
left adjoint to analysis, `Σ ⊣ Δ`. The paper does not state this, but it is the same
argument with the roles of `𝒴` and `𝒵` swapped. -/
def ResolutionPair.toAdjunction (R : E.ResolutionPair)
    (h₁ : ∀ z : Pred, E.synthesis.map (R.unit.app z) ≫ R.counit.app (E.synthesis.obj z) = 𝟙 _)
    (h₂ : ∀ y : Obs, R.unit.app (E.analysis.obj y) ≫ E.analysis.map (R.counit.app y) = 𝟙 _) :
    E.synthesis ⊣ E.analysis :=
  Adjunction.mkOfUnitCounit
    { unit := R.unit
      counit := R.counit
      left_triangle := by
        ext z
        simpa using h₁ z
      right_triangle := by
        ext y
        simpa using h₂ y }

/-! ### The Infinite Fidelity and Ideal Prediction assumptions -/

variable (E)

/-- **The Infinite Fidelity Assumption** (Equation 5.2). There is no noise and perfect
resolution inside the explanation: analysis followed by synthesis is the identity on
observations, and synthesis followed by analysis is the identity on predictions. -/
def InfiniteFidelity : Prop :=
  E.analysis ⋙ E.synthesis = 𝟭 Obs ∧ E.synthesis ⋙ E.analysis = 𝟭 Pred

variable {E}

/-- Under Infinite Fidelity the precision pair can be taken to be identities (up to the
equalities of Equation 5.2). -/
def InfiniteFidelity.precisionPair (h : E.InfiniteFidelity) : E.PrecisionPair where
  unit := eqToHom h.1.symm
  counit := eqToHom h.2

/-- Under Infinite Fidelity the precision unit is an isomorphism (it is an identity). -/
instance (h : E.InfiniteFidelity) : IsIso h.precisionPair.unit := by
  dsimp [InfiniteFidelity.precisionPair]; infer_instance

/-- Under Infinite Fidelity the precision counit is an isomorphism (it is an identity). -/
instance (h : E.InfiniteFidelity) : IsIso h.precisionPair.counit := by
  dsimp [InfiniteFidelity.precisionPair]; infer_instance

/-- **Equation 5.2, conclusion.** Infinite Fidelity gives `𝒴 ≅ 𝒵`. We return the
equivalence whose functor is the analysis `Δ`. -/
noncomputable def InfiniteFidelity.equivalence (h : E.InfiniteFidelity) : Obs ≌ Pred :=
  h.precisionPair.toEquivalence

/-- **Equation 5.2, conclusion, on objects.** Infinite Fidelity, as we define it, already
says that `Δ` and `Σ` are inverse functors on the nose: an isomorphism of categories
`𝒴 ≅ 𝒵`, which is how the paper writes it. This theorem records one consequence: the
analysis is a bijection on objects. `SideQuest.equivalenceOfStrictInverses` turns the two
equations into an equivalence. -/
theorem InfiniteFidelity.analysis_bijective (h : E.InfiniteFidelity) :
    Function.Bijective E.analysis.obj := by
  have h₁ : ∀ y, E.synthesis.obj (E.analysis.obj y) = y := fun y => by
    simpa using congrArg (fun F => F.obj y) h.1
  have h₂ : ∀ z, E.analysis.obj (E.synthesis.obj z) = z := fun z => by
    simpa using congrArg (fun F => F.obj z) h.2
  exact ⟨fun a b hab => by rw [← h₁ a, hab, h₁ b], fun z => ⟨_, h₂ z⟩⟩

end Explanation

/-! ### Ideal Prediction (Equation 5.3) -/

namespace Explanation

variable {Index : Type uI} [Category.{vI} Index] {Input : Type uX} [Category.{vX} Input]
  {Obs : Type uY} [Category.{vY} Obs]

/-- **The Ideal Prediction Assumption** (Equation 5.3). Predictions and observations live
in the same category (`𝒵 ≡ 𝒴`), analysis and synthesis are identities, and what we observe
is exactly what the mechanism predicts: `𝕐 = ℤ = 𝕄 ∘ 𝕏`. -/
def IdealPrediction (E : Explanation Index Input Obs Obs) : Prop :=
  E.analysis = 𝟭 Obs ∧ E.synthesis = 𝟭 Obs ∧ E.observation = E.prediction

/-- Ideal Prediction (5.3) is stricter than Infinite Fidelity (5.2), as the paper says. -/
theorem IdealPrediction.infiniteFidelity {E : Explanation Index Input Obs Obs}
    (h : E.IdealPrediction) : E.InfiniteFidelity := by
  obtain ⟨hΔ, hSyn, -⟩ := h
  constructor <;> simp [hΔ, hSyn, Functor.id_comp]

/-- **The explanation determined by a mechanism and an evaluation** (Equation 5.3).
Given `𝕏 : ℐ → 𝒳` and `𝕄 : 𝒳 → 𝒴`, the ideal explanation observes exactly what it
predicts. From Section 6 on, the paper works only with explanations of this form. -/
def ofMechanism (evaluation : Index ⥤ Input) (mechanism : Input ⥤ Obs) :
    Explanation Index Input Obs Obs where
  mechanism := mechanism
  evaluation := evaluation
  observation := evaluation ⋙ mechanism
  analysis := 𝟭 Obs
  synthesis := 𝟭 Obs

/-- `ofMechanism` satisfies Ideal Prediction. -/
theorem ofMechanism_idealPrediction (evaluation : Index ⥤ Input) (mechanism : Input ⥤ Obs) :
    (ofMechanism evaluation mechanism).IdealPrediction :=
  ⟨rfl, rfl, rfl⟩

/-- Every explanation satisfying Ideal Prediction is of the form `ofMechanism`. -/
theorem IdealPrediction.eq_ofMechanism {E : Explanation Index Input Obs Obs}
    (h : E.IdealPrediction) : E = ofMechanism E.evaluation E.mechanism := by
  obtain ⟨hΔ, hSyn, hY⟩ := h
  cases E
  simp_all [ofMechanism, prediction]

end Explanation

/-! ### Scope (Section 5): a global and a local explanation of the same function

The paper's scope example takes `𝒳 = 𝒴 = ℝ`. The global explanation `𝔼_G` indexes every
real number. The local explanation `𝔼_L` indexes the single input `1`. We use discrete
categories: a set seen as a category with only identity arrows. -/

namespace ScopeExample

/-- The mechanism of both explanations: squaring, seen as a functor between discrete
categories. -/
def square : Discrete ℝ ⥤ Discrete ℝ := Discrete.functor fun x => Discrete.mk (x * x)

/-- `𝔼_G`: the index category is all of `ℝ`, so the scope covers every input. -/
def global : Explanation (Discrete ℝ) (Discrete ℝ) (Discrete ℝ) (Discrete ℝ) :=
  Explanation.ofMechanism (𝟭 _) square

/-- `𝔼_L`: the index category is the one-point category, which selects the input `1`. -/
def «local» : Explanation (Discrete PUnit) (Discrete ℝ) (Discrete ℝ) (Discrete ℝ) :=
  Explanation.ofMechanism (Discrete.functor fun _ => Discrete.mk 1) square

/-- The local explanation observes only `1 * 1 = 1`, whatever the rest of `𝒳` is. -/
example : («local».observation.obj ⟨PUnit.unit⟩).as = 1 := by
  simp [«local», Explanation.ofMechanism, square]

end ScopeExample

end Wanderings
