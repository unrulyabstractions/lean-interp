import LeanInterp.Wanderings.Interpretation
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Oplax

/-!
# The shape of an explanation and interpretations as transformations
(Section 5; Equations 5.4, 5.5, 5.10 to 5.12, 5.17; footnote 32)

An explanation is a pattern of categories and functors. The paper isolates that pattern as
a *shape category* `𝒮`. An explanation is then a functor `𝒮 → Cat` that picks out its
categories and functors: its *diagram*. All explanations we compare send the apex of the
shape to the same index category `ℐ`.

The shape has four objects (index, input, observation, prediction) and five generating
arrows (evaluation, observation, mechanism, analysis, synthesis). We build `𝒮` as the free
category on this quiver (Mathlib's `Paths`). A functor out of a free category is the same
thing as a map on the generators, so the diagram is determined by the five functors.

An interpretation is then "a transformation between the two diagrams that is the identity
at `ℐ`". It has a functor `𝘐_a` for each object `a` of the shape and a comparison 2-cell
`φ_f : 𝘐_b ∘ 𝔻_t(f) ⇒ 𝔻_p(f) ∘ 𝘐_a` for each arrow `f : a → b`.

Main declarations:

* `ShapeObject`, `ShapeArrow`, `Shape`: the shape category `𝒮`.
* `Explanation.diagramOnGenerators`, `Explanation.diagram`: the diagram selection operator
  `diag : Expl → [𝒮, Cat]` of Equations 5.4 and 5.5.
* `GeneratorTransformation`: the data of Equation 5.12 on generating arrows.
* `Interpretation.toGeneratorTransformation`, `GeneratorTransformation.toInterpretation`,
  `Interpretation.toGeneratorTransformation_toInterpretation`: an interpretation is the same
  data as such a transformation.
* `strictTransformation`: Equation 5.17. Under perfect transport the interpretation is a
  strict natural transformation `diag 𝔼_t ⟶ diag 𝔼_p` in `[𝒮, Cat]`.
* `InterpretationExtendsToOplax`: footnote 32, stated as an open claim.
-/

namespace Wanderings

open CategoryTheory Functor

universe v u

/-! ### The shape category -/

/-- The four objects of the shape `𝒮` of an explanation. -/
inductive ShapeObject
  /-- The apex, sent to the index category `ℐ`. -/
  | index
  /-- Sent to the input category `𝒳`. -/
  | input
  /-- Sent to the observation category `𝒴`. -/
  | observation
  /-- Sent to the prediction category `𝒵`. -/
  | prediction
  deriving DecidableEq

/-- The five generating arrows of the shape `𝒮` of an explanation (Figure 6). -/
inductive ShapeArrow : ShapeObject → ShapeObject → Type
  /-- Sent to the evaluation `𝕏 : ℐ → 𝒳`. -/
  | evaluation : ShapeArrow .index .input
  /-- Sent to the observation `𝕐 : ℐ → 𝒴`. -/
  | observation : ShapeArrow .index .observation
  /-- Sent to the mechanism `𝕄 : 𝒳 → 𝒵`. -/
  | mechanism : ShapeArrow .input .prediction
  /-- Sent to the analysis `Δ : 𝒴 → 𝒵`. -/
  | analysis : ShapeArrow .observation .prediction
  /-- Sent to the synthesis `Σ : 𝒵 → 𝒴`. -/
  | synthesis : ShapeArrow .prediction .observation

/-- The generating arrows of the shape category `𝒮` make its objects a quiver. -/
instance : Quiver ShapeObject := ⟨ShapeArrow⟩

/-- **The shape category** `𝒮` (Section 5): the free category on the five generating arrows.
Its morphisms are finite paths of generating arrows, such as "evaluation, then mechanism". -/
abbrev Shape := Paths ShapeObject

/-! ### The diagram of an explanation -/

namespace Explanation

variable {Index Input Obs Pred : Type u} [Category.{v} Index] [Category.{v} Input]
  [Category.{v} Obs] [Category.{v} Pred] (E : Explanation Index Input Obs Pred)

/-- The diagram of an explanation on generators: each shape object goes to the matching
category, and each generating arrow to the matching functor. -/
def diagramOnGenerators : ShapeObject ⥤q Cat.{v, u} where
  obj
    | .index => Cat.of Index
    | .input => Cat.of Input
    | .observation => Cat.of Obs
    | .prediction => Cat.of Pred
  map
    | .evaluation => E.evaluation.toCatHom
    | .observation => E.observation.toCatHom
    | .mechanism => E.mechanism.toCatHom
    | .analysis => E.analysis.toCatHom
    | .synthesis => E.synthesis.toCatHom

/-- **The diagram of an explanation** `𝔻 := diag(𝔼)` (Equations 5.4 and 5.5). It is the
functor `𝒮 → Cat` that selects the explanation's categories and functors. A path of arrows
in the shape goes to the composite functor. -/
def diagram : Shape ⥤ Cat.{v, u} := Paths.lift E.diagramOnGenerators

/-- The diagram sends the arrow "evaluation, then mechanism" of the shape to the prediction
functor `ℤ = 𝕄 ∘ 𝕏`. So the prediction functor is part of the diagram, as the paper says
("canonically defined"). -/
theorem diagram_map_prediction :
    (E.diagram.map ((Paths.of ShapeObject).map ShapeArrow.evaluation ≫
        (Paths.of ShapeObject).map ShapeArrow.mechanism)).toFunctor = E.prediction := by
  simp [diagram, diagramOnGenerators, prediction]
  rfl

end Explanation

/-! ### Interpretations as transformations of diagrams (Equation 5.12) -/

/-- **The approximation transformation on generators** (Equation 5.12).
Given two diagrams on generators that agree at the apex (`hIndex`), this is: a functor
`app a : 𝔻_t(a) → 𝔻_p(a)` for every shape object, which is the identity at the apex, and a
2-cell `gap f : 𝘐_b ∘ 𝔻_t(f) ⇒ 𝔻_p(f) ∘ 𝘐_a` for every generating arrow `f : a → b`.
Its direction is the one the paper spells out in footnote 32. -/
structure GeneratorTransformation (Dt Dp : ShapeObject ⥤q Cat.{v, u})
    (hIndex : Dt.obj .index = Dp.obj .index) where
  /-- The transport functor `𝘐_a` at each shape object. -/
  app : ∀ a : ShapeObject, Dt.obj a ⟶ Dp.obj a
  /-- The transport at the apex is the identity of `ℐ`. -/
  app_index : app .index = eqToHom hIndex
  /-- The comparison 2-cell `φ_f : 𝘐_b ∘ 𝔻_t(f) ⇒ 𝔻_p(f) ∘ 𝘐_a`. -/
  gap : ∀ {a b : ShapeObject} (f : a ⟶ b), Dt.map f ≫ app b ⟶ app a ≫ Dp.map f

variable {Index Xt Yt Zt Xp Yp Zp : Type u} [Category.{v} Index] [Category.{v} Xt]
  [Category.{v} Yt] [Category.{v} Zt] [Category.{v} Xp] [Category.{v} Yp] [Category.{v} Zp]
  {Et : Explanation Index Xt Yt Zt} {Ep : Explanation Index Xp Yp Zp}

/-- **Every interpretation is an approximation transformation** (Equation 5.12). The
transports become the components and the five gaps `φ𝕏, φ𝕐, φ𝕄, φΔ, φΣ` become the 2-cells
at the five generating arrows. -/
def Interpretation.toGeneratorTransformation (I : Interpretation Et Ep) :
    GeneratorTransformation Et.diagramOnGenerators Ep.diagramOnGenerators rfl where
  app
    | .index => 𝟙 _
    | .input => I.inputTransport.toCatHom
    | .observation => I.observationTransport.toCatHom
    | .prediction => I.predictionTransport.toCatHom
  app_index := rfl
  gap := fun {a b} f => match a, b, f with
    | _, _, ShapeArrow.evaluation => NatTrans.toCatHom₂ I.evaluationGap
    | _, _, ShapeArrow.observation => NatTrans.toCatHom₂ I.observationGap
    | _, _, ShapeArrow.mechanism => NatTrans.toCatHom₂ I.mechanismGap
    | _, _, ShapeArrow.analysis => NatTrans.toCatHom₂ I.analysisGap
    | _, _, ShapeArrow.synthesis => NatTrans.toCatHom₂ I.synthesisGap

/-- **Every approximation transformation is an interpretation** (Equation 5.12, converse).
We read the transports off the components. At the two arrows out of the apex we use that
the apex component is the identity. -/
def GeneratorTransformation.toInterpretation
    (A : GeneratorTransformation Et.diagramOnGenerators Ep.diagramOnGenerators rfl) :
    Interpretation Et Ep where
  inputTransport := (A.app .input).toFunctor
  observationTransport := (A.app .observation).toFunctor
  predictionTransport := (A.app .prediction).toFunctor
  evaluationGap :=
    (A.gap ShapeArrow.evaluation).toNatTrans ≫
      eqToHom (by rw [A.app_index]; rfl)
  observationGap :=
    (A.gap ShapeArrow.observation).toNatTrans ≫
      eqToHom (by rw [A.app_index]; rfl)
  mechanismGap := (A.gap ShapeArrow.mechanism).toNatTrans
  analysisGap := (A.gap ShapeArrow.analysis).toNatTrans
  synthesisGap := (A.gap ShapeArrow.synthesis).toNatTrans

/-- Going from an interpretation to its transformation and back gives the interpretation
we started from. So the transformation of Equation 5.12 carries exactly the data of
Definition 5.7, nothing lost. -/
@[simp] theorem Interpretation.toGeneratorTransformation_toInterpretation
    (I : Interpretation Et Ep) : I.toGeneratorTransformation.toInterpretation = I := by
  cases I
  dsimp only [GeneratorTransformation.toInterpretation, Interpretation.toGeneratorTransformation]
  congr 1 <;>
  · ext i
    erw [NatTrans.comp_app, eqToHom_app, Category.comp_id]
    rfl

/-! ### Strict interpretations are natural transformations (Equation 5.17) -/

/-- A family of functors that commutes on the nose with every generating arrow is a natural
transformation between the diagrams in the 1-category `[𝒮, Cat]`. We check naturality on
paths by induction on their length. -/
def strictTransformation {Dt Dp : ShapeObject ⥤q Cat.{v, u}}
    (app : ∀ a, Dt.obj a ⟶ Dp.obj a)
    (comm : ∀ {a b : ShapeObject} (f : a ⟶ b), Dt.map f ≫ app b = app a ≫ Dp.map f) :
    Paths.lift Dt ⟶ Paths.lift Dp where
  app a := app a
  naturality := by
    intro a b p
    induction p with
    | nil => rfl
    | cons p f ih =>
      exact (congrArg (fun g => (Paths.lift Dt).map p ≫ g) (comm f)).trans
        (congrArg (fun g => g ≫ Dp.map f) ih)

/-- **Equation 5.17.** Under perfect observational transport, an interpretation is a
strict natural transformation `diag(𝔼_t) ⟶ diag(𝔼_p)` whose component at the apex is the
identity of `ℐ`. -/
def Interpretation.PerfectTransport.toNatTrans {inputTransport : Xt ⥤ Xp}
    {observationTransport : Yt ⥤ Yp} {predictionTransport : Zt ⥤ Zp}
    (h : Interpretation.PerfectTransport Et Ep inputTransport observationTransport
      predictionTransport) :
    Et.diagram ⟶ Ep.diagram :=
  strictTransformation
    (fun
      | .index => 𝟙 _
      | .input => inputTransport.toCatHom
      | .observation => observationTransport.toCatHom
      | .prediction => predictionTransport.toCatHom)
    (fun f => by
      cases f <;> apply Cat.ext
      · exact h.evaluation_eq
      · exact h.observation_eq
      · exact h.mechanism_eq
      · exact h.analysis_eq
      · exact h.synthesis_eq)

/-- The strict transformation of Equation 5.17 is the identity at the apex `ℐ`. -/
theorem Interpretation.PerfectTransport.toNatTrans_app_index {inputTransport : Xt ⥤ Xp}
    {observationTransport : Yt ⥤ Yp} {predictionTransport : Zt ⥤ Zp}
    (h : Interpretation.PerfectTransport Et Ep inputTransport observationTransport
      predictionTransport) :
    h.toNatTrans.app ShapeObject.index = 𝟙 (Cat.of Index) := rfl

/-! ### Footnote 32 (open) -/

/-- **Footnote 32 (stated, not proved here).** "This is an oplax natural transformation, so
interpretations are the arrows of the oplax version of `[𝒮, Cat]`."

Our precise reading, in Mathlib's terms. Each diagram `𝒮 → Cat` is an oplax functor
`LocallyDiscrete 𝒮 → Cat` (`Functor.toOplaxFunctor'`). The claim is that every
interpretation extends to an `Oplax.OplaxTrans` between them whose components are the
transports and whose 2-cells at the generating arrows are the gaps. The 2-cells at longer
paths come from pasting the generator 2-cells; what remains is to check Mathlib's
coherence axioms (`naturality_id`, `naturality_comp`) for that pasting. -/
def InterpretationExtendsToOplax : Prop :=
  ∀ {Index Xt Yt Zt Xp Yp Zp : Type u} [Category.{v} Index] [Category.{v} Xt]
    [Category.{v} Yt] [Category.{v} Zt] [Category.{v} Xp] [Category.{v} Yp] [Category.{v} Zp]
    {Et : Explanation Index Xt Yt Zt} {Ep : Explanation Index Xp Yp Zp}
    (I : Interpretation Et Ep),
    ∃ η : Oplax.OplaxTrans Et.diagram.toOplaxFunctor' Ep.diagram.toOplaxFunctor',
      (∀ a : ShapeObject, η.app ⟨a⟩ = I.toGeneratorTransformation.app a) ∧
      (∀ {a b : ShapeObject} (f : a ⟶ b),
        HEq (η.naturality ⟨(Paths.of ShapeObject).map f⟩) (I.toGeneratorTransformation.gap f))

end Wanderings
