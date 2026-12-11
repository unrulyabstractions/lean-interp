import LeanInterp.Bridges.CompositionalWanderings.Basic
import LeanInterp.CompositionalAbstraction.Component
import LeanInterp.Wanderings.Diagram
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian

/-!
# From Wanderings interpretations back to Lorenz and Tull's abstractions

Wanderings (Section 5, Equations 5.4 and 5.5) sees an explanation as a diagram. The
**shape** `𝒮` has four objects: the apex `ℐ` (the index object), the input, the observation
and the prediction. It has five generating arrows: evaluation, observation, mechanism,
analysis and synthesis. A diagram is a functor from the free category on `𝒮` to `Cat`. The
**free category** has as arrows the paths of generating arrows. `Cat` is the category of
categories and functors.

L-T (Definitions 5 and 6) see a model as a functor from the free category on a **signature**
(types and queries) to a semantics category `C`.

These are the same kind of object. The shape is a signature whose types are the four shape
objects and whose queries are the five generating arrows. An explanation is then an L-T model
of that signature in `C = Cat` (`explanationModel`), and its L-T functor is its Wanderings
diagram (`explanationModel_functor`). In `Cat`, every functor satisfies L-T's determinism
condition (Equation (2)), which Definition 14 requires.

Under this reading, an interpretation with perfect transport (Equation 5.17) is an L-T
downward abstraction (Definition 15) when its transports are epimorphisms in `Cat`. The maps
on types and queries are identities, and the component at the apex is the identity.

## Main results

* `consistent_iff_perfectTransport`: Equation (15) for every generating arrow is the same as
  perfect observational transport (Equation 5.17).
* `PerfectTransport.toDownward`, `toDownward_natTrans`: a strict interpretation with epic
  transports is a downward abstraction, and its natural transformation of Definition 15 is the
  natural transformation of Equation 5.17.
* `PerfectTransport.toComponent`, `toComponent_toDownward_tau`: the same interpretation is an
  L-T component-level abstraction (Definition 46) whose structure functor is the identity of
  the shape, and Proposition 47 gives back the transports.
* `strictTransformation_eq_liftNatTrans`: both formalizations prove "naturality on generators
  is enough on a free category", and the two constructions agree.

## Where the frameworks differ

The examples live in `ShapeExamples.lean`. The functor `negation` at the end of this file is
used there.

* `NonEpicExample`: Wanderings' transports need not be epic. A strict interpretation can
  transport into a larger input category, and then it is not an L-T type alignment.
* `MovingApexExample`: L-T's abstraction map may move the apex. A downward abstraction whose
  component at the apex relabels the cases is no Wanderings interpretation, which must be the
  identity at `ℐ`.
-/

noncomputable section

namespace CompositionalWanderings

open CategoryTheory CompositionalAbstraction Wanderings

universe v u

/-- `Cat` is a **copy-discard category**: copying is the diagonal into the product of
categories, and discarding is the unique functor to the terminal category. We take the
structure that Mathlib builds for every Cartesian monoidal category. Every functor is then
deterministic (Equation (2) of L-T). -/
instance catCopyDiscard : CopyDiscardCategory Cat.{v, u} :=
  CartesianCopyDiscard.ofCartesianMonoidalCategory

/-! ### Explanations are L-T models of the shape signature -/

/-- **The shape as an L-T signature** (Definitions 5 and 8). Its types are the four objects of
the shape `𝒮` and its queries are the five generating arrows: evaluation, observation,
mechanism, analysis and synthesis. -/
def shapeSignature : QuerySignature.{0, 0} := ⟨ShapeObject, ShapeArrow⟩

-- `t` marks the target and `p` the proxy. `X` is the input, `Y` the observation and `Z` the
-- prediction category.
variable {Index Xt Yt Zt Xp Yp Zp : Type u} [Category.{v} Index] [Category.{v} Xt]
  [Category.{v} Yt] [Category.{v} Zt] [Category.{v} Xp] [Category.{v} Yp] [Category.{v} Zp]

/-- **An explanation as an L-T model** (Definition 6) of the shape signature in `Cat`. Each
shape object goes to its category and each generating arrow to its functor. -/
def explanationModel (E : Explanation Index Xt Yt Zt) : QueryModel shapeSignature Cat.{v, u} :=
  ⟨E.diagramOnGenerators.obj, E.diagramOnGenerators.map⟩

/-- The L-T functor of the model, out of the free category on the shape signature, is the
Wanderings diagram `diag(𝔼) : 𝒮 ⥤ Cat` (Equations 5.4 and 5.5). -/
theorem explanationModel_functor (E : Explanation Index Xt Yt Zt) :
    (explanationModel E).functor = E.diagram := rfl

variable {Et : Explanation Index Xt Yt Zt} {Ep : Explanation Index Xp Yp Zp}

/-- The components of an interpretation at the four shape objects: the identity at the apex
`ℐ` and the three transports `𝘐𝕏`, `𝘐𝕐`, `𝘐ℤ` elsewhere (Equation 5.12). -/
def transportComponents (inputTransport : Xt ⥤ Xp) (observationTransport : Yt ⥤ Yp)
    (predictionTransport : Zt ⥤ Zp) :
    ∀ a : ShapeObject, (explanationModel Et).obj a ⟶ (explanationModel Ep).obj a
  | .index => 𝟙 _
  | .input => inputTransport.toCatHom
  | .observation => observationTransport.toCatHom
  | .prediction => predictionTransport.toCatHom

/-- **The type alignment of an interpretation** (Definition 14). The map on types is the
identity, and `τ_a` is the transport at `a`. L-T ask every `τ_a` to be epic, so this needs
epic transports. -/
def transportAlignment (inputTransport : Xt ⥤ Xp) (observationTransport : Yt ⥤ Yp)
    (predictionTransport : Zt ⥤ Zp)
    (epi : ∀ a, Epi (transportComponents (Et := Et) (Ep := Ep) inputTransport
      observationTransport predictionTransport a)) :
    TypeAlignment (explanationModel Et).obj (explanationModel Ep).obj where
  typeMap a := a
  tau := transportComponents inputTransport observationTransport predictionTransport
  tau_epi := epi
  tau_deterministic _ := inferInstance

/-- **Equation (15) is Equation 5.17.** For transports at the four shape objects, with the
identity at the apex, L-T consistency at every generating arrow is the same as Wanderings'
perfect observational transport. Epic transports are needed only to form the alignment. -/
theorem consistent_iff_perfectTransport (inputTransport : Xt ⥤ Xp)
    (observationTransport : Yt ⥤ Yp) (predictionTransport : Zt ⥤ Zp)
    (epi : ∀ a, Epi (transportComponents (Et := Et) (Ep := Ep) inputTransport
      observationTransport predictionTransport a)) :
    (∀ {a b : ShapeObject} (f : ShapeArrow a b),
        (transportAlignment inputTransport observationTransport predictionTransport epi).Consistent
          ((explanationModel Et).sem f) ((explanationModel Ep).sem f)) ↔
      Wanderings.Interpretation.PerfectTransport Et Ep inputTransport observationTransport
        predictionTransport := by
  constructor
  · intro h
    exact ⟨congrArg Cat.Hom.toFunctor (h ShapeArrow.evaluation),
      congrArg Cat.Hom.toFunctor (h ShapeArrow.observation),
      congrArg Cat.Hom.toFunctor (h ShapeArrow.mechanism),
      congrArg Cat.Hom.toFunctor (h ShapeArrow.analysis),
      congrArg Cat.Hom.toFunctor (h ShapeArrow.synthesis)⟩
  · intro h a b f
    cases f <;> apply Cat.ext
    · exact h.evaluation_eq
    · exact h.observation_eq
    · exact h.mechanism_eq
    · exact h.analysis_eq
    · exact h.synthesis_eq

/-- **Perfect transport with epic transports gives a downward abstraction** (Equation 5.17
to Definition 15). The maps on types and queries are identities, and `τ` is the transport. -/
def PerfectTransport.toDownward {inputTransport : Xt ⥤ Xp} {observationTransport : Yt ⥤ Yp}
    {predictionTransport : Zt ⥤ Zp}
    (h : Wanderings.Interpretation.PerfectTransport Et Ep inputTransport observationTransport
      predictionTransport)
    (epi : ∀ a, Epi (transportComponents (Et := Et) (Ep := Ep) inputTransport
      observationTransport predictionTransport a)) :
    DownwardAbstraction (explanationModel Et) (explanationModel Ep) where
  toTypeAlignment := transportAlignment inputTransport observationTransport predictionTransport epi
  queryMap f := f
  consistent f :=
    (consistent_iff_perfectTransport inputTransport observationTransport predictionTransport
      epi).2 h f

/-- **The two natural transformations agree.** The natural transformation of the downward
abstraction (Definition 15, `DownwardAbstraction.natTrans`) is the strict transformation of
diagrams of Equation 5.17 (`PerfectTransport.toNatTrans`). -/
theorem toDownward_natTrans {inputTransport : Xt ⥤ Xp} {observationTransport : Yt ⥤ Yp}
    {predictionTransport : Zt ⥤ Zp}
    (h : Wanderings.Interpretation.PerfectTransport Et Ep inputTransport observationTransport
      predictionTransport)
    (epi : ∀ a, Epi (transportComponents (Et := Et) (Ep := Ep) inputTransport
      observationTransport predictionTransport a)) :
    (PerfectTransport.toDownward h epi).natTrans = h.toNatTrans := by
  ext a
  cases a <;> rfl

/-- **The two formalizations build the same natural transformation.** Wanderings'
`strictTransformation` (Equation 5.17) and L-T's `liftNatTrans` (Definition 15) both build a
natural transformation between functors out of a free category from components that commute
with the generators. Here `⥤q` is a prefunctor: a map of objects and generating arrows. The
two constructions are equal. -/
theorem strictTransformation_eq_liftNatTrans {Dt Dp : ShapeObject ⥤q Cat.{v, u}}
    (app : ∀ a, Dt.obj a ⟶ Dp.obj a)
    (comm : ∀ {a b : ShapeObject} (f : a ⟶ b), Dt.map f ≫ app b = app a ≫ Dp.map f) :
    strictTransformation app comm = liftNatTrans Dt Dp app comm := rfl

/-! ### Component-level abstraction with the identity on the shape -/

/-- **An explanation as an L-T abstract query model** (Definitions 7 and 9). The structure
category is the shape `𝒮`, the semantics functor is the diagram `diag(𝔼)`, and each query (a
generating arrow) is sent to its one-step path. -/
def explanationAbstractModel (E : Explanation Index Xt Yt Zt) : AbstractQueryModel Cat.{v, u} where
  Struct := Shape
  interp := E.diagram
  Q := shapeSignature
  abs := Paths.of ShapeObject

/-- **Perfect transport with epic transports gives a component-level abstraction**
(Equation 5.12 against Definition 46). L-T's structure functor `π^S` maps high-level diagrams
to low-level diagrams. Here it is the identity of the shape, and `τ` is the strict
transformation of Equation 5.17. Remark: a general component-level abstraction may send a
generating arrow to a path of several arrows. An interpretation compares two diagrams of the
same shape, so it has no room for this. -/
def PerfectTransport.toComponent {inputTransport : Xt ⥤ Xp} {observationTransport : Yt ⥤ Yp}
    {predictionTransport : Zt ⥤ Zp}
    (h : Wanderings.Interpretation.PerfectTransport Et Ep inputTransport observationTransport
      predictionTransport)
    (epi : ∀ a, Epi (transportComponents (Et := Et) (Ep := Ep) inputTransport
      observationTransport predictionTransport a)) :
    ComponentAbstraction (explanationAbstractModel Et) (explanationAbstractModel Ep) where
  typeMap a := a
  queryMap f := f
  structFunctor := 𝟭 Shape
  tau := h.toNatTrans
  tau_epi a := by
    cases a
    exacts [epi .index, epi .input, epi .observation, epi .prediction]
  tau_deterministic _ := inferInstance
  square_obj _ := rfl
  square_map _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Proposition 47 gives back the transports.** L-T's Proposition 47 builds a downward
abstraction from the component-level abstraction `PerfectTransport.toComponent`. Its
abstraction maps are the transports, as in `PerfectTransport.toDownward`. -/
theorem toComponent_toDownward_tau {inputTransport : Xt ⥤ Xp} {observationTransport : Yt ⥤ Yp}
    {predictionTransport : Zt ⥤ Zp}
    (h : Wanderings.Interpretation.PerfectTransport Et Ep inputTransport observationTransport
      predictionTransport)
    (epi : ∀ a, Epi (transportComponents (Et := Et) (Ep := Ep) inputTransport
      observationTransport predictionTransport a)) (a : ShapeObject) :
    (PerfectTransport.toComponent h epi).toDownward.tau a =
      transportComponents inputTransport observationTransport predictionTransport a := by
  cases a <;> rfl

/-! ### Negation on Booleans, as a functor -/

/-- Negation of Booleans, as a functor between codiscrete categories. -/
def negation : Codiscrete Bool ⥤ Codiscrete Bool := Codiscrete.functorOfFun not

/-- Negating twice does nothing. -/
theorem negation_comp_negation : negation ⋙ negation = 𝟭 _ :=
  codiscrete_functor_ext fun x ↦ by simp [negation, Codiscrete.functorOfFun, Codiscrete.functor]

/-- Negation is an epimorphism in `Cat`: it is its own inverse, so it has a right inverse. -/
instance negation_epi : Epi negation.toCatHom := by
  have : IsSplitEpi negation.toCatHom :=
    IsSplitEpi.mk' ⟨negation.toCatHom, Cat.ext negation_comp_negation⟩
  infer_instance

end CompositionalWanderings
