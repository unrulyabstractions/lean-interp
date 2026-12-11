import LeanInterp.Bridges.CompositionalWanderings.Shape

/-!
# Examples for the shape-level bridge

Three small explanations, all built from codiscrete categories on `Bool` and `Unit`.

* `NegationExample`: a strict interpretation whose transports are all negation. Its transports
  are epic, so it is a downward abstraction and a component-level abstraction of L-T, with
  non-identity `τ`. This checks that the hypotheses of `PerfectTransport.toDownward` and
  `PerfectTransport.toComponent` can be met in a non-trivial case.
* `NonEpicExample`: a strict interpretation whose input transport is not epic. It is a
  Wanderings interpretation but gives no L-T type alignment.
* `MovingApexExample`: an L-T downward abstraction between two explanation models whose
  component at the apex negates the cases. No Wanderings interpretation has these components.
-/

noncomputable section

namespace CompositionalWanderings

open CategoryTheory CompositionalAbstraction Wanderings

/-! ### A strict interpretation that is a downward abstraction -/

namespace NegationExample

/-- The target: cases and inputs are Booleans, the evaluation is the identity, and the
mechanism negates. -/
def target :
    Explanation (Codiscrete Bool) (Codiscrete Bool) (Codiscrete Bool) (Codiscrete Bool) :=
  Explanation.ofMechanism (𝟭 _) negation

/-- The proxy: the evaluation negates the case, and the mechanism negates again. -/
def proxy :
    Explanation (Codiscrete Bool) (Codiscrete Bool) (Codiscrete Bool) (Codiscrete Bool) :=
  Explanation.ofMechanism negation negation

/-- Negating every input, observation and prediction makes every square commute. -/
theorem perfect :
    Wanderings.Interpretation.PerfectTransport target proxy negation negation negation :=
  ⟨codiscrete_functor_ext fun _ ↦ rfl, codiscrete_functor_ext fun _ ↦ rfl,
    codiscrete_functor_ext fun _ ↦ rfl, codiscrete_functor_ext fun _ ↦ rfl,
    codiscrete_functor_ext fun _ ↦ rfl⟩

/-- Every component is epic: the identity at the apex, and negation elsewhere. -/
theorem epi : ∀ a, Epi (transportComponents (Et := target) (Ep := proxy) negation negation
    negation a)
  | .index => inferInstanceAs (Epi (𝟙 _))
  | .input => negation_epi
  | .observation => negation_epi
  | .prediction => negation_epi

/-- The downward abstraction of L-T that the strict interpretation gives. -/
def downward : DownwardAbstraction (explanationModel target) (explanationModel proxy) :=
  PerfectTransport.toDownward perfect epi

/-- Its abstraction map on inputs is negation, not the identity, so the example is not
degenerate. -/
theorem downward_tau_input_ne_id :
    downward.tau ShapeObject.input ≠ 𝟙 (Cat.of (Codiscrete Bool)) := by
  intro h
  have := congrArg (fun F : Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete Bool) ↦
    (F.toFunctor.obj ⟨false⟩).as) h
  exact Bool.noConfusion this

/-- The same interpretation as a component-level abstraction (Definition 46), with the identity
of the shape as its structure functor. -/
def component :
    ComponentAbstraction (explanationAbstractModel target) (explanationAbstractModel proxy) :=
  PerfectTransport.toComponent perfect epi

/-- Proposition 47 gives back negation on inputs, so the component-level abstraction is not
degenerate either. -/
theorem component_toDownward_tau_input_ne_id :
    component.toDownward.tau ShapeObject.input ≠ 𝟙 (Cat.of (Codiscrete Bool)) :=
  (toComponent_toDownward_tau perfect epi ShapeObject.input).trans_ne downward_tau_input_ne_id

end NegationExample

/-! ### A strict interpretation that is not an L-T abstraction -/

namespace NonEpicExample

/-- The target: one case, one input, one observation. -/
def target : Explanation (Codiscrete Unit) (Codiscrete Unit) (Codiscrete Unit) (Codiscrete Unit) :=
  Explanation.ofMechanism (𝟭 _) (𝟭 _)

/-- The functor that picks the Boolean `true`. -/
def pickTrue : Codiscrete Unit ⥤ Codiscrete Bool := Codiscrete.functorOfFun fun _ ↦ true

/-- The proxy: its inputs are Booleans, its one case is evaluated at `true`, and its mechanism
forgets the input. -/
def proxy : Explanation (Codiscrete Unit) (Codiscrete Bool) (Codiscrete Unit) (Codiscrete Unit) :=
  Explanation.ofMechanism pickTrue (Codiscrete.functorOfFun fun _ ↦ ())

/-- Transporting the input to `true`, and leaving observations alone, makes every square
commute. -/
theorem perfect : Wanderings.Interpretation.PerfectTransport target proxy pickTrue (𝟭 _) (𝟭 _) :=
  ⟨codiscrete_functor_ext fun _ ↦ rfl, codiscrete_functor_ext fun _ ↦ rfl,
    codiscrete_functor_ext fun _ ↦ rfl, codiscrete_functor_ext fun _ ↦ rfl,
    codiscrete_functor_ext fun _ ↦ rfl⟩

/-- So there is a strict interpretation (Equation 5.17). -/
theorem isStrict : (Wanderings.Interpretation.ofPerfectTransport perfect).IsStrict :=
  ⟨perfect, rfl⟩

/-- The input transport is not epic in `Cat`: the identity of `Codiscrete Bool` and the
constant functor at `true` agree after it, but differ at `false`. -/
theorem pickTrue_not_epi : ¬ Epi pickTrue.toCatHom := by
  intro h
  have same : pickTrue.toCatHom ≫ (𝟭 (Codiscrete Bool)).toCatHom =
      pickTrue.toCatHom ≫ (Codiscrete.functorOfFun fun _ : Bool ↦ true).toCatHom :=
    Cat.ext (codiscrete_functor_ext fun _ ↦ rfl)
  have := congrArg (fun F : Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete Bool) ↦
    (F.toFunctor.obj ⟨false⟩).as) (h.left_cancellation _ _ same)
  exact Bool.noConfusion this

/-- **A strict interpretation that L-T reject.** The interpretation is strict, but not every
component is epic, so `transportAlignment` cannot be formed: Definition 14 asks every `τ` to be
epic, and Wanderings asks nothing of the transports. -/
theorem not_all_epi :
    ¬ ∀ a, Epi (transportComponents (Et := target) (Ep := proxy) pickTrue (𝟭 _) (𝟭 _) a) :=
  fun h ↦ pickTrue_not_epi (h ShapeObject.input)

end NonEpicExample

/-! ### An L-T abstraction that is not a Wanderings interpretation -/

namespace MovingApexExample

/-- One explanation in which every category is `Codiscrete Bool` and every functor is the
identity. -/
def selfExplanation :
    Explanation (Codiscrete Bool) (Codiscrete Bool) (Codiscrete Bool) (Codiscrete Bool) :=
  Explanation.ofMechanism (𝟭 _) (𝟭 _)

/-- Negation at every shape object, including the index category. -/
def negateAll :
    ∀ a, (explanationModel selfExplanation).obj a ⟶ (explanationModel selfExplanation).obj a
  | .index => negation.toCatHom
  | .input => negation.toCatHom
  | .observation => negation.toCatHom
  | .prediction => negation.toCatHom

/-- **A downward abstraction that moves the apex** (Definition 15). The maps on types and
queries are identities, and every `τ_a` is negation, including the one at the index category.
Negation commutes with identities, so Equation (15) holds. -/
def downward :
    DownwardAbstraction (explanationModel selfExplanation) (explanationModel selfExplanation) where
  typeMap a := a
  tau := negateAll
  tau_epi a := by cases a <;> exact negation_epi
  tau_deterministic _ := inferInstance
  queryMap f := f
  consistent f := by
    cases f <;> exact Cat.ext (codiscrete_functor_ext fun _ ↦ rfl)

/-- **No interpretation has these components.** Every transformation of Equation 5.12 is the
identity at the apex `ℐ`, since target and proxy share their cases. The abstraction above
negates the cases, so no transformation on generators has its components. -/
theorem no_generatorTransformation :
    ¬ ∃ T : GeneratorTransformation selfExplanation.diagramOnGenerators
        selfExplanation.diagramOnGenerators rfl, ∀ a, T.app a = downward.tau a := by
  rintro ⟨T, hT⟩
  have apex : downward.tau ShapeObject.index = 𝟙 _ := (hT _).symm.trans T.app_index
  have := congrArg (fun F : Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete Bool) ↦
    (F.toFunctor.obj ⟨false⟩).as) apex
  exact Bool.noConfusion (show true = false from this)

end MovingApexExample

end CompositionalWanderings
