import LeanInterp.Wanderings.Counterfactual

/-!
# Causal and mechanistic faithfulness (Section 6, "Mechanistic Faithfulness")

The paper combines the four causal-structural notions into one. An interpretation is
`ε`-causally faithful under a study `𝕊` when it is `ε`-observationally,
`ε`-interventionally and `ε`-counterfactually faithful under `𝕊`, and `ε`-robust around every
input it evaluates. Perfect causal transport is the case `ε = 0`.

Then the paper makes a negative point. Even perfect causal transport does not pin down the
mechanism: "a mechanism is only observable through its evaluations". We prove two precise
versions of this.

Main declarations:

* `IsCausallyFaithful`: the combined definition.
* `isCausallyFaithful_zero_of_perfect`: on-the-nose transport before and after every edit
  gives perfect causal transport (`ε = 0`).
* `mechanism_not_determined_by_observations`: two different mechanisms can have the same
  observations.
* `state_not_determined_by_edits`: two different state functors can agree under every
  edit, when the readout does not see the difference.
-/

noncomputable section

namespace Wanderings

open CategoryTheory Functor MeasureTheory
open scoped ENNReal

variable {Index : Type*} [Category Index] {Input : Type*} [Category Input]
  {Wt : Type*} [Category Wt] {Wp : Type*} [Category Wp]
  {Yt : Type*} [Category Yt] {Yp : Type*} [Category Yp]
  {St : StatefulMechanism Input Wt Yt} {Sp : StatefulMechanism Input Wp Yp}
  {Effect : Type*} [SeminormedAddCommGroup Effect]

/-- **`ε`-causal faithfulness** under an interventional study (Section 6, Mechanistic
Faithfulness). The interpretation must be `ε`-observationally faithful (6.8),
`ε`-interventionally faithful (6.25), `ε`-counterfactually faithful (6.36), and `ε`-robust
around every input it evaluates (6.9). The metrics, the noise kernel, the effect map and the
two statistics are parameters. -/
structure IsCausallyFaithful [Add Input] [MeasurableSpace Input]
    (I : StatefulInterpretation St Sp) {Arm : Type*} (study : Arm → StudyArm I)
    (evaluation : Index ⥤ Input) (dY : LawvereMetric Yp) (dW : LawvereMetric Wp)
    (noise : Measure Input) (effect : Yp → Effect)
    (interventionalStatistic : (Arm → ℝ≥0∞) → ℝ≥0∞)
    (counterfactualStatistic : (Arm × Index → ℝ≥0∞) → ℝ≥0∞) (ε : ℝ≥0∞) : Prop where
  /-- `ε`-observational faithfulness (Equation 6.8). -/
  observational : I.toBasic.IsObservationallyFaithful dY evaluation ε
  /-- `ε`-interventional faithfulness under the study (Equation 6.25). -/
  interventional : IsInterventionallyFaithful study dW evaluation interventionalStatistic ε
  /-- `ε`-counterfactual faithfulness under the study (Equation 6.36). -/
  counterfactual : IsCounterfactuallyFaithful study evaluation effect counterfactualStatistic ε
  /-- `ε`-robustness around every evaluated input (Equation 6.9). -/
  robust : ∀ i, I.toBasic.IsRobustAround dY noise (evaluation.obj i) ε

/-- Under on-the-nose transport, transporting a target observation gives exactly the proxy
observation. -/
private theorem cross_eq_of_perfect {I : StatefulInterpretation St Sp}
    (perfect : St.mechanism ⋙ I.observationTransport = Sp.mechanism) (x : Input) :
    I.observationTransport.obj (St.mechanism.obj x) = Sp.mechanism.obj x := by
  rw [← Functor.comp_obj, perfect]

/-- **Perfect causal transport** (Section 6, Mechanistic Faithfulness). Suppose transport is
exact on the nose: before editing (`𝘐𝕐 ∘ 𝕄_t = 𝕄_p`), after every edit of the study
(`𝘐𝕐^𝑱 ∘ edit(𝕄_t) = edit(𝕄_p)`), and on states for every edit (`𝘐𝒲^𝑱 ∘ 𝘑_t = 𝘑_p ∘ 𝘐𝒲`).
Then the interpretation is `0`-causally faithful with the max statistics, for every noise
kernel and every effect map. -/
theorem isCausallyFaithful_zero_of_perfect [Add Input] [MeasurableSpace Input]
    (I : StatefulInterpretation St Sp) {Arm : Type*} (study : Arm → StudyArm I)
    (evaluation : Index ⥤ Input) (dY : LawvereMetric Yp) (dW : LawvereMetric Wp)
    (noise : Measure Input) (effect : Yp → Effect)
    (perfectBefore : St.mechanism ⋙ I.observationTransport = Sp.mechanism)
    (perfectAfter : ∀ a, (St.edit (study a).pairing.targetEdit).mechanism ⋙
        (study a).intervened.observationTransport =
          (Sp.edit (study a).pairing.proxyEdit).mechanism)
    (perfectStates : ∀ a, (study a).pairing.targetEdit ⋙ (study a).intervened.stateTransport =
        I.stateTransport ⋙ (study a).pairing.proxyEdit) :
    IsCausallyFaithful I study evaluation dY dW noise effect maxStatistic maxStatistic 0 where
  observational :=
    (I.toBasic.observationalResidual_eq_zero_of_perfect dY perfectBefore evaluation).le
  interventional := (isInterventionallyFaithful_max_iff study dW evaluation 0).2 fun a =>
    (defectResidual_eq_zero_of_perfect dW evaluation St.state (perfectStates a)).le
  counterfactual := iSup_le fun p => by
    have zero := (study p.1).effectResidual_eq_zero_of_exact evaluation p.2 effect
      (cross_eq_of_perfect perfectBefore _) (cross_eq_of_perfect (perfectAfter p.1) _)
    simp [zero]
  robust i := I.toBasic.isRobustAround_of_perfect dY perfectBefore noise _ 0

/-! ### Below the identifiability limit -/

/-- **"A mechanism is only observable through its evaluations"** (Section 6, Mechanistic
Faithfulness). Two different mechanisms `𝒳 → 𝒴` can produce exactly the same observations
`𝕐 = 𝕄 ∘ 𝕏`. Here `𝒳` has two inputs and the evaluation selects only one of them. -/
theorem mechanism_not_determined_by_observations :
    ∃ (evaluation : Discrete PUnit.{1} ⥤ Discrete Bool)
      (mechanism mechanism' : Discrete Bool ⥤ Discrete Bool),
      mechanism ≠ mechanism' ∧ evaluation ⋙ mechanism = evaluation ⋙ mechanism' := by
  refine ⟨Discrete.functor fun _ => ⟨true⟩, 𝟭 _, Discrete.functor fun _ => ⟨true⟩, ?_, ?_⟩
  · intro h
    have := congrArg (fun F => (F.obj ⟨false⟩).as) h
    simp at this
  · exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
      obtain ⟨⟨⟨⟩⟩⟩ := f; simp)

/-- **Edits through a blind readout cannot identify the state** (Section 6, Mechanistic
Faithfulness). Two stateful mechanisms whose state functors differ can have the same edited
mechanism for *every* state edit, because the readout ignores the state. Interventional and
counterfactual tests only see edits through the readout, so they cannot tell these apart. -/
theorem state_not_determined_by_edits :
    ∃ (S S' : StatefulMechanism (Discrete Bool) (Discrete Bool) (Discrete PUnit.{1})),
      S.state ≠ S'.state ∧ ∀ J : Discrete Bool ⥤ Discrete Bool,
        (S.edit J).mechanism = (S'.edit J).mechanism := by
  refine ⟨⟨𝟭 _, Discrete.functor fun _ => ⟨PUnit.unit⟩⟩,
    ⟨Discrete.functor fun b => ⟨!b⟩, Discrete.functor fun _ => ⟨PUnit.unit⟩⟩, ?_, ?_⟩
  · intro h
    have := congrArg (fun F => (F.obj ⟨false⟩).as) h
    simp at this
  · intro J
    exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

end Wanderings
