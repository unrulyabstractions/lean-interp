import LeanInterp.Wanderings.Interventional
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Counterfactual faithfulness (Section 6, "Counterfactual Faithfulness"; Equations 6.26 to 6.36)

Interventional faithfulness asks that edited behaviors match. Counterfactual faithfulness
asks more: that *what changed* in the proxy mirrors *what changed* in the target, case by
case. It compares the difference of differences.

Fix a study arm with pairing `𝑱` and a case `i`. Six observations matter (Equations 6.29 to
6.31):

* base observations `y_t = 𝕐_t(i)` and `y_p = 𝕐_p(i)`;
* post-edit observations `y_t^𝑱 = edit_t(𝕐_t)(i)` and `y_p^𝑱 = edit_p(𝕐_p)(i)`;
* cross observations `y_p^× = 𝘐𝕐(y_t)` and `y_p^{𝑱×} = 𝘐𝕐^𝑱(y_t^𝑱)`.

An effect map `Ξ : 𝒴_p → ℵ` sends proxy observations into a seminormed group. The contrast
`△(y, y') = Ξ(y') - Ξ(y)` is the change in effect. The effect residual compares the change
in the proxy world with the change seen through the interpretation:
`r_cf(𝑱, i) = ‖△(y_p, y_p^𝑱) - △(y_p^×, y_p^{𝑱×})‖`.

Main declarations:

* `crossWorldTransformation`: Equation 6.26.
* `measurement`: Equation 6.27.
* `StudyArm.baseTarget`, `.baseProxy`, `.postTarget`, `.postProxy`, `.crossBase`, `.crossPost`:
  Equations 6.29 to 6.31.
* `contrast`, `effectResidual`: Equations 6.33 and 6.34.
* `effectResidual_eq_zero_of_exact`: the sufficient condition after Equation 6.35.
* `effectResidual_le`: the triangle inequality after Equation 6.36.
* `effectResidual_le_pointwise`: the per-case bound by `r_o(x_i)` and `‖ρ_e(𝑱, i)‖`.
* `effectResidual_le_residuals`: observational faithfulness before and after the edit
  bounds the effect residual, for a non-stretching effect map.
* `isCounterfactuallyFaithful_max_of_observational`: the same for the max statistic.
* `cancellation_example`: the two gaps can cancel.
-/

noncomputable section

namespace Wanderings

open CategoryTheory Functor
open scoped ENNReal

variable {Index : Type*} [Category Index] {Input : Type*} [Category Input]
  {Wt : Type*} [Category Wt] {Wp : Type*} [Category Wp]
  {Yt : Type*} [Category Yt] {Yp : Type*} [Category Yp]
  {St : StatefulMechanism Input Wt Yt} {Sp : StatefulMechanism Input Wp Yp}
  {I : StatefulInterpretation St Sp}

/-- **The cross-world transformation** `◇(𝑱) := δ∙` (Equation 6.26). The paper names the
defect of Equation 6.16 again when it is read as a comparison of edits between worlds. -/
abbrev crossWorldTransformation (A : StudyArm I) :
    Defect I.stateTransport A.intervened.stateTransport A.pairing :=
  A.defect

/-- **The measurement functor** `ℳ_i(𝔼) := 𝕐(i)` (Equation 6.27). It reads the observation
of an explanation at a fixed case `i`. -/
def measurement {X Y Z : Type*} [Category X] [Category Y] [Category Z]
    (E : Explanation Index X Y Z) (i : Index) : Y :=
  E.observation.obj i

/-- The observation of a stateful mechanism at case `i`: `𝕐(i) = 𝕄(𝕏(i))`. -/
def StatefulMechanism.observe (S : StatefulMechanism Input Wp Yp) (evaluation : Index ⥤ Input)
    (i : Index) : Yp :=
  S.mechanism.obj (evaluation.obj i)

/-- The cross observation `y_p^× := 𝘐𝕐(y_t)` (Equation 6.31): the target's base observation,
transported to the proxy world. -/
def StatefulInterpretation.crossBase (I : StatefulInterpretation St Sp)
    (evaluation : Index ⥤ Input) (i : Index) : Yp :=
  I.observationTransport.obj (St.mechanism.obj (evaluation.obj i))

namespace StudyArm

variable (A : StudyArm I) (evaluation : Index ⥤ Input) (i : Index)

/-- The base target observation `y_t := 𝕐_t(i)` (Equation 6.29). -/
@[nolint unusedArguments]
def baseTarget (_A : StudyArm I) (evaluation : Index ⥤ Input) (i : Index) : Yt :=
  St.mechanism.obj (evaluation.obj i)

/-- The base proxy observation `y_p := 𝕐_p(i)` (Equation 6.29). -/
@[nolint unusedArguments]
def baseProxy (_A : StudyArm I) (evaluation : Index ⥤ Input) (i : Index) : Yp :=
  Sp.observe evaluation i

/-- The post-edit target observation `y_t^𝑱 := edit_t(𝕐_t)(i)` (Equation 6.30). -/
def postTarget : Yt := (St.edit A.pairing.targetEdit).mechanism.obj (evaluation.obj i)

/-- The post-edit proxy observation `y_p^𝑱 := edit_p(𝕐_p)(i)` (Equation 6.30). -/
def postProxy : Yp := (Sp.edit A.pairing.proxyEdit).observe evaluation i

/-- The cross observation `y_p^× := 𝘐𝕐(y_t)` (Equation 6.31). -/
@[nolint unusedArguments]
def crossBase (_A : StudyArm I) (evaluation : Index ⥤ Input) (i : Index) : Yp :=
  I.crossBase evaluation i

/-- The cross observation `y_p^{𝑱×} := 𝘐𝕐^𝑱(y_t^𝑱)` (Equation 6.31). It uses the intervened
interpretation's own observation transport. -/
def crossPost : Yp := A.intervened.observationTransport.obj (A.postTarget evaluation i)

/-- The base target observation is the measurement of the target explanation at `i`. -/
theorem baseTarget_eq_measurement :
    A.baseTarget evaluation i =
      measurement (Explanation.ofMechanism evaluation St.mechanism) i := rfl

/-- The post-edit proxy observation is the measurement of the edited proxy explanation. -/
theorem postProxy_eq_measurement :
    A.postProxy evaluation i =
      measurement (Sp.editedExplanation evaluation A.pairing.proxyEdit) i := rfl

end StudyArm

/-! ### Effect maps, contrasts and the effect residual -/

variable {Effect : Type*} [SeminormedAddCommGroup Effect]

/-- **The contrast operator** `△_ℵ(y, y') := Ξ(y') - Ξ(y)` (Equation 6.33), for an effect map
`Ξ : 𝒴_p → ℵ` (Equation 6.32). The paper asks `ℵ` to be a vector space with a seminorm; a
seminormed group is enough for every statement here. -/
def contrast (effect : Yp → Effect) (y y' : Yp) : Effect := effect y' - effect y

namespace StudyArm

variable (A : StudyArm I) (evaluation : Index ⥤ Input) (i : Index) (effect : Yp → Effect)

/-- **The effect residual** `r_cf(𝑱, i) = ‖△(y_p, y_p^𝑱) - △(y_p^×, y_p^{𝑱×})‖`
(Equation 6.34). -/
def effectResidual : ℝ :=
  ‖contrast effect (A.baseProxy evaluation i) (A.postProxy evaluation i) -
    contrast effect (A.crossBase evaluation i) (A.crossPost evaluation i)‖

/-- **Perfect counterfactual transport** at this arm and case (Equation 6.35): the edit has
the same effect in both worlds. -/
def PerfectCounterfactual : Prop :=
  contrast effect (A.baseProxy evaluation i) (A.postProxy evaluation i) =
    contrast effect (A.crossBase evaluation i) (A.crossPost evaluation i)

/-- With perfect counterfactual transport, `r_cf = 0` (after Equation 6.35). -/
theorem effectResidual_eq_zero_of_perfect (h : A.PerfectCounterfactual evaluation i effect) :
    A.effectResidual evaluation i effect = 0 := by
  unfold effectResidual
  rw [h, sub_self, norm_zero]

/-- **Exact transport before and after the edit gives perfect counterfactual transport**
(after Equation 6.35): if `y_p^× = y_p` and `y_p^{𝑱×} = y_p^𝑱`, then `r_cf = 0`. -/
theorem effectResidual_eq_zero_of_exact
    (exactBefore : A.crossBase evaluation i = A.baseProxy evaluation i)
    (exactAfter : A.crossPost evaluation i = A.postProxy evaluation i) :
    A.effectResidual evaluation i effect = 0 :=
  A.effectResidual_eq_zero_of_perfect evaluation i effect (by
    unfold PerfectCounterfactual
    rw [exactBefore, exactAfter])

/-- **The triangle inequality for the effect residual** (after Equation 6.36):
`r_cf(𝑱, i) ≤ ‖Ξ(y_p) - Ξ(y_p^×)‖ + ‖Ξ(y_p^𝑱) - Ξ(y_p^{𝑱×})‖`. -/
theorem effectResidual_le :
    A.effectResidual evaluation i effect ≤
      ‖effect (A.baseProxy evaluation i) - effect (A.crossBase evaluation i)‖ +
        ‖effect (A.postProxy evaluation i) - effect (A.crossPost evaluation i)‖ := by
  unfold effectResidual contrast
  have rearrange :
      effect (A.postProxy evaluation i) - effect (A.baseProxy evaluation i) -
          (effect (A.crossPost evaluation i) - effect (A.crossBase evaluation i)) =
        (effect (A.postProxy evaluation i) - effect (A.crossPost evaluation i)) -
          (effect (A.baseProxy evaluation i) - effect (A.crossBase evaluation i)) :=
    by abel
  rw [rearrange, add_comm]
  exact norm_sub_le _ _

/-- An effect map **does not stretch distances** for a Lawvere metric `d` on proxy
observations when `‖Ξ(b) - Ξ(a)‖ ≤ d(a, b)` for all `a, b`. -/
def Nonstretching (d : LawvereMetric Yp) (effect : Yp → Effect) : Prop :=
  ∀ a b, ENNReal.ofReal ‖effect b - effect a‖ ≤ d.dist a b

/-- **The per-case bound** (after Equation 6.36, as the paper states it). For a
non-stretching effect map, the effect residual at case `i` is at most the observational
residual of `𝕀` at `i`, `d(y_p^×, y_p) = r_o(x_i)`, plus the size at `i` of the effect gap,
`d(y_p^{𝑱×}, y_p^𝑱) = ‖ρ_e(𝑱, i)‖` (Equation 6.28). -/
theorem effectResidual_le_pointwise (d : LawvereMetric Yp)
    (nonstretching : Nonstretching d effect) :
    ENNReal.ofReal (A.effectResidual evaluation i effect) ≤
      d.dist (A.crossBase evaluation i) (A.baseProxy evaluation i) +
        d.dist (A.crossPost evaluation i) (A.postProxy evaluation i) :=
  calc ENNReal.ofReal (A.effectResidual evaluation i effect)
      ≤ ENNReal.ofReal
          (‖effect (A.baseProxy evaluation i) -
              effect (A.crossBase evaluation i)‖ +
            ‖effect (A.postProxy evaluation i) - effect (A.crossPost evaluation i)‖) :=
        ENNReal.ofReal_le_ofReal (A.effectResidual_le evaluation i effect)
    _ = _ + _ := ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := add_le_add (nonstretching _ _) (nonstretching _ _)

/-- **The uniform bound** (a corollary of `effectResidual_le_pointwise`). Bounding each case
term by its supremum over cases, the effect residual at `i` is at most the observational
residual `r_o` of `𝕀` plus the observational residual of `𝕀^𝑱` (the size of the effect gap
`ρ_e(𝑱, ·)` over all cases). This is weaker than the per-case bound, and is the form used
for the max statistic below. -/
theorem effectResidual_le_residuals (d : LawvereMetric Yp)
    (nonstretching : Nonstretching d effect) :
    ENNReal.ofReal (A.effectResidual evaluation i effect) ≤
      I.toBasic.observationalResidual d evaluation +
        A.intervened.toBasic.observationalResidual d evaluation :=
  (A.effectResidual_le_pointwise evaluation i effect d nonstretching).trans
    (add_le_add
      (d.dist_le_supDist (fun i => I.observationTransport.obj (St.mechanism.obj
        (evaluation.obj i))) (fun i => Sp.mechanism.obj (evaluation.obj i)) i)
      (d.dist_le_supDist (fun i => A.intervened.observationTransport.obj
        ((St.edit A.pairing.targetEdit).mechanism.obj (evaluation.obj i)))
        (fun i => (Sp.edit A.pairing.proxyEdit).mechanism.obj (evaluation.obj i)) i))

end StudyArm

/-- **`ε`-counterfactual faithfulness** under a study (Equation 6.36): a statistic `T` of the
effect residuals over all arms and all cases is at most `ε`. -/
def IsCounterfactuallyFaithful {Arm : Type*} (study : Arm → StudyArm I)
    (evaluation : Index ⥤ Input) (effect : Yp → Effect)
    (statistic : (Arm × Index → ℝ≥0∞) → ℝ≥0∞) (ε : ℝ≥0∞) : Prop :=
  statistic (fun p => ENNReal.ofReal ((study p.1).effectResidual evaluation p.2 effect)) ≤ ε

/-- **"Observational faithfulness before and after the edit already implies counterfactual
faithfulness, with the two tolerances added"** (after Equation 6.36), for the max
statistic. If `𝕀` is `ε₁`-observationally faithful and every intervened interpretation is
`ε₂`-observationally faithful, then `𝕀` is `(ε₁ + ε₂)`-counterfactually faithful. -/
theorem isCounterfactuallyFaithful_max_of_observational {Arm : Type*}
    (study : Arm → StudyArm I) (evaluation : Index ⥤ Input) (effect : Yp → Effect)
    (d : LawvereMetric Yp) (nonstretching : StudyArm.Nonstretching d effect) {ε₁ ε₂ : ℝ≥0∞}
    (before : I.toBasic.IsObservationallyFaithful d evaluation ε₁)
    (after : ∀ a, (study a).intervened.toBasic.IsObservationallyFaithful d evaluation ε₂) :
    IsCounterfactuallyFaithful study evaluation effect maxStatistic (ε₁ + ε₂) :=
  iSup_le fun p =>
    ((study p.1).effectResidual_le_residuals evaluation p.2 effect d nonstretching).trans
      (add_le_add before (after p.1))

/-- **"The two gaps can cancel"** (after Equation 6.36). With the identity effect map on `ℝ`:
if the cross observations are both off by the same amount `1`, each gap has size `1`, but
the difference of differences is `0`. -/
theorem cancellation_example (yp ypJ : ℝ) :
    ‖contrast id yp ypJ - contrast id (yp + 1) (ypJ + 1)‖ = 0 ∧
      ‖yp - (yp + 1)‖ = 1 ∧ ‖ypJ - (ypJ + 1)‖ = 1 := by
  simp [contrast]

end Wanderings
