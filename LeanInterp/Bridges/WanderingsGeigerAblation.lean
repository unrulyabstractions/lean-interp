import LeanInterp.Bridges.WanderingsGeiger
import LeanInterp.Wanderings.CircuitTracing
import LeanInterp.CausalAbstraction.Methods.Ablation

/-!
# Bridge: Geiger's ablation collider and Wanderings' ablation defect (Figure 10)

Both papers read an ablation study as an abstraction, in different ways.

* **Geiger et al. (Section 3.5)** abstract the network `L` by a three-variable collider
  `X → Y ← Z`. Here `X` is the input, `Y` the output, and `Z` a bit that records whether the
  component was ablated. Their map `τ` sets the bit `Z` to `1` on a low-level run exactly when
  the ablated component differs from its value on the unablated run of the same input
  (`AblationStudy.tau`). The abstraction holds on an ablated input exactly when the ablation
  changes the component and the output is the expected one (`collider_correspond_ablated_iff`).
* **Wanderings (Section 7, Figure 10, footnote 49)** compares a target (the network) with a
  proxy (its explanation). Figure 10 ablates only the target. Footnote 49 takes the identity as
  the study interpretation, so both sides are the same network. The defect residual is then the
  largest distance an ablation moves a reached state (`CircuitTracing.ablation_defect_eq`). It
  "encodes the magnitude of effect of the ablated feature".

**The dictionary.** States are low-level runs. The ablation edit sends the run on input `x` to the
ablated run on `x` (`ablationEdit`). Two runs are at distance `0` when they agree on the ablated
component, and at distance `1` otherwise (`componentMetric`).

The collider's default input `x₀` appears in the statements below; no result depends on it.

**The results.**

* `ablatedBit_eq`: Geiger's bit `Z` on the ablated run of `x` is `1` exactly when the Wanderings
  defect at `x` is nonzero.
* `collider_correspond_ablated_iff_defect`: Geiger's collider abstraction holds on the ablated
  input `x` exactly when the Wanderings defect at `x` is `1` and the output is the expected one.
* `ablationDefect_eq_one_of_correspond`: if the collider abstraction holds on every ablated input,
  the Wanderings ablation defect `r_δ` is `1`.
* `not_correspond_of_ablationDefect_eq_zero`: if `r_δ = 0`, the collider abstraction fails on
  every ablated input (Geiger's finding that the ablation must change the component).

The last three results assume, at each input they use, a unique ablated solution and runs that
read the input back correctly.

`Example.ablatedBit_true`, `Example.bitStudy_correspond_and_defect_one` and
`Example.constStudy_defect_zero` show that the hypotheses of the forward results hold.
* `Example.defect_one_but_not_abstraction`: the converse fails. Geiger asks for a change on
  **every** input, while `r_δ` is a supremum: an ablation that changes the component on one input
  only has `r_δ = 1` and breaks the collider abstraction on the other input.
-/

noncomputable section

namespace Bridges.WanderingsGeiger

open CategoryTheory CausalAbstraction Wanderings CausalAbstraction.ColliderVar
open scoped ENNReal

universe v w

variable {VL : Type v} {ValL : VL → Type w} [∀ X, Nonempty (ValL X)] {In Out Hid : Type}

/-! ### The Wanderings reading of an ablation study -/

/-- **The ablation edit on runs** (Figure 10, `𝕁_ablate`). Read the input back off a run and
return the ablated run on that input. -/
def ablationEdit (S : AblationStudy ValL In Out Hid) (L : CausalModel ValL) :
    TotalSetting ValL → TotalSetting ValL :=
  fun w => S.ablatedRun L (S.readIn w)

/-- **The reached states**: input `x` reaches the unablated run on `x`. -/
def runState (S : AblationStudy ValL In Out Hid) (L : CausalModel ValL) :
    Discrete In ⥤ Codiscrete (TotalSetting ValL) :=
  Discrete.functor fun x => Codiscrete.mk (S.run L x)

/-- **The component metric**: two runs are at distance `0` when they give the ablated component
the same value, and at distance `1` otherwise. -/
def componentMetric (S : AblationStudy ValL In Out Hid) :
    LawvereMetric (Codiscrete (TotalSetting ValL)) :=
  (discreteMetric Hid).comap fun w => S.readHidden w.as

/-- **The ablation defect** `r_δ` of Figure 10. Ablate the target and leave the proxy alone. The
state alignment (the map from target states to proxy states) is the identity, before and after
the edit. -/
def ablationDefect (S : AblationStudy ValL In Out Hid) (L : CausalModel ValL) : ℝ≥0∞ :=
  defectResidual (componentMetric S) (evaluation := 𝟭 (Discrete In)) (runState S L)
    (originalAlignment := 𝟭 _) (intervenedAlignment := 𝟭 _)
    ⟨Codiscrete.functorOfFun (ablationEdit S L), 𝟭 _⟩

/-- The defect at one input `x`: the component distance between the ablated and the unablated
run on `x`. -/
def ablationDefectAt (S : AblationStudy ValL In Out Hid) (L : CausalModel ValL) (x : In) :
    ℝ≥0∞ :=
  (componentMetric S).dist (Codiscrete.mk (ablationEdit S L (S.run L x)))
    (Codiscrete.mk (S.run L x))

variable {S : AblationStudy ValL In Out Hid} {L : CausalModel ValL}

/-- **The ablation defect is the largest defect over the inputs** (Figure 10, through
`CircuitTracing.ablation_defect_eq`). -/
theorem ablationDefect_eq : ablationDefect S L = ⨆ x : Discrete In, ablationDefectAt S L x.as :=
  CircuitTracing.ablation_defect_eq _ _ _ _

/-- At an input that the unablated run reads back correctly, the defect is `0` exactly when the
ablation leaves the component unchanged. -/
theorem ablationDefectAt_eq_zero_iff {x : In} (hRun : S.readIn (S.run L x) = x) :
    ablationDefectAt S L x = 0 ↔
      S.readHidden (S.ablatedRun L x) = S.readHidden (S.run L x) := by
  rw [ablationDefectAt, ablationEdit, hRun]
  exact discreteMetric_dist_eq_zero_iff

/-- Every defect at one input is `0` or `1`. -/
theorem ablationDefectAt_eq_zero_or_one (x : In) :
    ablationDefectAt S L x = 0 ∨ ablationDefectAt S L x = 1 :=
  discreteMetric_dist_eq_zero_or_one _ _

/-- The ablation defect is at most `1`. -/
theorem ablationDefect_le_one : ablationDefect S L ≤ 1 := by
  rw [ablationDefect_eq]
  exact iSup_le fun x => by
    rcases ablationDefectAt_eq_zero_or_one (S := S) (L := L) x.as with h | h <;> simp [h]

variable [DecidableEq Hid]

/-- **Geiger's ablation bit is the Wanderings defect.** If both runs on `x` read the input back
correctly, Geiger's `τ` sets the bit `Z` of the ablated run to `1` exactly when the Wanderings
defect at `x` is nonzero. -/
theorem ablatedBit_eq {x : In} (hRun : S.readIn (S.run L x) = x)
    (hAblated : S.readIn (S.ablatedRun L x) = x) :
    (S.tau L (S.ablatedRun L x)).map (fun v => v ablated) =
      some (decide (ablationDefectAt S L x ≠ 0)) := by
  simp only [AblationStudy.tau, Option.map_some, hAblated, ne_eq,
    ablationDefectAt_eq_zero_iff hRun]

variable [Nonempty In] [Nonempty Out]

/-- **Geiger's collider abstraction on an ablated input, in Wanderings terms.** With unique
solutions and inputs read back correctly, Equation (3) holds on the ablated input `x` exactly
when the Wanderings defect at `x` is `1` (the ablation moves the component) and the ablated
output is the expected behavior `F_Y(x, 1)`. -/
theorem collider_correspond_ablated_iff_defect {x₀ : In} {F : In → Bool → Out} (x : In)
    (hu : ∃! v, v ∈ (L.intervene (hard (S.inputOf x) * S.ablation)).solutions)
    (hRun : S.readIn (S.run L x) = x) (hAblated : S.readIn (S.ablatedRun L x) = x) :
    SolutionsCorrespond (S.tau L) L (hard (S.inputOf x) * S.ablation) (collider x₀ F)
        (hard (setInput x * setAblated)) ↔
      ablationDefectAt S L x = 1 ∧ S.readOut (S.ablatedRun L x) = F x true := by
  rw [AblationStudy.collider_correspond_ablated_iff x hu hAblated]
  have one_iff : ablationDefectAt S L x = 1 ↔
      S.readHidden (S.ablatedRun L x) ≠ S.readHidden (S.run L x) := by
    rw [ne_eq, ← ablationDefectAt_eq_zero_iff hRun]
    rcases ablationDefectAt_eq_zero_or_one (S := S) (L := L) x with h | h <;> simp [h]
  rw [one_iff]

/-- Where Equation (3) holds on an ablated input, the Wanderings defect there is `1`. -/
theorem ablationDefectAt_eq_one_of_correspond {x₀ : In} {F : In → Bool → Out} {x : In}
    (hu : ∃! v, v ∈ (L.intervene (hard (S.inputOf x) * S.ablation)).solutions)
    (hRun : S.readIn (S.run L x) = x) (hAblated : S.readIn (S.ablatedRun L x) = x)
    (hcorr : SolutionsCorrespond (S.tau L) L (hard (S.inputOf x) * S.ablation) (collider x₀ F)
      (hard (setInput x * setAblated))) :
    ablationDefectAt S L x = 1 :=
  ((collider_correspond_ablated_iff_defect x hu hRun hAblated).1 hcorr).1

/-- **A full collider abstraction makes the ablation defect maximal.** Assume every input has a
unique ablated solution and runs that read the input back correctly. If Equation (3) holds on
every ablated input, the Wanderings ablation defect `r_δ` is `1`. -/
theorem ablationDefect_eq_one_of_correspond {x₀ : In} {F : In → Bool → Out}
    (hu : ∀ x, ∃! v, v ∈ (L.intervene (hard (S.inputOf x) * S.ablation)).solutions)
    (hRun : ∀ x, S.readIn (S.run L x) = x) (hAblated : ∀ x, S.readIn (S.ablatedRun L x) = x)
    (hcorr : ∀ x, SolutionsCorrespond (S.tau L) L (hard (S.inputOf x) * S.ablation)
      (collider x₀ F) (hard (setInput x * setAblated))) :
    ablationDefect S L = 1 := by
  have each : ∀ x, ablationDefectAt S L x = 1 := fun x =>
    ablationDefectAt_eq_one_of_correspond (hu x) (hRun x) (hAblated x) (hcorr x)
  have someInput : Nonempty (Discrete In) := ⟨⟨Classical.arbitrary In⟩⟩
  rw [ablationDefect_eq]
  simp only [each]
  exact ciSup_const

/-- **Zero defect breaks the collider abstraction everywhere** (Geiger et al.'s finding that the
ablation must change the component). If the Wanderings ablation defect is `0`, Equation (3) fails,
whatever the expected behavior `F_Y`, at every input with a unique ablated solution whose runs
read the input back correctly. -/
theorem not_correspond_of_ablationDefect_eq_zero {x₀ : In} {F : In → Bool → Out}
    (hzero : ablationDefect S L = 0) (x : In)
    (hu : ∃! v, v ∈ (L.intervene (hard (S.inputOf x) * S.ablation)).solutions)
    (hRun : S.readIn (S.run L x) = x) (hAblated : S.readIn (S.ablatedRun L x) = x) :
    ¬ SolutionsCorrespond (S.tau L) L (hard (S.inputOf x) * S.ablation) (collider x₀ F)
      (hard (setInput x * setAblated)) := by
  intro hcorr
  have atX : ablationDefectAt S L x = 0 := by
    rw [ablationDefect_eq, ENNReal.iSup_eq_zero] at hzero
    exact hzero ⟨x⟩
  have one := ablationDefectAt_eq_one_of_correspond hu hRun hAblated hcorr
  rw [atX] at one
  exact zero_ne_one one

/-! ### The converse fails: an ablation that moves the component on one input only -/

namespace Example

/-- The low-level model. We reuse the collider over Boolean inputs and outputs, with output map
`G`, as a small low-level network. -/
def lowModel (G : Bool → Bool → Bool) : CausalModel (ColliderVal Bool Bool) := collider false G

/-- **An ablation study on the collider.** Inputs are set by `X := x`; the ablation sets the
middle variable to `1`. The component read is `Z ∧ X`: the ablation moves it from `false` to `x`,
so it changes on input `true` and not on input `false`. -/
def study : AblationStudy (ColliderVal Bool Bool) Bool Bool Bool where
  inputOf := setInput
  ablation := hard setAblated
  readIn v := v input
  readHidden v := v ablated && v input
  readOut v := v output

/-- The unablated run on `x` is `(x, 0, G x 0)`. -/
theorem run_eq (G : Bool → Bool → Bool) (x : Bool) :
    study.run (lowModel G) x = fun | input => x | ablated => false | output => G x false := by
  rw [AblationStudy.run, lowModel, solve_collider]
  funext X
  cases X <;> rfl

/-- The ablated run on `x` is `(x, 1, G x 1)`. -/
theorem ablatedRun_eq (G : Bool → Bool → Bool) (x : Bool) :
    study.ablatedRun (lowModel G) x =
      fun | input => x | ablated => true | output => G x true := by
  rw [AblationStudy.ablatedRun, study, hard_mul, lowModel, solve_collider]
  funext X
  cases X <;> rfl

/-- Every run of the study reads its input back correctly. -/
theorem readIn_run (G : Bool → Bool → Bool) (x : Bool) :
    study.readIn (study.run (lowModel G) x) = x := by
  rw [run_eq]
  rfl

/-- Every ablated run of the study reads its input back correctly. -/
theorem readIn_ablatedRun (G : Bool → Bool → Bool) (x : Bool) :
    study.readIn (study.ablatedRun (lowModel G) x) = x := by
  rw [ablatedRun_eq]
  rfl

/-- Every ablated run of the collider has exactly one solution. -/
theorem ablated_unique (G : Bool → Bool → Bool) (x : Bool) :
    ∃! v, v ∈ ((lowModel G).intervene (hard (study.inputOf x) * study.ablation)).solutions := by
  rw [study, hard_mul]
  exact ((collider_isRecursive false G).hard _).existsUnique_solution

/-- On input `true` the ablation moves the component `Z ∧ X`, so the defect there is `1`. -/
theorem defectAt_true (G : Bool → Bool → Bool) : ablationDefectAt study (lowModel G) true = 1 := by
  rcases ablationDefectAt_eq_zero_or_one (S := study) (L := lowModel G) true with h | h
  · rw [ablationDefectAt_eq_zero_iff (readIn_run G true), run_eq, ablatedRun_eq] at h
    simp [study] at h
  · exact h

/-- **The Wanderings defect is maximal, yet the collider abstraction fails.** For every output map
`G`, the ablation defect `r_δ` is `1`: on input `true` the component moves. Every hypothesis of
`collider_correspond_ablated_iff_defect` holds on input `false`. There the component does not move,
so Equation (3) fails for the collider with default input `false` and `F_Y = G`. That output map
matches every low-level output, so the failure comes from the bit `Z` alone. -/
theorem defect_one_but_not_abstraction (G : Bool → Bool → Bool) :
    ablationDefect study (lowModel G) = 1 ∧
      ¬ SolutionsCorrespond (study.tau (lowModel G)) (lowModel G)
        (hard (study.inputOf false) * study.ablation) (collider false G)
        (hard (setInput false * setAblated)) := by
  have hRun := readIn_run G
  have hAblated := readIn_ablatedRun G
  have moves := defectAt_true G
  refine ⟨le_antisymm ablationDefect_le_one ?_, fun hcorr => ?_⟩
  · rw [ablationDefect_eq, ← moves]
    exact le_iSup (fun x : Discrete Bool => ablationDefectAt study (lowModel G) x.as) ⟨true⟩
  · have one := ablationDefectAt_eq_one_of_correspond (ablated_unique G false) (hRun false)
      (hAblated false) hcorr
    have zero : ablationDefectAt study (lowModel G) false = 0 := by
      rw [ablationDefectAt_eq_zero_iff (hRun false), run_eq, ablatedRun_eq]
      rfl
    rw [zero] at one
    exact zero_ne_one one

/-! ### Instances of the forward results -/

/-- **A study whose component is the bit `Z` itself.** It differs from `study` only in the
component read. -/
def bitStudy : AblationStudy (ColliderVal Bool Bool) Bool Bool Bool :=
  { study with readHidden := fun v => v ablated }

/-- **A study whose component never changes.** It reads a constant. -/
def constStudy : AblationStudy (ColliderVal Bool Bool) Bool Bool Bool :=
  { study with readHidden := fun _ => false }

/-- **Geiger's bit on the ablated run is `1`** (`ablatedBit_eq` applies). In `study` the ablation
moves the component `Z ∧ X` on input `true`, so `τ` sets the bit there. -/
theorem ablatedBit_true (G : Bool → Bool → Bool) :
    (study.tau (lowModel G) (study.ablatedRun (lowModel G) true)).map (fun v => v ablated) =
      some true := by
  rw [ablatedBit_eq (readIn_run G true) (readIn_ablatedRun G true), defectAt_true]
  simp

/-- **The full collider abstraction holds, and `r_δ = 1`** (`ablationDefect_eq_one_of_correspond`
applies). When the component is the bit `Z`, the ablation moves it on every input, so Equation (3)
holds on every ablated input for the collider with `F_Y = G`. -/
theorem bitStudy_correspond_and_defect_one (G : Bool → Bool → Bool) :
    (∀ x, SolutionsCorrespond (bitStudy.tau (lowModel G)) (lowModel G)
        (hard (bitStudy.inputOf x) * bitStudy.ablation) (collider false G)
        (hard (setInput x * setAblated))) ∧
      ablationDefect bitStudy (lowModel G) = 1 := by
  have hRun : ∀ x, bitStudy.readIn (bitStudy.run (lowModel G) x) = x := readIn_run G
  have hAblated : ∀ x, bitStudy.readIn (bitStudy.ablatedRun (lowModel G) x) = x :=
    readIn_ablatedRun G
  have moves : ∀ x, ablationDefectAt bitStudy (lowModel G) x = 1 := fun x => by
    rcases ablationDefectAt_eq_zero_or_one (S := bitStudy) (L := lowModel G) x with h | h
    · rw [ablationDefectAt_eq_zero_iff (hRun x)] at h
      change (study.ablatedRun (lowModel G) x) ablated = (study.run (lowModel G) x) ablated at h
      rw [run_eq, ablatedRun_eq] at h
      exact Bool.noConfusion h
    · exact h
  have hcorr : ∀ x, SolutionsCorrespond (bitStudy.tau (lowModel G)) (lowModel G)
      (hard (bitStudy.inputOf x) * bitStudy.ablation) (collider false G)
      (hard (setInput x * setAblated)) := fun x =>
    (collider_correspond_ablated_iff_defect (S := bitStudy) x (ablated_unique G x) (hRun x)
      (hAblated x)).2
      ⟨moves x, by
        change (study.ablatedRun (lowModel G) x) output = G x true
        rw [ablatedRun_eq]⟩
  exact ⟨hcorr, ablationDefect_eq_one_of_correspond (S := bitStudy) (fun x => ablated_unique G x)
    hRun hAblated hcorr⟩

/-- **Zero defect, and no collider abstraction** (`not_correspond_of_ablationDefect_eq_zero`
applies). When the component never changes, `r_δ = 0`, and Equation (3) fails on every ablated
input, for every expected output map `F`. -/
theorem constStudy_defect_zero (G : Bool → Bool → Bool) :
    ablationDefect constStudy (lowModel G) = 0 ∧
      ∀ (F : Bool → Bool → Bool) x, ¬ SolutionsCorrespond (constStudy.tau (lowModel G))
        (lowModel G) (hard (constStudy.inputOf x) * constStudy.ablation) (collider false F)
        (hard (setInput x * setAblated)) := by
  have hRun : ∀ x, constStudy.readIn (constStudy.run (lowModel G) x) = x := readIn_run G
  have hAblated : ∀ x, constStudy.readIn (constStudy.ablatedRun (lowModel G) x) = x :=
    readIn_ablatedRun G
  have zero : ablationDefect constStudy (lowModel G) = 0 := by
    rw [ablationDefect_eq, ENNReal.iSup_eq_zero]
    exact fun x => (ablationDefectAt_eq_zero_iff (hRun x.as)).2 rfl
  exact ⟨zero, fun F x => not_correspond_of_ablationDefect_eq_zero (S := constStudy) zero x
    (ablated_unique G x) (hRun x) (hAblated x)⟩

end Example

end Bridges.WanderingsGeiger
