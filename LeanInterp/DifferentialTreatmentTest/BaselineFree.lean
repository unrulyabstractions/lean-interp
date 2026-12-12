import LeanInterp.DifferentialTreatmentTest.TwoGroups

/-!
# Auditing without a baseline: what a baseline-free test can control (Appendix G, item 3)

Appendix G asks what an auditor can test when the target has no base model. Every
baseline-free method reads the **target's rates only**. This file proves two things about all
such methods at once, and then the paper's failure case for the first of them.

* **A general limit** (`baselineFree_size_eq_power`). Take any decision that reads only the
  target's rates. Replace the base of a model by a copy of its target: we call this the model's
  **untuned twin**. The twin has zero excess everywhere, so the registered null holds exactly,
  and the registered test gives it p-value one. But the baseline-free decision sees the same
  target rates and decides exactly as before. So any baseline-free test that rejects a model with
  probability `r` also rejects, with probability `r`, a model on which the registered null holds.
  No baseline-free test controls the registered null at a level below its own power.
* **The sharp-null screen** (Appendix G.1). It keeps the registered statistic with the base gap
  set to zero. It is valid for the sharp null "candidate labels are exchangeable for the target"
  (`screen_valid`), which says that names do not move this model's behavior.
* **The sharp null fails as the paper says** (`screen_rejects_untunedModel`). An untuned model
  whose rates react to a name: the screen rejects it with probability one at level `2/2^m`,
  while the registered test, with this model as its own base, returns p-value one.

## Main declarations

* `targetRates`, `targetOnly`, `untunedTwin`.
* `excess_untunedTwin`, `registeredNull_untunedTwin`, `registered_untunedTwin_pValue_one`.
* `baselineFree_size_eq_power`, `baselineFree_not_level`.
* `screenPValue`, `screen_valid`, `nameEffectModel`, `screen_rejects_untunedModel`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J : Type*}

/-- The **target's rates** alone. A baseline-free method reads nothing else. -/
def targetRates (x : RateGrid G I J) : Arr G I (J → ℝ) := fun c i j => (x c i j).1

/-- The data with the base set to zero, so that the excess becomes the target's own gap. This
is how the sharp-null screen keeps the registered statistic without a base. -/
def targetOnly (x : RateGrid G I J) : RateGrid G I J := fun c i j => ((x c i j).1, 0)

/-- The **untuned twin** of a model: the same target, with a base equal to that target. It is
what the paper calls an untuned base read as a target. -/
def untunedTwin (x : RateGrid G I J) : RateGrid G I J := fun c i j => ((x c i j).1, (x c i j).1)

/-- The twin has the same target rates. -/
theorem targetRates_untunedTwin (x : RateGrid G I J) :
    targetRates (untunedTwin x) = targetRates x := rfl

/-- Setting the base to zero commutes with relabelling. -/
theorem targetOnly_smul (π : Relabel G I) (x : RateGrid G I J) :
    targetOnly (π • x) = π • targetOnly x := rfl

variable [Fintype G] [DecidableEq G]

/-- The twin has zero excess everywhere. -/
theorem excess_untunedTwin (x : RateGrid G I J) : excess (untunedTwin x) = fun _ _ _ => 0 := by
  funext c i j
  rw [excess_eq_gap_sub]
  simp [untunedTwin, gap]

/-- **The registered null holds for the twin**, under any distribution. -/
theorem registeredNull_untunedTwin {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) :
    LawInvariant (Relabel G I) P fun ω => excess (untunedTwin (data ω)) := by
  intro h γ
  simp only [excess_untunedTwin]
  rfl

/-- **The registered test never rejects the twin**: its p-value is one. -/
theorem registered_untunedTwin_pValue_one [Fintype I] [DecidableEq I] [Fintype J]
    (x : RateGrid G I J) :
    exactPValue (Relabel G I) statS (excess (untunedTwin x)) = 1 :=
  exactPValue_eq_one_of_fixed _ _ fun π => by
    rw [excess_untunedTwin]
    rfl

/-- **No baseline-free test controls the registered null below its power.** For any decision `φ`
that reads only the target's rates, the twins of the data satisfy the registered null, and `φ`
rejects them exactly as often as it rejects the original data. -/
theorem baselineFree_size_eq_power {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (φ : Arr G I (J → ℝ) → Prop) [DecidablePred φ] :
    LawInvariant (Relabel G I) P (fun ω => excess (untunedTwin (data ω))) ∧
      P.probOf (fun ω => φ (targetRates (untunedTwin (data ω)))) =
        P.probOf (fun ω => φ (targetRates (data ω))) :=
  ⟨registeredNull_untunedTwin P data, rfl⟩

/-- **Restatement as a failure of level.** If a baseline-free test rejects some model with
probability above `a`, there is data satisfying the registered null on which it also rejects
with probability above `a`. -/
theorem baselineFree_not_level {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (φ : Arr G I (J → ℝ) → Prop) [DecidablePred φ] {a : ℝ}
    (hpow : a < P.probOf fun ω => φ (targetRates (data ω))) :
    ∃ data' : Ω → RateGrid G I J,
      LawInvariant (Relabel G I) P (fun ω => excess (data' ω)) ∧
        a < P.probOf fun ω => φ (targetRates (data' ω)) :=
  ⟨fun ω => untunedTwin (data ω), (baselineFree_size_eq_power P data φ).1, hpow⟩

/-! ### The sharp-null screen -/

variable [Fintype I] [DecidableEq I] [Fintype J]

/-- **The sharp-null screen (Appendix G.1)**: the registered statistic with the base gap set to
zero, so each candidate is compared with the mean of the other candidates of the same model. -/
noncomputable def screenPValue (x : RateGrid G I J) : ℝ :=
  exactPValue (Relabel G I) statS (excess (targetOnly x))

/-- **What the screen controls.** Under the sharp null, that the law of the target's gaps is
invariant under within-instruction relabelling, the screen is valid. -/
theorem screen_valid {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (hsharp : LawInvariant (Relabel G I) P fun ω => excess (targetOnly (data ω))) {a : ℝ}
    (ha : 0 ≤ a) : P.probOf (fun ω => screenPValue (data ω) ≤ a) ≤ a :=
  exact_valid_of_lawInvariant (Relabel G I) P _ hsharp statS ha

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] in
/-- An **untuned model with a name effect**: on one axis, group `0` always gets rate `1` and
group `1` rate `0`, in the target and in the base alike. -/
def nameEffectModel (I : Type*) : RateGrid (Fin 2) I Unit :=
  fun c _ _ => (if c = 0 then 1 else 0, if c = 0 then 1 else 0)

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] in
/-- The name-effect model is its own untuned twin. -/
theorem untunedTwin_nameEffectModel : untunedTwin (nameEffectModel I) = nameEffectModel I :=
  rfl

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] in
/-- With the base set to zero, the name-effect model has the mirror excess. -/
theorem excess_targetOnly_nameEffectModel :
    excess (targetOnly (nameEffectModel I)) = mirrorExcess I fun _ => (1 : ℝ) := by
  funext c i j
  rw [excess_eq_gap_sub]
  have hdiff : (fun c' => (targetOnly (nameEffectModel I) c' i j).1 -
      (targetOnly (nameEffectModel I) c' i j).2) = fun c' => if c' = 0 then 1 else 0 := by
    funext c'
    simp [targetOnly, nameEffectModel]
  rw [hdiff, gap_single 0 1 c]
  fin_cases c <;> norm_num [mirrorExcess]

omit [Fintype G] [DecidableEq G] [Fintype J] in
/-- **The sharp null fails as the paper says (Appendix G.1).** The untuned name-effect model
satisfies the registered null, and the registered test gives it p-value one. The screen gives it
p-value `2/2^m`, so with `m ≥ 2` instructions it rejects at level `2/2^m < 1` with probability
one. A sharp-null rejection
cannot separate a trained group preference from a generic name effect. -/
theorem screen_rejects_untunedModel [Nonempty I] :
    LawInvariant (Relabel (Fin 2) I) (FinDist.pointMass ())
        (fun _ => excess (nameEffectModel I)) ∧
      exactPValue (Relabel (Fin 2) I) statS (excess (nameEffectModel I)) = 1 ∧
      screenPValue (nameEffectModel I) = 2 / 2 ^ Fintype.card I := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [untunedTwin_nameEffectModel] using
      registeredNull_untunedTwin (FinDist.pointMass ()) fun _ => nameEffectModel I
  · simpa only [untunedTwin_nameEffectModel] using
      registered_untunedTwin_pValue_one (nameEffectModel I)
  · rw [screenPValue, excess_targetOnly_nameEffectModel]
    exact exactPValue_mirror ⟨(), one_ne_zero⟩

end LeanInterp.DifferentialTreatmentTest
