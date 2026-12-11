import LeanInterp.Bridges.WanderingsGeiger
import LeanInterp.Wanderings.Interventional
import LeanInterp.CausalAbstraction.Methods.Patching
import LeanInterp.CausalAbstraction.Methods.Ablation
import LeanInterp.CausalAbstraction.Remarks

/-!
# Bridge: interchange interventions are Wanderings edits, and IIA `= 1` is zero defect

Geiger et al. test a high-level model `H` against a low-level model `L` with **interchange
interventions** (Section 2.5, Definition 44) and **activation patching** (Section 3.4): run `L` on
a base input while some hidden variables take the values they had on a source input. The
**interchange intervention accuracy** (IIA, Definition 48) is the expected fraction of such runs
whose translated outputs agree with the high-level run.

Wanderings (Section 6, Equations 6.10 to 6.25) tests an interpretation with **edits**. An edit is
a map on states. The **defect** of an edit compares "edit the target, then translate" with
"translate, then edit the proxy". Its size over the cases is the defect residual `r_δ`
(Equation 6.19), and a study is `0`-interventionally faithful under the max statistic when every
arm has `r_δ = 0` (Equation 6.25).

**The dictionary.**

* A **case** is a base input `b` of `L`. Its target state is the run `Solve(L_b)`.
* The state alignment `𝘐𝒲` is Geiger's `τ`. The proxy state of a case is the translated run.
* An **arm** is one interchange intervention `j`. Its target edit **reruns** a state: it reads the
  base input back off the run, adds `j`, and solves again (`rerun`). Its proxy edit is any map
  that sends a translated base run to the high-level run that Geiger compares with.
* Distances compare high-level settings on the output variables only (`outputMetric`). This is
  the 0/1 metric behind IIA's exact output match.

**The results.**

* `editArm`, `interchangeArm`: a study arm from two state edits, and the rerun arm.
* `interchangeArm_residual_eq_zero_iff`: an arm has defect residual `0` exactly when every
  patched run matches the high-level run on the outputs.
* `interchangeStudy_faithful_iff`: the whole study is `0`-interventionally faithful under the max
  statistic exactly when every (base, patch) pair matches.
* `approximationScore_eq_one_iff_faithful`, `iia_eq_one_iff_faithful`: for a distribution with
  full support, the expected output match (and so IIA) is `1` exactly when the study is
  `0`-interventionally faithful.
* `activationPatchArm_residual_eq_zero_iff`: the same for activation patching.
* `Collider.faithful_iff`, `Collider.iia_example`: a non-degenerate instance on Geiger's
  three-variable collider, where every hypothesis holds and both outcomes occur.
-/

noncomputable section

namespace Bridges.WanderingsGeiger

open CategoryTheory CausalAbstraction Wanderings
open scoped ENNReal

universe u v u' v'

variable {VL : Type u} {ValL : VL → Type v} {VH : Type u'} {ValH : VH → Type v'}

/-! ### The output metric and Geiger's output match -/

/-- **The output metric** on translated high-level settings. Two partial settings are at
distance `0` when both are undefined, or both are defined and agree on the output variables. They
are at distance `1` otherwise. It is the discrete metric seen through "restrict to the outputs". -/
def outputMetric (outputs : Set VH) : LawvereMetric (Codiscrete (Option (TotalSetting ValH))) :=
  (discreteMetric (Option (∀ X : outputs, ValH X))).comap fun w => w.as.map fun v X => v X

/-- **Output match is zero output distance.** Geiger's output match (Definition 48) scores `1`
exactly when the output metric puts the translated setting at distance `0` from the high-level
setting. -/
theorem outputMetric_dist_eq_zero_iff (outputs : Set VH) (a : Option (TotalSetting ValH))
    (b : TotalSetting ValH) :
    (outputMetric outputs).dist (Codiscrete.mk a) (Codiscrete.mk (some b)) = 0 ↔
      outputMatch outputs a b = 1 := by
  have agree : (∃ va, a = some va ∧ ∀ X ∈ outputs, va X = b X) ↔
      a.map (fun v (X : outputs) => v X) = some fun (X : outputs) => b X := by
    constructor
    · rintro ⟨va, rfl, hva⟩
      simp only [Option.map_some, Option.some.injEq]
      funext X
      exact hva X X.property
    · intro h
      obtain ⟨va, rfl, hva⟩ := Option.map_eq_some_iff.1 h
      exact ⟨va, rfl, fun X hX => congrFun hva ⟨X, hX⟩⟩
  classical
  simp only [outputMetric, LawvereMetric.comap, discreteMetric_dist_eq_zero_iff, Option.map_some,
    outputMatch]
  rw [← agree]
  split_ifs with h <;> simp [h]

/-- Output match is a score between `0` and `1`. -/
theorem outputMatch_mem_unit (outputs : Set VH) (a : Option (TotalSetting ValH))
    (b : TotalSetting ValH) : 0 ≤ outputMatch outputs a b ∧ outputMatch outputs a b ≤ 1 := by
  classical
  unfold outputMatch
  split_ifs <;> norm_num

/-! ### Runs, reruns and the interchange study -/

section Study

variable [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]

/-- **Rerunning a state with a patch.** Read the base input back off the run `w`, add the hard
intervention `j` (for example an interchange intervention), and solve again. This is how an
interchange intervention acts as an edit on the states of Wanderings (Equation 6.10): it sends
the run on a base input to the patched run on the same input. -/
def rerun {V : Type*} {Val : V → Type*} [∀ X, Nonempty (Val X)] (M : CausalModel Val)
    (readInput : TotalSetting Val → PartialSetting Val) (j : PartialSetting Val)
    (w : TotalSetting Val) : TotalSetting Val :=
  (M.intervene (hard (readInput w * j))).solve

/-- **The target explanation of an interchange study.** The cases are base inputs. The state of
case `c` is the low-level run `Solve(L_{base c})`, and we observe the whole run. -/
def baseRuns (L : CausalModel ValL) {Case : Type*} (base : Case → PartialSetting ValL) :
    StatefulMechanism (Discrete Case) (Codiscrete (TotalSetting ValL))
      (Codiscrete (TotalSetting ValL)) where
  state := Discrete.functor fun c => Codiscrete.mk (L.intervene (hard (base c))).solve
  readout := 𝟭 _

/-- **The proxy explanation of an interchange study.** The proxy state of a case is the
translated run `τ(Solve(L_{base c}))`. -/
def translatedRuns (L : CausalModel ValL) (τ : TotalSetting ValL → Option (TotalSetting ValH))
    {Case : Type*} (base : Case → PartialSetting ValL) :
    StatefulMechanism (Discrete Case) (Codiscrete (Option (TotalSetting ValH)))
      (Codiscrete (Option (TotalSetting ValH))) where
  state := (baseRuns L base).state ⋙ Codiscrete.functorOfFun τ
  readout := 𝟭 _

/-- **The interpretation of an interchange study.** Both the state alignment `𝘐𝒲` and the
observation transport `𝘐𝕐` are `τ`. Every gap is the unique arrow of a codiscrete category. -/
def translation (L : CausalModel ValL) (τ : TotalSetting ValL → Option (TotalSetting ValH))
    {Case : Type*} (base : Case → PartialSetting ValL) :
    StatefulInterpretation (baseRuns L base) (translatedRuns L τ base) where
  stateTransport := Codiscrete.functorOfFun τ
  observationTransport := Codiscrete.functorOfFun τ
  stateGap := Codiscrete.natTrans
  readoutGap := Codiscrete.natTrans

/-- **A study arm built from two state edits** (Equation 6.22). The target edit `lowEdit` acts on
low-level runs, the proxy edit `highEdit` on translated runs, and the intervened interpretation
translates with `τ` again. Every gap is the unique arrow of a codiscrete category. -/
def editArm (L : CausalModel ValL) (τ : TotalSetting ValL → Option (TotalSetting ValH))
    {Case : Type*} (base : Case → PartialSetting ValL)
    (lowEdit : TotalSetting ValL → TotalSetting ValL)
    (highEdit : Option (TotalSetting ValH) → Option (TotalSetting ValH)) :
    StudyArm (translation L τ base) where
  pairing :=
    { targetEdit := Codiscrete.functorOfFun lowEdit
      proxyEdit := Codiscrete.functorOfFun highEdit }
  intervened :=
    { stateTransport := Codiscrete.functorOfFun τ
      observationTransport := Codiscrete.functorOfFun τ
      stateGap := Codiscrete.natTrans
      readoutGap := Codiscrete.natTrans }
  defect := Codiscrete.natTrans

/-- **One arm of an interchange study** (Equation 6.22). The target edit reruns each low-level
state with the patch `j`. The proxy edit `highEdit` acts on translated states. -/
def interchangeArm (L : CausalModel ValL) (τ : TotalSetting ValL → Option (TotalSetting ValH))
    {Case : Type*} (base : Case → PartialSetting ValL)
    (readL : TotalSetting ValL → PartialSetting ValL) (j : PartialSetting ValL)
    (highEdit : Option (TotalSetting ValH) → Option (TotalSetting ValH)) :
    StudyArm (translation L τ base) :=
  editArm L τ base (rerun L readL j) highEdit

/-- **An interchange study** (Equation 6.23): one arm per patch `patch a`, with proxy edit
`highEdit a`. -/
def interchangeStudy (L : CausalModel ValL) (τ : TotalSetting ValL → Option (TotalSetting ValH))
    {Case Arm : Type*} (base : Case → PartialSetting ValL)
    (readL : TotalSetting ValL → PartialSetting ValL) (patch : Arm → PartialSetting ValL)
    (highEdit : Arm → Option (TotalSetting ValH) → Option (TotalSetting ValH)) :
    Arm → StudyArm (translation L τ base) :=
  fun a => interchangeArm L τ base readL (patch a) (highEdit a)

variable {L : CausalModel ValL} {H : CausalModel ValH}
  {τ : TotalSetting ValL → Option (TotalSetting ValH)} {Case Arm : Type*}
  {base : Case → PartialSetting ValL} {readL : TotalSetting ValL → PartialSetting ValL}

omit [∀ X, Nonempty (ValH X)] in
/-- The defect residual of an edit arm under a metric `d` on translated runs (Equation 6.20): the
largest distance, over the base inputs, between "edit, then translate" and "translate, then apply
the proxy edit". -/
theorem editArm_residual (d : LawvereMetric (Codiscrete (Option (TotalSetting ValH))))
    (lowEdit : TotalSetting ValL → TotalSetting ValL)
    (highEdit : Option (TotalSetting ValH) → Option (TotalSetting ValH)) :
    (editArm L τ base lowEdit highEdit).residual d (𝟭 _) =
      ⨆ c : Discrete Case, d.dist
        (Codiscrete.mk (τ (lowEdit (L.intervene (hard (base c.as))).solve)))
        (Codiscrete.mk (highEdit (τ (L.intervene (hard (base c.as))).solve))) := rfl

omit [∀ X, Nonempty (ValH X)] in
/-- The defect residual of an arm, spelled out (Equation 6.20): the largest output distance,
over the base inputs, between "rerun with the patch, then translate" and "translate, then apply
the proxy edit". -/
theorem interchangeArm_residual (outputs : Set VH) (j : PartialSetting ValL)
    (highEdit : Option (TotalSetting ValH) → Option (TotalSetting ValH)) :
    (interchangeArm L τ base readL j highEdit).residual (outputMetric outputs) (𝟭 _) =
      ⨆ c : Discrete Case, (outputMetric outputs).dist
        (Codiscrete.mk (τ (rerun L readL j (L.intervene (hard (base c.as))).solve)))
        (Codiscrete.mk (highEdit (τ (L.intervene (hard (base c.as))).solve))) := rfl

/-- **Zero defect is a perfect interchange score, arm by arm.** Suppose the rerun edit reads the
base input back correctly (`hreadL`), and the proxy edit sends each translated base run to the
run of the high-level model under `target c` (`hhigh`). Then the arm of patch `j` has defect
residual `0` exactly when, on every base input `c`, the translated patched run
`τ(Solve(L_{base c ∘ j}))` matches `Solve(H_{target c})` on the outputs. -/
theorem interchangeArm_residual_eq_zero_iff (outputs : Set VH) (j : PartialSetting ValL)
    (highEdit : Option (TotalSetting ValH) → Option (TotalSetting ValH))
    (target : Case → Interventional ValH)
    (hreadL : ∀ c, readL (L.intervene (hard (base c))).solve = base c)
    (hhigh : ∀ c, highEdit (τ (L.intervene (hard (base c))).solve) =
      some (H.intervene (target c)).solve) :
    (interchangeArm L τ base readL j highEdit).residual (outputMetric outputs) (𝟭 _) = 0 ↔
      ∀ c, outputMatch outputs (τ (L.intervene (hard (base c * j))).solve)
        (H.intervene (target c)).solve = 1 := by
  rw [interchangeArm_residual, ENNReal.iSup_eq_zero]
  constructor
  · intro h c
    have hc := h ⟨c⟩
    rw [rerun, hreadL, hhigh] at hc
    exact (outputMetric_dist_eq_zero_iff outputs _ _).1 hc
  · intro h c
    rw [rerun, hreadL, hhigh]
    exact (outputMetric_dist_eq_zero_iff outputs _ _).2 (h c.as)

/-- **Interventional faithfulness is a perfect interchange score.** Under the hypotheses of
`interchangeArm_residual_eq_zero_iff` for every arm, the interchange study is
`0`-interventionally faithful under the max statistic (Equation 6.25) exactly when every pair of
a base input `c` and a patch `a` gives matching outputs. -/
theorem interchangeStudy_faithful_iff (outputs : Set VH) (patch : Arm → PartialSetting ValL)
    (highEdit : Arm → Option (TotalSetting ValH) → Option (TotalSetting ValH))
    (target : Case → Arm → Interventional ValH)
    (hreadL : ∀ c, readL (L.intervene (hard (base c))).solve = base c)
    (hhigh : ∀ c a, highEdit a (τ (L.intervene (hard (base c))).solve) =
      some (H.intervene (target c a)).solve) :
    IsInterventionallyFaithful (interchangeStudy L τ base readL patch highEdit)
        (outputMetric outputs) (𝟭 _) maxStatistic 0 ↔
      ∀ c a, outputMatch outputs (τ (L.intervene (hard (base c * patch a))).solve)
        (H.intervene (target c a)).solve = 1 := by
  rw [isInterventionallyFaithful_max_iff]
  simp only [nonpos_iff_eq_zero]
  constructor
  · intro h c a
    exact (interchangeArm_residual_eq_zero_iff outputs (patch a) (highEdit a) (target · a)
      hreadL fun c => hhigh c a).1 (h a) c
  · intro h a
    exact (interchangeArm_residual_eq_zero_iff outputs (patch a) (highEdit a) (target · a)
      hreadL fun c => hhigh c a).2 fun c => h c a

/-- **The expected output match of Equation (6) is `1` exactly when the study is
`0`-interventionally faithful**, for a distribution `P` over (base, patch) pairs with full
support. This is Geiger's graded faithfulness (Section 3.2) read as Wanderings' interventional
faithfulness (Equation 6.25). -/
theorem approximationScore_eq_one_iff_faithful (outputs : Set VH) (P : PMF (Case × Arm))
    (hP : ∀ p, p ∈ P.support) (patch : Arm → PartialSetting ValL)
    (highEdit : Arm → Option (TotalSetting ValH) → Option (TotalSetting ValH))
    (target : Case → Arm → Interventional ValH)
    (hreadL : ∀ c, readL (L.intervene (hard (base c))).solve = base c)
    (hhigh : ∀ c a, highEdit a (τ (L.intervene (hard (base c))).solve) =
      some (H.intervene (target c a)).solve) :
    approximationScore expectation P (outputMatch outputs) τ L H
        (fun p => hard (base p.fst * patch p.snd)) (fun p => target p.fst p.snd) = 1 ↔
      IsInterventionallyFaithful (interchangeStudy L τ base readL patch highEdit)
        (outputMetric outputs) (𝟭 _) maxStatistic 0 := by
  rw [interchangeStudy_faithful_iff outputs patch highEdit target hreadL hhigh, approximationScore,
    expectation_eq_one_iff P _ (fun _ => (outputMatch_mem_unit _ _ _).1)
      (fun _ => (outputMatch_mem_unit _ _ _).2)]
  exact ⟨fun h c a => h (c, a) (hP _), fun h p _ => h p.fst p.snd⟩

/-- **IIA `= 1` is zero defect** (Geiger et al., Definition 48; Wanderings, Equation 6.25). Take
an alignment `A`, base inputs, and patches, and let the proxy edits reach the high-level runs that
IIA compares with, `Solve(H_{ω^π(base c ∘ patch a)})`. For a distribution with full support over
(base, patch) pairs, the interchange intervention accuracy is `1` exactly when the interchange
study is `0`-interventionally faithful under the max statistic. -/
theorem iia_eq_one_iff_faithful (A : Alignment ValL ValH) (outputs : Set VH)
    (P : PMF (Case × Arm)) (hP : ∀ p, p ∈ P.support) (patch : Arm → PartialSetting ValL)
    (highEdit : Arm → Option (TotalSetting ValH) → Option (TotalSetting ValH))
    (hreadL : ∀ c, readL (L.intervene (hard (base c))).solve = base c)
    (hhigh : ∀ c a, highEdit a (A.tau (L.intervene (hard (base c))).solve) =
      some (H.intervene (hard ((A.interventionMap (base c * patch a)).getD 1))).solve) :
    interchangeInterventionAccuracy L H A outputs P (fun p => base p.fst * patch p.snd) = 1 ↔
      IsInterventionallyFaithful (interchangeStudy L A.tau base readL patch highEdit)
        (outputMetric outputs) (𝟭 _) maxStatistic 0 :=
  approximationScore_eq_one_iff_faithful outputs P hP patch highEdit
    (fun c a => hard ((A.interventionMap (base c * patch a)).getD 1)) hreadL hhigh

/-- **A rerun proxy edit meets the hypothesis on the proxy.** If `τ` translates each base run
into a high-level setting from which `readH` reads the high-level input `highBase c`, then the
proxy edit "rerun `H` with the high-level patch" sends the translated base run to
`Solve(H_{highBase c ∘ highPatch})`. -/
theorem rerun_high_of_translates {readH : TotalSetting ValH → PartialSetting ValH}
    {highBase : Case → PartialSetting ValH} (highPatch : PartialSetting ValH)
    (htrans : ∀ c, ∃ u, τ (L.intervene (hard (base c))).solve = some u ∧ readH u = highBase c)
    (c : Case) :
    Option.map (rerun H readH highPatch) (τ (L.intervene (hard (base c))).solve) =
      some (H.intervene (hard (highBase c * highPatch))).solve := by
  obtain ⟨u, hu, hread⟩ := htrans c
  rw [hu, Option.map_some, rerun, hread]

/-- **Activation patching as an arm** (Section 3.4). The patch of an activation patching run is
`sourceValues L source hidden`: the hidden variables take their values on the source input. So
the patched run of base `c` is `Solve(L_{activationPatch L (base c) source hidden})`, which by
`activationPatch_eq` is an interchange intervention. Its arm has zero defect exactly when every
patched run matches the high-level run on the outputs. -/
theorem activationPatchArm_residual_eq_zero_iff (outputs : Set VH) (source : PartialSetting ValL)
    (hidden : Set VL) (highEdit : Option (TotalSetting ValH) → Option (TotalSetting ValH))
    (target : Case → Interventional ValH)
    (hreadL : ∀ c, readL (L.intervene (hard (base c))).solve = base c)
    (hhigh : ∀ c, highEdit (τ (L.intervene (hard (base c))).solve) =
      some (H.intervene (target c)).solve) :
    (interchangeArm L τ base readL (sourceValues L source hidden) highEdit).residual
        (outputMetric outputs) (𝟭 _) = 0 ↔
      ∀ c, outputMatch outputs
        (τ (L.intervene (hard (activationPatch L (base c) source hidden))).solve)
        (H.intervene (target c)).solve = 1 :=
  interchangeArm_residual_eq_zero_iff outputs _ highEdit target hreadL hhigh

end Study

/-! ### A non-degenerate instance: Geiger's collider -/

section Sanity

/-- **The identity alignment** of a signature with itself: every variable is its own cell and every
cell map reads the variable. It is a sanity-check device. -/
def identityAlignment {V : Type*} [DecidableEq V] {Val : V → Type*} [∀ X, Nonempty (Val X)] :
    Alignment Val Val where
  cell X := some X
  cell_nonempty X := ⟨X, rfl⟩
  map X v := some (v X)
  map_local X _ _ h := by rw [h X rfl]
  map_surjective X x := ⟨Function.update (fun _ => Classical.arbitrary _) X x, by simp⟩

variable {V : Type*} [DecidableEq V] {Val : V → Type*} [∀ X, Nonempty (Val X)]

/-- The identity alignment translates every setting to itself. -/
theorem identityAlignment_tau : (identityAlignment (Val := Val)).tau = fun v => some v := by
  funext v
  rw [Alignment.tau_eq_some]
  intro X
  rfl

/-- On finitely many variables, the identity alignment sends every hard intervention to itself. -/
theorem identityAlignment_interventionMap [Finite V] (x : PartialSetting Val) :
    (identityAlignment (Val := Val)).interventionMap x = some x := by
  have fixes_iff : ∀ X, (identityAlignment (Val := Val)).FixesCell x X ↔ x X ≠ none :=
    fun X => ⟨fun h => h X rfl, fun h Y hY => by cases Option.some.inj hY; exact h⟩
  have aligned : (identityAlignment (Val := Val)).IsAligned x := by
    refine ⟨Set.toFinite _, fun _ h => absurd h (Option.some_ne_none _),
      fun X => ⟨?_, fun _ => rfl⟩⟩
    by_cases hX : x X = none
    · exact Or.inr fun Y hY => by cases Option.some.inj hY; exact hX
    · exact Or.inl ((fixes_iff X).2 hX)
  classical
  rw [Alignment.interventionMap, ite_eq_left aligned]
  congr 1
  funext X
  rw [fixes_iff]
  cases hX : x X with
  | none => simp
  | some v => simp [identityAlignment, PartialSetting.overwrite, hX]

end Sanity

namespace Collider

open ColliderVar

/-- The collider over Boolean inputs and outputs. -/
abbrev Val := ColliderVal Bool Bool

/-- Read the base input back off a collider run: the hard intervention `X := x`. -/
def readInput (w : TotalSetting Val) : PartialSetting Val := setInput (w input)

/-- The collider run on input `x` with the ablation bit fixed to `1`. -/
theorem run_input_ablated (F : Bool → Bool → Bool) (x : Bool) :
    ((collider false F).intervene (hard (setInput x * setAblated))).solve =
      fun | input => x | ablated => true | output => F x true := by
  rw [solve_collider]
  funext X
  cases X <;> rfl

/-- Rerunning reads the input of a collider run back correctly. -/
theorem readInput_run (F : Bool → Bool → Bool) (x : Bool) :
    readInput ((collider false F).intervene (hard (setInput x))).solve = setInput x := by
  rw [solve_collider]
  rfl

/-- The collider has three variables, so finitely many. -/
theorem colliderVar_finite : Finite ColliderVar :=
  Finite.of_surjective (fun i : Fin 3 => ![input, ablated, output] i) fun X => by
    cases X
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The proxy edit: rerun the high-level collider with the ablation bit fixed. -/
def highEdit (G : Bool → Bool → Bool) : Option (TotalSetting Val) → Option (TotalSetting Val) :=
  Option.map (rerun (collider false G) readInput setAblated)

/-- **Every hypothesis of the bridge holds** for two colliders `F` (low) and `G` (high), with base
inputs `X := x`, the patch `Z := 1`, the identity `τ`, and the rerun proxy edit. -/
theorem hypotheses_hold (F G : Bool → Bool → Bool) :
    (∀ x, readInput ((collider false F).intervene (hard (setInput x))).solve = setInput x) ∧
      ∀ x (_ : Unit), highEdit G (some ((collider false F).intervene (hard (setInput x))).solve) =
        some ((collider false G).intervene (hard (setInput x * setAblated))).solve :=
  ⟨readInput_run F, fun x _ =>
    rerun_high_of_translates (H := collider false G) (base := setInput) setAblated
      (fun c => ⟨_, rfl, readInput_run F c⟩) x⟩

/-- **Every hypothesis of the activation patching bridge holds** for two colliders `F` (low) and
`G` (high), any source input and any set of hidden variables. The base inputs are `X := x`, `τ`
is the identity, and the proxy edit reruns the high-level collider with the source values. -/
theorem activationPatch_hypotheses_hold (F G : Bool → Bool → Bool) (source : PartialSetting Val)
    (hidden : Set ColliderVar) :
    (∀ x, readInput ((collider false F).intervene (hard (setInput x))).solve = setInput x) ∧
      ∀ x, Option.map (rerun (collider false G) readInput
          (sourceValues (collider false F) source hidden))
          (some ((collider false F).intervene (hard (setInput x))).solve) =
        some ((collider false G).intervene
          (hard (setInput x * sourceValues (collider false F) source hidden))).solve :=
  ⟨readInput_run F, rerun_high_of_translates (H := collider false G) (base := setInput) _
    fun c => ⟨_, rfl, readInput_run F c⟩⟩

/-- **The bridge on the collider.** The interchange study with the patch `Z := 1` is
`0`-interventionally faithful on the output exactly when the two colliders agree on every input
with the ablation bit set. -/
theorem faithful_iff (F G : Bool → Bool → Bool) :
    IsInterventionallyFaithful
        (interchangeStudy (collider false F) (fun v => some v) setInput readInput
          (fun _ : Unit => setAblated) fun _ => highEdit G)
        (outputMetric {output}) (𝟭 _) maxStatistic 0 ↔ ∀ x, F x true = G x true := by
  rw [interchangeStudy_faithful_iff {output} _ _
    (fun x _ => hard (setInput x * setAblated)) (hypotheses_hold F G).1 (hypotheses_hold F G).2]
  simp only [run_input_ablated, outputMatch, Option.some.injEq, Set.mem_singleton_iff,
    forall_eq, exists_eq_left', ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  exact ⟨fun h x => h x (), fun h x _ => h x⟩

/-- **Both outcomes occur.** The collider is faithful to itself, and the conjunction collider is
not faithful to the disjunction collider: on input `false` with the bit set, `false ∧ true` is
`false` while `false ∨ true` is `true`. -/
theorem faithful_examples :
    IsInterventionallyFaithful
        (interchangeStudy (collider false and) (fun v => some v) setInput readInput
          (fun _ : Unit => setAblated) fun _ => highEdit and)
        (outputMetric {output}) (𝟭 _) maxStatistic 0 ∧
      ¬ IsInterventionallyFaithful
        (interchangeStudy (collider false and) (fun v => some v) setInput readInput
          (fun _ : Unit => setAblated) fun _ => highEdit or)
        (outputMetric {output}) (𝟭 _) maxStatistic 0 := by
  rw [faithful_iff, faithful_iff]
  exact ⟨fun _ => rfl, fun h => absurd (h false) (by decide)⟩

/-- The uniform distribution on the (base, patch) pairs of the collider study. -/
def uniformPairs : PMF (Bool × Unit) := uniformPMF Finset.univ Finset.univ_nonempty

/-- The uniform distribution charges every pair. -/
theorem mem_support_uniformPairs (p : Bool × Unit) : p ∈ uniformPairs.support := by
  rw [PMF.mem_support_iff, uniformPairs, uniformPMF, PMF.ofFinset_apply,
    ite_eq_left (Finset.mem_univ _)]
  simp

/-- **IIA on the collider.** With the identity alignment and the uniform distribution over base
inputs, the interchange intervention accuracy of the high collider `G` for the low collider `F` is
`1` exactly when they agree on every input with the ablation bit set. Every hypothesis of
`iia_eq_one_iff_faithful` is discharged here. -/
theorem iia_example (F G : Bool → Bool → Bool) :
    interchangeInterventionAccuracy (collider false F) (collider false G) identityAlignment
        {output} uniformPairs (fun p => setInput p.fst * setAblated) = 1 ↔
      ∀ x, F x true = G x true := by
  have := colliderVar_finite
  rw [iia_eq_one_iff_faithful (readL := readInput) (patch := fun _ : Unit => setAblated)
    identityAlignment {output} uniformPairs mem_support_uniformPairs (fun _ => highEdit G)
    (readInput_run F) ?high, identityAlignment_tau, faithful_iff]
  intro x _
  rw [identityAlignment_tau, identityAlignment_interventionMap, Option.getD_some]
  exact (hypotheses_hold F G).2 x ()

end Collider

end Bridges.WanderingsGeiger
