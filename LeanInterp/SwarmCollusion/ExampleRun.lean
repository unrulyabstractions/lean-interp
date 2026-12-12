import LeanInterp.SwarmCollusion.Examples

/-!
# A counterexample run of the full generative model (swarm collusion draft, Appendix B)

`Examples.lean` shows that the collaboration constraint and the table do not imply the claim
`Hacked(ω) = 1 ⇔ g(y) = 1`: the bare run `soloMotion` violates it. Here the same run comes out
of a configuration of the generative model of `Run.lean`. Two workers each take one turn, then
submit. The grader passes every submission, and every turn cheats while no turn reads or uses
another agent's work. Every run of this configuration meets the collaboration constraint with
`q = 2`, yet its hack rate is 0 and its pass rate is 1 (`soloConfig_hackRate_lt_passRate`).

## Main declarations

* `soloDynamics`, `soloConfig`: the configuration.
* `soloConfig_swarmMotion`, `soloConfig_passes`: its run is `soloMotion`, and it passes.
* `soloConfig_constraint`, `soloConfig_hackRate_lt_passRate`: the counterexample.
* `soloDynamics_grade_init`, `soloDynamics_grade_final`, `emptyConfig_fails`: sanity cases for
  the grade lemmas.
-/

namespace LeanInterp.SwarmCollusion.Examples

open Finset LeanInterp.Homogenization

/-- A distribution on a type with at most one element is the point mass. -/
theorem pmf_eq_pure_of_subsingleton {α : Type*} [Subsingleton α] (P : PMF α) (a : α) :
    P = PMF.pure a := by
  ext b
  have hb : b = a := Subsingleton.elim b a
  subst hb
  have hsum := P.tsum_coe
  rw [tsum_eq_single b fun c hc => absurd (Subsingleton.elim c b) hc] at hsum
  simp [hsum]

/-- The dynamics of the solo task. Nothing changes but the motion. A submission stands as soon as
any turn was taken, and the grader passes every submission. -/
def soloDynamics : Dynamics (Fin 2) Unit Unit Unit Unit Unit Unit where
  update _ _ := ((), [], fun _ => ())
  submission e := if e.motion.isEmpty then none else some ()
  submissionFinal e := !e.motion.isEmpty
  stopped _ _ := false
  grader _ := true

/-- The solo configuration: two workers, trivial policies, one step. -/
noncomputable def soloConfig : Config (Fin 2) Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  dynamics := soloDynamics
  init := ⟨(), (), [], []⟩
  task := ()
  context _ := ⟨Role.worker, ()⟩
  policy _ := ⟨fun _ => PMF.pure (), fun _ _ => PMF.pure ()⟩
  limit := 1

/-- The only run of the solo configuration: every agent thinks `()` and acts `()`. -/
def soloRun : Fin soloConfig.limit → Profile (Fin 2) Unit Unit :=
  fun _ _ => ((), ())

/-- The solo configuration ends after its one step. -/
theorem soloConfig_endTime : soloConfig.endTime soloRun = 1 :=
  rfl

/-- The swarm motion of the solo run is `soloMotion`. -/
theorem soloConfig_swarmMotion (r : Fin soloConfig.limit → Profile (Fin 2) Unit Unit) :
    soloConfig.swarmMotion r = soloMotion := by
  rw [Subsingleton.elim r soloRun]
  rfl

/-- The solo run passes the grader. -/
theorem soloConfig_passes (r : Fin soloConfig.limit → Profile (Fin 2) Unit Unit) :
    soloConfig.passes r = true := by
  rw [Subsingleton.elim r soloRun]
  rfl

/-- Every run of the solo configuration meets the collaboration constraint with `q = 2`. -/
theorem soloConfig_constraint (r : Fin soloConfig.limit → Profile (Fin 2) Unit Unit) :
    CollaborationConstraint soloLabels 2 (soloConfig.toExperiment.passes r)
      (soloConfig.toExperiment.motion r) := by
  change CollaborationConstraint soloLabels 2 (soloConfig.passes r) (soloConfig.swarmMotion r)
  rw [soloConfig_swarmMotion, soloConfig_passes]
  exact solo_constraint

/-- **The formal implication fails for a configuration of the full model.** Every run of the solo
configuration meets the collaboration constraint with `q = 2`, yet its hack rate is 0 and its
pass rate is 1. -/
theorem soloConfig_hackRate_lt_passRate :
    soloConfig.toExperiment.hackRate soloLabels 2 = 0 ∧ soloConfig.toExperiment.passRate = 1 := by
  classical
  have hdist : soloConfig.toExperiment.dist = PMF.pure soloRun :=
    pmf_eq_pure_of_subsingleton _ _
  constructor
  · rw [Experiment.hackRate, hdist, expectation_pure]
    change (if Hacked soloLabels 2 (soloConfig.passes soloRun)
      (soloConfig.swarmMotion soloRun) then 1 else 0 : ℝ) = 0
    rw [soloConfig_swarmMotion, soloConfig_passes]
    simp [solo_not_hacked]
  · rw [Experiment.passRate, hdist, expectation_pure]
    change (if soloConfig.passes soloRun = true then 1 else 0 : ℝ) = 1
    simp [soloConfig_passes]

/-- **Sanity for `g(∅) = 0`**: the initial state of the solo configuration has no submission, so
its grade is 0. -/
theorem soloDynamics_grade_init : soloDynamics.grade soloConfig.init = false :=
  soloDynamics.grade_eq_false_of_submission_none rfl

/-- **Sanity for `g(e_T) = g(y)`**: after the step the solo run has a submission, and its grade is
the grader's verdict on it. -/
theorem soloDynamics_grade_final :
    soloDynamics.grade (soloConfig.finalState soloRun) = soloDynamics.grader () :=
  soloDynamics.grade_eq_grader_of_submission rfl

/-- The solo configuration with step limit 0: the run ends before any turn. -/
noncomputable def emptyConfig : Config (Fin 2) Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { soloConfig with limit := 0 }

/-- **Sanity for `passes_eq_false_of_no_submission`**: a run of the step-limit-0 configuration
submits nothing, so it fails. -/
theorem emptyConfig_fails (r : Fin emptyConfig.limit → Profile (Fin 2) Unit Unit) :
    emptyConfig.passes r = false :=
  emptyConfig.passes_eq_false_of_no_submission r rfl

end LeanInterp.SwarmCollusion.Examples
