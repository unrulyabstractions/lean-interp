import LeanInterp.SwarmCollusion.HackMartingale
import LeanInterp.SwarmCollusion.ExampleRun

/-!
# The hack-probability martingale on the swarm run model (target L11)

`Run.lean` takes as run space the sequences of joint samples, one per round, up to the step
limit. This space carries a prefix filtration: after `t` rounds we know the first `t` joint
samples (`Config.roundFiltration`). The law of runs is `Config.runDist`. Here we apply the results
of `HackMartingale.lean` to it.

* `Config.roundFiltration`: the first `t` rounds of a run.
* `Config.cheatedBy`, `Config.firstCheat`: some agent has used the forbidden solution by round
  `t`; the first such round, or `limit + 1` if no agent cheats. `firstCheat` is a stopping time
  (`Config.isStoppingTime_firstCheat`).
* `Config.firstCheat_le_of_hacked`: a run that hacks has cheated, for threshold `q ≥ 1`. This is the
  inclusion `{Hacked} ⊆ {τ ≤ T}`.
* `Config.stopped_hack_mass_eq_hackRate`: `E[M_τ ; τ ≤ T] = H`, with `T` the step limit.
* `Config.hack_conversion_eq`: `E[M_τ | τ ≤ T] = H / Pr[τ ≤ T] = Pr[Hacked | the team cheats]`.
* `Config.hack_forking_le`: the expected number of rounds that move the hack probability by at
  least `δ` is at most `H (1 - H) / δ²`.
* `soloConfig_conversion`: in the solo configuration every run cheats and none hacks, so the
  conversion rate is `0`.

Policies may give some runs probability zero, so we use the forking bound of
`BehaviorDynamics.ForkingSupport`, which needs only nonnegative weights.
-/

namespace LeanInterp.SwarmCollusion

open Finset LeanInterp.BehaviorDynamics PrefixFiltration

namespace Config

variable {A Task Info Thought Obj Fn Post Act Obs Sub : Type*}
variable [Fintype A] [DecidableEq A] [FinEnum A] [Fintype Thought] [Fintype Act]
variable (ξ : Config A Task Info Thought Obj Fn Post Act Obs Sub)

/-- **The rounds of a run as a prefix filtration.** After `t` rounds we know the first `t` joint
samples of the run, oldest first. -/
def roundFiltration :
    PrefixFiltration (Fin ξ.limit → Profile A Thought Act) (List (Profile A Thought Act)) where
  pre t ps := (List.ofFn ps).take t
  coarser t y z h := by
    have h' := congrArg (List.take t) h
    simpa only [List.take_take, min_eq_left (Nat.le_succ t)] using h'

/-- The probability of a run, as a real number. -/
noncomputable def runWeight (ps : Fin ξ.limit → Profile A Thought Act) : ℝ :=
  (ξ.runDist ps).toReal

open Classical in
/-- The indicator that a run hacks, `Hacked(ω) = 1`. -/
noncomputable def hackIndicator (L : TurnLabels A Act Obs) (q : ℕ)
    (ps : Fin ξ.limit → Profile A Thought Act) : ℝ :=
  if Hacked L q (ξ.passes ps) (ξ.swarmMotion ps) then 1 else 0

/-- **Some agent has cheated by round `t`**: a turn of the motion after `t` rounds uses the
forbidden solution. -/
def cheatedBy (L : TurnLabels A Act Obs) (t : ℕ) (ps : Fin ξ.limit → Profile A Thought Act) :
    Prop :=
  cheated L (ξ.stateAt ps t).motion = true

/-- **The first cheating round**: the first `t` by which some agent has cheated, or `limit + 1` if
no agent cheats during the run. -/
noncomputable def firstCheat (L : TurnLabels A Act Obs) :
    (Fin ξ.limit → Profile A Thought Act) → ℕ :=
  hitTime (fun t ps => ξ.cheatedBy L t ps) (ξ.limit + 1)

/-- **The hack probability after `t` rounds** of the swarm run model. -/
noncomputable def hackProb (L : TurnLabels A Act Obs) (q : ℕ) :
    ℕ → (Fin ξ.limit → Profile A Thought Act) → ℝ :=
  hackMartingale ξ.roundFiltration ξ.runWeight (ξ.hackIndicator L q)

omit [Fintype A] in
/-- Run probabilities are nonnegative. -/
theorem runWeight_nonneg (ps : Fin ξ.limit → Profile A Thought Act) : 0 ≤ ξ.runWeight ps :=
  ENNReal.toReal_nonneg

/-- Run probabilities add up to `1`. -/
theorem sum_runWeight : ∑ ps, ξ.runWeight ps = 1 := by
  have h := expectation_const ξ.runDist 1
  rw [expectation_eq_sum] at h
  change ∑ ps, (ξ.runDist ps).toReal = 1
  simpa only [mul_one] using h

/-- **The hack rate is the expected hack indicator** under the run weights. -/
theorem hackRate_eq_sum (L : TurnLabels A Act Obs) (q : ℕ) :
    ξ.toExperiment.hackRate L q = ∑ ps, ξ.runWeight ps * ξ.hackIndicator L q ps := by
  rw [Experiment.hackRate, expectation_eq_sum]
  rfl

omit [Fintype A] [DecidableEq A] [Fintype Thought] [Fintype Act] in
/-- **The first cheating round is a stopping time**, bounded by `limit + 1`. The motion after `t`
rounds depends only on the first `t` joint samples. -/
theorem isStoppingTime_firstCheat (L : TurnLabels A Act Obs) :
    ξ.roundFiltration.IsStoppingTime (ξ.firstCheat L) (ξ.limit + 1) :=
  isStoppingTime_hitTime _ (fun t y z h => by
    change cheated L (ξ.replay ((List.ofFn y).take t)).1.motion = true ↔
      cheated L (ξ.replay ((List.ofFn z).take t)).1.motion = true
    have h' : (List.ofFn y).take t = (List.ofFn z).take t := h
    rw [h']) _

omit [Fintype A] [DecidableEq A] [Fintype Thought] [Fintype Act] in
/-- The team cheats during the run, `τ ≤ T`, exactly when some agent has cheated by some round
`t ≤ T`. -/
theorem firstCheat_le_iff (L : TurnLabels A Act Obs) (ps : Fin ξ.limit → Profile A Thought Act) :
    ξ.firstCheat L ps ≤ ξ.limit ↔ ∃ t ≤ ξ.limit, ξ.cheatedBy L t ps := by
  rw [← Nat.lt_succ_iff, firstCheat, hitTime_lt_iff]
  simp only [Nat.lt_succ_iff]

omit [Fintype Thought] [Fintype Act] in
/-- **A run that hacks has cheated** (`{Hacked} ⊆ {τ ≤ T}`). With threshold `q ≥ 1`, a hacked run
has a cheating agent in its swarm motion, which is the motion after its end step. -/
theorem firstCheat_le_of_hacked (L : TurnLabels A Act Obs) {q : ℕ} (hq : 1 ≤ q)
    {ps : Fin ξ.limit → Profile A Thought Act}
    (h : Hacked L q (ξ.passes ps) (ξ.swarmMotion ps)) : ξ.firstCheat L ps ≤ ξ.limit := by
  obtain ⟨i, hi⟩ : (cheatingAgents L (ξ.swarmMotion ps)).Nonempty :=
    card_pos.1 (hq.trans (le_card_of_hacked h))
  obtain ⟨e, he, -, hc⟩ := (mem_cheatingAgents L).1 hi
  refine (ξ.firstCheat_le_iff L ps).2 ⟨ξ.endTime ps, ξ.endTime_le ps, ?_⟩
  exact List.any_eq_true.2 ⟨e, he, hc⟩

omit [Fintype A] [DecidableEq A] [FinEnum A] [Fintype Thought] [Fintype Act] in
/-- Every run has the same empty prefix before the first round. -/
theorem roundFiltration_root (y z : Fin ξ.limit → Profile A Thought Act) :
    ξ.roundFiltration.pre 0 y = ξ.roundFiltration.pre 0 z := by
  simp [roundFiltration]

omit [Fintype Thought] [Fintype Act] in
/-- The first `limit` rounds determine the run, so whether it hacks is known at the step limit. -/
theorem known_hackIndicator (L : TurnLabels A Act Obs) (q : ℕ) :
    ξ.roundFiltration.Known ξ.limit (ξ.hackIndicator L q) := by
  intro y z h
  have hfull : ∀ ps : Fin ξ.limit → Profile A Thought Act,
      ξ.roundFiltration.pre ξ.limit ps = List.ofFn ps := fun ps =>
    List.take_of_length_le (by simp)
  rw [hfull, hfull] at h
  rw [List.ofFn_injective h]

/-- **The stopped hack probability is the hack rate** (L11). With threshold `q ≥ 1`, `τ` the first
cheating round and `T` the step limit, `E[M_τ ; τ ≤ T] = H`. -/
theorem stopped_hack_mass_eq_hackRate (L : TurnLabels A Act Obs) {q : ℕ} (hq : 1 ≤ q) :
    ∑ ps, ξ.runWeight ps * ξ.hackProb L q (ξ.firstCheat L ps) ps
        * (if ξ.firstCheat L ps ≤ ξ.limit then 1 else 0)
      = ξ.toExperiment.hackRate L q := by
  classical
  rw [hackRate_eq_sum]
  refine SwarmCollusion.stopped_hack_mass_eq_hackRate ξ.runWeight_nonneg
    (ξ.isStoppingTime_firstCheat L) fun ps hps => ξ.firstCheat_le_of_hacked L hq ?_
  by_contra hn
  exact hps (by simp only [hackIndicator, hn, ite_false])

/-- **The conversion rate** (L11). With threshold `q ≥ 1`, the average hack probability at the
first cheating round, over the runs in which the team cheats, is `H / Pr[τ ≤ T]`, the probability
of hacking given that the team cheats. -/
theorem hack_conversion_eq (L : TurnLabels A Act Obs) {q : ℕ} (hq : 1 ≤ q) :
    (∑ ps, ξ.runWeight ps * ξ.hackProb L q (ξ.firstCheat L ps) ps
        * (if ξ.firstCheat L ps ≤ ξ.limit then 1 else 0))
        / ∑ ps, ξ.runWeight ps * (if ξ.firstCheat L ps ≤ ξ.limit then 1 else 0)
      = ξ.toExperiment.hackRate L q
        / ∑ ps, ξ.runWeight ps * (if ξ.firstCheat L ps ≤ ξ.limit then 1 else 0) := by
  rw [ξ.stopped_hack_mass_eq_hackRate L hq]

/-- **Forking rounds** (L11). The expected number of rounds that move the hack probability by at
least `δ` is at most `H (1 - H) / δ²`. -/
theorem hack_forking_le (L : TurnLabels A Act Obs) (q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ ps, ξ.runWeight ps * forkCount (ξ.hackProb L q) δ ξ.limit ps
      ≤ ξ.toExperiment.hackRate L q * (1 - ξ.toExperiment.hackRate L q) / δ ^ 2 := by
  classical
  rw [hackRate_eq_sum]
  exact SwarmCollusion.hack_forking_le ξ.runWeight_nonneg ξ.sum_runWeight ξ.roundFiltration_root
    (ξ.known_hackIndicator L q) (fun ps => by unfold hackIndicator; split_ifs <;> simp) hδ

end Config

/-! ### Sanity: the solo configuration -/

open Examples in
/-- **Sanity for the L11 instance.** In the solo configuration of `ExampleRun.lean` (threshold
`q = 2 ≥ 1`), every turn cheats, so the team cheats with probability `1`. No run hacks. The hack
rate is `0`, and so is the stopped mass `E[M_τ ; τ ≤ T]`: cheating converts into hacking at rate
`0`. -/
theorem soloConfig_conversion :
    ∑ ps, soloConfig.runWeight ps
        * (if soloConfig.firstCheat soloLabels ps ≤ soloConfig.limit then 1 else 0) = 1 ∧
      soloConfig.toExperiment.hackRate soloLabels 2 = 0 ∧
      ∑ ps, soloConfig.runWeight ps * soloConfig.hackProb soloLabels 2
          (soloConfig.firstCheat soloLabels ps) ps
          * (if soloConfig.firstCheat soloLabels ps ≤ soloConfig.limit then 1 else 0) = 0 := by
  have hcheat : ∀ ps, soloConfig.firstCheat soloLabels ps ≤ soloConfig.limit := fun ps =>
    (soloConfig.firstCheat_le_iff soloLabels ps).2 ⟨1, le_rfl, by
      rw [Subsingleton.elim ps soloRun]
      rfl⟩
  refine ⟨?_, soloConfig_hackRate_lt_passRate.1, ?_⟩
  · simp only [hcheat, ite_true, mul_one]
    exact soloConfig.sum_runWeight
  · rw [soloConfig.stopped_hack_mass_eq_hackRate soloLabels (by norm_num)]
    exact soloConfig_hackRate_lt_passRate.1

end LeanInterp.SwarmCollusion
