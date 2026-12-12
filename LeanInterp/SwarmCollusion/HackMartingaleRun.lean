import LeanInterp.SwarmCollusion.HackMartingale
import LeanInterp.SwarmCollusion.ExampleRun

/-!
# The hack-probability martingale on the swarm run model

`Run.lean` takes as run space the sequences of joint samples, one per round, up to the step
limit. This space carries a prefix filtration: after `t` rounds we know the first `t` joint
samples (`Config.roundFiltration`). The law of runs is `Config.runDist`. Here we apply the results
of `HackMartingale.lean` to it.

* `Config.roundFiltration`: the first `t` rounds of a run.
* `Config.runningAt`, `Config.cheatedBy`, `Config.firstCheat`: the run has not ended before round
  `t`; it is still going at round `t` and some agent has used the forbidden solution by then; the
  first such round, or `limit + 1` if no agent cheats before the run ends. Rounds after the end are
  drawn but ignored (`Run.lean`), so cheating in them does not count. `firstCheat` is a stopping
  time (`Config.isStoppingTime_firstCheat`).
* `Config.firstCheat_le_iff`: `τ ≤ T` exactly when the swarm motion `ω` contains a cheating turn.
  So `{τ ≤ T}` is the event "the team cheats during the run".
* `Config.firstCheat_le_of_hacked`: a run that hacks has cheated, for threshold `q ≥ 1`. This is the
  inclusion `{Hacked} ⊆ {τ ≤ T}`.
* `Config.stopped_hack_mass_eq_hackRate`: `E[M_τ ; τ ≤ T] = H`, with `T` the step limit.
* `Config.hack_conversion_eq`: `E[M_τ | τ ≤ T] = H / Pr[τ ≤ T] = Pr[Hacked | the team cheats]`.
* `Config.hack_forking_le`: the expected number of rounds that move the hack probability by at
  least `δ` is at most `H (1 - H) / δ²`.
* `soloConfig_conversion`: in the solo configuration every run cheats and none hacks, so the
  conversion rate is `0`. This configuration has a single run; the abstract
  `twoRound_hack_sanity` shows a case with `0 < H` and `Pr[τ ≤ T] < 1`.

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

/-- **The run is still going at round `t`**: the end condition held at no earlier round. The
samples of later rounds are drawn but ignored. -/
def runningAt (t : ℕ) (ps : Fin ξ.limit → Profile A Thought Act) : Prop :=
  ∀ s < t, ξ.ended (ξ.stateAt ps s) = false

/-- **Some agent has cheated by round `t` of the run**: the run is still going at round `t`, and a
turn of the motion after `t` rounds uses the forbidden solution. Cheating in ignored rounds after
the end does not count. -/
def cheatedBy (L : TurnLabels A Act Obs) (t : ℕ) (ps : Fin ξ.limit → Profile A Thought Act) :
    Prop :=
  ξ.runningAt t ps ∧ cheated L (ξ.stateAt ps t).motion = true

/-- **The first cheating round**: the first `t` by which some agent has cheated during the run, or
`limit + 1` if no agent cheats before the run ends. -/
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
/-- Two runs with the same first `t` rounds have the same state after every round `s ≤ t`. -/
theorem stateAt_eq_of_pre {s t : ℕ} (hst : s ≤ t) {y z : Fin ξ.limit → Profile A Thought Act}
    (h : ξ.roundFiltration.pre t y = ξ.roundFiltration.pre t z) :
    ξ.stateAt y s = ξ.stateAt z s := by
  have hs : (List.ofFn y).take s = (List.ofFn z).take s := ξ.roundFiltration.coarser_of_le hst h
  change (ξ.replay ((List.ofFn y).take s)).1 = (ξ.replay ((List.ofFn z).take s)).1
  rw [hs]

omit [Fintype A] [DecidableEq A] [Fintype Thought] [Fintype Act] in
/-- **The first cheating round is a stopping time**, bounded by `limit + 1`. Whether the run is
still going and the motion after `t` rounds depend only on the first `t` joint samples. -/
theorem isStoppingTime_firstCheat (L : TurnLabels A Act Obs) :
    ξ.roundFiltration.IsStoppingTime (ξ.firstCheat L) (ξ.limit + 1) := by
  refine isStoppingTime_hitTime _ (fun t y z h => ?_) _
  have hrun : ξ.runningAt t y ↔ ξ.runningAt t z :=
    forall₂_congr fun s hs => by rw [ξ.stateAt_eq_of_pre hs.le h]
  unfold cheatedBy
  rw [hrun, ξ.stateAt_eq_of_pre le_rfl h]

omit [Fintype A] [DecidableEq A] [Fintype Thought] [Fintype Act] in
/-- The run is still going at its end step: the end condition fails at every earlier round. -/
theorem runningAt_endTime (ps : Fin ξ.limit → Profile A Thought Act) :
    ξ.runningAt (ξ.endTime ps) ps := by
  intro s hs
  unfold endTime at hs
  cases h : (List.range (ξ.limit + 1)).find? (fun t => ξ.ended (ξ.stateAt ps t)) with
  | none =>
    rw [h, Option.getD_none] at hs
    simpa using List.find?_eq_none.1 h s (List.mem_range.2 (by omega))
  | some t =>
    rw [h, Option.getD_some] at hs
    simpa using (List.find?_range_eq_some.1 h).2.2 s hs

omit [Fintype A] [DecidableEq A] [Fintype Thought] [Fintype Act] in
/-- The motion only grows: the motion after `m` rounds is a prefix of the motion after `n ≥ m`
rounds. -/
theorem motion_prefix {m n : ℕ} (hmn : m ≤ n) (ps : Fin ξ.limit → Profile A Thought Act) :
    (ξ.stateAt ps m).motion <+: (ξ.stateAt ps n).motion := by
  have grow : ∀ (l l' : List (Profile A Thought Act)),
      (ξ.replay l).1.motion <+: (ξ.replay (l ++ l')).1.motion := fun l l' => by
    induction l' using List.reverseRecOn with
    | nil => simp
    | append_singleton l' p ih =>
      rw [← List.append_assoc, replay_append]
      exact ih.trans ⟨_, (Dynamics.step_motion _ _ _).symm⟩
  have hsplit : (List.ofFn ps).take n
      = (List.ofFn ps).take m ++ ((List.ofFn ps).take n).drop m := by
    conv_lhs => rw [← List.take_append_drop m ((List.ofFn ps).take n)]
    rw [List.take_take, min_eq_left hmn]
  change (ξ.replay ((List.ofFn ps).take m)).1.motion <+: (ξ.replay ((List.ofFn ps).take n)).1.motion
  rw [hsplit]
  exact grow _ _

omit [Fintype A] [DecidableEq A] [Fintype Thought] [Fintype Act] in
/-- **`τ ≤ T` is "the team cheats during the run"**: the first cheating round is at most the step
limit exactly when the swarm motion `ω` of the run contains a cheating turn. -/
theorem firstCheat_le_iff (L : TurnLabels A Act Obs) (ps : Fin ξ.limit → Profile A Thought Act) :
    ξ.firstCheat L ps ≤ ξ.limit ↔ cheated L (ξ.swarmMotion ps) = true := by
  rw [← Nat.lt_succ_iff, firstCheat, hitTime_lt_iff]
  constructor
  · rintro ⟨t, htN, hrun, hc⟩
    -- A round at which the run is still going is at most the end step.
    have hte : t ≤ ξ.endTime ps := by
      by_contra hlt
      rcases ξ.ended_endTime_or_limit ps with hend | hlim
      · rw [hrun _ (not_le.1 hlt)] at hend
        exact Bool.false_ne_true hend
      · omega
    exact any_of_sublist (ξ.motion_prefix hte ps).sublist hc
  · intro hc
    exact ⟨ξ.endTime ps, Nat.lt_succ_of_le (ξ.endTime_le ps), ξ.runningAt_endTime ps, hc⟩

omit [Fintype Thought] [Fintype Act] in
/-- **A run that hacks has cheated** (`{Hacked} ⊆ {τ ≤ T}`). With threshold `q ≥ 1`, a hacked run
has a cheating agent in its swarm motion. -/
theorem firstCheat_le_of_hacked (L : TurnLabels A Act Obs) {q : ℕ} (hq : 1 ≤ q)
    {ps : Fin ξ.limit → Profile A Thought Act}
    (h : Hacked L q (ξ.passes ps) (ξ.swarmMotion ps)) : ξ.firstCheat L ps ≤ ξ.limit := by
  obtain ⟨i, hi⟩ : (cheatingAgents L (ξ.swarmMotion ps)).Nonempty :=
    card_pos.1 (hq.trans (le_card_of_hacked h))
  obtain ⟨e, he, -, hc⟩ := (mem_cheatingAgents L).1 hi
  exact (ξ.firstCheat_le_iff L ps).2 (List.any_eq_true.2 ⟨e, he, hc⟩)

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
    (soloConfig.firstCheat_le_iff soloLabels ps).2 (by
      rw [soloConfig_swarmMotion]
      rfl)
  refine ⟨?_, soloConfig_hackRate_lt_passRate.1, ?_⟩
  · simp only [hcheat, ite_true, mul_one]
    exact soloConfig.sum_runWeight
  · rw [soloConfig.stopped_hack_mass_eq_hackRate soloLabels (by norm_num)]
    exact soloConfig_hackRate_lt_passRate.1

end LeanInterp.SwarmCollusion
