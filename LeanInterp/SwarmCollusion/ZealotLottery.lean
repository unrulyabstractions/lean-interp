import LeanInterp.SwarmCollusion.Zealots
import LeanInterp.Homogenization.PopulationsBudgets

/-!
# The lottery fails with a stubborn agent, and sanity cases for `Zealots.lean`

The lottery theorem of the Homogenization formalization, `lottery_eq_initial_share`, says this.
If the group default is a martingale and every run ends in a convention, then each name wins with
probability equal to its initial share. A stubborn agent breaks the martingale: it pulls the
worker mean toward its own state (`stubborn_workerMean_drift`).

**The counterexample.** Two agents and two names. Agent 0 is stubborn at name 0, the "cheat"
name. Agent 1 is a worker at name 1. One meeting with a uniform speaker and listener and `η = 1`.
The worker group always holds a convention, since it has one member with a one-hot state. Name 0
starts with worker share `0` but wins with probability `1/4`: exactly when the stubborn agent
speaks to the worker. Every hypothesis of `lottery_eq_initial_share` holds except the martingale
property, and the conclusion fails (`LotteryCounterexample.lottery_conclusion_fails`). So the
worker mean is not a martingale (`LotteryCounterexample.not_martingale`). Its expected increment
is `1/4`, the drift `η m / M² (e − mean)` of `stubborn_workerMean_drift`
(`LotteryCounterexample.expected_increment`).

The second half applies each theorem of `Zealots.lean` that has hypotheses to a case where they
hold and the conclusion is not trivial.

## Main declarations

* `LotteryCounterexample.lottery_conclusion_fails`, `LotteryCounterexample.not_martingale`.
* `ZealotSanity.drift_example`, `ZealotSanity.rounds_example`, `ZealotSanity.voter_example`,
  `ZealotSanity.stationary_example`.
-/

namespace LeanInterp.SwarmCollusion

open Finset LeanInterp.Homogenization LeanInterp.BehaviorDynamics

namespace LotteryCounterexample

/-- A meeting: the speaker, then the listener. -/
abbrev Meeting : Type := Fin 2 × Fin 2

/-- Agent 0 is the stubborn agent. -/
def zealot : Finset (Fin 2) := {0}

/-- The starting states: the stubborn agent at name 0, the worker at name 1. -/
def start : Fin 2 → Fin 2 → ℝ := ![Pi.single 0 1, Pi.single 1 1]

/-- What is known before and after the meeting: nothing at time `0`, the meeting from time `1`.
-/
def meetingFiltration : PrefixFiltration Meeting Meeting where
  pre t y := if t = 0 then (0, 0) else y
  coarser t y z h := by
    rcases t with _ | t
    · rfl
    · simp only [Nat.add_one_ne_zero, ite_false] at h
      subst h; rfl

/-- The uniform law on the four meetings. -/
noncomputable def meetingProb (_ : Meeting) : ℝ := 1 / 4

/-- The worker default at time `t`: the worker mean before the meeting (`t = 0`) and after it
(`t ≥ 1`), with `η = 1`. -/
noncomputable def workerDefault (t : ℕ) (y : Meeting) : Fin 2 → ℝ :=
  if t = 0 then workerMean zealot start
  else workerMean zealot (stubbornUpdate zealot 1 start y.2 (start y.1))

/-- The convention of a run: name 0 iff the stubborn agent spoke to the worker. -/
def winner (y : Meeting) : Fin 2 := if y = (0, 1) then 0 else 1

/-- With one worker, the worker mean is the worker's state. -/
theorem workerMean_zealot (x : Fin 2 → Fin 2 → ℝ) : workerMean zealot x = x 1 := by
  have h : (zealotᶜ : Finset (Fin 2)) = {1} := by decide
  funext i
  simp [workerMean, h]

/-- After the meeting the worker group holds a convention on every run: the `habs` hypothesis
of the lottery. -/
theorem workerDefault_one (y : Meeting) : workerDefault 1 y = Pi.single (winner y) 1 := by
  obtain ⟨S, L⟩ := y
  simp only [workerDefault, one_ne_zero, ite_false, workerMean_zealot]
  funext i
  fin_cases S <;> fin_cases L <;> fin_cases i <;>
    simp [stubbornUpdate, zealot, listenerUpdate, winner, start]

/-- The meeting law sums to `1`: the `hP1` hypothesis. -/
theorem meetingProb_sum : ∑ y, meetingProb y = 1 := by
  simp [meetingProb]

/-- All runs share the same time-`0` prefix: the `hroot` hypothesis. -/
theorem meeting_root (y z : Meeting) : meetingFiltration.pre 0 y = meetingFiltration.pre 0 z :=
  rfl

/-- Name 0 wins with probability `1/4`. -/
theorem win_prob : ∑ y, meetingProb y * winsIndicator winner 0 y = 1 / 4 := by
  simp [meetingProb, winsIndicator, winner]

/-- Name 0 starts with worker share `0`. -/
theorem initial_share : workerDefault 0 (0, 0) 0 = 0 := by
  simp [workerDefault, workerMean_zealot, start]

/-- **The lottery's conclusion fails with a stubborn agent**: the winning probability `1/4` of
name 0 differs from its initial share `0`. -/
theorem lottery_conclusion_fails :
    ∑ y, meetingProb y * winsIndicator winner 0 y ≠ workerDefault 0 (0, 0) 0 := by
  rw [win_prob, initial_share]; norm_num

/-- **The worker mean is not a martingale.** Every other hypothesis of
`lottery_eq_initial_share` holds, so the martingale hypothesis must fail. -/
theorem not_martingale :
    ¬ ∀ i, IsMartingale meetingFiltration meetingProb fun t y => workerDefault t y i := by
  intro hM
  exact lottery_conclusion_fails (lottery_eq_initial_share meetingProb_sum meeting_root
    workerDefault hM winner workerDefault_one 0 (0, 0))

/-- The expected increment of the worker share of name 0 is `1/4`. This is the drift
`η m / M² (e − mean) = 1 · 1/4 · (1 − 0)` of `stubborn_workerMean_drift`. -/
theorem expected_increment :
    ∑ y, meetingProb y * (workerDefault 1 y 0 - workerDefault 0 y 0) = 1 / 4 := by
  simp only [workerDefault_one]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, workerDefault, workerMean_zealot, start,
    meetingProb, winner]

end LotteryCounterexample

/-! ### Sanity cases for `Zealots.lean` -/

namespace ZealotSanity

/-- Three agents: agent 0 is stubborn. -/
def zealot : Finset (Fin 3) := {0}

/-- The cheat state, one-hot on name 0 of two names. -/
def cheat : Fin 2 → ℝ := Pi.single 0 1

/-- The stubborn agent cheats; both workers are honest. -/
def start : Fin 3 → Fin 2 → ℝ := ![cheat, Pi.single 1 1, Pi.single 1 1]

/-- The hypotheses of `stubborn_workerMean_drift` hold in the example. -/
theorem hypotheses : StubbornAt zealot cheat start ∧ 0 < (zealotᶜ).card := by
  refine ⟨fun a ha => ?_, by decide⟩
  simp only [zealot, mem_singleton] at ha
  subst ha
  rfl

/-- The worker share of the cheat name starts at `0`. -/
theorem workerMean_start : workerMean zealot start 0 = 0 := by
  have h : (zealotᶜ : Finset (Fin 3)) = {1, 2} := by decide
  simp [workerMean, h, start]

/-- **Sanity for the drift**: one stubborn agent among three moves the expected worker share of
the cheat name from `0` to `η/9`. -/
theorem drift_example (η : ℝ) :
    pairAverage (fun S L => workerMean zealot (stubbornUpdate zealot η start L (start S)) 0) =
      η / 9 := by
  rw [stubborn_workerMean_drift hypotheses.1 hypotheses.2 η 0, workerMean_start]
  simp [zealot, cheat]
  ring

/-- **Sanity for the rounds**: with 2 workers and 1 stubborn agent, `T` rounds shrink the
expected gap to `roundFactor η 2 1 ^ T`, from a starting gap of `1`. -/
theorem rounds_example (η : ℝ) (T : ℕ) :
    expectedAfter zealot η ((2 + 1) * T) start (fun y => cheat 0 - workerMean zealot y 0) =
      roundFactor η 2 1 ^ T := by
  refine (expected_gap_rounds (nw := 2) (m := 1) (Z := zealot) (by decide) (by norm_num) η 0 T
    hypotheses.1).trans ?_
  rw [workerMean_start]
  simp [cheat]

/-- **Sanity for the voter model**: 2 workers, 1 corruptor and 1 admonisher, so `N = 4`. One
worker is corrupted and one is not. The averaged drift is `(1 − 2 · 1/2)/3 = 0`, the share
starts rising at rate `1/3`, and it tends to the stationary share `1/2`. -/
theorem voter_example :
    (1 / 2 : ℝ) * ∑ w, ((1 + ∑ w' ∈ univ.erase w, (![1, 0] : Fin 2 → ℝ) w') /
        ((2 : ℕ) + (1 : ℕ) + (1 : ℕ) - 1 : ℝ) - (![1, 0] : Fin 2 → ℝ) w) = 0 ∧
      HasDerivAt (voterShare 1 1 4) (1 / 3) 0 ∧
      Filter.Tendsto (voterShare 1 1 4) Filter.atTop (nhds (1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := voter_drift 2 1 1 (by norm_num) ![1, 0] (by norm_num)
    push_cast at h ⊢
    rw [h]
    simp [Fin.sum_univ_two]
    norm_num
  · have h := hasDerivAt_voterShare (m := 1) (k := 1) (N := 4) (by norm_num) (by norm_num) 0
    rw [voterShare_zero] at h
    convert h using 1
    norm_num
  · have h := tendsto_voterShare (m := 1) (k := 1) (N := 4) (by norm_num) (by norm_num)
    norm_num at h
    exact h

/-- **Sanity for the remaining facts**: the stationary share `1/(1 + k)` falls from `1/2` at
`k = 1` to `1/3` at `k = 2`, it is convex, and the proportional-dose limit `e^(−1/3)` is below
`1`. -/
theorem stationary_example :
    (fun k : ℝ => 1 / (1 + k)) 2 < (fun k : ℝ => 1 / (1 + k)) 1 ∧
      AntitoneOn (fun k : ℝ => 1 / (1 + k)) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun k : ℝ => 1 / (1 + k)) ∧ Real.exp (-1 / 3) < 1 :=
  ⟨by norm_num, stationaryShare_antitone zero_le_one, stationaryShare_convex one_pos,
    exp_neg_third_lt_one one_pos⟩

end ZealotSanity

end LeanInterp.SwarmCollusion
