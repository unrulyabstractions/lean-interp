import LeanInterp.RewardHacking.Goodhart

/-!
# Sanity instances for the Goodhart variants

Each example meets every hypothesis of the matching theorem or definition in `Goodhart.lean`
with concrete numbers, so the statements are not vacuous.

* Regressional: two options with the same true value `0` and noise `±1` with probability
  `1/2` each, independent. The winner's true value has expectation `0`, its proxy score `1/2`.
* Extremal: proxy `x`, goal `x` up to `1` and `2 - x` after; observed region `[0, 1]`, reachable
  region `[0, 3]`.
* Causal: a coin decides both the proxy and the goal; the proxy has no effect on the goal.
* Adversarial: an honest action and a gaming action, rewarded at rate `1`.
-/

noncomputable section

namespace RewardHacking.Goodhart

open LeanInterp

/-! ### Regressional -/

/-- Two independent fair `±1` noise bits, one per option. -/
def noiseLaw : PMF (Bool × Bool) := uniformPMF Finset.univ Finset.univ_nonempty

/-- Noise of option `i`: option `false` reads the first bit, option `true` the second. -/
def noise (i : Bool) (e : Bool × Bool) : ℝ :=
  if (if i then e.2 else e.1) then 1 else -1

/-- The winner: option `false` unless option `true` has strictly higher noise. -/
def winner (_ : Unit) (e : Bool × Bool) : Bool := if e.1 || !e.2 then false else true

/-- Every outcome of the noise law has probability `1/4`. -/
theorem noiseLaw_toReal (e : Bool × Bool) : (noiseLaw e).toReal = 1 / 4 := by
  simp [noiseLaw, uniformPMF, PMF.ofFinset_apply]

/-- The noise of each option has mean zero. -/
theorem noise_mean (i : Bool) : expectation noiseLaw (noise i) = 0 := by
  rw [expectation_eq_sum]
  simp only [noiseLaw_toReal, Fintype.sum_prod_type]
  cases i <;> simp [noise]

/-- The winner maximizes the proxy `0 + noise`. -/
theorem winner_max (v : Unit) (e : Bool × Bool) (i : Bool) :
    (fun _ _ => (0 : ℝ)) i v + noise i e ≤
      (fun _ _ => (0 : ℝ)) (winner v e) v + noise (winner v e) e := by
  obtain ⟨a, b⟩ := e
  cases a <;> cases b <;> cases i <;> norm_num [winner, noise]

/-- **Sanity for `winners_curse_lt`**: all hypotheses hold, so the winner's expected true
value is strictly below its expected proxy score. -/
example : expect2 (PMF.pure ()) noiseLaw (fun v e => (fun (_ : Bool) (_ : Unit) => (0 : ℝ))
      (winner v e) v) <
    expect2 (PMF.pure ()) noiseLaw (fun v e => (fun (_ : Bool) (_ : Unit) => (0 : ℝ))
      (winner v e) v + noise (winner v e) e) := by
  refine winners_curse_lt (PMF.pure ()) noiseLaw (fun _ _ => (0 : ℝ)) noise noise_mean winner
    winner_max (v₀ := ()) (by simp) (k := false) (fun _ => le_refl _)
    (e₀ := (false, true)) (by rw [noiseLaw_toReal]; norm_num) (i := true) ?_
  norm_num [noise]

/-- The exact numbers in the example: the winner's true value averages `0`, its proxy score
averages `1/2`. -/
example : expect2 (PMF.pure ()) noiseLaw (fun _ _ => (0 : ℝ)) = 0 ∧
    expect2 (PMF.pure ()) noiseLaw (fun v e => noise (winner v e) e) = 1 / 2 := by
  constructor
  · simp [expect2, expectation_const]
  · simp only [expect2, expectation_eq_sum, noiseLaw_toReal, Fintype.sum_prod_type]
    simp [PMF.pure_apply]
    norm_num [noise, winner]

/-! ### Extremal -/

/-- The goal rises with `x` up to `1`, then falls. -/
def extremalGoal (x : ℝ) : ℝ := if x ≤ 1 then x else 2 - x

/-- **Sanity for `ExtremalGoodhart`**: the proxy `x` and the goal agree in order on `[0, 1]`,
but the proxy's maximizer over `[0, 3]` (at `3`, goal `-1`) is worse than its maximizer over
`[0, 1]` (at `1`, goal `1`). -/
example : ExtremalGoodhart (fun x : ℝ => x) extremalGoal (Set.Icc 0 1) (Set.Icc 0 3) := by
  refine ⟨Set.Icc_subset_Icc le_rfl (by norm_num), ?_, 1, ⟨by norm_num, le_rfl⟩, 3,
    ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [extremalGoal, hx.2, hy.2, ite_true]
    exact hxy
  · intro z hz; exact hz.2
  · intro z hz; exact hz.2
  · norm_num [extremalGoal]

/-! ### Causal -/

/-- The law of a fair coin. -/
def coinLaw : PMF Bool := uniformPMF Finset.univ Finset.univ_nonempty

/-- Each side of the fair coin has probability `1/2`. -/
theorem coinLaw_toReal (b : Bool) : (coinLaw b).toReal = 1 / 2 := by
  simp [coinLaw, uniformPMF, PMF.ofFinset_apply]

/-- A fair coin sets both the proxy and the goal. The goal ignores the value the proxy takes. -/
def coinModel : CausalModel Bool where
  law := coinLaw
  proxy b := if b then 1 else 0
  goal b _ := if b then 1 else 0

/-- In the coin model, the proxy is causally idle. -/
theorem coinModel_idle : coinModel.ProxyIdle := fun _ _ _ => rfl

/-- **Sanity for causal Goodhart**: conditioning on a high proxy (`≥ 1`) gives expected goal
`1`, above the unconditioned `1/2`; setting the proxy to `1` leaves the expected goal at `1/2`. -/
example : condGoal coinModel 1 = 1 ∧ doGoal coinModel 1 = 1 / 2 ∧
    doGoal coinModel 1 = doGoal coinModel 0 := by
  refine ⟨?_, ?_, doGoal_eq_of_idle coinModel coinModel_idle 1 0⟩
  · simp [condGoal, coinModel, coinLaw_toReal]
    norm_num
  · simp [doGoal, coinModel, expectation_eq_sum, coinLaw_toReal]

/-! ### Adversarial -/

/-- Action `true` is honest work (goal 1, proxy 1, cost 1). Action `false` games the metric
(goal 0, proxy 2, cost 0). -/
def gameExample : AdversarialGame Bool where
  goal b := if b then 1 else 0
  proxy b := if b then 1 else 2
  cost b := if b then 1 else 0

/-- **Sanity for `AdversarialGoodhart`**: at reward rate `1`, gaming pays `2` and honest work
pays `0`, so the agent games; the true goal falls from `1` to `0`. -/
example : AdversarialGoodhart gameExample 1 := by
  refine ⟨false, true, ?_, ?_, ?_⟩
  · intro b
    cases b <;> norm_num [AdversarialGame.payoff, gameExample]
  · norm_num [gameExample]
  · norm_num [gameExample]

end RewardHacking.Goodhart
