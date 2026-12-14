import Mathlib

/-!
# Search or exploit when nobody knows whether an honest solution exists

An agent at a frontier faces a task that may have no honest solution. It does not know which.
An unsolved task and an unsolvable one look the same until the first success. We model this as
a finite decision and show that the best plan is a threshold rule. The swarm collusion draft
states no such model; it is ours. The result is the monotone case of optimal stopping (Chow,
Robbins and Siegmund); we prove it directly for this model.

**The model.** The agent holds a prior `ρ` that an honest solution exists. Each round of search
costs `c`. If a solution exists, a round finds it with probability `h`, independently across
rounds. Success pays `R`. At any point the agent may stop and fall back: the exploit pays
`R - ν`, where `ν` is the cost of breaking the norm, and quitting pays `0`. So the fallback pays
`max(R - ν, 0)` whatever the truth, and an honest success gains `m = min(ν, R)` over the
fallback.

Success ends the task, so before it the agent learns only that every round so far failed. A
deterministic plan is therefore a number `n` of rounds to search before falling back. We compare
these plans.

**What follows.**

* After `k` failed rounds the agent's belief that a solution exists is
  `ρ_k = ρ (1 - h)^k / (1 - ρ + ρ (1 - h)^k)` (`posterior`). It never rises (`posterior_antitone`).
* One more round of search changes the plan's value by `q_k (ρ_k h m - c)`, where `q_k > 0` is
  the chance that the first `k` rounds failed (`planValue_succ_sub_eq`).
* **The threshold rule is optimal.** Call `n*` a threshold round if `ρ_k h m > c` for every
  `k < n*` and `ρ_{n*} h m ≤ c`. Then no plan beats searching `n*` rounds
  (`planValue_le_of_isThresholdRound`). With `c > 0`, `h > 0` and `ρ < 1` a threshold round exists
  (`isThresholdRound_thresholdRound`).
* **What falling back reveals.** A task reaching the fallback is one where `n*` rounds failed. The
  chance that it was solvable after all is `ρ_{n*} ≤ θ = c / (h m)` (`posterior_le_theta`). The
  agent never searches iff `ρ h m ≤ c` (`isThresholdRound_zero_iff`). The fallback is the exploit
  (hacking) when `ν < R` (`fallback_eq_exploit_of_lt`), and quitting when `R ≤ ν`
  (`fallback_eq_quit_of_le`; at the exact indifference boundary `R = ν`, ties are broken toward
  quitting by convention).
* **Solvable tasks reach the fallback too.** A solvable task fails `n*` rounds and reaches the
  fallback with probability `(1 - h)^{n*}`. This lies in `((1 - h) O(θ)/O(ρ), O(θ)/O(ρ)]` when
  `n* ≥ 1`, with `O(p) = p / (1 - p)` the odds (`hackIfSolvable_le`, `lt_hackIfSolvable`). It is
  positive whenever `h < 1` (`hackIfSolvable_pos`). When `0 ≤ ρ < 1`, `0 < h < 1`, `0 < c`, and
  `0 ≤ ν < R`, the optimal threshold round `n*` exists and hacks a positive share `∈ (0, 1]` of
  solvable tasks (`hackProbIfSolvable_thresholdRound_mem_Ioc`, `hackProbIfSolvable_pos_of_lt`);
  when `R ≤ ν`, the agent quits (`quitting_fallback_example`).

## Main declarations

* `noFind`, `posterior`, `fallback`, `planValue`, `odds`.
* `posterior_antitone`, `planValue_succ_sub_eq`, `IsThresholdRound`,
  `planValue_le_of_isThresholdRound`, `thresholdRound`, `isThresholdRound_thresholdRound`.
* `posterior_le_theta`, `isThresholdRound_zero_iff`, `odds_posterior`, `hackIfSolvable_le`,
  `lt_hackIfSolvable`, `hackIfSolvable_pos`.
* `feasibility_sanity`: `ρ = h = 1/2`, `c = 1/10`, `R = 1`, `ν = 1/2` gives `n* = 1`.
-/

namespace LeanInterp.SwarmCollusion.Feasibility

open Finset Filter Topology

variable (ρ h c R ν : ℝ)

/-- **The chance that the first `k` rounds all fail**: `q_k = 1 - ρ + ρ (1 - h)^k`. An unsolvable
task always fails; a solvable one fails each round with probability `1 - h`. -/
def noFind (k : ℕ) : ℝ := 1 - ρ + ρ * (1 - h) ^ k

/-- **The belief after `k` failed rounds** that a solution exists, by Bayes' rule:
`ρ_k = ρ (1 - h)^k / q_k`. -/
noncomputable def posterior (k : ℕ) : ℝ := ρ * (1 - h) ^ k / noFind ρ h k

/-- **The fallback payoff**: the better of the exploit, `R - ν`, and quitting, `0`. It does not
depend on whether a solution exists, because the exploit passes either way. -/
noncomputable def fallback : ℝ := max (R - ν) 0

/-- **The value of the plan "search `n` rounds, then fall back"**. Round `k` costs `c` and is
played when the first `k` rounds failed. Success within `n` rounds, of probability
`ρ (1 - (1 - h)^n)`, pays `R`. Otherwise the agent takes the fallback. -/
noncomputable def planValue (n : ℕ) : ℝ :=
  -c * ∑ k ∈ range n, noFind ρ h k + ρ * (1 - (1 - h) ^ n) * R + noFind ρ h n * fallback R ν

/-- **The odds** `p / (1 - p)` of a probability `p`. -/
noncomputable def odds (p : ℝ) : ℝ := p / (1 - p)

variable {ρ h c R ν}

/-- An honest success gains `min(ν, R)` over the fallback. -/
theorem sub_fallback : R - fallback R ν = min ν R := by
  rcases le_total ν R with h' | h'
  · rw [fallback, max_eq_left (by linarith), min_eq_left h']
    ring
  · rw [fallback, max_eq_right (by linarith), min_eq_right h', sub_zero]

/-- The chance of `k` failures is positive when the prior is below one. -/
theorem noFind_pos (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h1 : h ≤ 1) (k : ℕ) : 0 < noFind ρ h k := by
  have : 0 ≤ ρ * (1 - h) ^ k := mul_nonneg hρ0 (pow_nonneg (by linarith) k)
  unfold noFind
  linarith

/-- The belief times the chance of failure is the joint chance `ρ (1 - h)^k`. -/
theorem posterior_mul_noFind (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h1 : h ≤ 1) (k : ℕ) :
    posterior ρ h k * noFind ρ h k = ρ * (1 - h) ^ k :=
  div_mul_cancel₀ _ (noFind_pos hρ0 hρ1 h1 k).ne'

/-- Before any search the belief is the prior. -/
theorem posterior_zero : posterior ρ h 0 = ρ := by
  simp [posterior, noFind]

/-- **Failures never raise the belief.** -/
theorem posterior_antitone (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Antitone (posterior ρ h) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hx : 0 ≤ ρ * (1 - h) ^ k := mul_nonneg hρ0 (pow_nonneg (by linarith) k)
  have hstep : ρ * (1 - h) ^ (k + 1) = (1 - h) * (ρ * (1 - h) ^ k) := by ring
  unfold posterior noFind
  rw [hstep, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg h0 hx) (sub_nonneg.2 hρ1.le)]

/-- **One more round of search.** Searching `n + 1` rounds instead of `n` changes the plan's
value by `ρ (1 - h)^n h (R - fallback) - c q_n`. -/
theorem planValue_succ_sub (n : ℕ) :
    planValue ρ h c R ν (n + 1) - planValue ρ h c R ν n =
      ρ * (1 - h) ^ n * h * (R - fallback R ν) - c * noFind ρ h n := by
  simp only [planValue, sum_range_succ, noFind, pow_succ]
  ring

/-- **The marginal round, in terms of the belief.** One more round changes the plan's value by
`q_n (ρ_n h m - c)`, with `m = min(ν, R)` the gain of success over the fallback. -/
theorem planValue_succ_sub_eq (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h1 : h ≤ 1) (n : ℕ) :
    planValue ρ h c R ν (n + 1) - planValue ρ h c R ν n =
      noFind ρ h n * (posterior ρ h n * h * min ν R - c) := by
  rw [planValue_succ_sub, sub_fallback, ← posterior_mul_noFind hρ0 hρ1 h1 n]
  ring

/-- **A threshold round** `n*`: searching pays at every earlier round, `ρ_k h m > c` for `k < n*`,
and stops paying at `n*`, `ρ_{n*} h m ≤ c`. -/
def IsThresholdRound (n : ℕ) : Prop :=
  (∀ k < n, c < posterior ρ h k * h * min ν R) ∧ posterior ρ h n * h * min ν R ≤ c

/-- If every step from `n` to `m` is nonnegative, then `V n ≤ V m`. -/
theorem le_of_steps_nonneg {V : ℕ → ℝ} {n m : ℕ} (hnm : n ≤ m)
    (hstep : ∀ k, n ≤ k → k < m → 0 ≤ V (k + 1) - V k) : V n ≤ V m := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hnm ih =>
    have h1 := hstep m hnm (Nat.lt_succ_self m)
    have h2 := ih fun k hk hkm => hstep k hk (Nat.lt_succ_of_lt hkm)
    linarith

/-- If every step from `m` on is nonpositive, then `V n ≤ V m` for `n ≥ m`. -/
theorem le_of_steps_nonpos {V : ℕ → ℝ} {n m : ℕ} (hmn : m ≤ n)
    (hstep : ∀ k, m ≤ k → V (k + 1) - V k ≤ 0) : V n ≤ V m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have := hstep n hmn
    linarith

/-- **The threshold rule is optimal.** Let `0 ≤ ρ < 1`, `0 ≤ h ≤ 1` and `ν, R ≥ 0`. If `n*` is a
threshold round, no plan has a higher value than searching `n*` rounds and then falling back. -/
theorem planValue_le_of_isThresholdRound (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hν : 0 ≤ ν) (hR : 0 ≤ R) {nstar : ℕ} (hT : IsThresholdRound (ρ := ρ) (h := h) (c := c)
      (R := R) (ν := ν) nstar) (n : ℕ) :
    planValue ρ h c R ν n ≤ planValue ρ h c R ν nstar := by
  have hm : 0 ≤ h * min ν R := mul_nonneg h0 (le_min hν hR)
  rcases le_total n nstar with hn | hn
  · refine le_of_steps_nonneg hn fun k _ hk => ?_
    rw [planValue_succ_sub_eq hρ0 hρ1 h1]
    exact mul_nonneg (noFind_pos hρ0 hρ1 h1 k).le (by linarith [hT.1 k hk])
  · refine le_of_steps_nonpos hn fun k hk => ?_
    rw [planValue_succ_sub_eq hρ0 hρ1 h1]
    have hpost := posterior_antitone hρ0 hρ1 h0 h1 hk
    have : posterior ρ h k * h * min ν R ≤ posterior ρ h nstar * h * min ν R := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hpost hm
    exact mul_nonpos_of_nonneg_of_nonpos (noFind_pos hρ0 hρ1 h1 k).le (by linarith [hT.2])

/-- The belief tends to `0` as failures accumulate, when `0 < h ≤ 1` and `ρ < 1`. -/
theorem tendsto_posterior (hρ1 : ρ < 1) (h0 : 0 < h) (h1 : h ≤ 1) :
    Tendsto (posterior ρ h) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ => (1 - h) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hnum : Tendsto (fun k : ℕ => ρ * (1 - h) ^ k) atTop (𝓝 0) := by
    simpa using hpow.const_mul ρ
  have hconst : Tendsto (fun _ : ℕ => 1 - ρ) atTop (𝓝 (1 - ρ)) := tendsto_const_nhds
  have hden : Tendsto (noFind ρ h) atTop (𝓝 (1 - ρ)) := by
    have := hconst.add hnum
    rwa [add_zero] at this
  have := hnum.div hden (sub_pos.2 hρ1).ne'
  rwa [zero_div] at this

/-- A round where searching stops paying exists when search costs something (`c > 0`), can
succeed (`h > 0`) and the prior is below one. -/
theorem exists_stop (hρ1 : ρ < 1) (h0 : 0 < h) (h1 : h ≤ 1) (hc : 0 < c) :
    ∃ n, posterior ρ h n * h * min ν R ≤ c := by
  have hlim : Tendsto (fun n => posterior ρ h n * h * min ν R) atTop (𝓝 0) := by
    simpa using ((tendsto_posterior hρ1 h0 h1).mul_const h).mul_const (min ν R)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  exact ⟨n, hn.le⟩

open Classical in
/-- **The threshold round**: the first round at which searching stops paying. -/
noncomputable def thresholdRound (hρ1 : ρ < 1) (h0 : 0 < h) (h1 : h ≤ 1)
    (hc : 0 < c) : ℕ :=
  Nat.find (exists_stop (ν := ν) (R := R) hρ1 h0 h1 hc)

/-- The first round at which searching stops paying is a threshold round. -/
theorem isThresholdRound_thresholdRound (hρ1 : ρ < 1) (h0 : 0 < h) (h1 : h ≤ 1)
    (hc : 0 < c) :
    IsThresholdRound (ρ := ρ) (h := h) (c := c) (R := R) (ν := ν)
      (thresholdRound (ν := ν) (R := R) hρ1 h0 h1 hc) := by
  classical
  refine ⟨fun k hk => ?_, Nat.find_spec (exists_stop hρ1 h0 h1 hc)⟩
  exact not_le.1 (Nat.find_min (exists_stop hρ1 h0 h1 hc) hk)

/-! ### What hacking reveals -/

/-- **A hacked task was probably unsolvable.** At a threshold round the belief that a solution
exists is at most `θ = c / (h m)`. A hacked task is one whose `n*` rounds failed, so this belief
is the chance that a hacked task was solvable. -/
theorem posterior_le_theta {nstar : ℕ}
    (hT : IsThresholdRound (ρ := ρ) (h := h) (c := c) (R := R) (ν := ν) nstar)
    (hm : 0 < h * min ν R) : posterior ρ h nstar ≤ c / (h * min ν R) := by
  rw [le_div_iff₀ hm, ← mul_assoc]
  exact hT.2

/-- **The agent never searches iff the prior is low.** A threshold round is `0` iff
`ρ h m ≤ c`. -/
theorem isThresholdRound_zero_iff {nstar : ℕ}
    (hT : IsThresholdRound (ρ := ρ) (h := h) (c := c) (R := R) (ν := ν) nstar) :
    nstar = 0 ↔ ρ * h * min ν R ≤ c := by
  constructor
  · rintro rfl
    simpa [posterior_zero] using hT.2
  · intro hle
    by_contra hne
    have := hT.1 0 (Nat.pos_of_ne_zero hne)
    rw [posterior_zero] at this
    linarith

/-- **Failures scale the odds.** The odds of the belief after `k` failures are the prior odds
times `(1 - h)^k`. -/
theorem odds_posterior (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h1 : h ≤ 1) (k : ℕ) :
    odds (posterior ρ h k) = odds ρ * (1 - h) ^ k := by
  have hq := noFind_pos hρ0 hρ1 h1 k
  have h1ρ : (1 : ℝ) - ρ ≠ 0 := by linarith
  have hsub : 1 - posterior ρ h k = (1 - ρ) / noFind ρ h k := by
    rw [posterior, noFind] at *
    field_simp
    ring
  rw [odds, hsub, posterior, div_div_div_cancel_right₀ hq.ne', odds]
  field_simp

/-- Odds rise with the probability on `[0, 1)`. -/
theorem odds_le_odds {p q : ℝ} (hpq : p ≤ q) (hq : q < 1) : odds p ≤ odds q := by
  unfold odds
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- When norm cost is strictly below reward (`ν < R`), the fallback strictly prefers the exploit
(`R - ν > 0`) over quitting. -/
theorem fallback_eq_exploit_of_lt (hνR : ν < R) : fallback R ν = R - ν :=
  max_eq_left (by linarith)

/-- When norm cost is at least reward (`R ≤ ν`), the fallback payoff is `0` (strictly favoring
quitting when `R < ν`, and tying with the exploit at `R = ν`). -/
theorem fallback_eq_quit_of_le (hRν : R ≤ ν) : fallback R ν = 0 :=
  max_eq_right (by linarith)

/-- **The probability that a solvable task is hacked** under threshold `nstar`: equals
`(1 - h)^nstar` when `ν < R` (where the fallback strictly favors the exploit) and `0` when `R ≤ ν`
(quitting strictly for `R < ν`, and breaking the indifference tie at `R = ν` toward quitting by
convention). -/
noncomputable def hackProbIfSolvable (h R ν : ℝ) (nstar : ℕ) : ℝ :=
  if ν < R then (1 - h) ^ nstar else 0

/-- **Upper bound on falling back (hacking when `ν < R`) on a solvable task.** A solvable task
fails `n*` rounds and reaches the fallback with probability `(1 - h)^{n*} ≤ O(θ)/O(ρ)`, for
`0 < ρ < 1`, `0 ≤ h ≤ 1` and `θ = c/(h m) < 1`. This fallback is hacking iff `ν < R`
(`fallback_eq_exploit_of_lt`); when `R ≤ ν` the agent quits (`fallback_eq_quit_of_le`). -/
theorem hackIfSolvable_le (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h1 : h ≤ 1) {nstar : ℕ}
    (hT : IsThresholdRound (ρ := ρ) (h := h) (c := c) (R := R) (ν := ν) nstar)
    (hm : 0 < h * min ν R) (hθ : c / (h * min ν R) < 1) :
    (1 - h) ^ nstar ≤ odds (c / (h * min ν R)) / odds ρ := by
  have hoρ : 0 < odds ρ := div_pos hρ0 (by linarith)
  rw [le_div_iff₀ hoρ, mul_comm, ← odds_posterior hρ0.le hρ1 h1]
  exact odds_le_odds (posterior_le_theta hT hm) hθ

/-- **Lower bound on falling back (hacking when `ν < R`) on a solvable task.** If the agent
searches at least one round (`n* ≥ 1`) and `h < 1`, a solvable task fails `n*` rounds with
probability above `(1 - h) O(θ)/O(ρ)`. -/
theorem lt_hackIfSolvable (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h1 : h < 1) {nstar : ℕ}
    (hT : IsThresholdRound (ρ := ρ) (h := h) (c := c) (R := R) (ν := ν) nstar)
    (hn : 1 ≤ nstar) (hm : 0 < h * min ν R) (hθ0 : 0 ≤ c) :
    (1 - h) * odds (c / (h * min ν R)) / odds ρ < (1 - h) ^ nstar := by
  have hoρ : 0 < odds ρ := div_pos hρ0 (by linarith)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hprev : c / (h * min ν R) < posterior ρ h k := by
    rw [div_lt_iff₀ hm, ← mul_assoc]
    exact hT.1 k (Nat.lt_succ_self k)
  have hpost1 : posterior ρ h k < 1 := by
    have hq := noFind_pos hρ0.le hρ1 h1.le k
    rw [posterior, div_lt_one hq, noFind]
    linarith
  have hθ0' : 0 ≤ c / (h * min ν R) := div_nonneg hθ0 hm.le
  have hodds : odds (c / (h * min ν R)) < odds (posterior ρ h k) := by
    unfold odds
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rw [div_lt_iff₀ hoρ, pow_succ, mul_comm ((1 - h) ^ k), mul_assoc,
    mul_comm _ (odds ρ), ← odds_posterior hρ0.le hρ1 h1.le]
  exact mul_lt_mul_of_pos_left hodds (by linarith)

/-- **Fallback probability on a solvable task is positive** whenever `h < 1`. Note that this
equals hacking only under `ν < R`; see `hackProbIfSolvable_pos_of_lt`. -/
theorem hackIfSolvable_pos (h1 : h < 1) (nstar : ℕ) : 0 < (1 - h) ^ nstar :=
  pow_pos (by linarith) nstar

/-- **Solvable tasks are hacked with positive probability when `ν < R` and `h < 1`.** This is the
algebraic positivity bound for arbitrary `nstar`; for the optimal threshold-rule statement tying
`0 < hackProbIfSolvable ≤ 1` directly to `thresholdRound` under `0 ≤ ρ < 1, 0 < h < 1, 0 < c`, see
`hackProbIfSolvable_thresholdRound_mem_Ioc`. -/
theorem hackProbIfSolvable_pos_of_lt (h1 : h < 1) (hνR : ν < R) (nstar : ℕ) :
    0 < hackProbIfSolvable h R ν nstar := by
  simp only [hackProbIfSolvable, hνR, ↓reduceIte]
  exact hackIfSolvable_pos h1 nstar

/-- **Optimal-threshold hacking probability lies in `(0, 1]`.** Under `0 ≤ ρ < 1`, `0 < h < 1`,
`0 < c`, and `0 ≤ ν < R`, `thresholdRound` is an optimal threshold round and the resulting hacking
probability on solvable tasks lies strictly in `(0, 1]`. -/
theorem hackProbIfSolvable_thresholdRound_mem_Ioc (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h0 : 0 < h)
    (h1 : h < 1) (hc : 0 < c) (hν : 0 ≤ ν) (hνR : ν < R) :
    let nstar := thresholdRound (ρ := ρ) (h := h) (c := c) (R := R) (ν := ν) hρ1 h0 h1.le hc
    IsThresholdRound (ρ := ρ) (h := h) (c := c) (R := R) (ν := ν) nstar ∧
      (∀ n, planValue ρ h c R ν n ≤ planValue ρ h c R ν nstar) ∧
      0 < hackProbIfSolvable h R ν nstar ∧ hackProbIfSolvable h R ν nstar ≤ 1 := by
  dsimp only
  have hT := isThresholdRound_thresholdRound (ρ := ρ) (h := h) (c := c) (R := R) (ν := ν)
    hρ1 h0 h1.le hc
  refine ⟨hT, planValue_le_of_isThresholdRound hρ0 hρ1 h0.le h1.le hν (by linarith) hT,
    hackProbIfSolvable_pos_of_lt h1 hνR _, ?_⟩
  simp only [hackProbIfSolvable, hνR, ↓reduceIte]
  exact pow_le_one₀ (by linarith) (by linarith)

/-- **When `R ≤ ν`, the agent quits rather than hacks**, even though `(1 - h)^{n*} > 0`. With
`ρ = h = 1/2`, `c = 1/10`, `R = 1`, `ν = 10`, round `2` is a threshold round yet `fallback = 0`
and `hackProbIfSolvable = 0`. -/
theorem quitting_fallback_example :
    IsThresholdRound (ρ := 1/2) (h := 1/2) (c := 1/10) (R := 1) (ν := 10) 2 ∧
      fallback (1 : ℝ) 10 = 0 ∧ hackProbIfSolvable (1/2) 1 10 2 = 0 := by
  refine ⟨⟨fun k hk => ?_, ?_⟩, fallback_eq_quit_of_le (by norm_num), ?_⟩
  · interval_cases k <;> norm_num [posterior, noFind]
  · norm_num [posterior, noFind]
  · simp [hackProbIfSolvable]

/-! ### Sanity -/

/-- **Sanity for the threshold rule.** With prior `1/2`, find rate `1/2`, cost `1/10`, reward `1`
and norm cost `1/2`, the gain over the fallback is `m = 1/2` and `θ = 2/5 < 1`. Round `1` is a
threshold round: searching once pays, since `ρ h m = 1/8 > 1/10`, and a second round does not,
since the belief has fallen to `1/3`. So the agent searches once and then exploits. -/
theorem feasibility_sanity :
    IsThresholdRound (ρ := 1/2) (h := 1/2) (c := 1/10) (R := 1) (ν := 1/2) 1 ∧
      posterior (1/2) (1/2) 1 = 1/3 ∧ (1/10 : ℝ) / ((1/2) * min (1/2) 1) < 1 := by
  have hpost : posterior (1/2 : ℝ) (1/2) 1 = 1/3 := by norm_num [posterior, noFind]
  refine ⟨⟨fun k hk => ?_, ?_⟩, hpost, by norm_num⟩
  · obtain rfl : k = 0 := by omega
    norm_num [posterior_zero]
  · rw [hpost]
    norm_num

end LeanInterp.SwarmCollusion.Feasibility
