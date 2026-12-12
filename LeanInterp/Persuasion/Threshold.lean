import LeanInterp.Persuasion.ConcaveClosure

/-!
# Threshold receivers: the persuasion ceiling `min(1, μ₀(E)/θ)`

Fix an event `E` (a set of states) and a threshold `θ ∈ (0, 1]`. A **threshold receiver** acts
exactly when her posterior probability of `E` is at least `θ`. Sender wants her to act, whatever
the state. The prosecutor example of the paper is the case of two states, `E = {guilty}`,
`θ = 1/2`.

Sender's payoff at a belief is the step function `v̂(μ) = 1[μ(E) ≥ θ]` (`thresholdValue`). Its
**concave closure** `V` is the smallest concave function above `v̂` (`ConcaveClosure.lean`). By
the paper's Corollary 2, `V(μ₀)` is the best value a signal achieves. Here that value is a
probability of action, and

`V(μ₀) = min(1, μ₀(E)/θ)`.

The upper bound is Markov's inequality applied to the posterior probability of `E`, whose mean is
`μ₀(E)` by Bayes plausibility (`expect_thresholdValue_le`). The bound is attained by a binary
signal (`ceilingSignal`). It always recommends acting in `E`. Outside `E` it recommends acting
just often enough that the posterior after the recommendation is exactly `θ`. This is the shape
of the paper's optimal investigation, equation (1).

## Main declarations

* `eventProb`, `thresholdValue`: `μ(E)` and the step function `1[μ(E) ≥ θ]`.
* `expect_thresholdValue_le_min`: every Bayes-plausible `τ` gives action probability at most
  `min(1, μ₀(E)/θ)`.
* `ceilingSignal`, `expect_induced_ceilingSignal`: a signal that attains it.
* `concaveClosure_thresholdValue`: `V(μ) = min(1, μ(E)/θ)`.
* `thresholdGame`, `thresholdGame_senderValue`: the persuasion game whose `v̂` is the step
  function.
* `thresholdGame_signalValue_le`, `thresholdGame_optimalSignalExists`: the ceiling for every
  signal, and an optimal signal.
-/

namespace LeanInterp.Persuasion

open Finset

universe u

section

variable {Ω : Type u} [Fintype Ω]

/-- The probability `μ(E) = ∑_{ω ∈ E} μ(ω)` of an event `E` under the belief `μ`. -/
def eventProb (μ : Ω → ℝ) (E : Finset Ω) : ℝ := ∑ ω ∈ E, μ ω

/-- **The threshold payoff** `1[μ(E) ≥ θ]`: Sender gets `1` exactly when Receiver's belief in `E`
reaches `θ`, which is when she acts. -/
noncomputable def thresholdValue (E : Finset Ω) (θ : ℝ) (μ : Ω → ℝ) : ℝ :=
  if θ ≤ eventProb μ E then 1 else 0

/-- An event has probability between `0` and `1` under a belief. -/
theorem eventProb_mem_Icc {μ : Ω → ℝ} (hμ : IsBelief μ) (E : Finset Ω) :
    0 ≤ eventProb μ E ∧ eventProb μ E ≤ 1 := by
  refine ⟨sum_nonneg fun ω _ => hμ.1 ω, ?_⟩
  rw [← hμ.2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ E) fun ω _ _ => hμ.1 ω

/-- **The event probability is a martingale under Bayes updating**: averaging the posterior
probability of `E` gives the prior probability of `E`. -/
theorem expect_eventProb {μ : Ω → ℝ} {τ : PosteriorDist Ω} (hτ : BayesPlausible μ τ)
    (E : Finset Ω) : expect τ (fun ν => eventProb ν E) = eventProb μ E := by
  rw [← hτ.2, expect_eq_sum, eventProb]
  simp only [eventProb, mean_apply, mul_sum]
  exact sum_comm

/-- The threshold payoff lies below `μ(E)/θ` at every belief, the pointwise form of Markov's
inequality. -/
theorem thresholdValue_le_div {E : Finset Ω} {θ : ℝ} (hθ : 0 < θ) {ν : Ω → ℝ} (hν : IsBelief ν) :
    thresholdValue E θ ν ≤ eventProb ν E / θ := by
  unfold thresholdValue
  split_ifs with h
  · rw [le_div_iff₀ hθ, one_mul]
    exact h
  · exact div_nonneg (eventProb_mem_Icc hν E).1 hθ.le

/-- **Markov's inequality for posteriors.** Under a Bayes-plausible `τ`, the probability that
Receiver's posterior of `E` reaches `θ` is at most `μ₀(E)/θ`. -/
theorem expect_thresholdValue_le {E : Finset Ω} {θ : ℝ} (hθ : 0 < θ) {μ : Ω → ℝ}
    {τ : PosteriorDist Ω} (hτ : BayesPlausible μ τ) :
    expect τ (thresholdValue E θ) ≤ eventProb μ E / θ := by
  rw [← expect_eventProb hτ E, expect_eq_sum, expect_eq_sum, sum_div]
  refine sum_le_sum fun ν hν => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (thresholdValue_le_div hθ (hτ.1.support_isBelief ν hν))
    (hτ.1.nonneg ν)

/-- **The persuasion ceiling.** Under every Bayes-plausible `τ`, the probability of action is at
most `min(1, μ₀(E)/θ)`. -/
theorem expect_thresholdValue_le_min {E : Finset Ω} {θ : ℝ} (hθ : 0 < θ) {μ : Ω → ℝ}
    {τ : PosteriorDist Ω} (hτ : BayesPlausible μ τ) :
    expect τ (thresholdValue E θ) ≤ min 1 (eventProb μ E / θ) := by
  refine le_min (expect_le_of_le hτ.1 fun ν _ => ?_) (expect_thresholdValue_le hθ hτ)
  unfold thresholdValue
  split_ifs <;> norm_num

/-! ### The signal that attains the ceiling -/

/-- The rate at which the ceiling signal recommends acting outside `E`. It is `1` if Receiver
already acts at the prior. Otherwise it is `μ₀(E)(1 - θ) / (θ(1 - μ₀(E)))`, chosen so that the
posterior of `E` after the recommendation to act is exactly `θ`. We clip it to `[0, 1]`; the
clipping never binds under the hypotheses we use. -/
noncomputable def ceilingRate (μ₀ : Ω → ℝ) (E : Finset Ω) (θ : ℝ) : ℝ :=
  if θ ≤ eventProb μ₀ E then 1
  else max 0 (min 1 (eventProb μ₀ E * (1 - θ) / (θ * (1 - eventProb μ₀ E))))

omit [Fintype Ω] in
/-- The ceiling rate lies in `[0, 1]`. -/
theorem ceilingRate_mem_Icc (μ₀ : Ω → ℝ) (E : Finset Ω) (θ : ℝ) :
    0 ≤ ceilingRate μ₀ E θ ∧ ceilingRate μ₀ E θ ≤ 1 := by
  unfold ceilingRate
  split_ifs
  · norm_num
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

open Classical in
/-- **The ceiling signal.** Realization `true` recommends acting. It is sent always in `E`, and
with probability `ceilingRate` outside `E`. -/
noncomputable def ceilingSignal (μ₀ : Ω → ℝ) (E : Finset Ω) (θ : ℝ) : Signal Ω Bool where
  prob ω b :=
    if b then (if ω ∈ E then 1 else ceilingRate μ₀ E θ)
    else 1 - (if ω ∈ E then 1 else ceilingRate μ₀ E θ)
  nonneg ω b := by
    have h := ceilingRate_mem_Icc μ₀ E θ
    cases b <;> split_ifs <;> linarith
  sum_eq_one ω := by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

open Classical in
/-- Under a belief `μ`, the mean of a function equal to `a` on `E` and to `b` off `E` is
`b + (a - b) μ(E)`. -/
theorem sum_ite_mem_mul {μ : Ω → ℝ} (hμ : IsBelief μ) (E : Finset Ω) (a b : ℝ) :
    ∑ ω, (if ω ∈ E then a else b) * μ ω = b + (a - b) * eventProb μ E := by
  have h : ∀ ω, (if ω ∈ E then a else b) * μ ω = b * μ ω + (a - b) * (if ω ∈ E then μ ω else 0) :=
    fun ω => by split_ifs <;> ring
  simp only [h, sum_add_distrib, ← mul_sum, hμ.2, mul_one, sum_ite_mem, univ_inter, eventProb]

/-- The probability that the ceiling signal recommends acting is `c + (1 - c) μ₀(E)`, with `c` the
ceiling rate: always in `E`, and with probability `c` outside it. -/
theorem signalProb_ceilingSignal_true {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) (θ : ℝ) :
    signalProb μ₀ (ceilingSignal μ₀ E θ) true
      = ceilingRate μ₀ E θ + (1 - ceilingRate μ₀ E θ) * eventProb μ₀ E := by
  simp only [signalProb, ceilingSignal, ite_true]
  exact sum_ite_mem_mul hμ E 1 _

/-- After the recommendation to act, the posterior probability of `E` is `μ₀(E)` divided by the
probability of the recommendation. -/
theorem eventProb_posterior_true (μ₀ : Ω → ℝ) (E : Finset Ω) (θ : ℝ) :
    eventProb (posterior μ₀ (ceilingSignal μ₀ E θ) true) E
      = eventProb μ₀ E / signalProb μ₀ (ceilingSignal μ₀ E θ) true := by
  simp only [eventProb, posterior, ← sum_div]
  congr 1
  refine sum_congr rfl fun ω hω => ?_
  simp only [ceilingSignal, ite_true, hω, ite_true, one_mul]

/-- After the recommendation not to act, the posterior probability of `E` is `0`: the signal
never says "do not act" in `E`. -/
theorem eventProb_posterior_false (μ₀ : Ω → ℝ) (E : Finset Ω) (θ : ℝ) :
    eventProb (posterior μ₀ (ceilingSignal μ₀ E θ) false) E = 0 := by
  refine sum_eq_zero fun ω hω => ?_
  simp only [posterior, ceilingSignal, Bool.false_eq_true, ite_false, hω, ite_true, sub_self,
    zero_mul, zero_div]

/-- **The ceiling signal attains the ceiling.** Its probability of action is exactly
`min(1, μ₀(E)/θ)`. -/
theorem expect_induced_ceilingSignal {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    expect (induced μ₀ (ceilingSignal μ₀ E θ)) (thresholdValue E θ)
      = min 1 (eventProb μ₀ E / θ) := by
  have hE := eventProb_mem_Icc hμ E
  rw [expect_induced, Fintype.sum_bool]
  have hfalse : thresholdValue E θ (posterior μ₀ (ceilingSignal μ₀ E θ) false) = 0 := by
    simp only [thresholdValue, eventProb_posterior_false, not_le.2 hθ, ite_false]
  rw [hfalse, mul_zero, add_zero, signalProb_ceilingSignal_true hμ, thresholdValue,
    eventProb_posterior_true, signalProb_ceilingSignal_true hμ]
  by_cases hact : θ ≤ eventProb μ₀ E
  -- The prior already persuades: the signal always says act.
  · have hrate : ceilingRate μ₀ E θ = 1 := by simp only [ceilingRate, hact, ite_true]
    have hmin : min 1 (eventProb μ₀ E / θ) = 1 :=
      min_eq_left ((one_le_div hθ).2 hact)
    simp only [hrate, sub_self, zero_mul, add_zero, div_one, hact, ite_true, mul_one, hmin]
  -- Otherwise the ceiling rate is the formula, which lies in `[0, 1]`.
  · replace hact := not_le.1 hact
    have hlt1 : 0 < 1 - eventProb μ₀ E := by linarith
    have hraw : 0 ≤ eventProb μ₀ E * (1 - θ) / (θ * (1 - eventProb μ₀ E)) :=
      div_nonneg (mul_nonneg hE.1 (by linarith)) (mul_nonneg hθ.le hlt1.le)
    have hraw1 : eventProb μ₀ E * (1 - θ) / (θ * (1 - eventProb μ₀ E)) ≤ 1 := by
      rw [div_le_one (mul_pos hθ hlt1)]
      nlinarith
    have hrate : ceilingRate μ₀ E θ = eventProb μ₀ E * (1 - θ) / (θ * (1 - eventProb μ₀ E)) := by
      simp only [ceilingRate, not_le.2 hact, ite_false, min_eq_right hraw1, max_eq_right hraw]
    have hprob : ceilingRate μ₀ E θ + (1 - ceilingRate μ₀ E θ) * eventProb μ₀ E
        = eventProb μ₀ E / θ := by
      rw [hrate]
      field_simp
      ring
    have hmin : min 1 (eventProb μ₀ E / θ) = eventProb μ₀ E / θ :=
      min_eq_right ((div_le_one hθ).2 hact.le)
    rw [hprob, hmin]
    -- The posterior of `E` after the recommendation to act is exactly `θ`.
    rcases hE.1.lt_or_eq with hpos | hzero
    · have hpost : eventProb μ₀ E / (eventProb μ₀ E / θ) = θ := by
        field_simp
      simp only [hpost, le_refl, ite_true, mul_one]
    · simp only [← hzero, zero_div, zero_mul]

/-- **The concave closure of a threshold payoff** is `V(μ) = min(1, μ(E)/θ)`. In the prosecutor
example this is the paper's Figure 2C: `V(μ) = 2μ` for `μ ≤ 1/2` and `1` above. -/
theorem concaveClosure_thresholdValue {μ : Ω → ℝ} (hμ : IsBelief μ) (E : Finset Ω) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    concaveClosure (thresholdValue E θ) μ = min 1 (eventProb μ E / θ) := by
  rw [concaveClosure_eq_sSup]
  refine le_antisymm (csSup_le ⟨_, _, bayesPlausible_single hμ, rfl⟩ ?_) ?_
  · rintro z ⟨τ, hτ, rfl⟩
    exact expect_thresholdValue_le_min hθ hτ
  · rw [← expect_induced_ceilingSignal hμ E hθ hθ1]
    refine le_csSup ⟨1, ?_⟩ ⟨_, bayesPlausible_induced hμ, rfl⟩
    rintro z ⟨τ, hτ, rfl⟩
    exact (expect_thresholdValue_le_min hθ hτ).trans (min_le_left _ _)

end

/-! ### The threshold game -/

section Game

variable {Ω : Type} [Fintype Ω]

open Classical in
/-- **The threshold game.** Receiver acts (`true`) or not (`false`). Acting pays her
`1[ω ∈ E] - θ`, so she acts exactly when her belief in `E` is at least `θ`. Sender gets `1` when
she acts, whatever the state. -/
noncomputable def thresholdGame (E : Finset Ω) (θ : ℝ) : Game Ω Bool where
  u a ω := if a then (if ω ∈ E then 1 else 0) - θ else 0
  v a _ := if a then 1 else 0

/-- Receiver's expected payoff from acting is `μ(E) - θ`. -/
theorem thresholdGame_payoff_true {μ : Ω → ℝ} (hμ : IsBelief μ) (E : Finset Ω) (θ : ℝ) :
    expectedPayoff μ (thresholdGame E θ).u true = eventProb μ E - θ := by
  classical
  have h := sum_ite_mem_mul hμ E 1 0
  simp only [expectedPayoff, thresholdGame, ite_true, mul_sub, sum_sub_distrib, ← sum_mul, hμ.2,
    one_mul]
  simp only [mul_comm (μ _), h, zero_add, sub_zero, one_mul]

/-- **The equilibrium action of the threshold game** is to act exactly when `μ(E) ≥ θ`. At
`μ(E) = θ` Receiver is indifferent and acts, as Sender prefers. -/
theorem thresholdGame_isEquilibriumAction {μ : Ω → ℝ} (hμ : IsBelief μ) (E : Finset Ω)
    (θ : ℝ) : (thresholdGame E θ).IsEquilibriumAction μ (decide (θ ≤ eventProb μ E)) := by
  have hfalse : ∀ f : Bool → Ω → ℝ, (∀ ω, f false ω = 0) → expectedPayoff μ f false = 0 :=
    fun f hf => by simp only [expectedPayoff, hf, mul_zero, sum_const_zero]
  have hu0 := hfalse (thresholdGame E θ).u fun ω => rfl
  have hv0 := hfalse (thresholdGame E θ).v fun ω => rfl
  have hv1 : expectedPayoff μ (thresholdGame E θ).v true = 1 := by
    simp only [expectedPayoff, thresholdGame, ite_true, mul_one, hμ.2]
  have hu1 := thresholdGame_payoff_true hμ E θ
  by_cases h : θ ≤ eventProb μ E
  · simp only [h, decide_true]
    refine ⟨fun a => ?_, fun a _ => ?_⟩ <;> cases a
    · rw [hu0, hu1]; linarith
    · exact le_rfl
    · rw [hv0, hv1]; norm_num
    · exact le_rfl
  · simp only [h, decide_false]
    replace h := not_le.1 h
    refine ⟨fun a => ?_, fun a ha => ?_⟩ <;> cases a
    · exact le_rfl
    · rw [hu0, hu1]; linarith
    · exact le_rfl
    · exact absurd (ha false) (by rw [hu0, hu1]; linarith)

/-- **Sender's payoff in the threshold game** is the threshold payoff `1[μ(E) ≥ θ]`. -/
theorem thresholdGame_senderValue {μ : Ω → ℝ} (hμ : IsBelief μ) (E : Finset Ω) (θ : ℝ) :
    (thresholdGame E θ).senderValue μ = thresholdValue E θ μ := by
  rw [(thresholdGame E θ).senderValue_eq_of_isEquilibriumAction
    (thresholdGame_isEquilibriumAction hμ E θ)]
  by_cases h : θ ≤ eventProb μ E
  · simp only [h, decide_true, thresholdValue, ite_true, expectedPayoff, thresholdGame, mul_one,
      hμ.2]
  · simp only [h, decide_false, thresholdValue, ite_false, expectedPayoff, thresholdGame,
      Bool.false_eq_true, mul_zero, sum_const_zero]

/-- The value of a signal in the threshold game is the probability that Receiver acts. -/
theorem thresholdGame_signalValue {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) (θ : ℝ)
    {S : Type} [Fintype S] (π : Signal Ω S) :
    (thresholdGame E θ).signalValue μ₀ π = expect (induced μ₀ π) (thresholdValue E θ) := by
  rw [(thresholdGame E θ).signalValue_eq_expect hμ.1]
  exact expect_congr (bayesPlausible_induced hμ).1 fun ν hν => thresholdGame_senderValue hν E θ

/-- **The ceiling for every signal.** No signal makes a threshold receiver act with probability
above `min(1, μ₀(E)/θ)`. -/
theorem thresholdGame_signalValue_le {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ}
    (hθ : 0 < θ) {S : Type} [Fintype S] (π : Signal Ω S) :
    (thresholdGame E θ).signalValue μ₀ π ≤ min 1 (eventProb μ₀ E / θ) := by
  rw [thresholdGame_signalValue hμ]
  exact expect_thresholdValue_le_min hθ (bayesPlausible_induced hμ)

/-- The ceiling signal's value in the threshold game is `min(1, μ₀(E)/θ)`. -/
theorem thresholdGame_signalValue_ceilingSignal {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (thresholdGame E θ).signalValue μ₀ (ceilingSignal μ₀ E θ) = min 1 (eventProb μ₀ E / θ) := by
  rw [thresholdGame_signalValue hμ, expect_induced_ceilingSignal hμ E hθ hθ1]

/-- **An optimal signal exists** for a threshold receiver: the ceiling signal. Realization `true`
means act. Realization `false` means do not act. -/
theorem thresholdGame_optimalSignalExists {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : (thresholdGame E θ).OptimalSignalExists μ₀ := by
  refine ⟨Bool, inferInstance, ceilingSignal μ₀ E θ, fun S' _ π' => ?_⟩
  rw [thresholdGame_signalValue_ceilingSignal hμ E hθ hθ1]
  exact thresholdGame_signalValue_le hμ E hθ π'

end Game

end LeanInterp.Persuasion
