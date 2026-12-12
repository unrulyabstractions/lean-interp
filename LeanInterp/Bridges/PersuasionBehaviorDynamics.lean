import LeanInterp.BehaviorDynamics.Maximal
import LeanInterp.Persuasion.Prosecutor

/-!
# Bayesian persuasion and behavior dynamics: posteriors are a martingale

A signal reveals information in one step. Before the realization, Receiver's probability of an
event `E` is the prior `μ₀(E)`. After it, the probability is the posterior `μ_s(E)`. A
**filtration** records what is known at each time. We put this two-time process on the prefix
filtrations of the behavior-dynamics formalization, whose maximal inequality then applies.

A **behavior** there is a function from outcomes to `[0, 1]`. Here it is `b = 1[ω ∈ E]`. We
write `𝔼[·]` for the mean under the joint law, so `𝔼[b] = μ₀(E)`. The **action probability** of a
signal is `𝔼_τ 1[μ(E) ≥ θ]`, the chance that a threshold receiver acts. In Lean it is
`expect (induced μ₀ π) (thresholdValue E θ)`.

* **The space.** Outcomes are pairs `(ω, s)` of a state and a realization, with joint law
  `P(ω, s) = μ₀(ω) π(s | ω)` (`jointLaw`). At time `0` nothing is known. From time `1` on the
  realization `s` is known (`signalFiltration`).
* **The process.** Receiver's belief in `E` is the conditional expectation of `b` given what is
  known: `μ₀(E)` at time `0` (`posteriorProcess_zero`) and `μ_s(E)` from time `1` on
  (`posteriorProcess_eq_posterior`).
* **Bayes plausibility is the martingale property.** The process is a martingale
  (`isMartingale_posteriorProcess`). Its first step says exactly that the posteriors average to
  the prior (`martingale_step_iff_bayesPlausible`).
* **The persuasion ceiling is the maximal inequality.** The maximal inequality bounds the
  probability that the belief ever reaches `θ` by `μ₀(E)/θ`. So no signal has action probability
  above `μ₀(E)/θ` (`actProb_le_of_maximal_inequality`). When every outcome has positive
  probability, this is exactly the bound `𝔼[b]/θ` of `ever_reaches_le`
  (`actProb_le_ever_reaches_bound`).
* **The two numbers agree, and the bound is attained.** When the prior is below the threshold,
  the best action probability `min(1, μ₀(E)/θ)` equals the bound `𝔼[b]/θ` of `ever_reaches_le`
  (`persuasionCeiling_eq_ever_reaches_bound`). The ceiling signal reaches `θ` with probability
  exactly `μ₀(E)/θ`, so the maximal inequality is tight (`ceilingSignal_reaches_eq`).
* **Prosecutor example.** A noisy test on the prosecutor's prior meets the full-support
  hypothesis (`noisyTest_actProb_le`). The ceiling signal reaches `1/2` with probability `0.6`
  (`prosecutor_reaches_eq`).
-/

namespace LeanInterp.Bridges.PersuasionBehaviorDynamics

open Finset LeanInterp.Persuasion LeanInterp.BehaviorDynamics

variable {Ω S : Type} [Fintype Ω] [Fintype S]

/-- **The joint law** of state and realization: `P(ω, s) = μ₀(ω) π(s | ω)`. -/
def jointLaw (μ₀ : Ω → ℝ) (π : Signal Ω S) (y : Ω × S) : ℝ := μ₀ y.1 * π.prob y.1 y.2

/-- **The signal filtration.** At time `0` nothing is known (`none`). From time `1` on the
realization is known (`some s`). -/
def signalFiltration (Ω S : Type) : PrefixFiltration (Ω × S) (Option S) where
  pre t y := if t = 0 then none else some y.2
  coarser t y z h := by
    by_cases ht : t = 0
    · simp only [ht, ite_true]
    · simp only [ht, ite_false, Nat.add_one_ne_zero] at h ⊢
      exact h

open Classical in
/-- **The behavior**: the indicator that the state lies in `E`. -/
noncomputable def eventIndicator (E : Finset Ω) (y : Ω × S) : ℝ := if y.1 ∈ E then 1 else 0

/-- **Receiver's belief in `E` over time**: the conditional expectation of the indicator of `E`
given what the signal filtration knows. -/
noncomputable def posteriorProcess (μ₀ : Ω → ℝ) (π : Signal Ω S) (E : Finset Ω) :
    ℕ → Ω × S → ℝ :=
  (signalFiltration Ω S).condExp (jointLaw μ₀ π) (eventIndicator E)

variable {μ₀ : Ω → ℝ} {π : Signal Ω S}

/-- The joint law is nonnegative. -/
theorem jointLaw_nonneg (hμ : IsBelief μ₀) (y : Ω × S) : 0 ≤ jointLaw μ₀ π y :=
  mul_nonneg (hμ.1 y.1) (π.nonneg y.1 y.2)

/-- The joint law sums to one. -/
theorem sum_jointLaw (hμ : IsBelief μ₀) : ∑ y, jointLaw μ₀ π y = 1 := by
  simp only [jointLaw, Fintype.sum_prod_type, ← mul_sum, π.sum_eq_one, mul_one, hμ.2]

/-- The mean of the behavior under the joint law is the prior probability of `E`. -/
theorem sum_jointLaw_mul_eventIndicator (E : Finset Ω) :
    ∑ y, jointLaw μ₀ π y * eventIndicator E y = eventProb μ₀ E := by
  classical
  have hinner : ∀ ω, ∑ s, jointLaw μ₀ π (ω, s) * eventIndicator E (ω, s)
      = if ω ∈ E then μ₀ ω else 0 := fun ω => by
    simp only [jointLaw, eventIndicator]
    split_ifs
    · simp only [mul_one, ← mul_sum, π.sum_eq_one]
    · simp only [mul_zero, sum_const_zero]
  rw [Fintype.sum_prod_type]
  simp only [hinner]
  rw [sum_ite_mem, univ_inter, eventProb]

/-- **At time `0` Receiver's belief in `E` is the prior `μ₀(E)`.** -/
theorem posteriorProcess_zero (hμ : IsBelief μ₀) (E : Finset Ω) (y : Ω × S) :
    posteriorProcess μ₀ π E 0 y = eventProb μ₀ E := by
  rw [posteriorProcess, PrefixFiltration.condExp_zero (fun _ _ => rfl) (sum_jointLaw hμ),
    sum_jointLaw_mul_eventIndicator]

/-- From time `1` on, a sum over the cell of `y` is a sum over states at the realization of `y`. -/
theorem sum_cell_eq {t : ℕ} (ht : t ≠ 0) (y : Ω × S) (g : Ω × S → ℝ) :
    ∑ z ∈ (signalFiltration Ω S).cell t y, g z = ∑ ω, g (ω, y.2) := by
  classical
  simp only [PrefixFiltration.cell, signalFiltration, ht, ite_false, Option.some.injEq]
  rw [sum_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun ω _ => by rw [sum_ite_eq' univ y.2 (fun s => g (ω, s))]; simp

/-- **From time `1` on Receiver's belief in `E` is the posterior `μ_s(E)`.** It holds also for a
realization of probability zero, where both sides are `0`. -/
theorem posteriorProcess_eq_posterior (E : Finset Ω) {t : ℕ} (ht : t ≠ 0) (y : Ω × S) :
    posteriorProcess μ₀ π E t y = eventProb (posterior μ₀ π y.2) E := by
  classical
  rw [posteriorProcess, PrefixFiltration.condExp, sum_cell_eq ht, sum_cell_eq ht]
  simp only [eventProb, posterior, ← sum_div, jointLaw, eventIndicator, mul_ite, mul_one,
    mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  congr 1
  · exact sum_congr rfl fun ω _ => mul_comm _ _
  · exact sum_congr rfl fun ω _ => mul_comm _ _

/-- **Receiver's belief is a martingale.** This is the tower property of conditional
expectation, `isMartingale_condExp` of `BehaviorDynamics`. -/
theorem isMartingale_posteriorProcess (hμ : IsBelief μ₀) (E : Finset Ω) :
    IsMartingale (signalFiltration Ω S) (jointLaw μ₀ π) (posteriorProcess μ₀ π E) :=
  (signalFiltration Ω S).isMartingale_condExp (jointLaw_nonneg hμ) _

/-- The average belief at time `1` is the average posterior `∑_s Pr(s) μ_s(E)`. -/
theorem sum_jointLaw_mul_posteriorProcess_one (E : Finset Ω) :
    ∑ y, jointLaw μ₀ π y * posteriorProcess μ₀ π E 1 y
      = expect (induced μ₀ π) (fun ν => eventProb ν E) := by
  rw [expect_induced, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [posteriorProcess_eq_posterior E one_ne_zero, jointLaw, ← sum_mul]
  congr 1
  rw [signalProb]
  exact sum_congr rfl fun ω _ => mul_comm _ _

/-- **Bayes plausibility is the martingale property.** The first step of the martingale, tested
against the constant `1`, says `𝔼[M₁ - M₀] = 0`. This holds exactly when the posteriors of `E`
average to the prior of `E`: `∑_s Pr(s) μ_s(E) = μ₀(E)`. -/
theorem martingale_step_iff_bayesPlausible (hμ : IsBelief μ₀) (E : Finset Ω) :
    ∑ y, jointLaw μ₀ π y * (posteriorProcess μ₀ π E 1 y - posteriorProcess μ₀ π E 0 y) * 1 = 0
      ↔ expect (induced μ₀ π) (fun ν => eventProb ν E) = eventProb μ₀ E := by
  have hsplit : ∑ y, jointLaw μ₀ π y *
      (posteriorProcess μ₀ π E 1 y - posteriorProcess μ₀ π E 0 y) * 1
      = expect (induced μ₀ π) (fun ν => eventProb ν E) - eventProb μ₀ E := by
    simp only [mul_one, mul_sub, sum_sub_distrib, sum_jointLaw_mul_posteriorProcess_one,
      posteriorProcess_zero hμ, ← sum_mul, sum_jointLaw hμ, one_mul]
  rw [hsplit, sub_eq_zero]

/-- **The martingale property gives Bayes plausibility for `E`.** The step of
`isMartingale_posteriorProcess`, through `martingale_step_iff_bayesPlausible`, reproves
`expect_eventProb` for induced posteriors. -/
theorem bayesPlausible_of_martingale (hμ : IsBelief μ₀) (E : Finset Ω) :
    expect (induced μ₀ π) (fun ν => eventProb ν E) = eventProb μ₀ E :=
  (martingale_step_iff_bayesPlausible hμ E).1
    ((isMartingale_posteriorProcess hμ E).step 0 _ (PrefixFiltration.known_const 0 1))

/-! ### The ceiling as a maximal inequality -/

/-- Receiver's belief is nonnegative. -/
theorem posteriorProcess_nonneg (hμ : IsBelief μ₀) (E : Finset Ω) (t : ℕ) (y : Ω × S) :
    0 ≤ posteriorProcess μ₀ π E t y := by
  classical
  unfold posteriorProcess PrefixFiltration.condExp
  refine div_nonneg (sum_nonneg fun z _ => mul_nonneg (jointLaw_nonneg hμ z) ?_)
    (sum_nonneg fun z _ => jointLaw_nonneg hμ z)
  unfold eventIndicator
  split_ifs <;> norm_num

/-- The probability of action is at most the probability that Receiver's belief ever reaches
`θ` within `n ≥ 1` steps. -/
theorem actProb_le_reaches (hμ : IsBelief μ₀) (E : Finset Ω) (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    expect (induced μ₀ π) (thresholdValue E θ)
      ≤ ∑ y, jointLaw μ₀ π y * reaches (posteriorProcess μ₀ π E) θ 0 n y := by
  classical
  rw [expect_induced, Fintype.sum_prod_type, sum_comm]
  refine sum_le_sum fun s _ => ?_
  have hreach : ∀ ω, thresholdValue E θ (posterior μ₀ π s)
      ≤ reaches (posteriorProcess μ₀ π E) θ 0 n (ω, s) := by
    intro ω
    unfold thresholdValue reaches
    split_ifs with h1 h2
    · exact le_rfl
    · have h1' : θ ≤ posteriorProcess μ₀ π E 1 (ω, s) := by
        rw [posteriorProcess_eq_posterior E one_ne_zero]; exact h1
      exact absurd ⟨1, zero_le_one, hn, h1'⟩ h2
    · norm_num
    · exact le_rfl
  calc signalProb μ₀ π s * thresholdValue E θ (posterior μ₀ π s)
      = ∑ ω, jointLaw μ₀ π (ω, s) * thresholdValue E θ (posterior μ₀ π s) := by
        rw [← sum_mul, signalProb]
        congr 1
        exact sum_congr rfl fun ω _ => mul_comm _ _
    _ ≤ ∑ ω, jointLaw μ₀ π (ω, s) * reaches (posteriorProcess μ₀ π E) θ 0 n (ω, s) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hreach ω) (jointLaw_nonneg hμ _)

/-- **The persuasion ceiling from the maximal inequality.** For every signal, the probability
that a threshold receiver acts is at most `μ₀(E)/θ`. The proof applies the maximal inequality
of `BehaviorDynamics` to Receiver's belief, a nonnegative martingale that starts at `μ₀(E)`. -/
theorem actProb_le_of_maximal_inequality (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ}
    (hθ : 0 < θ) : expect (induced μ₀ π) (thresholdValue E θ) ≤ eventProb μ₀ E / θ := by
  have hmax := maximal_inequality (isMartingale_posteriorProcess (π := π) hμ E)
    (jointLaw_nonneg hμ) (posteriorProcess_nonneg hμ E) (lam := θ) (t₀ := 0) (n := 1) zero_le_one
    (PrefixFiltration.known_const 0 1) fun _ => zero_le_one
  simp only [mul_one, posteriorProcess_zero hμ, ← sum_mul, sum_jointLaw hμ, one_mul] at hmax
  rw [le_div_iff₀ hθ]
  calc expect (induced μ₀ π) (thresholdValue E θ) * θ
      ≤ (∑ y, jointLaw μ₀ π y * reaches (posteriorProcess μ₀ π E) θ 0 1 y) * θ :=
        mul_le_mul_of_nonneg_right (actProb_le_reaches hμ E θ le_rfl) hθ.le
    _ ≤ eventProb μ₀ E := by rw [mul_comm]; exact hmax

/-- **The ceiling is the bound of `ever_reaches_le`** when every outcome has positive probability
(the hypothesis of `ever_reaches_le`): the probability of action is at most `𝔼[b]/θ`, the bound
that `ever_reaches_le` gives for the behavior `b = 1[ω ∈ E]`. -/
theorem actProb_le_ever_reaches_bound (hμ : IsBelief μ₀)
    (hpos : ∀ y, 0 < jointLaw μ₀ π y) (E : Finset Ω) {θ : ℝ} (hθ : 0 < θ) :
    expect (induced μ₀ π) (thresholdValue E θ)
      ≤ (∑ y, jointLaw μ₀ π y * eventIndicator E y) / θ := by
  classical
  have hb : ∀ y : Ω × S, 0 ≤ eventIndicator E y ∧ eventIndicator E y ≤ 1 := fun y => by
    unfold eventIndicator; split_ifs <;> norm_num
  have hever := ever_reaches_le (F := signalFiltration Ω S) hpos (sum_jointLaw hμ)
    (fun _ _ => rfl) hb hθ 1
  exact (actProb_le_reaches hμ E θ le_rfl).trans hever

/-- **The two numbers agree.** When the prior probability of `E` is at most `θ`, the best
probability of action `min(1, μ₀(E)/θ)` (`concaveClosure_thresholdValue`) equals the bound
`𝔼[b]/θ` of `ever_reaches_le`, for the joint law of every signal. -/
theorem persuasionCeiling_eq_ever_reaches_bound (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hle : eventProb μ₀ E ≤ θ) (π : Signal Ω S) :
    concaveClosure (thresholdValue E θ) μ₀
      = (∑ y, jointLaw μ₀ π y * eventIndicator E y) / θ := by
  rw [concaveClosure_thresholdValue hμ E hθ hθ1, sum_jointLaw_mul_eventIndicator,
    min_eq_right ((div_le_one hθ).2 hle)]

/-- **The maximal inequality is tight.** When `μ₀(E) < θ ≤ 1`, the ceiling signal's belief process
reaches `θ` with probability exactly `μ₀(E)/θ`, the bound of the maximal inequality. -/
theorem ceilingSignal_reaches_eq (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hlt : eventProb μ₀ E < θ) :
    ∑ y, jointLaw μ₀ (ceilingSignal μ₀ E θ) y
        * reaches (posteriorProcess μ₀ (ceilingSignal μ₀ E θ) E) θ 0 1 y
      = eventProb μ₀ E / θ := by
  classical
  set σ := ceilingSignal μ₀ E θ
  -- Reaching `θ` by time `1` means the posterior at time `1` is at least `θ`.
  have hreach : ∀ y, reaches (posteriorProcess μ₀ σ E) θ 0 1 y
      = thresholdValue E θ (posterior μ₀ σ y.2) := by
    intro y
    unfold reaches thresholdValue
    have hiff : (∃ t, 0 ≤ t ∧ t ≤ 1 ∧ θ ≤ posteriorProcess μ₀ σ E t y)
        ↔ θ ≤ eventProb (posterior μ₀ σ y.2) E := by
      constructor
      · rintro ⟨t, -, ht1, hθt⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht1 with rfl | rfl
        · rw [posteriorProcess_zero hμ] at hθt; linarith
        · rwa [posteriorProcess_eq_posterior E one_ne_zero] at hθt
      · intro h
        exact ⟨1, zero_le_one, le_rfl, by rwa [posteriorProcess_eq_posterior E one_ne_zero]⟩
    simp only [hiff]
  have hexp : ∑ y, jointLaw μ₀ σ y * reaches (posteriorProcess μ₀ σ E) θ 0 1 y
      = expect (induced μ₀ σ) (thresholdValue E θ) := by
    rw [expect_induced, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [hreach, ← sum_mul]
    congr 1
    rw [signalProb]
    exact sum_congr rfl fun ω _ => mul_comm _ _
  rw [hexp, expect_induced_ceilingSignal hμ E hθ hθ1, min_eq_right ((div_le_one hθ).2 hlt.le)]

/-! ### Prosecutor example -/

/-- A noisy test of guilt: it says guilty (`true`) with probability `4/5` for the guilty and `1/5`
for the innocent. Under an interior prior every outcome has positive probability. -/
noncomputable def noisyTest : Signal Bool Bool where
  prob ω s := if s = ω then 4 / 5 else 1 / 5
  nonneg ω s := by split_ifs <;> norm_num
  sum_eq_one ω := by cases ω <;> norm_num [Fintype.sum_bool]

/-- **Sanity for `actProb_le_ever_reaches_bound`.** With the prosecutor's prior, the noisy test
makes every outcome positive, and its action probability is at most `3/5`. -/
theorem noisyTest_actProb_le :
    (∀ y, 0 < jointLaw prosecutorPrior noisyTest y) ∧
      expect (induced prosecutorPrior noisyTest) (thresholdValue {true} (1 / 2)) ≤ 3 / 5 := by
  have hpos : ∀ y, 0 < jointLaw prosecutorPrior noisyTest y := by
    rintro ⟨ω, s⟩
    cases ω <;> cases s <;> norm_num [jointLaw, prosecutorPrior, noisyTest]
  refine ⟨hpos, ?_⟩
  have h := actProb_le_ever_reaches_bound prosecutorPrior_isInterior.1 hpos {true}
    (θ := 1 / 2) (by norm_num)
  rw [sum_jointLaw_mul_eventIndicator, eventProb_guilty] at h
  norm_num [prosecutorPrior] at h
  linarith

/-- **Sanity for `ceilingSignal_reaches_eq`.** In the prosecutor example the ceiling signal
reaches posterior `1/2` with probability exactly `0.6`. -/
theorem prosecutor_reaches_eq :
    ∑ y, jointLaw prosecutorPrior (ceilingSignal prosecutorPrior {true} (1 / 2)) y
        * reaches (posteriorProcess prosecutorPrior
            (ceilingSignal prosecutorPrior {true} (1 / 2)) {true}) (1 / 2) 0 1 y = 3 / 5 := by
  rw [ceilingSignal_reaches_eq prosecutorPrior_isInterior.1 {true} (by norm_num) (by norm_num)
    (by rw [eventProb_guilty]; norm_num [prosecutorPrior]), eventProb_guilty]
  norm_num [prosecutorPrior]

end LeanInterp.Bridges.PersuasionBehaviorDynamics
