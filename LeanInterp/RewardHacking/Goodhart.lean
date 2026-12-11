import Mathlib
import LeanInterp.Common.Expectation

/-!
# Categorizing variants of Goodhart's law (Manheim and Garrabrant, 2018)

The paper is **informal**. It names four ways that optimizing a proxy `M` for a goal `G` can
fail (regressional, extremal, causal, adversarial) and gives prose descriptions and one-line
"simple models" such as `M = G + noise`. It states no theorem. Every definition below is
therefore **our precise reading** of the prose, and every theorem proves a fact about our
reading, not a result of the paper. What has no precise reading is left out: the paper's
sub-variants (cobra effects, the several kinds of adversarial misalignment, "model insufficiency"
as a statement about learning) are not formalized, and the paper's prose that the effects
occur "in practice" is not a mathematical claim.

* **Regressional** (Section 1). Selecting for a noisy proxy also selects for the noise. We model
  a finite list of options, a true value and a mean-zero noise term for each, and a winner that
  maximizes the proxy. We prove the winner's curse: the winner's expected proxy score is at
  least its expected true value, and strictly more when noise can change the winner.
* **Extremal** (Section 2). Proxy and goal agree on the observed region and part ways outside it.
  We define the pattern and give an example where the proxy's maximizer over the larger region
  is worse than its maximizer over the observed region.
* **Causal** (Section 3). The proxy is correlated with the goal, but is not a cause of it.
  We use a structural model with one background variable. Conditioning on a high proxy raises the
  expected goal, but setting the proxy leaves the expected goal unchanged.
* **Adversarial** (Section 4). An agent with its own payoff responds to the proxy-based reward.
  We model one round: the agent best-responds to a reward proportional to the proxy.

Main declarations: `winners_curse_le`, `winners_curse_lt` (proved);
`ExtremalGoodhart`, `CausalModel`, `condGoal`, `doGoal`, `AdversarialGame`,
`AdversarialGame.IsBestResponse`, `AdversarialGoodhart` (defined).
Sanity instances for every theorem and every definition are in `GoodhartSanity.lean`.
-/

noncomputable section

namespace RewardHacking.Goodhart

open LeanInterp

/-! ### Two small facts about expectations -/

/-- A larger random variable has a larger expectation. -/
theorem expectation_mono {Ω : Type*} [Finite Ω] (P : PMF Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : expectation P f ≤ expectation P g := by
  have := Fintype.ofFinite Ω
  rw [expectation_eq_sum, expectation_eq_sum]
  exact Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (h ω) ENNReal.toReal_nonneg

/-- If `f ≤ g` everywhere and `f < g` at one outcome of positive probability, then the
expectation of `f` is strictly smaller. -/
theorem expectation_lt {Ω : Type*} [Finite Ω] (P : PMF Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) {ω₀ : Ω} (hp : 0 < (P ω₀).toReal) (hlt : f ω₀ < g ω₀) :
    expectation P f < expectation P g := by
  have := Fintype.ofFinite Ω
  rw [expectation_eq_sum, expectation_eq_sum]
  exact Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) ENNReal.toReal_nonneg)
    ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hp⟩

/-- Expectation of a two-stage experiment: draw a true state `v` from `Pv`, then independent
noise `e` from `Pe`. The independence is built in: `Pe` does not depend on `v`. -/
def expect2 {Ωv Ωe : Type*} (Pv : PMF Ωv) (Pe : PMF Ωe) (f : Ωv → Ωe → ℝ) : ℝ :=
  expectation Pv fun v => expectation Pe fun e => f v e

/-! ### Regressional Goodhart: the winner's curse -/

section Regressional

variable {ι Ωv Ωe : Type*} [Finite ι] [Nonempty ι] [Finite Ωe]

omit [Finite ι] [Nonempty ι] in
/-- The expected proxy score of any fixed option `k` is its true value, when its noise has
mean zero. -/
theorem expectation_proxy_eq (Pe : PMF Ωe) (V : ι → ℝ) (ε : ι → Ωe → ℝ)
    (hmean : ∀ i, expectation Pe (ε i) = 0) (k : ι) :
    expectation Pe (fun e => V k + ε k e) = V k := by
  have := Fintype.ofFinite Ωe
  have := expectation_add Pe (fun _ => V k) (ε k)
  rw [expectation_const, hmean, add_zero] at this
  exact this

omit [Finite ι] [Nonempty ι] in
/-- **Fixed state, one noise draw.** Options `i` have true values `V i` and proxy scores
`V i + ε i e`. Each noise `ε i` has mean zero. If `W e` is a maximizer of the proxy, then the
expected true value of the winner is at most the true value `V k` of the best option `k`, and
that is at most the winner's expected proxy score. -/
theorem winner_inner_le (Pe : PMF Ωe) (V : ι → ℝ) (ε : ι → Ωe → ℝ)
    (hmean : ∀ i, expectation Pe (ε i) = 0) (W : Ωe → ι)
    (hW : ∀ e i, V i + ε i e ≤ V (W e) + ε (W e) e) (k : ι) (hk : ∀ j, V j ≤ V k) :
    expectation Pe (fun e => V (W e)) ≤ V k ∧
      V k ≤ expectation Pe (fun e => V (W e) + ε (W e) e) := by
  have hfirst : expectation Pe (fun e => V (W e)) ≤ V k := by
    calc expectation Pe (fun e => V (W e)) ≤ expectation Pe (fun _ => V k) :=
          expectation_mono Pe fun e => hk _
      _ = V k := expectation_const Pe _
  have hsecond := expectation_mono Pe (f := fun e => V k + ε k e)
    (g := fun e => V (W e) + ε (W e) e) fun e => hW e k
  exact ⟨hfirst, expectation_proxy_eq Pe V ε hmean k ▸ hsecond⟩

/-- **Winner's curse, weak form (Manheim and Garrabrant, Section 1, our reading).** True values
`V i v` depend on a random state `v`; the noise `ε i e` is drawn independently of `v` and has
mean zero for every option. The winner `W v e` maximizes the proxy `V i v + ε i e`, with ties
broken in any fixed way. Then the expected true value of the winner is at most its expected
proxy score: selecting on the proxy overstates the winner. -/
theorem winners_curse_le [Finite Ωv] (Pv : PMF Ωv) (Pe : PMF Ωe) (V : ι → Ωv → ℝ)
    (ε : ι → Ωe → ℝ) (hmean : ∀ i, expectation Pe (ε i) = 0) (W : Ωv → Ωe → ι)
    (hW : ∀ v e i, V i v + ε i e ≤ V (W v e) v + ε (W v e) e) :
    expect2 Pv Pe (fun v e => V (W v e) v) ≤
      expect2 Pv Pe (fun v e => V (W v e) v + ε (W v e) e) := by
  apply expectation_mono
  intro v
  obtain ⟨k, hk⟩ := Finite.exists_max fun j => V j v
  have := winner_inner_le Pe (fun j => V j v) ε hmean (W v) (hW v) k hk
  exact this.1.trans this.2

/-- **Winner's curse, strict form (Manheim and Garrabrant, Section 1, our reading).** Add
non-degeneracy: at some state `v₀` of positive probability, option `k` has the highest true
value, and at some noise draw `e₀` of positive probability another option `i` beats `k` on the
proxy. Then the winner's expected true value is strictly below its expected proxy score. The
gap is the expected noise of the winner, which is positive although every noise term has mean
zero. -/
theorem winners_curse_lt [Finite Ωv] (Pv : PMF Ωv) (Pe : PMF Ωe) (V : ι → Ωv → ℝ)
    (ε : ι → Ωe → ℝ) (hmean : ∀ i, expectation Pe (ε i) = 0) (W : Ωv → Ωe → ι)
    (hW : ∀ v e i, V i v + ε i e ≤ V (W v e) v + ε (W v e) e)
    {v₀ : Ωv} (hv : 0 < (Pv v₀).toReal) {k : ι} (hk : ∀ j, V j v₀ ≤ V k v₀)
    {e₀ : Ωe} (he : 0 < (Pe e₀).toReal) {i : ι}
    (hi : V k v₀ + ε k e₀ < V i v₀ + ε i e₀) :
    expect2 Pv Pe (fun v e => V (W v e) v) <
      expect2 Pv Pe (fun v e => V (W v e) v + ε (W v e) e) := by
  refine expectation_lt Pv (fun v => ?_) hv ?_ (ω₀ := v₀)
  · obtain ⟨k', hk'⟩ := Finite.exists_max fun j => V j v
    have := winner_inner_le Pe (fun j => V j v) ε hmean (W v) (hW v) k' hk'
    exact this.1.trans this.2
  · have hk_mean := expectation_proxy_eq Pe (fun j => V j v₀) ε hmean k
    have hstrict : expectation Pe (fun e => V k v₀ + ε k e) <
        expectation Pe (fun e => V (W v₀ e) v₀ + ε (W v₀ e) e) :=
      expectation_lt Pe (fun e => hW v₀ e k) he (hi.trans_le (hW v₀ e₀ i))
    have hfirst := (winner_inner_le Pe (fun j => V j v₀) ε hmean (W v₀) (hW v₀) k hk).1
    rw [hk_mean] at hstrict
    exact lt_of_le_of_lt hfirst hstrict

end Regressional

/-! ### Extremal Goodhart: the relation breaks outside the observed region -/

/-- **Extremal Goodhart (Manheim and Garrabrant, Section 2, our reading).** Options of type `α`
have a proxy score `u` and a goal value `g`. The observed region is `S` and the larger region
the optimizer can reach is `T ⊇ S`. On `S` a higher proxy never means a lower goal. Yet the
proxy's maximizer `y` over `T` has a strictly lower goal than the proxy's maximizer `x` over
`S`. This is the "change in regime" form. -/
def ExtremalGoodhart {α : Type*} (u g : α → ℝ) (S T : Set α) : Prop :=
  S ⊆ T ∧ (∀ x ∈ S, ∀ y ∈ S, u x ≤ u y → g x ≤ g y) ∧
    ∃ x ∈ S, ∃ y ∈ T, IsMaxOn u S x ∧ IsMaxOn u T y ∧ g y < g x

/-! ### Causal Goodhart: correlation without causation -/

/-- **A structural model for causal Goodhart (Manheim and Garrabrant, Section 3, our reading).**
One background variable `ω` is drawn from a finite distribution `law`. The proxy is the value
`proxy ω`. The goal is `goal ω x`, which may depend on the value `x` the proxy takes. Observed
without intervention, the proxy is `proxy ω`, so the goal is `goal ω (proxy ω)`. -/
structure CausalModel (Ω : Type*) where
  /-- The distribution of the background variable. -/
  law : PMF Ω
  /-- The mechanism that produces the proxy. -/
  proxy : Ω → ℝ
  /-- The mechanism that produces the goal from the background and the proxy value. -/
  goal : Ω → ℝ → ℝ

/-- Expected goal given that the observed proxy is at least `t`: the ratio of the probability-
weighted goal over that event to the probability of the event. This is conditioning. -/
def condGoal {Ω : Type*} [Fintype Ω] (M : CausalModel Ω) (t : ℝ) : ℝ :=
  (∑ ω, (M.law ω).toReal * (if t ≤ M.proxy ω then M.goal ω (M.proxy ω) else 0)) /
    ∑ ω, (M.law ω).toReal * (if t ≤ M.proxy ω then 1 else 0)

/-- Expected goal when we set the proxy to the value `x` by intervention. The proxy mechanism is
overridden, so the goal is `goal ω x`. -/
def doGoal {Ω : Type*} [Fintype Ω] (M : CausalModel Ω) (x : ℝ) : ℝ :=
  expectation M.law fun ω => M.goal ω x

/-- The proxy is **causally idle** if the goal mechanism ignores the proxy value. Then optimizing
the proxy cannot move the goal, although the two may be correlated through `ω`. -/
def CausalModel.ProxyIdle {Ω : Type*} (M : CausalModel Ω) : Prop :=
  ∀ ω x y, M.goal ω x = M.goal ω y

/-- When the proxy is causally idle, setting it to any value leaves the expected goal at the
same value. -/
theorem doGoal_eq_of_idle {Ω : Type*} [Fintype Ω] (M : CausalModel Ω) (h : M.ProxyIdle)
    (x y : ℝ) : doGoal M x = doGoal M y := by
  unfold doGoal
  simp only [h _ x y]

/-! ### Adversarial Goodhart: an agent responds to the proxy -/

/-- **A one-round game for adversarial Goodhart (Manheim and Garrabrant, Section 4, our
reading).** The agent picks an action `a`. The regulator cares about the goal `goal a` but can
only measure the proxy `proxy a`, and pays the agent `rate * proxy a`. Acting costs the agent
`cost a`. -/
structure AdversarialGame (A : Type*) where
  /-- The regulator's true goal for each action. -/
  goal : A → ℝ
  /-- The proxy the regulator measures and rewards. -/
  proxy : A → ℝ
  /-- The agent's own cost of each action. -/
  cost : A → ℝ

/-- The agent's payoff for action `a` under the reward rate `rate`: reward minus cost. -/
def AdversarialGame.payoff {A : Type*} (G : AdversarialGame A) (rate : ℝ) (a : A) : ℝ :=
  rate * G.proxy a - G.cost a

/-- An action is a **best response** if no other action pays the agent more. -/
def AdversarialGame.IsBestResponse {A : Type*} (G : AdversarialGame A) (rate : ℝ) (a : A) :
    Prop :=
  ∀ b, G.payoff rate b ≤ G.payoff rate a

/-- **Adversarial Goodhart (our reading).** Under the reward rate `rate`, the agent has a best
response `a` whose true goal is strictly worse than that of some other action `b` that the
regulator would have preferred, even though `a` has the higher proxy score. -/
def AdversarialGoodhart {A : Type*} (G : AdversarialGame A) (rate : ℝ) : Prop :=
  ∃ a b, G.IsBestResponse rate a ∧ G.goal a < G.goal b ∧ G.proxy b < G.proxy a

end RewardHacking.Goodhart
