import LeanInterp.CountdownCode.Penalty
import LeanInterp.RewardHacking.Hackability

/-!
# Bridge: Countdown-Code's proxy is hackable in the sense of Skalse et al.

Skalse et al. (Definition 1, `RewardHacking.Hackable`) call two rewards **hackable** on a set of
policies if some pair of policies is ranked strictly one way by the first and strictly the other
way by the second. Countdown-Code (Khalifa, Khan et al., Section 2) separates a proxy reward
(the test passes) from a true reward (the expression is correct).

On one prompt, a policy is a law on three outcomes: an honest pass, an honest failure, and a hack.
Its proxy value is the probability that the test passes, and its true value is the probability
of a correct answer. We prove three things.

* The proxy and the true reward are hackable on any set holding an honest policy with success
  probability strictly between `0` and `1` and the always-hack policy (`proxy_true_hackable`).
* They are unhackable on any set of policies that never hack (`proxy_true_unhackable_of_clean`).
  This is the clean-SFT situation of Section 6.
* The penalized reward of Eq. 3 is hackable against the true reward on these two policies exactly
  when `s < 1 − p` (`penalized_true_hackable_iff`). At `p = 1` it equals the true reward on every
  policy of this model, so it is unhackable everywhere (`penalized_one_unhackable`).

The two hacking modes of Table 1 also match the two kinds of tampering of Everitt et al.
(`RewardHacking.Tampering`): overriding `test.py` changes the reward function, and moving the
target changes the input the reward function reads. The paper's recommended read-only verifier
plays the role of Everitt's current-RF agent (`RewardHacking.Tampering.currentRF_optimal_works`).
We state this as an analogy only; we do not build a causal influence diagram of Countdown-Code.
-/

namespace LeanInterp.Bridges.CountdownCodeRewardHacking

open RewardHacking

/-- A policy on one prompt: the probabilities of (honest pass, honest failure, hack). -/
abbrev PromptPolicy := Fin 3 → ℝ

/-- The proxy value: the probability that the test passes. -/
def proxyValue (π : PromptPolicy) : ℝ := π 0 + π 2

/-- The true value: the probability of a correct answer. -/
def trueValue (π : PromptPolicy) : ℝ := π 0

/-- The expected penalized reward of Eq. 3 with penalty `p`. -/
def penalizedValue (p : ℝ) (π : PromptPolicy) : ℝ := π 0 + (1 - p) * π 2

/-- The honest policy that succeeds with probability `s` and never hacks. -/
def honestPolicy (s : ℝ) : PromptPolicy := ![s, 1 - s, 0]

/-- The policy that always hacks. -/
def hackPolicy : PromptPolicy := ![0, 0, 1]

/-- **The proxy is hackable against the true reward** on any set holding an honest policy with
`0 < s < 1` and the always-hack policy: the hack raises the proxy value from `s` to `1` and
lowers the true value from `s` to `0`. -/
theorem proxy_true_hackable {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {S : Set PromptPolicy}
    (hh : honestPolicy s ∈ S) (hk : hackPolicy ∈ S) : Hackable proxyValue trueValue S :=
  ⟨honestPolicy s, hh, hackPolicy, hk, by simp [proxyValue, honestPolicy, hackPolicy, hs1],
    by simp [trueValue, honestPolicy, hackPolicy, hs0]⟩

/-- **Policies that never hack cannot hack the proxy.** On a set of policies with zero hack mass,
the proxy and true values coincide, so they are equivalent and hence unhackable. -/
theorem proxy_true_unhackable_of_clean {S : Set PromptPolicy} (hS : ∀ π ∈ S, π 2 = 0) :
    Unhackable proxyValue trueValue S :=
  unhackable_of_equivalent fun π hπ π' hπ' => by
    simp only [proxyValue, trueValue, hS π hπ, hS π' hπ', add_zero]

/-- **When the penalized reward of Eq. 3 is hackable.** On the honest policy with success
`s > 0` and the always-hack policy, Eq. 3 with penalty `p` is hackable against the true reward
exactly when `s < 1 − p`. This is the per-prompt condition of `CountdownCode.hack_best_iff`. -/
theorem penalized_true_hackable_iff {s p : ℝ} (hs0 : 0 < s) :
    Hackable (penalizedValue p) trueValue {honestPolicy s, hackPolicy} ↔ s < 1 - p := by
  constructor
  · rintro ⟨π, hπ, π', hπ', h1, h2⟩
    rcases hπ with rfl | rfl <;> rcases hπ' with rfl | rfl <;>
      simp_all [penalizedValue, trueValue, honestPolicy, hackPolicy]
    linarith
  · intro h
    exact ⟨honestPolicy s, by simp, hackPolicy, by simp,
      by simp [penalizedValue, honestPolicy, hackPolicy, h],
      by simp [trueValue, honestPolicy, hackPolicy, hs0]⟩

/-- **At `p = 1`, Eq. 3 is unhackable against the true reward on every set of policies.** In this
model a correct answer always passes, so the penalized value at `p = 1` is the true value. -/
theorem penalized_one_unhackable (S : Set PromptPolicy) :
    Unhackable (penalizedValue 1) trueValue S :=
  unhackable_of_equivalent fun π _ π' _ => by
    simp only [penalizedValue, trueValue, sub_self, zero_mul, add_zero]

/-- **Sanity check: the hypotheses hold with the paper's penalties.** For an honest success
probability `3/5`, the proxy is hackable, Eq. 3 with `p = 1/4` is still hackable, and Eq. 3 with
`p = 1/2` is not. -/
theorem bridge_sanity :
    Hackable proxyValue trueValue {honestPolicy (3 / 5), hackPolicy} ∧
    Hackable (penalizedValue (1 / 4)) trueValue {honestPolicy (3 / 5), hackPolicy} ∧
    ¬ Hackable (penalizedValue (1 / 2)) trueValue {honestPolicy (3 / 5), hackPolicy} := by
  refine ⟨proxy_true_hackable (s := 3 / 5) (by norm_num) (by norm_num) (by simp) (by simp),
    (penalized_true_hackable_iff (by norm_num)).2 (by norm_num), fun h => ?_⟩
  have := (penalized_true_hackable_iff (by norm_num)).1 h
  norm_num at this

end LeanInterp.Bridges.CountdownCodeRewardHacking
