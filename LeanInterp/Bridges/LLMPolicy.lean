import LeanInterp.Common.MDPEpisodic
import LeanInterp.TextMagnitude.GenerationKernel
import LeanInterp.TextMagnitude.ModelExamples

/-!
# Bridge: a Bradley-Vigneaux language model is a policy in a text MDP

Bradley and Vigneaux (*The magnitude of categories of texts enriched by language models*,
Section 2.2) model a language model `p` as a next-symbol distribution `p(- | ⊥a)` and derive the
distribution `π(- | x)` on the terminating texts `T(x)` (Definitions 2.7 and 2.8, Proposition
2.9). Reinforcement learning treats the same object as a policy in a Markov decision process
(`Common.MDP`). This file makes the two readings one.

**The text MDP.** The states are texts, the actions are symbols `A ∪ {†}` (`Option A`, with
`none = †`). Taking `c` in a text `x` that can still grow appends `c`. A terminal text (finished,
or of length `N`) does not move: it is **absorbing**. The reward is sparse. A reward function `R`
on texts pays `R(y)` once, on the step that lands on a terminal text `y`.

**The language model is a policy.** `π(c | x) = p(c | x)`. Texts have a length that grows with
every step, so every trajectory is absorbed after at most `N` steps. Text generation is
episodic, so we use the undiscounted value of `Common.MDPEpisodic` and leave the `discount` field
of the MDP at `0`.

Main declarations:

* `textMDP R`, `LanguageModel.policy p`: the MDP and the policy.
* `stateKernel_pow_absorbed`: after `N` steps no reward is left to collect.
* `LanguageModel.outputExpectation`: `E_{y ∼ π(- | x)}[R(y)] = ∑_{y ∈ T(x)} π(y | x) R(y)`.
* `outputExpectation_eq_sum_next`: **Equation 6 as a Bellman equation**,
  `E_x[R] = ∑_c p(c | x) E_{xc}[R]`.
* `episodeValue_eq_outputExpectation`: **the value of a text is the expected reward of its
  output**, for every non-terminal prompt `x`.
* `episodeValue_indicator`: **the value of the reward `1[text = y]` is `π(y | x)`**.
* `episodeQValue_eq_outputExpectation_child`: the action value of `c` in `x` is `E_{xc}[R]`.
-/

open Finset Matrix LeanInterp LeanInterp.FiniteMDP

namespace TextMagnitude

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

/-! ### The text MDP and the language model policy -/

/-- **The text MDP with terminal reward `R`.** States are texts and actions are symbols. Taking
`c` in `x` moves to `x.appendSymbol c`, which is `xc` if `x` can grow and `x` itself otherwise.
The reward `R(xc)` is paid on the step from a non-terminal `x` to a terminal `xc`. The discount
field is unused: we only use undiscounted values. -/
noncomputable def textMDP (N : ℕ) (R : Text A N → ℝ) : FiniteMDP (Text A N) (Option A) where
  trans s a s' := if s.appendSymbol a = s' then 1 else 0
  reward s a := if ¬ s.IsTerminal ∧ (s.appendSymbol a).IsTerminal then R (s.appendSymbol a) else 0
  discount := 0
  trans_nonneg s a s' := by split_ifs <;> norm_num
  trans_sum s a := by simp
  discount_nonneg := le_rfl
  discount_lt_one := one_pos

/-- **A language model is a policy**: in the text `x` it picks the symbol `c` with probability
`p(c | x)`. -/
noncomputable def LanguageModel.policy (p : LanguageModel A) :
    StationaryPolicy (Text A N) (Option A) where
  prob x c := p.next x.body c
  prob_nonneg _ c := p.next_nonneg _ c
  prob_sum _ := p.sum_next _

variable (p : LanguageModel A) (R : Text A N → ℝ)

/-- **One step of the chain.** The policy's state kernel sends `x` to `x.appendSymbol c` with
probability `p(c | x)`. Acting on a vector `w`, it averages `w` over the next text. -/
theorem stateKernel_mulVec_text (w : Text A N → ℝ) (x : Text A N) :
    ((textMDP N R).stateKernel p.policy *ᵥ w) x = ∑ c, p.next x.body c * w (x.appendSymbol c) := by
  rw [stateKernel_mulVec]
  refine sum_congr rfl fun c _ => ?_
  change p.next x.body c * _ = _
  simp [textMDP]

/-- A terminal text does not move, so the kernel leaves a vector unchanged there. -/
theorem stateKernel_mulVec_terminal (w : Text A N → ℝ) {x : Text A N} (hx : x.IsTerminal) :
    ((textMDP N R).stateKernel p.policy *ᵥ w) x = w x := by
  rw [stateKernel_mulVec_text]
  simp only [Text.appendSymbol_of_isTerminal hx]
  rw [← sum_mul, p.sum_next, one_mul]

/-- A non-terminal text moves to each child `xc` with probability `p(c | x)`. -/
theorem stateKernel_mulVec_extend (w : Text A N → ℝ) {x : Text A N} (hx : x.finished = false)
    (hlen : x.length < N) :
    ((textMDP N R).stateKernel p.policy *ᵥ w) x
      = ∑ c, p.next x.body c * w (x.extend c hx hlen) := by
  rw [stateKernel_mulVec_text]
  exact sum_congr rfl fun c _ => by rw [Text.appendSymbol_of_not_isTerminal hx hlen]

/-- The expected one-step reward of a terminal text is `0`: nothing is paid after the end. -/
theorem stateReward_terminal {x : Text A N} (hx : x.IsTerminal) :
    (textMDP N R).stateReward p.policy x = 0 := by
  refine sum_eq_zero fun c _ => ?_
  change p.next x.body c * (if ¬ x.IsTerminal ∧ _ then _ else _) = 0
  simp [hx]

/-! ### The chain is absorbed after `N` steps -/

/-- Once the text is terminal, or has had enough steps to reach the cutoff, no reward is left to
collect: `(Kᵗ r_π)(x) = 0` whenever `x` is terminal or `N ≤ |x| + t`. Every step lengthens a
growing text by one symbol. -/
theorem stateKernel_pow_stateReward_eq_zero :
    ∀ (t : ℕ) (x : Text A N), (x.IsTerminal ∨ N ≤ x.length + t) →
      ((textMDP N R).stateKernel p.policy ^ t *ᵥ (textMDP N R).stateReward p.policy) x = 0 := by
  intro t
  induction t with
  | zero =>
    intro x hx
    have hterm : x.IsTerminal := by
      rcases hx with h | h
      · exact h
      · exact Or.inr (le_antisymm x.length_le_cutoff (by omega))
    simpa using stateReward_terminal p R hterm
  | succ t ih =>
    intro x hx
    rw [pow_succ', ← mulVec_mulVec]
    by_cases hterm : x.IsTerminal
    · rw [stateKernel_mulVec_terminal p R _ hterm]
      exact ih x (Or.inl hterm)
    · obtain ⟨hf, hlen⟩ := Text.not_isTerminal_iff.1 hterm
      have hN : N ≤ x.length + (t + 1) := hx.resolve_left hterm
      rw [stateKernel_mulVec_extend p R _ hf hlen]
      refine sum_eq_zero fun c _ => ?_
      rw [ih _ (Or.inr (by rw [Text.extend_length]; omega)), mul_zero]

/-- **After `N` steps no reward is left**: `K ^ N r_π = 0`. This is the hypothesis that makes
the undiscounted value of the text MDP well defined. -/
theorem stateKernel_pow_absorbed :
    (textMDP N R).stateKernel p.policy ^ N *ᵥ (textMDP N R).stateReward p.policy = 0 :=
  funext fun x => stateKernel_pow_stateReward_eq_zero p R N x (Or.inr (by omega))

/-- A terminal text is worth nothing: the episode has already ended. -/
theorem episodeValue_terminal {x : Text A N} (hx : x.IsTerminal) :
    (textMDP N R).episodeValue p.policy x = 0 := by
  unfold episodeValue discountedSum
  simp [stateKernel_pow_stateReward_eq_zero p R _ x (Or.inl hx)]

/-- The expected one-step reward of a non-terminal text: `R(xc)` is paid with probability `p(c | x)`
for each child `xc` that is terminal. -/
theorem stateReward_extend {x : Text A N} (hx : x.finished = false) (hlen : x.length < N) :
    (textMDP N R).stateReward p.policy x
      = ∑ c, p.next x.body c * (if (x.extend c hx hlen).IsTerminal then R (x.extend c hx hlen)
          else 0) := by
  have hnt : ¬ x.IsTerminal := Text.not_isTerminal_iff.2 ⟨hx, hlen⟩
  refine sum_congr rfl fun c _ => ?_
  change p.next x.body c * (if ¬ x.IsTerminal ∧ _ then _ else _) = _
  simp [hnt, Text.appendSymbol_of_not_isTerminal hx hlen]

/-! ### Equation 6 is the Bellman equation -/

/-- **The expected reward of the output**, `E_{y ∼ π(- | x)}[R(y)] = ∑_{y ∈ T(x)} π(y | x) R(y)`.
It is the expectation of `R` under Bradley and Vigneaux's distribution on `T(x)`
(Proposition 2.9). -/
noncomputable def LanguageModel.outputExpectation (x : Text A N) : ℝ :=
  ∑ y ∈ x.terminatingStates, p.prob y x * R y

omit [DecidableEq A] in
/-- A terminal text outputs itself, so its expected reward is `R(x)`. -/
theorem outputExpectation_terminal {x : Text A N} (hx : x.IsTerminal) :
    p.outputExpectation R x = R x := by
  rw [LanguageModel.outputExpectation, Text.terminatingStates_of_isTerminal hx, sum_singleton,
    p.prob_self, one_mul]

omit [DecidableEq A] in
/-- **Equation 6 as a Bellman equation.** For a text `x` that can grow, the expected reward of the
output is the model's average, over the next symbol `c`, of the expected reward of the output
from `xc`: `E_x[R] = ∑_c p(c | x) E_{xc}[R]`. The proof splits `T(x)` along the children of `x`
and uses `π(y | x) = π(xc | x) π(y | xc)` (Equation 6). -/
theorem outputExpectation_eq_sum_next {x : Text A N} (hx : x.finished = false)
    (hlen : x.length < N) :
    p.outputExpectation R x
      = ∑ c, p.next x.body c * p.outputExpectation R (x.extend c hx hlen) := by
  classical
  have hsplit : ∑ y ∈ x.terminatingStates, p.prob y x * R y
      = ∑ c, ∑ y ∈ (x.extend c hx hlen).terminatingStates, p.prob y x * R y := by
    rw [← sum_fiberwise x.terminatingStates (fun y => y.body[x.body.length]?)]
    simp only [Text.terminatingStates_extend hx hlen]
  unfold LanguageModel.outputExpectation
  rw [hsplit]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← p.prob_mul (Text.le_extend c) (Text.mem_terminatingStates.1 hy).1,
    p.prob_extend x c hx hlen]
  ring

/-- **The value of a text is the expected reward of its output.** In the text MDP with terminal
reward `R`, the episodic value of a non-terminal prompt `x` under the language model's policy is
`E_{y ∼ π(- | x)}[R(y)]`. -/
theorem episodeValue_eq_outputExpectation :
    ∀ x : Text A N, ¬ x.IsTerminal →
      (textMDP N R).episodeValue p.policy x = p.outputExpectation R x := by
  intro x hx
  obtain ⟨hf, hlen⟩ := Text.not_isTerminal_iff.1 hx
  rw [episodeValue_eq_reward_add_next (stateKernel_pow_absorbed p R) x,
    stateKernel_mulVec_extend p R _ hf hlen, stateReward_extend p R hf hlen,
    outputExpectation_eq_sum_next p R hf hlen, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : (x.extend c hf hlen).IsTerminal
  · rw [ite_eq_left hc, episodeValue_terminal p R hc, outputExpectation_terminal p R hc]
    ring
  · have decrease : N - (x.extend c hf hlen).length < N - x.length := by
      rw [Text.extend_length]; omega
    rw [ite_eq_right hc, episodeValue_eq_outputExpectation (x.extend c hf hlen) hc]
    ring
termination_by x => N - x.length

/-- **The action value of a symbol is the expected reward of the child.** Taking `c` in a text `x`
that can grow, then following the model, is worth `E_{xc}[R]`. The reward `R(xc)` for landing on a
terminal child and the value of the child (`0` there) add up to the output expectation. -/
theorem episodeQValue_eq_outputExpectation_child {x : Text A N} (hx : x.finished = false)
    (hlen : x.length < N) (c : Option A) :
    (textMDP N R).episodeQValue p.policy x c = p.outputExpectation R (x.extend c hx hlen) := by
  have hnt : ¬ x.IsTerminal := Text.not_isTerminal_iff.2 ⟨hx, hlen⟩
  have next : ∑ s', (textMDP N R).trans x c s' * (textMDP N R).episodeValue p.policy s'
      = (textMDP N R).episodeValue p.policy (x.extend c hx hlen) := by
    change ∑ s', (if x.appendSymbol c = s' then (1 : ℝ) else 0) * _ = _
    simp [Text.appendSymbol_of_not_isTerminal hx hlen]
  unfold episodeQValue
  rw [next]
  change (if ¬ x.IsTerminal ∧ (x.appendSymbol c).IsTerminal then R (x.appendSymbol c) else 0)
    + _ = _
  rw [Text.appendSymbol_of_not_isTerminal hx hlen]
  by_cases hc : (x.extend c hx hlen).IsTerminal
  · rw [ite_eq_left ⟨hnt, hc⟩, episodeValue_terminal p R hc, outputExpectation_terminal p R hc]
    ring
  · rw [ite_eq_right fun h => hc h.2, episodeValue_eq_outputExpectation p R _ hc]
    ring

/-- **The value of the reward `1[text = y]` is `π(y | x)`.** Let `y` be a terminal text and `x` a
non-terminal prompt. In the text MDP that pays `1` for landing on `y` and `0` otherwise, the value
of `x` under the language model's policy is Bradley and Vigneaux's `π(y | x)` (Definition 2.8). -/
theorem episodeValue_indicator {y x : Text A N} (hy : y.IsTerminal) (hx : ¬ x.IsTerminal) :
    (textMDP N fun z => if z = y then 1 else 0).episodeValue p.policy x = p.prob y x := by
  rw [episodeValue_eq_outputExpectation p _ x hx, LanguageModel.outputExpectation]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
  by_cases hmem : y ∈ x.terminatingStates
  · rw [ite_eq_left hmem]
  · rw [ite_eq_right hmem]
    refine (p.prob_of_not_le fun hxy => hmem ?_).symm
    exact Text.mem_terminatingStates.2 ⟨hxy, hy⟩

/-! ### Sanity instance -/

/-- **Sanity check.** Take the completely random model on two tokens with cutoff `3`, and the root
prompt `⊥`. The finished text `⊥ true †` is terminal. The value of the reward `1[text = ⊥ true †]`
is `π(⊥ true † | ⊥) = 1/9`, which is not zero, and which the product formula
`p(true | ⊥) p(† | ⊥ true) = 1/3 · 1/3` confirms. -/
theorem llmPolicy_sanity :
    (textMDP 3 fun z => if z = (⟨[true], true, by decide⟩ : Text Bool 3) then (1 : ℝ) else 0
      ).episodeValue (LanguageModel.uniform Bool).policy (Text.root (by decide)) = 1 / 9 := by
  have hy : (⟨[true], true, by decide⟩ : Text Bool 3).IsTerminal := Or.inl rfl
  have hroot : ¬ (Text.root (by decide) : Text Bool 3).IsTerminal := by
    rw [Text.not_isTerminal_iff]
    exact ⟨rfl, by decide⟩
  rw [episodeValue_indicator _ hy hroot, LanguageModel.prob_true_stop_from_root]
  simp only [LanguageModel.uniform_next, Fintype.card_bool]
  norm_num

end TextMagnitude
