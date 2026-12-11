import LeanInterp.Bridges.LLMPolicyTrajectory
import LeanInterp.ValueIterationOptics.ValueIteration

/-!
# Bridge: value iteration as optic composition on the text MDP

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Section 4, especially 4.3, against Bradley and Vigneaux, *The magnitude of categories of texts
enriched by language models*, Section 2.2 and Equation 6 (`π(y | x) π(z | y) = π(z | x)` for texts
`x ≤ y ≤ z`, where `π(y | x)` is the probability that the model grows `x` into `y`).

**The setting.** `LLMPolicy.lean` reads a language model `p` as a policy in the text MDP
`textMDP N R`. States are texts of at most `N` symbols (`N` is the cutoff). Actions are next
symbols, and `p(c | x)` is the model's probability of the symbol `c` after `x`. A text is
**terminal** when it is finished or has length `N`; the chain then stays there forever. The
reward `R(y)` is paid once, on the step that lands on a terminal text `y`. Text generation is not
discounted, so we use the optics with discount `β = 1`.

**Notation.** `T(x)` is the set of terminal texts that extend `x`. `E_x[R]`, written `E[R]` as a
function of `x`, is the expected reward `∑_{y ∈ T(x)} π(y | x) R(y)` of the finished text the
model writes from `x` (`outputExpectation`). `r_π(x)` is the expected reward of one step from `x`
(`stateReward`). The **episodic value** is the expected total undiscounted reward collected from
`x` (`episodeValue`).

**The optics.** The **policy optic** `π` picks an action, and the **transition optic** `λ` moves
to the next state and pays the reward. Their composite `π ; λ` runs `π`, then `λ`. **Closing an
optic by `V`** (Lean: `costate V`) runs the forward pass, applies `V` to the output, feeds that
payoff through the backward map, and takes the expectation. In theorem names, `textBackupOptic`
stands for `backupOptic (textMDP N R) p.policy 1`, and `rewardFreeBackupOptic` for the same optic
of the reward-free MDP `textMDP N 0`.

**What we prove.**

1. Closing the backup optic `π ; λ` by a guess `V` is one undiscounted Bellman backup.
   Equation 6, in the form `E_x[R] = ∑_c p(c | x) E_{xc}[R]`, says that the output expectation
   `E[R]` is a fixed point of the **reward-free** backup, the backup of `textMDP N 0`, at every
   text.
2. `E[R]` is **not** a fixed point of the backup of `textMDP N R`. That backup sends `E[R]` to
   `E[R] + r_π`, where `r_π(x)` is the expected reward of one step from `x`. The two conventions
   differ at terminal texts: `E[R]` is `R(x)` there, while the MDP has value `0` there, because
   the reward was already paid on arrival. The episodic value, which is `E[R]` on non-terminal
   texts and `0` on terminal ones, is a fixed point of the backup. It is not the only one: a
   terminal text keeps any guess, since the chain stays there and pays nothing.
3. The `n`-fold optic composite, `n ≥ N`, closed by `0` is the episodic value, so it is
   `E_{y ∼ π(- | x)}[R(y)]` at every non-terminal prompt `x`. The `n`-fold reward-free composite
   closed by `R` is `E[R]` at every text, terminal ones included.

The forward pass of the composite is Bradley and Vigneaux's iterated step channel
(`ValueIterationOpticsLLMPolicyChannel.lean`).

Main declarations:

* `costate_textBackupOptic`: one backup on the text MDP.
* `stateKernel_mulVec_outputExpectation`, `costate_rewardFreeBackupOptic_outputExpectation`:
  **Equation 6 is the fixed-point equation of the reward-free backup**.
* `costate_textBackupOptic_outputExpectation`, `textBackup_outputExpectation_sanity`: the backup
  with reward shifts `E[R]` by `r_π`, and on an example it really moves.
* `costate_textBackupOptic_episodeValue`, `episodeValue_eq_ite`: the episodic value is a fixed
  point.
* `costate_pow_textBackupOptic_zero`, `costate_pow_textBackupOptic_eq_outputExpectation`,
  `costate_pow_rewardFreeBackupOptic`: **`N` rounds of value iteration compute `E[R]`**.
* `textValueIteration_sanity`: three rounds on the uniform model give `1/9` for a non-constant
  reward.
-/

open Finset Matrix LeanInterp LeanInterp.FiniteMDP LeanInterp.ValueIterationOptics

namespace TextMagnitude

universe u

variable {A : Type u} [Fintype A] [DecidableEq A] {N : ℕ} (p : LanguageModel A)
  (R : Text A N → ℝ)

/-! ### One backup on the text MDP -/

/-- **One backup on the text MDP.** Closing the backup optic `π ; λ` of the language model's
policy, with discount `1`, by a guess `V` gives the expected one-step reward plus the model's
average of `V` over the next text: `r_π(x) + ∑_c p(c | x) V(x.appendSymbol c)`. -/
theorem costate_textBackupOptic (V : Text A N → ℝ) (x : Text A N) :
    (backupOptic (textMDP N R) p.policy 1).costate V x
      = (textMDP N R).stateReward p.policy x + ∑ c, p.next x.body c * V (x.appendSymbol c) := by
  rw [costate_backupOptic, bellmanOperator_eq_kernel_form, one_mul, stateKernel_mulVec_text]

/-! ### Equation 6 is a fixed-point equation -/

/-- **Equation 6: one step of the chain leaves `E[R]` unchanged.** The model's one-step average of
the output expectation is the output expectation itself, at every text:
`∑_c p(c | x) E_{x.appendSymbol c}[R] = E_x[R]`. At a non-terminal text this is
`outputExpectation_eq_sum_next`, the split of `T(x)` by Equation 6. At a terminal text the chain
does not move. This holds for every MDP reward `R'`, because the transition kernel ignores
rewards. -/
theorem stateKernel_mulVec_outputExpectation (R' : Text A N → ℝ) :
    (textMDP N R').stateKernel p.policy *ᵥ p.outputExpectation R = p.outputExpectation R := by
  funext x
  by_cases hx : x.IsTerminal
  · exact stateKernel_mulVec_terminal p R' _ hx
  · obtain ⟨hf, hlen⟩ := Text.not_isTerminal_iff.1 hx
    rw [stateKernel_mulVec_extend p R' _ hf hlen, outputExpectation_eq_sum_next p R hf hlen]

/-- The text MDP with reward `0` pays nothing. -/
theorem stateReward_rewardFree :
    (textMDP N fun _ => (0 : ℝ)).stateReward p.policy = 0 := by
  funext x
  refine sum_eq_zero fun c _ => ?_
  change p.next x.body c * (if _ then (0 : ℝ) else 0) = 0
  simp

/-- **Equation 6 is the fixed-point equation of the reward-free backup.** Closing the backup optic
of `textMDP N 0` by the output expectation `E[R]` returns `E[R]`, at every text. So `E[R]` is a
fixed point of value iteration when the MDP pays no step reward and `R` enters only through the
guess. -/
theorem costate_rewardFreeBackupOptic_outputExpectation :
    (backupOptic (textMDP N fun _ => (0 : ℝ)) p.policy 1).costate (p.outputExpectation R)
      = p.outputExpectation R := by
  funext x
  rw [costate_backupOptic, bellmanOperator_eq_kernel_form, stateReward_rewardFree, one_mul,
    stateKernel_mulVec_outputExpectation, Pi.zero_apply, zero_add]

/-- **The backup with reward does not fix `E[R]`: it adds the one-step reward.** Closing the backup
optic of `textMDP N R` by `E[R]` gives `E[R] + r_π`. So `E[R]` is a fixed point exactly at the
texts where the expected one-step reward `r_π(x)` is `0`. The reward is counted twice: once on
the step into a terminal child `xc`, and once in the guess `E_{xc}[R] = R(xc)`. -/
theorem costate_textBackupOptic_outputExpectation (x : Text A N) :
    (backupOptic (textMDP N R) p.policy 1).costate (p.outputExpectation R) x
      = p.outputExpectation R x + (textMDP N R).stateReward p.policy x := by
  rw [costate_backupOptic, bellmanOperator_eq_kernel_form, one_mul,
    stateKernel_mulVec_outputExpectation]
  ring

/-- **The episodic value is `E[R]` off the terminal texts and `0` on them.** -/
theorem episodeValue_eq_ite (x : Text A N) :
    (textMDP N R).episodeValue p.policy x
      = if x.IsTerminal then 0 else p.outputExpectation R x := by
  split_ifs with hx
  · exact episodeValue_terminal p R hx
  · exact episodeValue_eq_outputExpectation p R x hx

/-- **The episodic value is a fixed point.** Closing the backup optic of `textMDP N R` by the
episodic value returns the episodic value. By `episodeValue_eq_ite`, this is `E[R]` with the
terminal texts reset to `0`. The fixed point is not unique: the backup leaves any guess unchanged
at a terminal text. Value iteration from `0` picks the episodic value
(`costate_pow_textBackupOptic_zero`). -/
theorem costate_textBackupOptic_episodeValue :
    (backupOptic (textMDP N R) p.policy 1).costate ((textMDP N R).episodeValue p.policy)
      = (textMDP N R).episodeValue p.policy := by
  funext x
  rw [costate_backupOptic, bellmanOperator_eq_kernel_form, one_mul,
    episodeValue_eq_reward_add_next (stateKernel_pow_absorbed p R) x]

/-! ### `N` rounds of value iteration compute the expected output reward -/

/-- Closing the backup optic is the Bellman operator, as a map of guesses. -/
theorem costate_backupOptic_eq_bellmanOperator (R' : Text A N → ℝ) (β : ℝ) :
    (fun V => (backupOptic (textMDP N R') p.policy β).costate V)
      = bellmanOperator (textMDP N R') p.policy β :=
  funext fun V => costate_backupOptic _ _ _ V

/-- **`N` rounds from `0` reach the episodic value.** For `n ≥ N`, closing the `n`-fold composite
of the backup optic by the zero guess gives the episodic value of the text MDP. -/
theorem costate_pow_textBackupOptic_zero {n : ℕ} (hn : N ≤ n) (x : Text A N) :
    ((backupOptic (textMDP N R) p.policy 1).pow n).costate 0 x
      = (textMDP N R).episodeValue p.policy x := by
  rw [StochOptic.costate_pow, costate_backupOptic_eq_bellmanOperator,
    episodeValue_eq_iterate _ _ (stateKernel_pow_absorbed p R) hn]

/-- **Value iteration as optic composition computes `E_{y ∼ π(- | x)}[R(y)]`.** For `n ≥ N` and
a non-terminal prompt `x`, closing the `n`-fold composite of the backup optic by `0` gives the
expected reward of the model's output from `x`. At a terminal text it gives `0` instead of
`R(x)` (`costate_pow_textBackupOptic_zero`, `episodeValue_eq_ite`). -/
theorem costate_pow_textBackupOptic_eq_outputExpectation {n : ℕ} (hn : N ≤ n) {x : Text A N}
    (hx : ¬ x.IsTerminal) :
    ((backupOptic (textMDP N R) p.policy 1).pow n).costate 0 x = p.outputExpectation R x := by
  rw [costate_pow_textBackupOptic_zero p R hn, episodeValue_eq_outputExpectation p R x hx]

/-- Iterating the reward-free backup is applying the power of the state kernel. -/
theorem iterate_rewardFree (n : ℕ) (V : Text A N → ℝ) :
    (bellmanOperator (textMDP N fun _ => (0 : ℝ)) p.policy 1)^[n] V
      = (textMDP N fun _ => (0 : ℝ)).stateKernel p.policy ^ n *ᵥ V := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', ← mulVec_mulVec]
    funext x
    rw [bellmanOperator_eq_kernel_form, stateReward_rewardFree, one_mul, Pi.zero_apply,
      zero_add]

/-- After `N` steps the chain averages `R` over Proposition 2.9's distribution. Write `K` for the
one-step state kernel. Then `(K ^ N R)(x) = E_x[R]`. This holds for every MDP reward `R'`, because
the transition kernel ignores rewards. -/
theorem stateKernel_pow_cutoff_mulVec (R' : Text A N → ℝ) :
    (textMDP N R').stateKernel p.policy ^ N *ᵥ R = p.outputExpectation R := by
  funext x
  change ∑ y, ((textMDP N R').stateKernel p.policy ^ N) x y * R y = _
  simp only [stateKernel_pow_cutoff p R', ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
    univ_inter]
  -- What is left is the definition of `outputExpectation`.
  rfl

/-- Any number of steps of the chain leaves `E[R]` unchanged (Equation 6, iterated). -/
theorem stateKernel_pow_mulVec_outputExpectation (R' : Text A N → ℝ) (m : ℕ) :
    (textMDP N R').stateKernel p.policy ^ m *ᵥ p.outputExpectation R = p.outputExpectation R := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mulVec_mulVec, stateKernel_mulVec_outputExpectation, ih]

/-- **The reward-free composite closed by `R` is `E[R]` at every text.** For `n ≥ N`, closing the
`n`-fold composite of the reward-free backup optic by `R` gives the expected reward of the output,
terminal texts included. Here `R` enters as the boundary guess, and Equation 6 keeps `E[R]` fixed
for the remaining `n - N` rounds. -/
theorem costate_pow_rewardFreeBackupOptic {n : ℕ} (hn : N ≤ n) :
    ((backupOptic (textMDP N fun _ => (0 : ℝ)) p.policy 1).pow n).costate R
      = p.outputExpectation R := by
  -- Split `n = (n - N) + N`: `N` steps reach `E[R]`, and the rest keep it fixed.
  have split : n = (n - N) + N := by omega
  rw [StochOptic.costate_pow, costate_backupOptic_eq_bellmanOperator, iterate_rewardFree p, split,
    pow_add, ← mulVec_mulVec, stateKernel_pow_cutoff_mulVec,
    stateKernel_pow_mulVec_outputExpectation]

/-! ### Sanity instances -/

/-- The finished text `⊥ †` on `Bool` with cutoff `3`: the model stops at once. Here `⊥` starts a
text and `†` ends it (notation of `TextMagnitude/Generation.lean`). -/
def stopAtOnce : Text Bool 3 := ⟨[], true, by decide⟩

/-- The reward that pays `1` for the output `⊥ †` and `0` otherwise. It is not constant. -/
noncomputable def stopReward : Text Bool 3 → ℝ := fun z => if z = stopAtOnce then 1 else 0

/-- **Sanity: the backup with reward really moves `E[R]`.** Take the uniform model on `Bool` with
cutoff `3`, the reward `1[text = ⊥ †]`, and the root prompt `⊥`. Closing the backup optic by
`E[R]` gives `E_⊥[R] + 1/3`: the model stops at once with probability `1/3`, and that reward is
counted twice. So `E[R]` is not a fixed point of the backup with reward. -/
theorem textBackup_outputExpectation_sanity :
    (backupOptic (textMDP 3 stopReward) (LanguageModel.uniform Bool).policy 1).costate
        ((LanguageModel.uniform Bool).outputExpectation stopReward) (Text.root (by decide))
      = (LanguageModel.uniform Bool).outputExpectation stopReward (Text.root (by decide))
        + 1 / 3 := by
  rw [costate_textBackupOptic_outputExpectation, stateReward_extend _ _ rfl (by decide)]
  simp [Fintype.sum_option, stopReward, stopAtOnce, Text.extend, Text.root, Text.IsTerminal,
    Text.length, LanguageModel.uniform_next]
  norm_num

/-- The reward that pays `1` for the output `⊥ true †` and `0` otherwise. It is not constant. -/
noncomputable def trueStopReward : Text Bool 3 → ℝ :=
  fun z => if z = (⟨[true], true, by decide⟩ : Text Bool 3) then 1 else 0

/-- **Sanity: three rounds of value iteration.** On the uniform model on `Bool` with cutoff `3`,
the reward `1[text = ⊥ true †]`, and the root prompt `⊥`, closing the `3`-fold composite of the
backup optic by `0` gives `π(⊥ true † | ⊥) = 1/9`. The reward is not constant and the value is
not zero. -/
theorem textValueIteration_sanity :
    ((backupOptic (textMDP 3 trueStopReward) (LanguageModel.uniform Bool).policy 1).pow 3).costate
      0 (Text.root (by decide)) = 1 / 9 := by
  rw [costate_pow_textBackupOptic_zero _ _ le_rfl]
  exact llmPolicy_sanity

/-- **Sanity: the reward-free composite.** On the uniform model on `Bool` with cutoff `3` and the
reward `1[text = ⊥ †]`, the hypothesis `N ≤ n` of `costate_pow_rewardFreeBackupOptic` holds with
`n = 4`, and four reward-free rounds closed by the reward give `E[R]` at the root. The two other
results of this section apply to the same instance (`textValueIteration_sanity`). -/
theorem rewardFreeValueIteration_sanity :
    ((backupOptic (textMDP 3 fun _ => (0 : ℝ)) (LanguageModel.uniform Bool).policy 1).pow 4).costate
        stopReward (Text.root (by decide))
      = (LanguageModel.uniform Bool).outputExpectation stopReward (Text.root (by decide)) := by
  rw [costate_pow_rewardFreeBackupOptic _ _ (by norm_num)]

end TextMagnitude
