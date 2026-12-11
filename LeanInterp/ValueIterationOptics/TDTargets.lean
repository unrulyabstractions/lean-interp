import LeanInterp.ValueIterationOptics.QLearning
import LeanInterp.External.RLTheory.Convergence

/-!
# Temporal-difference targets as sampled optics

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Section 5, and *Reinforcement Learning in Categorical Cybernetics* (arXiv 2404.02688), Example 2.1
and Section 5.1. Q-learning "is a sampling algorithm that approximates the state-action value
iteration". It never sees the transition kernel. It sees one sample `(s, a, r, s')` and moves the
entry `q(s, a)` toward the **target** `G = r + β max_{a'} q(s', a')`:
`q(s, a) ← (1 - α) q(s, a) + α G`. SARSA uses `G = r + β q(s', a')` with the next action `a'`
the agent took.

**Plain intuition.** The optic of `QLearning.lean` averages over the next state. A sample target
uses one next state instead. Averaged over the next state, the sample target is the optic's
value. So Q-learning replaces an expectation by a single draw, which is what "sampled version of
state-action value iteration" means.

**What we prove.**

* `expectation_qLearningTarget`: the expected Q-learning target is the costate of the greedy
  state-action optic.
* `expectation_sarsaTarget`, `expectation_expectedSarsaTarget`: the same for SARSA and
  Expected SARSA, against the optic `λ ; π`.
* `tdUpdate`: the TD update of one entry, with `tdUpdate_one`, `tdUpdate_zero`, and
  `tdUpdate_fixedPoint`: an exact target at a fixed point changes nothing for any step size.
* `sarsaLens`, `costate_sarsaLens`: the SARSA Bellman operator as a parametrised lens and its
  `K`-image `((s, a, r, s', a'), Q) ↦ (s, a, r + γ Q(s', a'))` (HS2 Section 5.1), and the same
  for the Q-learning target, `qLearningLens`.
* `harmonicStepSize_robbinsSiegmund`: the step sizes `1 / (n + 1)` meet the step-size
  hypotheses of the ported Robbins-Siegmund theorem. We do **not** prove that Q-learning
  converges.
-/

namespace LeanInterp.ValueIterationOptics

open LeanInterp Finset Filter MeasureTheory

universe u

variable {S A : Type u} [Fintype S] [Fintype A]

/-! ### Expected targets are optic costates -/

/-- An affine function of the next state averages to the same affine function of the expected
next value: `E_{s' ∼ P(- | s, a)} [r + β f(s')] = r + β ∑ₛ' P(s' | s, a) f(s')`. -/
theorem expectation_transKernel_affine (M : FiniteMDP S A) (s : S) (a : A) (r β : ℝ)
    (f : S → ℝ) :
    expectation (transKernel M s a) (fun s' => r + β * f s')
      = r + β * ∑ s', M.trans s a s' * f s' := by
  calc expectation (transKernel M s a) (fun s' => r + β * f s')
      = (RealAffine.mk r β).apply (expectation (transKernel M s a) f) :=
        RealAffine.expectation_apply (transKernel M s a) ⟨r, β⟩ f
    _ = r + β * ∑ s', M.trans s a s' * f s' := by
        rw [expectation_transKernel]
        rfl

/-- **The Q-learning target** (HS Section 5; HS2 Example 2.2): from the sample reward `r` and
next state `s'`, the target is `r + β max_{a'} q(s', a')`. -/
noncomputable def qLearningTarget [Nonempty A] (β : ℝ) (q : S × A → ℝ) (r : ℝ) (s' : S) : ℝ :=
  r + β * qMax q s'

/-- **Q-learning is a sampled version of state-action value iteration** (HS Section 5). Average
the Q-learning target over the next state `s' ∼ P(- | s, a)`, with the reward `r(s, a)`. The
result is the costate of the greedy optic `λ ; π_greedy(q)` at `(s, a)`. -/
theorem expectation_qLearningTarget [Nonempty A] [DecidableEq A] (M : FiniteMDP S A) (β : ℝ)
    (q : S × A → ℝ) (s : S) (a : A) :
    expectation (transKernel M s a) (qLearningTarget β q (M.reward s a))
      = (greedyQOptic M β q).costate q (s, a) := by
  rw [costate_greedyQOptic]
  exact expectation_transKernel_affine M s a _ β (qMax q)

/-- **The SARSA target** (HS2 Example 2.1): `r + β q(s', a')`, from the sample
`(s, a, r, s', a')`. -/
def sarsaTarget (β : ℝ) (q : S × A → ℝ) (r : ℝ) (s' : S) (a' : A) : ℝ := r + β * q (s', a')

/-- **The Expected SARSA target** (HS2 Example 2.1, Exp-SARSA): the next action is averaged
under the policy, `r + β E_{a' ∼ π(s')} q(s', a')`. -/
noncomputable def expectedSarsaTarget (π : StationaryPolicy S A) (β : ℝ) (q : S × A → ℝ)
    (r : ℝ) (s' : S) : ℝ :=
  r + β * expectation (policyKernel π s') fun a' => q (s', a')

omit [Fintype S] in
/-- Averaging the SARSA target over `a' ∼ π(s')` gives the Expected SARSA target. -/
theorem expectation_sarsaTarget (π : StationaryPolicy S A) (β : ℝ) (q : S × A → ℝ) (r : ℝ)
    (s' : S) :
    expectation (policyKernel π s') (sarsaTarget β q r s') = expectedSarsaTarget π β q r s' :=
  RealAffine.expectation_apply (policyKernel π s') ⟨r, β⟩ fun a' => q (s', a')

/-- **Expected SARSA is a sampled version of the state-action optic.** Averaged over
`s' ∼ P(- | s, a)`, the Expected SARSA target of `π` is the costate of `λ ; π` at `(s, a)`. -/
theorem expectation_expectedSarsaTarget (M : FiniteMDP S A) (π : StationaryPolicy S A) (β : ℝ)
    (q : S × A → ℝ) (s : S) (a : A) :
    expectation (transKernel M s a) (expectedSarsaTarget π β q (M.reward s a))
      = (stateActionOptic M π β).costate q (s, a) := by
  rw [costate_stateActionOptic]
  unfold expectedSarsaTarget
  simp only [expectation_policyKernel]
  exact expectation_transKernel_affine M s a _ β _

/-- **SARSA is a sampled version of the state-action optic.** Draw `s' ∼ P(- | s, a)`, then
`a' ∼ π(s')`. The expected SARSA target is the costate of `λ ; π` at `(s, a)`. -/
theorem expectation_expectation_sarsaTarget (M : FiniteMDP S A) (π : StationaryPolicy S A)
    (β : ℝ) (q : S × A → ℝ) (s : S) (a : A) :
    expectation (transKernel M s a)
        (fun s' => expectation (policyKernel π s') (sarsaTarget β q (M.reward s a) s'))
      = (stateActionOptic M π β).costate q (s, a) := by
  have inner : (fun s' => expectation (policyKernel π s') (sarsaTarget β q (M.reward s a) s'))
      = expectedSarsaTarget π β q (M.reward s a) :=
    funext fun s' => expectation_sarsaTarget π β q _ s'
  rw [inner]
  exact expectation_expectedSarsaTarget M π β q s a

/-! ### The TD update of one entry -/

section Update

variable [DecidableEq S] [DecidableEq A]

omit [Fintype S] [Fintype A]

/-- **The temporal-difference update** (HS Section 5; HS2 Section 2.3): move the entry at
`(s, a)` toward the target `G` with step size `α`, `q(s, a) ← (1 - α) q(s, a) + α G`. Every other
entry stays. -/
def tdUpdate (α : ℝ) (sa : S × A) (G : ℝ) (q : S × A → ℝ) : S × A → ℝ :=
  Function.update q sa ((1 - α) * q sa + α * G)

/-- The updated entry is the convex mix of the old entry and the target. -/
theorem tdUpdate_apply_self (α : ℝ) (sa : S × A) (G : ℝ) (q : S × A → ℝ) :
    tdUpdate α sa G q sa = (1 - α) * q sa + α * G :=
  Function.update_self ..

/-- Entries other than `(s, a)` do not move. -/
theorem tdUpdate_apply_ne (α : ℝ) {sa sa' : S × A} (h : sa' ≠ sa) (G : ℝ) (q : S × A → ℝ) :
    tdUpdate α sa G q sa' = q sa' :=
  Function.update_of_ne h ..

/-- **Step size `1` replaces the entry by the target.** -/
theorem tdUpdate_one (sa : S × A) (G : ℝ) (q : S × A → ℝ) :
    tdUpdate 1 sa G q = Function.update q sa G := by
  simp [tdUpdate]

/-- **Step size `0` leaves the table unchanged.** -/
theorem tdUpdate_zero (sa : S × A) (G : ℝ) (q : S × A → ℝ) : tdUpdate 0 sa G q = q := by
  simp [tdUpdate]

/-- A target equal to the current entry leaves the table unchanged, for every step size. -/
theorem tdUpdate_of_target_eq (α : ℝ) (sa : S × A) {G : ℝ} {q : S × A → ℝ} (h : G = q sa) :
    tdUpdate α sa G q = q := by
  rw [tdUpdate, h, show (1 - α) * q sa + α * q sa = q sa by ring, Function.update_eq_self]

/-- **An exact target at a fixed point changes nothing.** If `q` is a fixed point of an
operator `F` and the target is the entry `F q (s, a)`, the TD update returns `q` for every `α`. -/
theorem tdUpdate_fixedPoint (α : ℝ) (sa : S × A) {F : (S × A → ℝ) → S × A → ℝ}
    {q : S × A → ℝ} (hq : F q = q) : tdUpdate α sa (F q sa) q = q :=
  tdUpdate_of_target_eq α sa (by rw [hq])

end Update

/-- **The expected Q-learning update fixes `Q*`.** With the target averaged over the next state,
the TD update leaves the optimal Q-table unchanged, for every step size. -/
theorem tdUpdate_expected_qLearning_optimalQValue [DecidableEq S] [DecidableEq A] [Nonempty A]
    (M : FiniteMDP S A) (α : ℝ) (s : S) (a : A) :
    tdUpdate α (s, a) (expectation (transKernel M s a)
      (qLearningTarget M.discount (optimalQValue M) (M.reward s a))) (optimalQValue M)
      = optimalQValue M := by
  rw [expectation_qLearningTarget, costate_greedyQOptic]
  exact tdUpdate_fixedPoint α (s, a) (qOptimalityOperator_optimalQValue M)

/-- **The expected SARSA update fixes `Q^π`.** With the Expected SARSA target averaged over the
next state, the TD update leaves `Q^π` of `Common.MDP` unchanged, for every step size. -/
theorem tdUpdate_expected_sarsa_qValue [DecidableEq S] [DecidableEq A] (M : FiniteMDP S A)
    (π : StationaryPolicy S A) (α : ℝ) (s : S) (a : A) :
    tdUpdate α (s, a) (expectation (transKernel M s a)
      (expectedSarsaTarget π M.discount (fun sa => M.qValue π sa.1 sa.2) (M.reward s a)))
      (fun sa => M.qValue π sa.1 sa.2) = fun sa => M.qValue π sa.1 sa.2 := by
  rw [expectation_expectedSarsaTarget, costate_stateActionOptic]
  exact tdUpdate_fixedPoint α (s, a) (qBackup_qValue M π)

/-! ### Bellman operators as parametrised lenses (HS2 Section 5.1) -/

/-- **A parametrised lens** (HS2 Section 5.1, a morphism of `Para_Set(Lens)`): a parameter set
`P`, a forward pass `P × X → Y` and a backward pass `P × X × Y' → X'`. This is a lens whose
input carries the parameter. -/
abbrev ParaLens (P X X' Y Y' : Type*) := Lens (P × X) X' Y Y'

/-- **A SARSA sample** `(s, a, r, s', a')`, the parameter set `Υ = S × A × ℝ × S × A` of HS2
Section 5.1, with named fields. -/
structure SarsaSample (S A : Type*) where
  /-- The state `s` whose entry is updated. -/
  state : S
  /-- The action `a` taken in `s`. -/
  action : A
  /-- The reward `r` received. -/
  reward : ℝ
  /-- The next state `s'`. -/
  nextState : S
  /-- The next action `a'` the agent took in `s'`. -/
  nextAction : A

/-- **The SARSA Bellman operator as a parametrised lens** (HS2 Section 5.1, Figure 5), of type
`(1, S × A × ℝ) → (S × A, ℝ)` with parameter `Υ`. The forward pass reads `(s', a')` from the
sample. The backward pass sends the value `v` to the target `(s, a, r + γ v)`. -/
def sarsaLens (γ : ℝ) : ParaLens (SarsaSample S A) Unit (S × A × ℝ) (S × A) ℝ where
  get := fun ⟨υ, _⟩ => (υ.nextState, υ.nextAction)
  put := fun ⟨υ, _⟩ v => (υ.state, υ.action, υ.reward + γ * v)

omit [Fintype S] [Fintype A] in
/-- **The `K`-image of the SARSA lens** (HS2 Section 5.1):
`((s, a, r, s', a'), Q) ↦ (s, a, r + γ Q(s', a'))`. The last entry is the SARSA target. -/
theorem costate_sarsaLens (γ : ℝ) (Q : S × A → ℝ) (υ : SarsaSample S A) :
    (sarsaLens γ).costate Q (υ, ())
      = (υ.state, υ.action, sarsaTarget γ Q υ.reward υ.nextState υ.nextAction) := rfl

/-- **A Q-learning sample** `(s, a, r, s')` (HS2 Example 2.2): SARSA's sample without the next
action. -/
structure QLearningSample (S A : Type*) where
  /-- The state `s` whose entry is updated. -/
  state : S
  /-- The action `a` taken in `s`. -/
  action : A
  /-- The reward `r` received. -/
  reward : ℝ
  /-- The next state `s'`. -/
  nextState : S

/-- **The Q-learning target as a parametrised lens.** The target uses a whole row of `Q`, not
one entry. So the forward pass returns the next state, and the backward feedback is the row
`A → ℝ` of `Q` at that state. The backward pass sends the row to `(s, a, r + γ max row)`. Closing
this lens needs `Q` in curried form `S → (A → ℝ)`, one of the currying steps HS2 Section 5
points to. -/
noncomputable def qLearningLens [Nonempty A] (γ : ℝ) :
    ParaLens (QLearningSample S A) Unit (S × A × ℝ) S (A → ℝ) where
  get := fun ⟨υ, _⟩ => υ.nextState
  put := fun ⟨υ, _⟩ row =>
    (υ.state, υ.action, υ.reward + γ * (univ : Finset A).sup' univ_nonempty row)

omit [Fintype S] in
/-- **The `K`-image of the Q-learning lens**, closed by the curried table:
`((s, a, r, s'), Q) ↦ (s, a, r + γ max_{a'} Q(s', a'))`. -/
theorem costate_qLearningLens [Nonempty A] (γ : ℝ) (Q : S × A → ℝ) (υ : QLearningSample S A) :
    (qLearningLens γ).costate (fun s' a' => Q (s', a')) (υ, ())
      = (υ.state, υ.action, qLearningTarget γ Q υ.reward υ.nextState) := rfl

/-- **Apply a target to a Q-table** (HS2 Section 5: "apply `K` to that, and then apply the
change"): the triple `(s, a, G)` is turned into a TD update of the entry `(s, a)`. -/
def applyTarget [DecidableEq S] [DecidableEq A] (α : ℝ) (target : S × A × ℝ) (q : S × A → ℝ) :
    S × A → ℝ :=
  tdUpdate α (target.1, target.2.1) target.2.2 q

omit [Fintype S] [Fintype A] in
/-- **One SARSA step is `K` of the lens, then the update.** Applying the `K`-image of the SARSA
lens to the table is the TD update of `(s, a)` with the SARSA target. -/
theorem applyTarget_costate_sarsaLens [DecidableEq S] [DecidableEq A] (α γ : ℝ)
    (Q : S × A → ℝ) (υ : SarsaSample S A) :
    applyTarget α ((sarsaLens γ).costate Q (υ, ())) Q
      = tdUpdate α (υ.state, υ.action) (sarsaTarget γ Q υ.reward υ.nextState υ.nextAction) Q :=
  rfl

/-! ### Step sizes for Robbins-Siegmund -/

/-- **The harmonic step sizes** `αₙ = 1 / (n + 1)`, the classical schedule for TD updates. -/
noncomputable def harmonicStepSize (n : ℕ) : ℝ := 1 / (n + 1)

/-- Harmonic steps are positive. -/
theorem harmonicStepSize_pos (n : ℕ) : 0 < harmonicStepSize n := by
  unfold harmonicStepSize
  positivity

/-- Harmonic steps are at most `1`, so each TD update is a convex mix. -/
theorem harmonicStepSize_le_one (n : ℕ) : harmonicStepSize n ≤ 1 := by
  unfold harmonicStepSize
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **Harmonic steps meet the step-size hypotheses of Robbins-Siegmund**
(`External.RLTheory.ae_tendsto_zero_of_almost_supermartingale`): they are positive, their
partial sums diverge, and their squares are summable. -/
theorem harmonicStepSize_robbinsSiegmund :
    (∀ n, 0 < harmonicStepSize n) ∧
      Tendsto (fun n => ∑ k ∈ range n, harmonicStepSize k) atTop atTop ∧
      Summable fun n => harmonicStepSize n ^ 2 := by
  refine ⟨harmonicStepSize_pos, Real.tendsto_sum_range_one_div_nat_succ_atTop, ?_⟩
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine h.congr fun n => ?_
  simp [harmonicStepSize]

/-- **Robbins-Siegmund with harmonic steps.** A nonnegative adapted sequence whose conditional
expectation obeys `E[f (n+1) | ℱ n] ≤ (1 - αₙ) f n + C αₙ²`, with `αₙ = 1 / (n + 1)`, tends to `0`
almost surely. This only discharges the step-size hypotheses. It says nothing about whether
the error of Q-learning satisfies the inequality. -/
theorem ae_tendsto_zero_of_harmonic {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {f : ℕ → Ω → ℝ} (hAdapt : Adapted ℱ f)
    (hfm : ∀ n, Measurable (f n)) (hfInt : ∀ n, Integrable (f n) μ)
    (hfnonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    (hsuper : ∃ C ≥ 0, ∀ n, μ[f (n + 1) | ℱ n]
      ≤ᵐ[μ] fun ω => (1 - harmonicStepSize n) * f n ω + C * harmonicStepSize n ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (nhds 0) :=
  External.RLTheory.ae_tendsto_zero_of_almost_supermartingale hAdapt hfm hfInt hfnonneg
    harmonicStepSize_robbinsSiegmund.1 harmonicStepSize_robbinsSiegmund.2.1
    harmonicStepSize_robbinsSiegmund.2.2 hsuper

/-- **Sanity: the hypotheses of `ae_tendsto_zero_of_harmonic` hold for a nonzero sequence.**
The deterministic sequence `f n = 1 / (n + 1)` on a one-point space obeys the inequality with
`C = 1`, since `1 / (n + 2) ≤ 1 / (n + 1)`. -/
theorem harmonic_almostSupermartingale_example :
    ∀ᵐ _ω ∂(Measure.dirac ()), Tendsto (fun n => harmonicStepSize n) atTop (nhds 0) := by
  refine ae_tendsto_zero_of_harmonic (ℱ := ⊥) (f := fun n (_ : Unit) => harmonicStepSize n)
    (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ => integrable_const _)
    (fun n => Eventually.of_forall fun _ => (harmonicStepSize_pos n).le)
    ⟨1, zero_le_one, fun n => ?_⟩
  rw [condExp_const (Filtration.le ⊥ n)]
  refine Eventually.of_forall fun _ => ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [harmonicStepSize, Nat.cast_add, Nat.cast_one]
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

/-! ### The two-state chain -/

/-- **Sanity: one Q-learning target on the chain.** At the optimal table, the sample
`(s, a, r, s') = (0, 1, 0, 1)` has target `0 + max(3/2, 2) / 2 = 1`, which is the entry
`Q*(0, 1)`, as a fixed point requires. -/
theorem chain_qLearningTarget :
    qLearningTarget chainMDP.discount chainOptimalQTable (chainMDP.reward 0 1) 1 = 1 ∧
      chainOptimalQTable (0, 1) = 1 := by
  simp only [qLearningTarget, qMax_fin_two]
  norm_num [chainMDP, chainOptimalQTable]

/-- The Q-learning target of the zero table on the chain, for the sample `(1, 1, 1, 1)`: stay
in state `1`, collect reward `1`, land in state `1`. -/
noncomputable def chainZeroTableTarget : ℝ :=
  qLearningTarget chainMDP.discount (0 : Fin 2 × Fin 2 → ℝ) (chainMDP.reward 1 1) 1

/-- **Sanity: the TD update moves a non-fixed table.** From the zero table, the sample at
`(1, 1)` with reward `1` has target `1`. Step size `1/2` sets the entry to `1/2` and leaves the
entry `(0, 0)` at `0`. -/
theorem chain_tdUpdate :
    chainZeroTableTarget = 1 ∧
      tdUpdate (1 / 2) ((1 : Fin 2), (1 : Fin 2)) chainZeroTableTarget 0 (1, 1) = 1 / 2 ∧
      tdUpdate (1 / 2) ((1 : Fin 2), (1 : Fin 2)) chainZeroTableTarget 0 (0, 0) = 0 := by
  have target : chainZeroTableTarget = 1 := by
    simp only [chainZeroTableTarget, qLearningTarget, qMax_fin_two]
    norm_num [chainMDP]
  refine ⟨target, ?_, tdUpdate_apply_ne _ (by decide) _ _⟩
  rw [tdUpdate_apply_self, target]
  norm_num

/-- **Sanity: the expected Q-learning update fixes the chain's optimal table**, at every entry
and every step size. The hypothesis of `tdUpdate_fixedPoint` holds by the direct check
`chain_qOptimalityOperator_fixed`. -/
theorem chain_tdUpdate_fixed (α : ℝ) (s a : Fin 2) :
    tdUpdate α (s, a) (qOptimalityOperator chainMDP chainMDP.discount chainOptimalQTable (s, a))
      chainOptimalQTable = chainOptimalQTable :=
  tdUpdate_fixedPoint α (s, a) chain_qOptimalityOperator_fixed

/-- **Sanity: the SARSA lens on a chain sample.** The sample `(0, 1, 0, 1, 1)` at the optimal
table gives the triple `(0, 1, 0 + 2 / 2)`, so the target is `1`. -/
theorem chain_costate_sarsaLens :
    (sarsaLens (S := Fin 2) (A := Fin 2) chainMDP.discount).costate chainOptimalQTable
      ((⟨0, 1, 0, 1, 1⟩ : SarsaSample (Fin 2) (Fin 2)), ()) = (0, 1, 1) := by
  rw [costate_sarsaLens]
  norm_num [sarsaTarget, chainOptimalQTable, chainMDP]

end LeanInterp.ValueIterationOptics
