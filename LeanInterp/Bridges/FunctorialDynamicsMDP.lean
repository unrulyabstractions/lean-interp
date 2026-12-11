import LeanInterp.FunctorialDynamics.Stochastic
import LeanInterp.Common.MDP

/-!
# Bridge: the Markov chain of a policy is a stochastic dynamical system

`Common.MDP` defines a finite MDP and the Markov chain it induces under a stationary policy:
the state kernel `K_π(s, s') = ∑ₐ π(a | s) P(s' | s, a)`. In Wang's framework
(arXiv 2607.17455, Section 2.5 and Example 2.11) this chain is a **stochastic dynamical system**.
It is the functor `ℕ → DStoch` that sends the single object to the state set and the step `1` to
the channel `s ↦ K_π(s, ·)`.

* `FiniteMDP.stateChannel`: the state kernel as a channel in `DStoch`.
* `FiniteMDP.policySystem`: the system, a functor `B ℕ ⥤ DStoch`.
* `iterate_stateChannel_apply`: the `n`-step transition probability is the `n`-th power of the
  matrix `K_π`, `ofReal ((K_π ^ n) s s')`.
* `iterate_state_apply`: running a start distribution `μ` through `n` steps gives
  `FiniteMDP.stateDistribution μ n`.
* `policyInvariant`: a distribution fixed by `K_π` is an invariant subsystem of the system.
* `uniformTwo_fixed`: in the two-state example, the uniform distribution is such a
  distribution, and the start `startAtZero` is not.

What the bridge does not cover: rewards and discounting. The system is the chain alone, and
Wang's framework has no notion of reward.
-/

-- `Common.MDP` carries `DecidableEq S` in its section variables, so every theorem here does too.
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

namespace LeanInterp.Bridges.FunctorialDynamicsMDP

open CategoryTheory LeanInterp FunctorialDynamics Matrix

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
  (M : FiniteMDP S A) (π : StationaryPolicy S A)

/-- The rows of the state kernel are probability vectors. -/
theorem isProbabilityVector_stateKernel_row (s : S) :
    IsProbabilityVector (M.stateKernel π s) := by
  obtain ⟨hnn, hsum⟩ := (mem_rowStochastic_iff_sum).1 (M.stateKernel_mem π)
  exact ⟨hnn s, hsum s⟩

/-- The rows of every power of the state kernel are probability vectors. -/
theorem isProbabilityVector_stateKernel_pow (n : ℕ) (s : S) :
    IsProbabilityVector ((M.stateKernel π ^ n) s) := by
  obtain ⟨hnn, hsum⟩ := (mem_rowStochastic_iff_sum).1 (pow_mem (M.stateKernel_mem π) n)
  exact ⟨hnn s, hsum s⟩

/-- **The state kernel as a channel** in `DStoch`: from state `s`, the next state has the
probabilities of the row `K_π(s, ·)`. -/
noncomputable def stateChannel : S → PMF S :=
  fun s => (isProbabilityVector_stateKernel_row M π s).toPMF

/-- The channel gives the entries of the state kernel. -/
theorem stateChannel_apply (s s' : S) :
    stateChannel M π s s' = ENNReal.ofReal (M.stateKernel π s s') := by
  simp [stateChannel, IsProbabilityVector.toPMF, PMF.ofFintype_apply]

/-- **The Markov chain of a policy as a stochastic dynamical system** (Example 2.11 of Wang): the
functor `B ℕ ⥤ DStoch` with state object `S` and step the channel of the state kernel. -/
noncomputable def policySystem : SingleObj (Multiplicative ℕ) ⥤ DStoch.{0} :=
  markovChain (stateChannel M π)

/-- **The `n`-step transition probabilities are the powers of the state kernel.** The chance of
going from `s` to `s'` in `n` steps of the channel is the `(s, s')` entry of `K_π ^ n`. -/
theorem iterate_stateChannel_apply (n : ℕ) (s s' : S) :
    DStoch.iterate (DStoch.ofKernel (stateChannel M π)) n s s' =
      ENNReal.ofReal ((M.stateKernel π ^ n) s s') := by
  induction n generalizing s with
  | zero =>
    simp only [DStoch.iterate_zero, DStoch.id_apply, PMF.pure_apply, pow_zero, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  | succ n ih =>
    rw [DStoch.iterate_succ, DStoch.comp_apply_apply, tsum_fintype]
    have hnn : ∀ y, 0 ≤ (M.stateKernel π ^ n) y s' := fun y =>
      ((isProbabilityVector_stateKernel_pow M π n y).1 s')
    calc ∑ y, (DStoch.ofKernel (stateChannel M π) s) y *
          DStoch.iterate (DStoch.ofKernel (stateChannel M π)) n y s'
        = ∑ y, ENNReal.ofReal (M.stateKernel π s y * (M.stateKernel π ^ n) y s') := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [ENNReal.ofReal_mul ((isProbabilityVector_stateKernel_row M π s).1 y), ih]
          rfl
      _ = ENNReal.ofReal ((M.stateKernel π ^ (n + 1)) s s') := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun y _ =>
            mul_nonneg ((isProbabilityVector_stateKernel_row M π s).1 y) (hnn y), pow_succ',
            Matrix.mul_apply]

/-- The system of the policy acts on the evolution `n` by the `n`-step channel. -/
theorem policySystem_map (n : ℕ) :
    (policySystem M π).map (evN n) = DStoch.iterate (DStoch.ofKernel (stateChannel M π)) n :=
  markovChain_map _ n

/-- **Running a start distribution through the system gives the state distribution of
`Common.MDP`.** For a start distribution `μ`, the state at time `n` has probabilities
`FiniteMDP.stateDistribution μ n = μ Kⁿ`. -/
theorem iterate_state_apply {μ : S → ℝ} (hμ : IsProbabilityVector μ) (n : ℕ) (s : S) :
    (hμ.toPMF.bind (DStoch.iterate (DStoch.ofKernel (stateChannel M π)) n)) s =
      ENNReal.ofReal (M.stateDistribution π μ n s) := by
  rw [PMF.bind_apply, tsum_fintype]
  have hnn : ∀ y, 0 ≤ (M.stateKernel π ^ n) y s := fun y =>
    ((isProbabilityVector_stateKernel_pow M π n y).1 s)
  calc ∑ y, hμ.toPMF y * DStoch.iterate (DStoch.ofKernel (stateChannel M π)) n y s
      = ∑ y, ENNReal.ofReal (μ y * (M.stateKernel π ^ n) y s) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ENNReal.ofReal_mul (hμ.1 y), iterate_stateChannel_apply]
        simp [IsProbabilityVector.toPMF, PMF.ofFintype_apply]
    _ = ENNReal.ofReal (M.stateDistribution π μ n s) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hμ.1 y) (hnn y)]
        simp [FiniteMDP.stateDistribution, Matrix.vecMul, dotProduct]

/-- **A distribution fixed by `K_π` is a stationary distribution** of the channel. -/
theorem isStationary_of_vecMul {μ : S → ℝ} (hμ : IsProbabilityVector μ)
    (h : μ ᵥ* M.stateKernel π = μ) : IsStationary (stateChannel M π) hμ.toPMF := by
  refine PMF.ext fun s => ?_
  have h1 := iterate_state_apply M π hμ 1 s
  have h2 : DStoch.iterate (DStoch.ofKernel (stateChannel M π)) 1 = stateChannel M π := by
    rw [DStoch.iterate_succ, DStoch.iterate_zero, Category.comp_id]; rfl
  rw [h2] at h1
  change (hμ.toPMF.bind (stateChannel M π)) s = hμ.toPMF s
  rw [h1]
  simp [FiniteMDP.stateDistribution, h, IsProbabilityVector.toPMF, PMF.ofFintype_apply]

/-- **A fixed distribution of `K_π` is an invariant subsystem** (Definition 3.1 of Wang) of the
policy system, with underlying object the one-point type. -/
noncomputable def policyInvariant {μ : S → ℝ} (hμ : IsProbabilityVector μ)
    (h : μ ᵥ* M.stateKernel π = μ) : InvariantSubsystem (policySystem M π) :=
  stationaryInvariant (stateChannel M π) hμ.toPMF (isStationary_of_vecMul M π hμ h)

/-! ## A concrete instance -/

/-- In the two-state example the policy that always switches gives the deterministic chain
`s ↦ 1 - s`. -/
theorem switchPolicy_stateKernel (s s' : Fin 2) :
    chainMDP.stateKernel switchPolicy s s' = if s' = 1 - s then 1 else 0 := by
  fin_cases s <;> fin_cases s' <;> simp [FiniteMDP.stateKernel, chainMDP, switchPolicy]

/-- The uniform distribution on the two states. -/
noncomputable def uniformTwo : Fin 2 → ℝ := fun _ => 1 / 2

/-- The uniform distribution is a probability vector. -/
theorem uniformTwo_isProbabilityVector : IsProbabilityVector uniformTwo :=
  ⟨fun _ => by simp [uniformTwo], by simp [uniformTwo]⟩

/-- **A non-degenerate invariant state.** The uniform distribution is fixed by the switching
chain of the two-state example. -/
theorem uniformTwo_fixed : uniformTwo ᵥ* chainMDP.stateKernel switchPolicy = uniformTwo := by
  funext s'
  fin_cases s' <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, switchPolicy_stateKernel, uniformTwo]

/-- **The start `startAtZero` is not stationary**, so the invariant subsystem above is a proper
condition: the chain started at state `0` moves to state `1`. -/
theorem startAtZero_not_fixed :
    ¬ startAtZero ᵥ* chainMDP.stateKernel switchPolicy = startAtZero := by
  intro h
  have := congrFun h 0
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, switchPolicy_stateKernel, startAtZero] at this

/-- The uniform distribution is an invariant subsystem of the switching chain of the two-state
example. -/
noncomputable def uniformInvariant : InvariantSubsystem (policySystem chainMDP switchPolicy) :=
  policyInvariant chainMDP switchPolicy uniformTwo_isProbabilityVector uniformTwo_fixed

end LeanInterp.Bridges.FunctorialDynamicsMDP
