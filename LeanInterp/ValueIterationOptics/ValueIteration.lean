import LeanInterp.ValueIterationOptics.Bellman

/-!
# Value iteration is iterated optic composition

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Introduction and Sections 4.1 and 4.3. Iterating value improvement is the composite of optics
`… ; (π ; λ) ; (π ; λ) ; V`. The paper states that this "converges efficiently to the true value
function of the policy". We prove it for the shared finite MDP.

**Plain intuition.** Start from a guess `V₀` for the value of each state. One backup replaces
each guess by "the reward now plus the discounted guess for where we land". Composing `n`
backups as optics, then closing the composite by `V₀`, runs `n` rounds of this. The `n`-th
guess is the expected reward of the first `n` steps, plus the discounted guess `V₀` for the
rest. As `n` grows, the guess forgets `V₀` and converges to the value `V^π` of
`Common.MDP`.

Main declarations:

* `valueIterationOptic`: the `n`-fold composite of the backup optic.
* `costate_valueIterationOptic`: closing it by `V₀` is `n` Bellman backups of `V₀`.
* `tendsto_valueIteration`: **the composite converges to `FiniteMDP.value`**, for every
  start `V₀`.
* `bellman_iterate_zero`: from `V₀ = 0`, the `n`-th guess is the finite-horizon value
  `∑_{t<n} βᵗ (Kᵗ r_π)(s)`.
* `episodeValue_eq_iterate`: with `β = 1`, an absorbed chain reaches `FiniteMDP.episodeValue`
  after finitely many backups.
-/

namespace LeanInterp.ValueIterationOptics

open LeanInterp Finset Matrix Filter

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]
variable (M : FiniteMDP S A) (π : StationaryPolicy S A)

/-- **The `n`-step value-iteration optic** (Introduction and Section 4.3): the `n`-fold
sequential composite of the Bellman backup optic `π ; λ` with itself, at the MDP's own
discount. -/
noncomputable def valueIterationOptic (n : ℕ) : StochOptic S S :=
  (backupOptic M π M.discount).pow n

omit [DecidableEq S] in
/-- **Value iteration is iterated optic composition.** Closing the `n`-step composite by `V₀`
gives `n` Bellman backups of `V₀`: the `n`-th step of value improvement. -/
theorem costate_valueIterationOptic (n : ℕ) (V₀ : S → ℝ) :
    (valueIterationOptic M π n).costate V₀ = (bellmanOperator M π M.discount)^[n] V₀ := by
  rw [valueIterationOptic, StochOptic.costate_pow]
  congr 1
  funext v
  exact costate_backupOptic M π M.discount v

/-! ### Convergence to the value of the policy -/

/-- One backup shrinks the distance to the value function by the discount: the difference
`T V - V^π` is `γ K (V - V^π)`. -/
theorem bellmanOperator_sub_value (V : S → ℝ) (s : S) :
    bellmanOperator M π M.discount V s - M.value π s
      = M.discount * (M.stateKernel π *ᵥ (V - M.value π)) s := by
  have h := congrFun (bellmanOperator_value M π) s
  rw [bellmanOperator_eq_kernel_form] at h
  rw [bellmanOperator_eq_kernel_form, mulVec_sub, Pi.sub_apply]
  linarith

/-- **The error contracts geometrically.** If `V₀` is within `B` of `V^π` everywhere, then `n`
backups leave it within `γⁿ B`. -/
theorem abs_iterate_sub_value_le {V₀ : S → ℝ} {B : ℝ} (hB : ∀ s, |V₀ s - M.value π s| ≤ B)
    (n : ℕ) (s : S) :
    |(bellmanOperator M π M.discount)^[n] V₀ s - M.value π s| ≤ M.discount ^ n * B := by
  induction n generalizing s with
  | zero => simpa using hB s
  | succ n ih =>
    rw [Function.iterate_succ_apply', bellmanOperator_sub_value, abs_mul,
      abs_of_nonneg M.discount_nonneg, pow_succ']
    have step := abs_mulVec_le_of_stochastic (M.stateKernel_mem π)
      (v := (bellmanOperator M π M.discount)^[n] V₀ - M.value π) (B := M.discount ^ n * B)
      (fun s' => by simpa using ih s') s
    calc M.discount * |(M.stateKernel π *ᵥ
          ((bellmanOperator M π M.discount)^[n] V₀ - M.value π)) s|
        ≤ M.discount * (M.discount ^ n * B) := mul_le_mul_of_nonneg_left step M.discount_nonneg
      _ = M.discount * M.discount ^ n * B := by ring

/-- **The value-iteration composite converges to the value of the policy** (Introduction:
"converges efficiently to the true value function of the policy"). For every start `V₀`, the
costate of the `n`-step optic at `s` tends to `V^π(s)` of `Common.MDP`. -/
theorem tendsto_valueIteration (V₀ : S → ℝ) (s : S) :
    Tendsto (fun n => (valueIterationOptic M π n).costate V₀ s) atTop (nhds (M.value π s)) := by
  set B : ℝ := ∑ s', |V₀ s' - M.value π s'| with hBdef
  have hB : ∀ s', |V₀ s' - M.value π s'| ≤ B := fun s' =>
    single_le_sum (f := fun s'' => |V₀ s'' - M.value π s''|) (fun _ _ => abs_nonneg _)
      (mem_univ s')
  have rate : Tendsto (fun n : ℕ => M.discount ^ n * B) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
      M.discount_lt_one).mul_const B
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n => ?_) rate
  rw [Real.norm_eq_abs, costate_valueIterationOptic]
  exact abs_iterate_sub_value_le M π hB n s

/-! ### Finite-horizon value iteration -/

omit [Fintype A] in
/-- One more step of the chain moves a vector through the kernel first:
`(Kᵗ⁺¹ v)(s) = ∑ₛ' K(s, s') (Kᵗ v)(s')`. -/
theorem pow_succ_mulVec_apply (K : Matrix S S ℝ) (v : S → ℝ) (t : ℕ) (s : S) :
    (K ^ (t + 1) *ᵥ v) s = ∑ s', K s s' * (K ^ t *ᵥ v) s' := by
  rw [pow_succ', ← mulVec_mulVec]
  rfl

/-- **Finite-horizon value iteration.** Starting from `V₀ = 0`, the `n`-th backup is the expected
discounted reward of the first `n` steps, `∑_{t<n} βᵗ (Kᵗ r_π)(s)`. Each backup of the optic
composite adds one more step of look-ahead. -/
theorem bellman_iterate_zero (β : ℝ) (n : ℕ) (s : S) :
    (bellmanOperator M π β)^[n] 0 s
      = ∑ t ∈ range n, β ^ t * (M.stateKernel π ^ t *ᵥ M.stateReward π) s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    set K := M.stateKernel π
    set r := M.stateReward π
    have next : (K *ᵥ (bellmanOperator M π β)^[n] 0) s
        = ∑ t ∈ range n, β ^ t * (K ^ (t + 1) *ᵥ r) s := by
      have outer : (K *ᵥ (bellmanOperator M π β)^[n] 0) s
          = ∑ s', K s s' * (bellmanOperator M π β)^[n] 0 s' := rfl
      simp only [outer, ih, mul_sum, pow_succ_mulVec_apply]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun s' _ => by ring
    rw [Function.iterate_succ_apply', bellmanOperator_eq_kernel_form, next, sum_range_succ',
      mul_sum]
    simp only [pow_zero, one_mulVec, one_mul, pow_succ]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun t _ => by ring

/-- **Absorbed chains.** If `K ^ T r_π = 0`, then `Kᵗ r_π = 0` for every `t ≥ T`. -/
theorem pow_mulVec_stateReward_eq_zero {T : ℕ} (h : M.stateKernel π ^ T *ᵥ M.stateReward π = 0)
    {t : ℕ} (ht : T ≤ t) : M.stateKernel π ^ t *ᵥ M.stateReward π = 0 := by
  rw [show t = (t - T) + T by omega, pow_add, ← mulVec_mulVec, h, mulVec_zero]

/-- **Undiscounted value iteration reaches the episodic value.** With `β = 1`, the composite of
`n ≥ T` backups, closed by `0`, is `FiniteMDP.episodeValue` whenever the chain is absorbed after
`T` steps (`K ^ T r_π = 0`). This is the setting of text generation. -/
theorem episodeValue_eq_iterate {T : ℕ} (h : M.stateKernel π ^ T *ᵥ M.stateReward π = 0)
    {n : ℕ} (hn : T ≤ n) (s : S) :
    M.episodeValue π s = (bellmanOperator M π 1)^[n] 0 s := by
  rw [bellman_iterate_zero, FiniteMDP.episodeValue, discountedSum]
  refine (tsum_eq_sum (s := range n) fun t ht => ?_).trans ?_
  · have hT : T ≤ t := hn.trans (by simpa using ht)
    simp [pow_mulVec_stateReward_eq_zero M π h hT]
  · simp

/-! ### A concrete example -/

/-- **Sanity: one backup on the two-state chain.** On `chainMDP` under `switchPolicy`, one
backup of the zero guess gives `(0, 1)`: only state `1` pays. The hypotheses of the convergence
theorem hold here, and the values are not trivial. -/
theorem chain_backup_zero (s : Fin 2) :
    (backupOptic chainMDP switchPolicy chainMDP.discount).costate 0 s = if s = 1 then 1 else 0 := by
  rw [costate_backupOptic]
  fin_cases s <;> simp [bellmanOperator, chainMDP, switchPolicy]

/-- **Sanity: value iteration on the chain converges to `(2/3, 4/3)`.** The composite of backup
optics, closed by the zero guess, tends to the values computed by hand in `chainMDP_value`. The
two limits differ, so the theorem is not about a constant function. -/
theorem chain_valueIteration (s : Fin 2) :
    Tendsto (fun n => (valueIterationOptic chainMDP switchPolicy n).costate 0 s) atTop
      (nhds (if s = 1 then 4 / 3 else 2 / 3)) := by
  rw [← chainMDP_value]
  exact tendsto_valueIteration chainMDP switchPolicy 0 s

end LeanInterp.ValueIterationOptics
