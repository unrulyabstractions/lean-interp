import LeanInterp.RLForLLM.PerformanceDifference

/-!
# The trust-region bound behind TRPO and PPO

TRPO and PPO improve a policy `π` by maximizing a **surrogate** that can be estimated from
samples of `π` alone. For a new policy `π'` the surrogate is

  `L_π(π') = J(π) + ∑_s ρ^π(s) ∑ₐ π'(a | s) A^π(s, a)`,

where `ρ^π(s) = ∑ₜ γᵗ Pr(sₜ = s)` is the discounted visit count of `π`. For `π > 0`, this equals
the PPO form `J(π) + ∑_{s,a} ρ^π(s, a) (π'(a | s) / π(a | s)) A^π(s, a)` with the importance
ratio `π' / π`. By the performance-difference lemma, the true gain differs from the surrogate
only through the change of visit counts:

  `J(π') - L_π(π') = ∑_s (ρ^{π'}(s) - ρ^π(s)) ∑ₐ π'(a | s) A^π(s, a)`.

If `π'` stays close to `π` the visit counts stay close, and the surrogate is accurate. The
quantitative statement of Schulman et al. (TRPO, 2015, Theorem 1) bounds the error by the square
of the distance between the policies. Write `α` for a bound on `∑ₐ |π'(a | s) - π(a | s)|` over
all states (twice the total variation distance), and `ε` for a bound on `|A^π|`. Then

  `|J(π') - L_π(π')| ≤ γ ε α² / (1 - γ)²`.

With `α = 2 α_TV`, this is the TRPO constant `4 γ ε α_TV² / (1 - γ)²`.

Main declarations:

* `visitCount`, `surrogate`, `surrogate_eq_ratio_form`.
* `value_sub_surrogate`: the exact identity above.
* `l1_pow_sub_le`: the state distributions of two close chains drift at most linearly in time.
* `l1_visitCount_sub_le`: so the visit counts differ by at most `α γ / (1 - γ)²`.
* `abs_policyAdvantage_le`: the surrogate's per-state term is at most `ε α`.
* `trust_region_bound`: the bound.
* `trust_region_sanity`: the bound holds in a two-state chain whose policies have different returns.
-/

open Finset Matrix Filter

namespace LeanInterp

section Matrices

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **A stochastic matrix does not increase the `ℓ¹` norm of a row vector.** -/
theorem l1_vecMul_le {K : Matrix S S ℝ} (hK : K ∈ rowStochastic ℝ S) (x : S → ℝ) :
    ∑ s', |(x ᵥ* K) s'| ≤ ∑ s, |x s| := by
  have entry : ∀ s', |(x ᵥ* K) s'| ≤ ∑ s, |x s| * K s s' := fun s' =>
    calc |(x ᵥ* K) s'| = |∑ s, x s * K s s'| := rfl
      _ ≤ ∑ s, |x s * K s s'| := abs_sum_le_sum_abs _ _
      _ = ∑ s, |x s| * K s s' :=
        sum_congr rfl fun s _ => by rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hK)]
  calc ∑ s', |(x ᵥ* K) s'| ≤ ∑ s', ∑ s, |x s| * K s s' := sum_le_sum fun s' _ => entry s'
    _ = ∑ s, |x s| * ∑ s', K s s' := by rw [sum_comm]; simp only [mul_sum]
    _ = ∑ s, |x s| := by simp only [sum_row_of_mem_rowStochastic hK, mul_one]

/-- A probability vector stays a probability vector under `t` steps of a stochastic matrix. -/
theorem isProbabilityVector_vecMul_pow {K : Matrix S S ℝ} (hK : K ∈ rowStochastic ℝ S)
    {μ : S → ℝ} (hμ : IsProbabilityVector μ) (t : ℕ) : IsProbabilityVector (μ ᵥ* K ^ t) := by
  have hKt : K ^ t ∈ rowStochastic ℝ S := pow_mem hK t
  refine ⟨nonneg_vecMul_of_mem_rowStochastic hKt hμ.1, ?_⟩
  have := vecMul_dotProduct_one_eq_one_rowStochastic hKt (x := μ) (by simpa [dotProduct] using hμ.2)
  simpa [dotProduct] using this

omit [DecidableEq S] in
/-- **Two chains whose rows differ by at most `α` in `ℓ¹` move a distribution by at most `α`.**
For a probability vector `ν`, `‖ν K' - ν K‖₁ ≤ α`. -/
theorem l1_vecMul_sub_le {K K' : Matrix S S ℝ} {α : ℝ}
    (hα : ∀ s, ∑ s', |K' s s' - K s s'| ≤ α) {ν : S → ℝ} (hν : IsProbabilityVector ν) :
    ∑ s', |(ν ᵥ* K') s' - (ν ᵥ* K) s'| ≤ α := by
  have entry : ∀ s', |(ν ᵥ* K') s' - (ν ᵥ* K) s'| ≤ ∑ s, ν s * |K' s s' - K s s'| := fun s' =>
    calc |(ν ᵥ* K') s' - (ν ᵥ* K) s'| = |∑ s, ν s * (K' s s' - K s s')| := by
          simp only [vecMul, dotProduct, mul_sub, sum_sub_distrib]
      _ ≤ ∑ s, |ν s * (K' s s' - K s s')| := abs_sum_le_sum_abs _ _
      _ = ∑ s, ν s * |K' s s' - K s s'| :=
        sum_congr rfl fun s _ => by rw [abs_mul, abs_of_nonneg (hν.1 s)]
  calc ∑ s', |(ν ᵥ* K') s' - (ν ᵥ* K) s'| ≤ ∑ s', ∑ s, ν s * |K' s s' - K s s'| :=
        sum_le_sum fun s' _ => entry s'
    _ = ∑ s, ν s * ∑ s', |K' s s' - K s s'| := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ s, ν s * α := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hα s) (hν.1 s)
    _ = α := by rw [← sum_mul, hν.2, one_mul]

/-- **Distributions drift at most linearly.** If the rows of `K'` and `K` differ by at most `α`,
then after `t` steps from a probability vector `μ` the two distributions differ by at most
`t α` in `ℓ¹`. -/
theorem l1_pow_sub_le {K K' : Matrix S S ℝ} (hK : K ∈ rowStochastic ℝ S)
    (hK' : K' ∈ rowStochastic ℝ S) {α : ℝ} (hα : ∀ s, ∑ s', |K' s s' - K s s'| ≤ α)
    {μ : S → ℝ} (hμ : IsProbabilityVector μ) (t : ℕ) :
    ∑ s, |(μ ᵥ* K' ^ t) s - (μ ᵥ* K ^ t) s| ≤ t * α := by
  induction t with
  | zero => simp
  | succ t ih =>
    set a := μ ᵥ* K' ^ t
    set b := μ ᵥ* K ^ t
    have hb : IsProbabilityVector b := isProbabilityVector_vecMul_pow hK hμ t
    have split : ∀ s', (μ ᵥ* K' ^ (t + 1)) s' - (μ ᵥ* K ^ (t + 1)) s'
        = ((a - b) ᵥ* K') s' + ((b ᵥ* K') s' - (b ᵥ* K) s') := fun s' => by
      rw [pow_succ, pow_succ, ← vecMul_vecMul, ← vecMul_vecMul, sub_vecMul]
      simp only [Pi.sub_apply]
      ring
    calc ∑ s', |(μ ᵥ* K' ^ (t + 1)) s' - (μ ᵥ* K ^ (t + 1)) s'|
        ≤ ∑ s', (|((a - b) ᵥ* K') s'| + |(b ᵥ* K') s' - (b ᵥ* K) s'|) :=
          sum_le_sum fun s' _ => by rw [split]; exact abs_add_le _ _
      _ = ∑ s', |((a - b) ᵥ* K') s'| + ∑ s', |(b ᵥ* K') s' - (b ᵥ* K) s'| := sum_add_distrib
      _ ≤ ∑ s, |(a - b) s| + α :=
          add_le_add (l1_vecMul_le hK' (a - b)) (l1_vecMul_sub_le hα hb)
      _ ≤ (t + 1 : ℕ) * α := by
          have : ∑ s, |(a - b) s| ≤ t * α := ih
          push_cast
          linarith

end Matrices

/-- The absolute value of a convergent series is at most the series of absolute values. -/
theorem abs_tsum_le_tsum_abs {f : ℕ → ℝ} (hf : Summable fun t => |f t|) :
    |∑' t, f t| ≤ ∑' t, |f t| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by simpa using hf)

namespace FiniteMDP

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
variable (M : FiniteMDP S A) (π π' : StationaryPolicy S A)

/-- **The discounted visit count** `ρ^π(s) = ∑ₜ γᵗ Pr(sₜ = s)` of a state, for an agent that
starts in `μ` and follows `π`. -/
noncomputable def visitCount (μ : S → ℝ) (s : S) : ℝ :=
  ∑' t : ℕ, M.discount ^ t * M.stateDistribution π μ t s

/-- **The TRPO/PPO surrogate** `L_π(π') = J(π) + ∑_s ρ^π(s) ∑ₐ π'(a | s) A^π(s, a)`. It uses the
visit counts of the old policy `π`, so it can be estimated from samples of `π`. -/
noncomputable def surrogate (μ : S → ℝ) : ℝ :=
  M.expectedReturn π μ + ∑ s, M.visitCount π μ s * M.policyAdvantage π π' s

/-- The occupancy measure is the visit count times the action probability. -/
theorem occupancy_eq_prob_mul_visitCount (μ : S → ℝ) (s : S) (a : A) :
    M.occupancy π μ s a = π.prob s a * M.visitCount π μ s := rfl

/-- **The surrogate in PPO form.** For a policy `π` with all action probabilities positive,
`L_π(π') = J(π) + ∑_{s,a} ρ^π(s, a) (π'(a | s) / π(a | s)) A^π(s, a)`: the old occupancy measure,
an importance ratio, and the old advantage. -/
theorem surrogate_eq_ratio_form (hπ : ∀ s a, 0 < π.prob s a) (μ : S → ℝ) :
    M.surrogate π π' μ = M.expectedReturn π μ
      + ∑ s, ∑ a, M.occupancy π μ s a * (π'.prob s a / π.prob s a) * M.advantage π s a := by
  unfold surrogate
  congr 1
  refine sum_congr rfl fun s _ => ?_
  unfold policyAdvantage
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [occupancy_eq_prob_mul_visitCount]
  field_simp [(hπ s a).ne']

/-- **The exact gap between a policy's gain and its surrogate.** With `ρ' = ρ^{π'}` and
`ρ = ρ^π`, `J(π') - L_π(π') = ∑_s (ρ'(s) - ρ(s)) ∑ₐ π'(a | s) A^π(s, a)`. It follows from the
performance-difference lemma. The gap is small when the visit counts of the two policies are
close. -/
theorem value_sub_surrogate {μ : S → ℝ} (hμ : IsProbabilityVector μ) :
    M.expectedReturn π' μ - M.surrogate π π' μ
      = ∑ s, (M.visitCount π' μ s - M.visitCount π μ s) * M.policyAdvantage π π' s := by
  have pd := M.performance_difference π π' hμ
  have per_state : ∀ s, ∑ a, M.occupancy π' μ s a * M.advantage π s a
      = M.visitCount π' μ s * M.policyAdvantage π π' s := fun s => by
    unfold policyAdvantage
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [occupancy_eq_prob_mul_visitCount]; ring
  simp only [per_state] at pd
  unfold surrogate
  simp only [sub_mul, sum_sub_distrib]
  linarith

/-! ### The bound -/

variable {α ε : ℝ}

omit [DecidableEq S] in
/-- **Close policies have close state kernels.** If `∑ₐ |π'(a | s) - π(a | s)| ≤ α` in every
state, the rows of the two state kernels differ by at most `α` in `ℓ¹`. -/
theorem stateKernel_row_sub_le (hα : ∀ s, ∑ a, |π'.prob s a - π.prob s a| ≤ α) (s : S) :
    ∑ s', |M.stateKernel π' s s' - M.stateKernel π s s'| ≤ α := by
  have entry : ∀ s', |M.stateKernel π' s s' - M.stateKernel π s s'|
      ≤ ∑ a, |π'.prob s a - π.prob s a| * M.trans s a s' := fun s' =>
    calc |M.stateKernel π' s s' - M.stateKernel π s s'|
        = |∑ a, (π'.prob s a - π.prob s a) * M.trans s a s'| := by
          simp only [stateKernel, sub_mul, sum_sub_distrib]
      _ ≤ ∑ a, |(π'.prob s a - π.prob s a) * M.trans s a s'| := abs_sum_le_sum_abs _ _
      _ = ∑ a, |π'.prob s a - π.prob s a| * M.trans s a s' :=
        sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (M.trans_nonneg s a s')]
  calc ∑ s', |M.stateKernel π' s s' - M.stateKernel π s s'|
      ≤ ∑ s', ∑ a, |π'.prob s a - π.prob s a| * M.trans s a s' := sum_le_sum fun s' _ => entry s'
    _ = ∑ a, |π'.prob s a - π.prob s a| * ∑ s', M.trans s a s' := by
        rw [sum_comm]; simp only [mul_sum]
    _ = ∑ a, |π'.prob s a - π.prob s a| := by simp only [M.trans_sum, mul_one]
    _ ≤ α := hα s

/-- **The average advantage is small when the policies are close.** If `|A^π| ≤ ε` and
`∑ₐ |π'(a | s) - π(a | s)| ≤ α`, then `|δ(s)| ≤ ε α`. The policy `π` has zero average advantage
against itself, so `δ(s) = ∑ₐ (π' - π)(a | s) A^π(s, a)`. -/
theorem abs_policyAdvantage_le (hε : ∀ s a, |M.advantage π s a| ≤ ε)
    (hα : ∀ s, ∑ a, |π'.prob s a - π.prob s a| ≤ α) (hε₀ : 0 ≤ ε) (s : S) :
    |M.policyAdvantage π π' s| ≤ ε * α := by
  have shift : M.policyAdvantage π π' s
      = ∑ a, (π'.prob s a - π.prob s a) * M.advantage π s a := by
    have := M.sum_advantage_self π s
    unfold policyAdvantage
    simp only [sub_mul, sum_sub_distrib, this, sub_zero]
  rw [shift]
  calc |∑ a, (π'.prob s a - π.prob s a) * M.advantage π s a|
      ≤ ∑ a, |(π'.prob s a - π.prob s a) * M.advantage π s a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |π'.prob s a - π.prob s a| * ε :=
        sum_le_sum fun a _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hε s a) (abs_nonneg _)
    _ = (∑ a, |π'.prob s a - π.prob s a|) * ε := by rw [sum_mul]
    _ ≤ α * ε := mul_le_mul_of_nonneg_right (hα s) hε₀
    _ = ε * α := mul_comm _ _

/-- **The visit counts of close policies are close.** The `ℓ¹` distance between `ρ^{π'}` and
`ρ^π` is at most `α γ / (1 - γ)²`. The distributions at time `t` differ by at most `t α`
(`l1_pow_sub_le`), and `∑ₜ t γᵗ = γ / (1 - γ)²`. -/
theorem l1_visitCount_sub_le {μ : S → ℝ} (hμ : IsProbabilityVector μ)
    (hα : ∀ s, ∑ a, |π'.prob s a - π.prob s a| ≤ α) :
    ∑ s, |M.visitCount π' μ s - M.visitCount π μ s|
      ≤ α * (M.discount / (1 - M.discount) ^ 2) := by
  have hγ₀ := M.discount_nonneg
  have hγ₁ := M.discount_lt_one
  have hnorm : ‖M.discount‖ < 1 := by rwa [Real.norm_of_nonneg hγ₀]
  have drift : ∀ t : ℕ, ∑ s, |M.stateDistribution π' μ t s - M.stateDistribution π μ t s|
      ≤ t * α := fun t =>
    l1_pow_sub_le (M.stateKernel_mem π) (M.stateKernel_mem π')
      (fun s => M.stateKernel_row_sub_le π π' hα s) hμ t
  have summ_geo : Summable fun t : ℕ => (t : ℝ) * M.discount ^ t := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have term_le : ∀ (s : S) (t : ℕ),
      |M.discount ^ t * (M.stateDistribution π' μ t s - M.stateDistribution π μ t s)|
        ≤ α * ((t : ℝ) * M.discount ^ t) := fun s t => by
    have single := single_le_sum (f := fun s => |M.stateDistribution π' μ t s
      - M.stateDistribution π μ t s|) (fun _ _ => abs_nonneg _) (mem_univ s)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    nlinarith [drift t, pow_nonneg hγ₀ t]
  have summ_term : ∀ s, Summable fun t : ℕ => |M.discount ^ t * (M.stateDistribution π' μ t s
      - M.stateDistribution π μ t s)| := fun s =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (term_le s) (summ_geo.mul_left α)
  have diff : ∀ s, M.visitCount π' μ s - M.visitCount π μ s
      = ∑' t : ℕ, M.discount ^ t
          * (M.stateDistribution π' μ t s - M.stateDistribution π μ t s) := by
    intro s
    unfold visitCount
    rw [← (M.summable_visits π' hμ s).tsum_sub (M.summable_visits π hμ s)]
    exact tsum_congr fun t => by ring
  have step_one : ∀ s, |M.visitCount π' μ s - M.visitCount π μ s|
      ≤ ∑' t : ℕ, |M.discount ^ t
          * (M.stateDistribution π' μ t s - M.stateDistribution π μ t s)| := fun s => by
    rw [diff s]
    exact abs_tsum_le_tsum_abs (summ_term s)
  have step_two : ∀ t : ℕ, ∑ s, |M.discount ^ t * (M.stateDistribution π' μ t s
      - M.stateDistribution π μ t s)| ≤ α * ((t : ℝ) * M.discount ^ t) := fun t =>
    calc ∑ s, |M.discount ^ t * (M.stateDistribution π' μ t s - M.stateDistribution π μ t s)|
        = M.discount ^ t * ∑ s, |M.stateDistribution π' μ t s - M.stateDistribution π μ t s| := by
          rw [mul_sum]
          exact sum_congr rfl fun s _ => by rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
      _ ≤ M.discount ^ t * (t * α) := mul_le_mul_of_nonneg_left (drift t) (pow_nonneg hγ₀ t)
      _ = α * ((t : ℝ) * M.discount ^ t) := by ring
  calc ∑ s, |M.visitCount π' μ s - M.visitCount π μ s|
      ≤ ∑ s, ∑' t : ℕ, |M.discount ^ t * (M.stateDistribution π' μ t s
          - M.stateDistribution π μ t s)| := sum_le_sum fun s _ => step_one s
    _ = ∑' t : ℕ, ∑ s, |M.discount ^ t * (M.stateDistribution π' μ t s
          - M.stateDistribution π μ t s)| :=
        (Summable.tsum_finsetSum fun s _ => summ_term s).symm
    _ ≤ ∑' t : ℕ, α * ((t : ℝ) * M.discount ^ t) :=
        Summable.tsum_le_tsum step_two (summable_sum fun s _ => summ_term s)
          (summ_geo.mul_left α)
    _ = α * (M.discount / (1 - M.discount) ^ 2) := by
        rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hnorm]

/-- **The trust-region bound** (Schulman et al., TRPO, 2015, Theorem 1; cf. Achiam et al.). If
the advantages of `π` are at most `ε` in absolute value and `π'` differs from `π` by at most `α`
in `ℓ¹` in every state, then
`|J(π') - L_π(π')| ≤ γ ε α² / (1 - γ)²`.
A policy that improves the surrogate by more than this amount improves the true return. -/
theorem trust_region_bound {μ : S → ℝ} (hμ : IsProbabilityVector μ)
    (hε : ∀ s a, |M.advantage π s a| ≤ ε) (hα : ∀ s, ∑ a, |π'.prob s a - π.prob s a| ≤ α)
    (hε₀ : 0 ≤ ε) :
    |M.expectedReturn π' μ - M.surrogate π π' μ|
      ≤ M.discount * ε * α ^ 2 / (1 - M.discount) ^ 2 := by
  rw [M.value_sub_surrogate π π' hμ]
  have hδ := M.abs_policyAdvantage_le π π' hε hα hε₀
  have hl1 := M.l1_visitCount_sub_le π π' hμ hα
  have := hμ.nonempty
  have hεα : 0 ≤ ε * α := le_trans (abs_nonneg _) (hδ (Classical.arbitrary S))
  calc |∑ s, (M.visitCount π' μ s - M.visitCount π μ s) * M.policyAdvantage π π' s|
      ≤ ∑ s, |(M.visitCount π' μ s - M.visitCount π μ s) * M.policyAdvantage π π' s| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, |M.visitCount π' μ s - M.visitCount π μ s| * (ε * α) :=
        sum_le_sum fun s _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hδ s) (abs_nonneg _)
    _ = (∑ s, |M.visitCount π' μ s - M.visitCount π μ s|) * (ε * α) := by rw [sum_mul]
    _ ≤ α * (M.discount / (1 - M.discount) ^ 2) * (ε * α) :=
        mul_le_mul_of_nonneg_right hl1 hεα
    _ = M.discount * ε * α ^ 2 / (1 - M.discount) ^ 2 := by ring

/-! ### Sanity instance -/

/-- In `chainMDP`, the advantages of the staying policy are `0`, `1`, `-1`, `0`: all at most `1`.
Moving from state `0` to state `1` is worth `1` more than staying put, and the reverse is worth
`1` less. -/
theorem chainMDP_advantage_stay_le (s a : Fin 2) : |chainMDP.advantage stayPolicy s a| ≤ 1 := by
  simp only [advantage, qValue, chainMDP_value_stay, Fin.sum_univ_two]
  fin_cases s <;> fin_cases a <;> simp [chainMDP] <;> norm_num

/-- **Sanity check for the trust-region bound.** The staying and switching policies of `chainMDP`
differ by `2` in `ℓ¹` in every state, the advantages of the staying policy are at most `1`, and
the discount is `1/2`. All hypotheses hold, and the policies have different returns from state
`0`, namely `0` and `2/3`. The bound says that the surrogate is off by at most
`γ ε α² / (1 - γ)² = 8`. -/
theorem trust_region_sanity :
    chainMDP.expectedReturn switchPolicy startAtZero
        - chainMDP.expectedReturn stayPolicy startAtZero = 2 / 3 ∧
    |chainMDP.expectedReturn switchPolicy startAtZero
        - chainMDP.surrogate stayPolicy switchPolicy startAtZero| ≤ 8 := by
  refine ⟨performance_difference_sanity.1, ?_⟩
  have hα : ∀ s, ∑ a, |switchPolicy.prob s a - stayPolicy.prob s a| ≤ 2 := fun s => by
    fin_cases s <;> simp [switchPolicy, stayPolicy, Fin.sum_univ_two] <;> norm_num
  have := chainMDP.trust_region_bound stayPolicy switchPolicy startAtZero_isProbabilityVector
    chainMDP_advantage_stay_le hα (by norm_num : (0 : ℝ) ≤ 1)
  refine this.trans (le_of_eq ?_)
  simp [chainMDP]
  norm_num

end FiniteMDP

end LeanInterp
