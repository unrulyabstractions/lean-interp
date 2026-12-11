import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Discounted sums along a stochastic matrix

This file is the analytic engine behind `Common.MDP`. Fix a finite set of states `S`, a
row-stochastic matrix `K` (one step of a Markov chain) and a discount `γ ∈ [0, 1)`. For a reward
vector `v : S → ℝ`, the **discounted sum** is
`∑ₜ γᵗ (Kᵗ v)`. Entry `s` is the expected discounted total reward of the chain started at `s`.

We show that the series converges, that it solves the fixed-point equation `w = v + γ K w`, and
that this equation has no other solution. We also bound the distribution of the chain at time
`t`, which is needed to define the visitation measure.

Main declarations:

* `discountedSum`: the series `∑ₜ γᵗ Kᵗ v`.
* `summable_discounted_term`: the series converges.
* `discountedSum_eq`: it satisfies `w = v + γ K w`.
* `summable_of_pow_mulVec_eq_zero`: an absorbed chain gives a finite sum, for any `γ`.
* `eq_discountedSum_of_fixedPoint`: any solution of that equation is the series.
-/

open Matrix Finset Filter

namespace LeanInterp

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- One step of a stochastic matrix never increases a bound on the entries of a vector: an
average of numbers of size at most `B` has size at most `B`. -/
theorem abs_mulVec_le_of_stochastic {K : Matrix S S ℝ} (hK : K ∈ rowStochastic ℝ S)
    {v : S → ℝ} {B : ℝ} (hv : ∀ s, |v s| ≤ B) (s : S) : |(K *ᵥ v) s| ≤ B := by
  have entry : ∀ s', |K s s' * v s'| ≤ K s s' * B := fun s' => by
    rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hK)]
    exact mul_le_mul_of_nonneg_left (hv s') (nonneg_of_mem_rowStochastic hK)
  calc |(K *ᵥ v) s| = |∑ s', K s s' * v s'| := rfl
    _ ≤ ∑ s', |K s s' * v s'| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s', K s s' * B := sum_le_sum fun s' _ => entry s'
    _ = B := by rw [← sum_mul, sum_row_of_mem_rowStochastic hK, one_mul]

/-- The bound survives any number of steps: `|(Kᵗ v)(s)| ≤ B` whenever `|v(s)| ≤ B`. -/
theorem abs_pow_mulVec_le {K : Matrix S S ℝ} (hK : K ∈ rowStochastic ℝ S) {v : S → ℝ} {B : ℝ}
    (hv : ∀ s, |v s| ≤ B) (t : ℕ) (s : S) : |(K ^ t *ᵥ v) s| ≤ B := by
  induction t generalizing s with
  | zero => simpa using hv s
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact abs_mulVec_le_of_stochastic hK ih s

/-- **The discounted sum** `∑ₜ γᵗ (Kᵗ v)(s)`. If `K` is one step of a Markov chain and `v` is a
reward per state, this is the expected discounted reward collected from `s`. -/
noncomputable def discountedSum (γ : ℝ) (K : Matrix S S ℝ) (v : S → ℝ) (s : S) : ℝ :=
  ∑' t : ℕ, γ ^ t * (K ^ t *ᵥ v) s

/-- A series of terms bounded by `γᵗ B` with `0 ≤ γ < 1` converges. -/
theorem summable_of_geometric_bound {γ B : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {f : ℕ → ℝ}
    (hf : ∀ t, |f t| ≤ γ ^ t * B) : Summable f :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right B) hf

/-- **The discounted series converges.** Its `t`-th term is bounded by `γᵗ B`. -/
theorem summable_discounted_term {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {K : Matrix S S ℝ}
    (hK : K ∈ rowStochastic ℝ S) {v : S → ℝ} {B : ℝ} (hv : ∀ s, |v s| ≤ B) (s : S) :
    Summable fun t : ℕ => γ ^ t * (K ^ t *ᵥ v) s := by
  refine summable_of_geometric_bound (B := B) hγ₀ hγ₁ fun t => ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  exact mul_le_mul_of_nonneg_left (abs_pow_mulVec_le hK hv t s) (pow_nonneg hγ₀ t)

/-- **The fixed-point equation, from convergence alone.** If the series converges at every
state, then it satisfies `w = v + γ K w`: collect the reward now, then discount the expected
value one step later. This version needs no bound `γ < 1`: it also covers an undiscounted sum
that is finite because the chain is absorbed. -/
theorem discountedSum_eq_of_summable {γ : ℝ} {K : Matrix S S ℝ} {v : S → ℝ}
    (summ : ∀ s, Summable fun t : ℕ => γ ^ t * (K ^ t *ᵥ v) s) (s : S) :
    discountedSum γ K v s = v s + γ * (K *ᵥ discountedSum γ K v) s := by
  have step : ∀ t : ℕ, γ ^ (t + 1) * (K ^ (t + 1) *ᵥ v) s
      = γ * ∑ s', K s s' * (γ ^ t * (K ^ t *ᵥ v) s') := fun t => by
    rw [pow_succ' K t, ← mulVec_mulVec, pow_succ' γ t]
    simp only [mulVec, dotProduct]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s' _ => ?_
    ring
  have swap : ∑' t : ℕ, ∑ s', K s s' * (γ ^ t * (K ^ t *ᵥ v) s')
      = ∑ s', K s s' * discountedSum γ K v s' := by
    have := Summable.tsum_finsetSum (s := univ)
      (f := fun s' t => K s s' * (γ ^ t * (K ^ t *ᵥ v) s')) fun s' _ => (summ s').mul_left (K s s')
    rw [this]
    exact sum_congr rfl fun s' _ => tsum_mul_left
  unfold discountedSum
  rw [(summ s).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, pow_zero, Matrix.one_mulVec, step]
  rw [tsum_mul_left, swap]
  rfl

/-- **The fixed-point equation.** The discounted sum satisfies `w = v + γ K w`. -/
theorem discountedSum_eq {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {K : Matrix S S ℝ}
    (hK : K ∈ rowStochastic ℝ S) {v : S → ℝ} {B : ℝ} (hv : ∀ s, |v s| ≤ B) (s : S) :
    discountedSum γ K v s = v s + γ * (K *ᵥ discountedSum γ K v) s :=
  discountedSum_eq_of_summable (summable_discounted_term hγ₀ hγ₁ hK hv) s

/-- **A chain that is absorbed gives a finite sum.** If `K ^ T v = 0`, then `Kᵗ v = 0` for
`t ≥ T`, so the series has finitely many nonzero terms and converges for every `γ`. -/
theorem summable_of_pow_mulVec_eq_zero (γ : ℝ) {K : Matrix S S ℝ} {v : S → ℝ} {T : ℕ}
    (h : K ^ T *ᵥ v = 0) (s : S) :
    Summable fun t : ℕ => γ ^ t * (K ^ t *ᵥ v) s := by
  refine summable_of_ne_finset_zero (s := range T) fun t ht => ?_
  have hT : T ≤ t := by simpa using ht
  have : K ^ t *ᵥ v = 0 := by
    rw [show t = (t - T) + T by omega, pow_add, ← mulVec_mulVec, h, mulVec_zero]
  simp [this]

/-- **Uniqueness.** A vector `w` with `w = v + γ K w` is the discounted sum. The difference of
two solutions `d` satisfies `d = γ K d`, hence `d = γᵗ Kᵗ d`, which tends to `0`. -/
theorem eq_discountedSum_of_fixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {K : Matrix S S ℝ} (hK : K ∈ rowStochastic ℝ S) {v : S → ℝ} {B : ℝ}
    (hv : ∀ s, |v s| ≤ B) {w : S → ℝ} (hw : ∀ s, w s = v s + γ * (K *ᵥ w) s) (s : S) :
    w s = discountedSum γ K v s := by
  set d : S → ℝ := fun s => w s - discountedSum γ K v s with hd
  have hd_step : ∀ s, d s = γ * (K *ᵥ d) s := fun s => by
    have split : (K *ᵥ d) s = (K *ᵥ w) s - (K *ᵥ discountedSum γ K v) s := by
      have : d = w - discountedSum γ K v := rfl
      rw [this, Matrix.mulVec_sub]
      rfl
    have h₁ := hw s
    have h₂ := discountedSum_eq hγ₀ hγ₁ hK hv s
    rw [split]
    simp only [hd]
    linarith
  have bound : ∀ t : ℕ, ∀ s, |d s| ≤ γ ^ t * ∑ s', |d s'| := by
    intro t
    induction t with
    | zero =>
      intro s
      have := single_le_sum (f := fun s' => |d s'|) (fun _ _ => abs_nonneg _) (mem_univ s)
      simpa using this
    | succ t ih =>
      intro s
      rw [hd_step s, abs_mul, abs_of_nonneg hγ₀, pow_succ']
      have := abs_mulVec_le_of_stochastic hK ih s
      calc γ * |(K *ᵥ d) s| ≤ γ * (γ ^ t * ∑ s', |d s'|) :=
            mul_le_mul_of_nonneg_left this hγ₀
        _ = γ * γ ^ t * ∑ s', |d s'| := by ring
  have limit : Tendsto (fun t : ℕ => γ ^ t * ∑ s', |d s'|) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const (∑ s', |d s'|)
  have zero : |d s| ≤ 0 := ge_of_tendsto' limit fun t => bound t s
  have : d s = 0 := abs_nonpos_iff.1 zero
  simpa [hd, sub_eq_zero] using this

end LeanInterp
