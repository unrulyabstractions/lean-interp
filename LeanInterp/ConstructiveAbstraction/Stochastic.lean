import LeanInterp.ConstructiveAbstraction.SCM
import LeanInterp.ConstructiveAbstraction.AuditEdit

/-!
# The stochastic macro intervention of Remark 1 (Section 5)

Remark 1 describes an alternative to choosing one implementation of a macro intervention. To
implement `do(X̄ := x̄)`, draw the micro state from the observational distribution `ρ`
conditioned on `p(X) = x̄`, that is `do(X ∼ ρ_{X | p(X) = x̄})`. This "leaves the ambiguity of
implementations in their natural distribution": every micro state that reaches the target is
used, weighted by how often it occurs.

We formalize this for a discrete distribution, a `PMF`, and prove three facts.

* The stochastic intervention reaches the macro target surely: its image under `p` is the point
  mass at `x̄` (`map_stochasticIntervention`). Every micro state `x` it can draw gives a hard
  intervention `do(X := x)` that meets criterion 1 of Definition 3 (`macroTarget_of_mem_support`).
* Its weights are the observational weights, renormalized on the fiber `p(x) = x̄`
  (`stochasticIntervention_apply`, `expectation_stochasticIntervention`).
* For an outcome `Y = m(p(X)) + q(X)` with macro readout `m` and residual `q` (Section 7), the
  expected outcome under the stochastic intervention is `m(x̄)` plus the conditional mean of the
  residual given `p(X) = x̄` (`expectation_outcome_stochasticIntervention`). So the readout
  predicts the effect of the stochastic intervention exactly when the residual has zero conditional
  mean at `x̄` (`expectation_eq_readout_iff`).

The last fact is our reading of the remark's sentence "`Ā` should describe the effect of changing
the macro cause variable on the outcome averaged uniformly over choices of micro-level
implementations - this choice of `Ā` is given by setting `q` to be uncorrelated with values of
`Ā`". It differs from that sentence in two ways. The average weights each implementation by `ρ`,
as the stochastic intervention does, not uniformly. And it asks the residual to have zero
conditional mean given the macro state, which is stronger than being uncorrelated with it. Section
7 states the zero conditional mean form for the least-squares fit.

The paper calls `ρ` "the observational measure of `X`" but does not set up a measure space. We use
a discrete distribution (`PMF`). The expectation results also assume that the micro space is
finite, so that expectations are finite sums.
-/

namespace ConstructiveAbstraction

namespace Stochastic

open Finset

variable {X Xbar : Type*}

/-- The macro value `x̄` is **reachable** under `ρ`: some micro state of positive probability
aggregates to `x̄`. Conditioning on `p(X) = x̄` needs this. -/
def Reachable (ρ : PMF X) (p : X → Xbar) (xbar : Xbar) : Prop :=
  ∃ x ∈ ρ.support, p x = xbar

/-- The **stochastic macro intervention** `do(X ∼ ρ_{X | p(X) = x̄})` of Remark 1: the
observational distribution `ρ` conditioned on the fiber `p(x) = x̄`. -/
noncomputable def stochasticIntervention (ρ : PMF X) (p : X → Xbar) (xbar : Xbar)
    (h : Reachable ρ p xbar) : PMF X :=
  ρ.filter {x | p x = xbar} (by obtain ⟨x, hx, hpx⟩ := h; exact ⟨x, hpx, hx⟩)

variable {ρ : PMF X} {p : X → Xbar} {xbar : Xbar} (h : Reachable ρ p xbar)

/-- The weights of the stochastic intervention: `ρ(x) / ρ(p(X) = x̄)` on the fiber, `0` off it. -/
theorem stochasticIntervention_apply (x : X) :
    stochasticIntervention ρ p xbar h x =
      {y | p y = xbar}.indicator ρ x * (∑' y, {y | p y = xbar}.indicator ρ y)⁻¹ :=
  PMF.filter_apply _ x

/-- The stochastic intervention draws exactly the observationally possible micro states in the
fiber `p(x) = x̄`. -/
theorem support_stochasticIntervention :
    (stochasticIntervention ρ p xbar h).support = {x | p x = xbar} ∩ ρ.support :=
  PMF.support_filter _

/-- **The macro target is reached surely.** Pushed forward by `p`, the stochastic intervention is
the point mass at `x̄`. -/
theorem map_stochasticIntervention :
    (stochasticIntervention ρ p xbar h).map p = PMF.pure xbar := by
  -- The pushforward is supported on `p` of the fiber, which is `{x̄}`.
  have hsupp : ((stochasticIntervention ρ p xbar h).map p).support = {xbar} := by
    rw [PMF.support_map, support_stochasticIntervention]
    obtain ⟨x, hx, hpx⟩ := h
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, ⟨hz, _⟩, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ⟨x, ⟨hpx, hx⟩, hpx.trans hy.symm⟩⟩
  ext y
  rw [PMF.pure_apply]
  split_ifs with hy
  · rw [hy, PMF.apply_eq_one_iff, hsupp]
  · rw [PMF.apply_eq_zero_iff, hsupp]
    exact hy

/-- **Each draw is a hard intervention that meets the macro target.** For every micro state `x` the
stochastic intervention can draw, the hard intervention `do(X := x)` satisfies criterion 1 of
Definition 3 for the macro intervention `do(X̄ := x̄)`: `p ∘ do(x) = do(x̄) ∘ p`. -/
theorem macroTarget_of_mem_support {x : X} (hx : x ∈ (stochasticIntervention ρ p xbar h).support)
    (y : X) : p (doIntervention x y) = doIntervention xbar (p y) := by
  rw [support_stochasticIntervention] at hx
  exact hx.1

/-! ## Expectations -/

section Expectation

variable [Fintype X]

/-- The **expectation** of a real function `g` under a distribution `μ` on a finite space, as the
finite sum `∑ₓ μ(x) g(x)`. It equals the integral of `g` against `μ.toMeasure`; we use the sum
because every result here is a finite rearrangement. -/
noncomputable def expectation (μ : PMF X) (g : X → ℝ) : ℝ := ∑ x, (μ x).toReal * g x

/-- **Observational weights.** The expectation of `g` under the stochastic intervention is the
conditional expectation of `g` under `ρ` given `p(X) = x̄`:
`(∑_{p(x) = x̄} ρ(x) g(x)) / (∑_{p(x) = x̄} ρ(x))`. -/
theorem expectation_stochasticIntervention [DecidableEq Xbar] (g : X → ℝ) :
    expectation (stochasticIntervention ρ p xbar h) g =
      (∑ x ∈ univ.filter (p · = xbar), (ρ x).toReal * g x) /
        ∑ x ∈ univ.filter (p · = xbar), (ρ x).toReal := by
  -- Each indicator weight is `ρ(x)` on the fiber and `0` off it.
  have hind : ∀ x, ({y | p y = xbar}.indicator ρ x).toReal =
      if p x = xbar then (ρ x).toReal else 0 := fun x ↦ by
    by_cases hx : p x = xbar <;> simp [Set.indicator, hx]
  have hmass : (∑' y, {y | p y = xbar}.indicator ρ y).toReal =
      ∑ x ∈ univ.filter (p · = xbar), (ρ x).toReal := by
    rw [tsum_fintype, ENNReal.toReal_sum fun x _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top ρ x) (Set.indicator_le_self _ _ x), sum_filter]
    exact sum_congr rfl fun x _ ↦ hind x
  simp only [expectation, stochasticIntervention_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    hmass, hind, div_eq_mul_inv, sum_filter]
  rw [sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

/-- Expectation is additive in the integrand. -/
theorem expectation_add (μ : PMF X) (g g' : X → ℝ) :
    expectation μ (g + g') = expectation μ g + expectation μ g' := by
  simp only [expectation, Pi.add_apply, mul_add, sum_add_distrib]

/-- The expectation of a constant under a distribution is that constant. -/
theorem expectation_const (μ : PMF X) (c : ℝ) : expectation μ (fun _ ↦ c) = c := by
  have hsum : ∑ x, μ x = 1 := (tsum_fintype (fun x ↦ μ x)).symm.trans μ.tsum_coe
  rw [expectation, ← sum_mul, ← ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top μ x, hsum,
    ENNReal.toReal_one, one_mul]

/-- **The expected outcome under the stochastic intervention.** Write the outcome as the macro
readout plus its residual, `Y = m(p(X)) + q(X)` (Section 7). Under `do(X ∼ ρ_{X | p(X) = x̄})`,
the expected outcome is `m(x̄)` plus the expected residual, which by
`expectation_stochasticIntervention` is the conditional mean of `q` given `p(X) = x̄`. -/
theorem expectation_outcome_stochasticIntervention (Y : X → ℝ) (m : Xbar → ℝ) :
    expectation (stochasticIntervention ρ p xbar h) Y =
      m xbar + expectation (stochasticIntervention ρ p xbar h) (AuditEdit.residual Y p m) := by
  set σ := stochasticIntervention ρ p xbar h
  -- On the support of `σ`, `m(p(x)) = m(x̄)`, so `Y = m(x̄) + q` there.
  have hY : expectation σ Y = expectation σ ((fun _ ↦ m xbar) + AuditEdit.residual Y p m) := by
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ σ.support
    · have hpx : p x = xbar := ((support_stochasticIntervention h).subset hx).1
      simp only [Pi.add_apply, AuditEdit.residual, hpx, add_sub_cancel]
    · rw [(PMF.apply_eq_zero_iff σ x).mpr hx, ENNReal.toReal_zero, zero_mul, zero_mul]
  rw [hY, expectation_add, expectation_const]

/-- **When the readout predicts the stochastic intervention.** The macro readout `m` predicts the
expected outcome of `do(X ∼ ρ_{X | p(X) = x̄})` exactly when the residual `q = Y - m ∘ p` has zero
conditional mean given `p(X) = x̄`. This is the condition that Section 7 asks of the auditing
readout ("residuals `q_audit` have zero conditional mean"). -/
theorem expectation_eq_readout_iff (Y : X → ℝ) (m : Xbar → ℝ) :
    expectation (stochasticIntervention ρ p xbar h) Y = m xbar ↔
      expectation (stochasticIntervention ρ p xbar h) (AuditEdit.residual Y p m) = 0 := by
  rw [expectation_outcome_stochasticIntervention h Y m, add_eq_left]

end Expectation

/-! ## Sanity check -/

/-- An observational distribution on three micro states `0, 1, 2`, with probabilities `1/6`,
`1/3` and `1/2`. -/
noncomputable def sixthThirdHalf : PMF (Fin 3) :=
  PMF.ofFintype ![1 / 6, 1 / 3, 1 / 2] (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    -- Compare the real numbers `1/6 + 1/3 + 1/2` and `1`.
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.one_ne_top,
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num)

/-- The aggregation of the example: states `0` and `1` aggregate to `true`, state `2` to `false`. -/
def notTwo (i : Fin 3) : Bool := decide (i ≠ 2)

/-- The macro value `true` is reachable: state `0` has positive probability. -/
theorem sixthThirdHalf_reachable : Reachable sixthThirdHalf notTwo true :=
  ⟨0, by simp [sixthThirdHalf], by decide⟩

/-- **Sanity check, support.** The stochastic intervention for `do(X̄ := true)` keeps exactly the
two micro states of the fiber, `0` and `1`, and drops state `2`. So it conditions on a proper
fiber, and it is not a point mass. -/
theorem support_stochasticIntervention_sixthThirdHalf :
    (stochasticIntervention sixthThirdHalf notTwo true sixthThirdHalf_reachable).support =
      {0, 1} := by
  rw [support_stochasticIntervention]
  ext i
  fin_cases i <;> simp [sixthThirdHalf, notTwo]

/-- **Sanity check, weights.** Under the stochastic intervention state `0` has probability `1/3`:
its observational weight `1/6`, renormalized by the mass `1/2` of the fiber. A uniform choice
between the two implementations `0` and `1` would give `1/2` instead. -/
theorem expectation_stochasticIntervention_sixthThirdHalf :
    expectation (stochasticIntervention sixthThirdHalf notTwo true sixthThirdHalf_reachable)
      (fun i ↦ if i = 0 then 1 else 0) = 1 / 3 := by
  rw [expectation_stochasticIntervention]
  simp [Finset.sum_filter, Fin.sum_univ_three, sixthThirdHalf, notTwo]
  norm_num

end Stochastic

end ConstructiveAbstraction
