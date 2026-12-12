import LeanInterp.ModelCollapse.TwoPoint
import LeanInterp.ModelCollapse.GaussianMoments

/-!
# The distance to the original law: bounded in mean, unbounded in mean square

Shumailov et al., *The Curse of Recursion* (arXiv 2305.17493v3), end of Section 4, and the
words after Theorem 3.1 of the Nature 2024 version.

A model `s : TwoPointModel` is a pair `(μ, σ)`, written `(s.1, s.2)` in the code: the law with
mass `1/2` at `μ - σ` and at `μ + σ`. The code allows `σ < 0` and uses `|σ|`, since `(μ, σ)` and
`(μ, -σ)` are the same law. `twoPointExpect k f s₀` is the expected value of `f` after `k`
generations of `TwoPoint.lean` from the start `s₀ = (μ₀, σ₀)`.

The paper measures the error of generation `n` by the risk
`R = ‖μₙ - μ‖² + ‖σₙ - σ‖²` (`twoPointRisk`). For two Gaussians `R` is the squared
Wasserstein-2 distance. For two two-point laws `R` is the cost of the coupling that matches the
lower atoms and the upper atoms (`twoPointCouplingCost_eq`). The Wasserstein-2 distance is the
least such cost over all couplings, so informally `√R` bounds it from above
(`twoPointDistance`). We do not define the Wasserstein distance in Lean.

The arXiv text concludes that "the average distance of n'th generation from the original grows
and can become infinite in the limit". The Nature text reads Theorem 3.1 as "the nth generation
approximation diverge[s] arbitrarily far from the original one". In the two-point chain, which
meets the assumptions of Section 4.3 with `M = 2` and no extra noise:

* the mean risk diverges, `E[R_k] = σ₀² (k/2 + 2 - 2 (√2/2)^k)` (`twoPoint_risk_eq`,
  `tendsto_twoPoint_risk`), as Eq. 4 and Eq. 15 say;
* the mean distance stays bounded, `E[√R_k] ≤ (3 + √2/2) σ₀` at every generation
  (`twoPoint_distance_le`);
* the model is a delta function from some generation on, with probability tending to `1`
  (`twoPoint_notCollapsed`), and a delta function never moves (`twoPointStep_delta`). Informally,
  the distance then stops changing.

Informally, the divergence is a divergence of the mean square, carried by rare runs whose
variance doubles again and again. `twoPoint_distance_bounded_risk_unbounded` states both halves.
For every chain with the moments of `FitMoments`, the mean absolute error of the fitted mean is
bounded while its mean square diverges (`FitMoments.absErr_bounded_meanSqErr_unbounded`). The
two-point chain has these moments (`twoPointMoments`).
-/

namespace LeanInterp.ModelCollapse

open Finset Filter Topology

/-- **The risk of Eq. 4** between the original model `s₀` and the model `s`:
`(μ - μ₀)² + (|σ| - |σ₀|)²`. -/
def twoPointRisk (s₀ s : TwoPointModel) : ℝ := (s.1 - s₀.1) ^ 2 + (|s.2| - |s₀.2|) ^ 2

/-- **The cost of the monotone coupling** of two two-point laws: mass `1/2` moves from
`μ - |σ|` to `μ₀ - |σ₀|` and mass `1/2` from `μ + |σ|` to `μ₀ + |σ₀|`. The squared
Wasserstein-2 distance is the least cost over all couplings, so it is at most this cost. -/
noncomputable def twoPointCouplingCost (s₀ s : TwoPointModel) : ℝ :=
  1 / 2 * ((s.1 - |s.2|) - (s₀.1 - |s₀.2|)) ^ 2 + 1 / 2 * ((s.1 + |s.2|) - (s₀.1 + |s₀.2|)) ^ 2

/-- **The coupling cost is the risk.** Informally, `W₂² ≤ R` for two-point laws follows. -/
theorem twoPointCouplingCost_eq (s₀ s : TwoPointModel) :
    twoPointCouplingCost s₀ s = twoPointRisk s₀ s := by
  simp only [twoPointCouplingCost, twoPointRisk]
  ring

/-- **The distance** `√R`. Informally, it bounds the Wasserstein-2 distance between the two
two-point laws from above (`twoPointCouplingCost_eq`). -/
noncomputable def twoPointDistance (s₀ s : TwoPointModel) : ℝ := Real.sqrt (twoPointRisk s₀ s)

/-- The factor `√2/2` lies in `(0, 1)`. -/
theorem sqrt_two_div_two_mem : 0 < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The powers of `√2/2` are at most `1`. -/
theorem sqrt_two_div_two_pow_le_one (k : ℕ) : (Real.sqrt 2 / 2) ^ k ≤ 1 :=
  pow_le_one₀ sqrt_two_div_two_mem.1.le sqrt_two_div_two_mem.2.le

/-- **The mean risk in closed form**: from `s₀ = (μ₀, σ₀)`,
`E[R_k] = σ₀² (k/2 + 2 - 2 (√2/2)^k)`. -/
theorem twoPoint_risk_eq (k : ℕ) (s₀ : TwoPointModel) :
    twoPointExpect k (twoPointRisk s₀) s₀ =
      s₀.2 ^ 2 * (k / 2 + 2 - 2 * (Real.sqrt 2 / 2) ^ k) := by
  have hsplit : twoPointRisk s₀ = fun s => (s.1 - s₀.1) ^ 2 +
      (s.2 ^ 2 + ((-2 * |s₀.2|) * |s.2| + s₀.2 ^ 2)) := by
    funext s
    have hsq : (|s.2| - |s₀.2|) ^ 2 = s.2 ^ 2 - 2 * |s₀.2| * |s.2| + s₀.2 ^ 2 := by
      rw [sub_sq, sq_abs, sq_abs]
      ring
    simp only [twoPointRisk, hsq]
    ring
  rw [hsplit, twoPointExpect_add, twoPointExpect_add, twoPointExpect_add,
    twoPointExpect_const_mul, twoPointExpect_const]
  simp only [twoPoint_meanSqErr, twoPoint_var, twoPoint_sd, sub_self]
  have habs : |s₀.2| * |s₀.2| = s₀.2 ^ 2 := by rw [← sq, sq_abs]
  linear_combination (-2 * (Real.sqrt 2 / 2) ^ k) * habs

/-- **The mean risk diverges** (Eq. 4 and Eq. 15): `E[R_k] → ∞` from every `σ₀ ≠ 0`. -/
theorem tendsto_twoPoint_risk {s₀ : TwoPointModel} (hs : s₀.2 ≠ 0) :
    Tendsto (fun k => twoPointExpect k (twoPointRisk s₀) s₀) atTop atTop := by
  have hpos : 0 < s₀.2 ^ 2 := by positivity
  have hle : ∀ k : ℕ, s₀.2 ^ 2 / 2 * k ≤ twoPointExpect k (twoPointRisk s₀) s₀ := fun k => by
    rw [twoPoint_risk_eq]
    have hc : (Real.sqrt 2 / 2) ^ k ≤ 1 := sqrt_two_div_two_pow_le_one k
    nlinarith
  exact tendsto_atTop_mono hle
    (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)

/-- The distance is at most `|μ - μ₀| + |σ| + |σ₀|`. -/
theorem twoPointDistance_le (s₀ s : TwoPointModel) :
    twoPointDistance s₀ s ≤ |s.1 - s₀.1| + |s.2| + |s₀.2| := by
  have hnn : 0 ≤ |s.1 - s₀.1| + |s.2| + |s₀.2| := by positivity
  have hdiff : |(|s.2| - |s₀.2|)| ≤ |s.2| + |s₀.2| := by
    rw [abs_le]
    constructor <;> linarith [abs_nonneg s.2, abs_nonneg s₀.2]
  rw [twoPointDistance, Real.sqrt_le_left hnn, twoPointRisk]
  have h1 : (s.1 - s₀.1) ^ 2 = |s.1 - s₀.1| ^ 2 := (sq_abs _).symm
  have h2 : (|s.2| - |s₀.2|) ^ 2 = |(|s.2| - |s₀.2|)| ^ 2 := (sq_abs _).symm
  rw [h1, h2]
  nlinarith [abs_nonneg (s.1 - s₀.1), abs_nonneg (|s.2| - |s₀.2|)]

/-- **The mean distance stays bounded**: `E[√R_k] ≤ (3 + √2/2) |σ₀|` at every generation `k`.
The constant adds three bounds: `E|μ_k - μ₀| ≤ (1 + √2/2)|σ₀|` (`twoPoint_absErr_le`),
`E|σ_k| ≤ |σ₀|` (`twoPoint_sd`), and the term `|σ₀|` of `twoPointDistance_le`. -/
theorem twoPoint_distance_le (k : ℕ) (s₀ : TwoPointModel) :
    twoPointExpect k (twoPointDistance s₀) s₀ ≤ (3 + Real.sqrt 2 / 2) * |s₀.2| := by
  have hmono := twoPointExpect_mono k (twoPointDistance_le s₀) s₀
  rw [twoPointExpect_add, twoPointExpect_add, twoPointExpect_const] at hmono
  have hmean := twoPoint_absErr_le s₀.1 k s₀
  have hsd := twoPoint_sd k s₀
  have hc : (Real.sqrt 2 / 2) ^ k ≤ 1 := sqrt_two_div_two_pow_le_one k
  have hsdle : (Real.sqrt 2 / 2) ^ k * |s₀.2| ≤ |s₀.2| :=
    mul_le_of_le_one_left (abs_nonneg _) hc
  simp only [sub_self, abs_zero, zero_add, absErrConst] at hmean
  -- `hmono`: `E[√R_k] ≤ E|μ_k - μ₀| + E|σ_k| + |σ₀|`, after beta reduction.
  simp only at hmono
  linarith

/-- **Bounded in mean, unbounded in mean square** (end of Section 4). From `σ₀ ≠ 0` the mean
distance to the original law stays below `(3 + √2/2) |σ₀|`, while the mean risk tends to
infinity. The chain meets the assumptions of Section 4.3 with `M = 2` and no extra noise
(`twoPoint_hypotheses`). The paper's "average distance ... can become infinite" holds for the
mean squared distance and fails for the mean distance. -/
theorem twoPoint_distance_bounded_risk_unbounded {s₀ : TwoPointModel} (hs : s₀.2 ≠ 0) :
    (∀ k, twoPointExpect k (twoPointDistance s₀) s₀ ≤ (3 + Real.sqrt 2 / 2) * |s₀.2|) ∧
      Tendsto (fun k => twoPointExpect k (twoPointRisk s₀) s₀) atTop atTop :=
  ⟨fun k => twoPoint_distance_le k s₀, tendsto_twoPoint_risk hs⟩

/-! ### The two-point chain has the moments of `FitMoments` -/

/-- One step raises `|μ - a|` by at most `|σ|/√2` on average. -/
theorem twoPointStep_abs_le (a : ℝ) (s : TwoPointModel) :
    twoPointStep (fun s => |s.1 - a|) s ≤ |s.1 - a| + 1 / Real.sqrt 2 * |s.2| := by
  rw [twoPointStep_eq]
  have h1 : |s.1 - s.2 - a| ≤ |s.1 - a| + |s.2| := by
    rw [show s.1 - s.2 - a = (s.1 - a) + -s.2 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have h2 : |s.1 + s.2 - a| ≤ |s.1 - a| + |s.2| := by
    rw [show s.1 + s.2 - a = (s.1 - a) + s.2 by ring]
    exact abs_add_le _ _
  have hhalf : 1 / 2 ≤ 1 / Real.sqrt 2 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hσ := abs_nonneg s.2
  nlinarith

/-- **The two-point chain as a `FitMoments`**: `σ = |σ₀| > 0`, two samples per generation, and
the factor `√2/2`. Every field is a moment of the chain from `s₀`. This shows that the
hypotheses of `FitMoments` hold in an actual fit-and-sample chain. -/
noncomputable def twoPointMoments (s₀ : TwoPointModel) (hs : s₀.2 ≠ 0) : FitMoments where
  sigma := |s₀.2|
  size := fun _ => 2
  sdFactor := fun _ => Real.sqrt 2 / 2
  meanSqErr := fun k => twoPointExpect k (fun s => (s.1 - s₀.1) ^ 2) s₀
  varMean := fun k => twoPointExpect k (fun s => s.2 ^ 2) s₀
  sdMean := fun k => twoPointExpect k (fun s => |s.2|) s₀
  absErr := fun k => twoPointExpect k (fun s => |s.1 - s₀.1|) s₀
  sigma_pos := abs_pos.2 hs
  two_le_size := fun _ => le_rfl
  sdFactor_pos := fun _ => sqrt_two_div_two_mem.1
  sdFactor_lt_one := fun _ => sqrt_two_div_two_mem.2
  meanSqErr_zero := by simp
  varMean_zero := by simp
  sdMean_zero := rfl
  absErr_zero := by simp
  meanSqErr_succ := fun i => by
    simp only [twoPoint_meanSqErr, twoPoint_var, sub_self]
    push_cast
    ring
  varMean_succ := fun i => by simp only [twoPoint_var]
  sdMean_succ := fun i => by
    simp only [twoPoint_sd]
    ring
  absErr_succ_le := fun i => by
    rw [twoPointExpect_succ]
    have hmono := twoPointExpect_mono i (twoPointStep_abs_le s₀.1) s₀
    rw [twoPointExpect_add, twoPointExpect_const_mul] at hmono
    simp only [Nat.cast_ofNat]
    calc _ ≤ _ := hmono
      _ = _ := by ring

/-- **Sanity check**: the general risk formula of `FitMoments` agrees with the two-point chain,
`E[R_k] = σ₀² (k/2 + 2 - 2 (√2/2)^k)`. -/
theorem twoPointMoments_risk {s₀ : TwoPointModel} (hs : s₀.2 ≠ 0) (k : ℕ) :
    (twoPointMoments s₀ hs).risk k = twoPointExpect k (twoPointRisk s₀) s₀ := by
  rw [FitMoments.risk_eq, twoPoint_risk_eq]
  simp only [twoPointMoments, sum_const, card_range, nsmul_eq_mul, prod_const, sq_abs]
  ring

end LeanInterp.ModelCollapse
