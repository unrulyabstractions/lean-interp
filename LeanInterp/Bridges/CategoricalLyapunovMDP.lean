import LeanInterp.CategoricalLyapunov.Discrete
import LeanInterp.ValueIterationOptics.ValueIteration
import LeanInterp.ValueIterationOptics.OptimalValue

/-!
# The value-iteration error is a Lyapunov function

Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I* (arXiv 2502.15276), Section 4.2, meets
Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Sections 4.1 and 4.3, on the shared finite MDP of `Common.MDP`.

**The idea in plain words.** Value iteration applies one Bellman backup `F` again and again to a
guess `V` for the value of each state. So it is a discrete-time dynamical system on value
functions. We measure guesses with the supremum distance `‖V - W‖ = maxₛ |V s - W s|`. The true
value `V*` is a fixed point of `F`, so it is an equilibrium of the system. The error
`L(V) = ‖V - V*‖` is a **Lyapunov function** in the sense of Paper I: it is zero exactly at `V*`,
it is squeezed between two class-`K` bounds of the distance (here both bounds are the identity),
and it does not increase along `F`. In fact it shrinks by the discount `β` at every step. The
categorical theory then says that `V*` is a stable equilibrium of the flow `n ↦ Fⁿ`.

The argument needs only one fact about `F`: it pulls every point toward `V*` by a factor `K`.
We call this `ContractsToward F x K`. Section 1 proves the Lyapunov statements for any such map
on any metric space. Sections 2 and 3 apply them to the Bellman operator of a stationary policy
and to the Bellman optimality operator. Section 4 checks everything on the two-state chain of
`Common.MDP`, where the error is not constant and the factor `1/2` is attained.

Main declarations:

* `ContractsToward`: `‖F y - x‖ ≤ K ‖y - x‖` for every `y`.
* `distanceLyapunov`: the error `y ↦ ‖y - x‖`.
* `ContractsToward.discreteLyapunov`, `.discreteStable`, `.isStable`, `.lyapunovMorphism`:
  the error is a Lyapunov function, so `x` is stable, pointwise and categorically.
* `ContractsToward.distance_lt`: strict decrease off the equilibrium when `K < 1`.
* `bellman_contractsToward`, `value_discreteLyapunov`, `value_isStable`,
  `valueIteration_nnDist_le`: the policy case.
* `optimality_contractsToward`, `optimalValue_discreteLyapunov`, `optimalValue_isStable`,
  `greedyChain_nnDist_le`: the optimality case.
* `chain_lyapunov_values`, `chain_optimal_lyapunov_values`: the concrete instance.
-/

open CategoryTheory NNReal Finset

namespace LeanInterp.Bridges.CategoricalLyapunovMDP

open LeanInterp LeanInterp.ValueIterationOptics LeanInterp.CategoricalLyapunov.TypeSetting

/-! ### 1. Distance to a point that the map pulls toward -/

section General

variable {E : Type} [MetricSpace E]

/-- **`F` pulls every point toward `x` by the factor `K`**: the distance from `F y` to `x` is at
most `K` times the distance from `y` to `x`. A `K`-Lipschitz map with fixed point `x` has this
property, but the property is weaker: it only compares points with `x`. -/
def ContractsToward (F : E → E) (x : E) (K : ℝ≥0) : Prop :=
  ∀ y, nnDist (F y) x ≤ K * nnDist y x

/-- **The error function** `y ↦ ‖y - x‖`: the distance to the equilibrium, as a nonnegative real.
This is the candidate Lyapunov function. -/
def distanceLyapunov (x : E) : E → ℝ≥0 := fun y => nnDist y x

namespace ContractsToward

variable {F : E → E} {x : E} {K : ℝ≥0}

/-- **A point that `F` pulls toward is an equilibrium.** Taking `y = x` gives
`‖F x - x‖ ≤ K · 0 = 0`. -/
theorem fixed (h : ContractsToward F x K) : F x = x := by
  have h0 : nnDist (F x) x ≤ 0 := by simpa using h x
  exact nnDist_eq_zero.1 (le_antisymm h0 zero_le)

/-- **Iterating multiplies the factors**: after `n` steps the distance to `x` is at most
`Kⁿ` times the starting distance. -/
theorem iterate (h : ContractsToward F x K) (n : ℕ) (y : E) :
    nnDist (F^[n] y) x ≤ K ^ n * nnDist y x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (h _).trans (by gcongr)

/-- **The error is a Lyapunov function** (Paper I, Section 4.2, pointwise form). Both class-`K`
bounds are the identity, since the error is the distance itself. The error does not increase
along `F` when `K ≤ 1`. -/
theorem discreteLyapunov (h : ContractsToward F x K) (hK : K ≤ 1) :
    DiscreteLyapunov F x (distanceLyapunov x) := by
  refine ⟨OrderIso.refl _, OrderIso.refl _, fun _ => le_rfl, fun _ => le_rfl, fun y => ?_⟩
  calc nnDist (F y) x ≤ K * nnDist y x := h y
    _ ≤ 1 * nnDist y x := by gcongr
    _ = nnDist y x := one_mul _

/-- **Strict decrease.** If `K < 1`, the error drops strictly at every point other than the
equilibrium. -/
theorem distance_lt (h : ContractsToward F x K) (hK : K < 1) {y : E} (hy : y ≠ x) :
    distanceLyapunov x (F y) < distanceLyapunov x y := by
  have hpos : 0 < nnDist y x := pos_iff_ne_zero.2 fun h0 => hy (nnDist_eq_zero.1 h0)
  exact (h y).trans_lt (mul_lt_of_lt_one_left hpos hK)

/-- **Stability, pointwise.** By Proposition 2 of Paper I (`discreteStable_iff_exists_lyapunov`),
the Lyapunov function makes `x` a stable fixed point of `F`. -/
theorem discreteStable (h : ContractsToward F x K) (hK : K ≤ 1) : DiscreteStable F x :=
  (discreteStable_iff_exists_lyapunov F x).2 ⟨_, h.discreteLyapunov hK⟩

/-- **Stability, categorically.** The point `x` is a stable equilibrium of the discrete flow
`n ↦ Fⁿ` in the metric setting of Paper I, Section 4.1. -/
theorem isStable (h : ContractsToward F x K) (hK : K ≤ 1) :
    (metricSetting ℕ E).IsStable (discreteFlow F) (pt x) :=
  (discrete_isStable_iff F x).2 (h.discreteStable hK)

/-- **The error is a categorical Lyapunov morphism** of the discrete flow at `x`. -/
theorem lyapunovMorphism (h : ContractsToward F x K) (hK : K ≤ 1) :
    Nonempty ((metricSetting ℕ E).LyapunovMorphism (discreteFlow F) (pt x)
      (↾(distanceLyapunov x))) :=
  (discrete_lyapunov_iff F x _).2 (h.discreteLyapunov hK)

end ContractsToward

end General

/-! ### 2. The Bellman operator of a stationary policy -/

section Policy

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
variable (M : FiniteMDP S A) (π : StationaryPolicy S A)

omit [DecidableEq S] in
/-- One coordinate of the supremum distance is at most the whole distance. -/
theorem abs_sub_le_dist (V W : S → ℝ) (s : S) : |V s - W s| ≤ dist V W := by
  simpa [Real.dist_eq] using dist_le_pi_dist V W s

/-- **The value-iteration error shrinks geometrically** (supremum distance). This restates the
repository's `abs_iterate_sub_value_le` with the bound `B = ‖V - V^π‖`:
`‖𝔅_πⁿ V - V^π‖ ≤ βⁿ ‖V - V^π‖`. -/
theorem bellman_iterate_dist_le (V : S → ℝ) (n : ℕ) :
    dist ((bellmanOperator M π M.discount)^[n] V) (M.value π)
      ≤ M.discount ^ n * dist V (M.value π) := by
  refine (dist_pi_le_iff (mul_nonneg (pow_nonneg M.discount_nonneg n) dist_nonneg)).2 fun s => ?_
  rw [Real.dist_eq]
  exact abs_iterate_sub_value_le M π (abs_sub_le_dist V _) n s

omit [DecidableEq S] in
/-- The discount, as a nonnegative real, is below `1`. -/
theorem discount_toNNReal_lt_one : Real.toNNReal M.discount < 1 := by
  rw [← Real.toNNReal_one]
  exact (Real.toNNReal_lt_toNNReal_iff zero_lt_one).2 M.discount_lt_one

/-- **The Bellman operator pulls every guess toward `V^π` by the discount.** -/
theorem bellman_contractsToward :
    ContractsToward (bellmanOperator M π M.discount) (M.value π) (Real.toNNReal M.discount) :=
  fun V => by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ M.discount_nonneg, coe_nnDist,
      coe_nnDist]
    simpa using bellman_iterate_dist_le M π V 1

/-- **`V^π` is an equilibrium** of the Bellman operator (the repository's
`bellmanOperator_value`). -/
theorem value_isEquilibrium : bellmanOperator M π M.discount (M.value π) = M.value π :=
  bellmanOperator_value M π

/-- **The error `‖V - V^π‖` is a Lyapunov function** for the Bellman operator, with both class-`K`
bounds equal to the identity. -/
theorem value_discreteLyapunov :
    DiscreteLyapunov (bellmanOperator M π M.discount) (M.value π) (distanceLyapunov (M.value π)) :=
  (bellman_contractsToward M π).discreteLyapunov (discount_toNNReal_lt_one M).le

/-- **The error strictly decreases by the factor `β`**: `‖𝔅_π V - V^π‖ ≤ β ‖V - V^π‖`, and
the inequality `‖𝔅_π V - V^π‖ < ‖V - V^π‖` is strict whenever `V ≠ V^π`. -/
theorem value_error_step (V : S → ℝ) :
    dist (bellmanOperator M π M.discount V) (M.value π) ≤ M.discount * dist V (M.value π) ∧
      (V ≠ M.value π → distanceLyapunov (M.value π) (bellmanOperator M π M.discount V)
        < distanceLyapunov (M.value π) V) := by
  refine ⟨by simpa using bellman_iterate_dist_le M π V 1, fun hV => ?_⟩
  exact (bellman_contractsToward M π).distance_lt (discount_toNNReal_lt_one M) hV

/-- **`V^π` is a stable equilibrium** of the Bellman operator, pointwise. -/
theorem value_discreteStable : DiscreteStable (bellmanOperator M π M.discount) (M.value π) :=
  (bellman_contractsToward M π).discreteStable (discount_toNNReal_lt_one M).le

/-- **`V^π` is a stable equilibrium** of the discrete flow of the Bellman operator in the metric
setting of Paper I. -/
theorem value_isStable :
    (metricSetting ℕ (S → ℝ)).IsStable (discreteFlow (bellmanOperator M π M.discount))
      (pt (M.value π)) :=
  (bellman_contractsToward M π).isStable (discount_toNNReal_lt_one M).le

/-- **The error is a categorical Lyapunov morphism** for the Bellman flow at `V^π`. -/
theorem value_lyapunovMorphism :
    Nonempty ((metricSetting ℕ (S → ℝ)).LyapunovMorphism
      (discreteFlow (bellmanOperator M π M.discount)) (pt (M.value π))
      (↾(distanceLyapunov (M.value π)))) :=
  (bellman_contractsToward M π).lyapunovMorphism (discount_toNNReal_lt_one M).le

/-- **The value-iteration optic, in Lyapunov terms.** Closing the `n`-step composite of backup
optics by `V₀` leaves a Lyapunov value at most `βⁿ` times the starting one:
`‖(valueIterationOptic n).costate V₀ - V^π‖ ≤ βⁿ ‖V₀ - V^π‖`. -/
theorem valueIteration_nnDist_le (V₀ : S → ℝ) (n : ℕ) :
    distanceLyapunov (M.value π) ((valueIterationOptic M π n).costate V₀)
      ≤ Real.toNNReal M.discount ^ n * distanceLyapunov (M.value π) V₀ := by
  rw [costate_valueIterationOptic]
  exact (bellman_contractsToward M π).iterate n V₀

end Policy

/-! ### 3. The Bellman optimality operator -/

section Optimal

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
variable (M : FiniteMDP S A)

/-- **The optimality operator pulls every guess toward `V*` by the discount.** This follows from
the repository's `contractingWith_optimalityOperator` and the fixed-point equation. -/
theorem optimality_contractsToward :
    ContractsToward (optimalityOperator M M.discount) (optimalValue M)
      (Real.toNNReal M.discount) := fun V => by
  have h := (contractingWith_optimalityOperator M).2.nnDist_le V (optimalValue M)
  rwa [optimalityOperator_optimalValue] at h

/-- **The error `‖V - V*‖` is a Lyapunov function** for the optimality operator. -/
theorem optimalValue_discreteLyapunov :
    DiscreteLyapunov (optimalityOperator M M.discount) (optimalValue M)
      (distanceLyapunov (optimalValue M)) :=
  (optimality_contractsToward M).discreteLyapunov (discount_toNNReal_lt_one M).le

/-- **The error strictly decreases** under the optimality operator at every `V ≠ V*`. -/
theorem optimalValue_error_lt {V : S → ℝ} (hV : V ≠ optimalValue M) :
    distanceLyapunov (optimalValue M) (optimalityOperator M M.discount V)
      < distanceLyapunov (optimalValue M) V :=
  (optimality_contractsToward M).distance_lt (discount_toNNReal_lt_one M) hV

/-- **`V*` is a stable equilibrium** of the discrete flow of the optimality operator in the
metric setting of Paper I. -/
theorem optimalValue_isStable :
    (metricSetting ℕ (S → ℝ)).IsStable (discreteFlow (optimalityOperator M M.discount))
      (pt (optimalValue M)) :=
  (optimality_contractsToward M).isStable (discount_toNNReal_lt_one M).le

/-- **Value iteration with greedy policies, in Lyapunov terms.** Closing the greedy optic
composite by `V₀` leaves an error at most `βⁿ ‖V₀ - V*‖`. -/
theorem greedyChain_nnDist_le [DecidableEq A] (V₀ : S → ℝ) (n : ℕ) :
    distanceLyapunov (optimalValue M) ((greedyChain M M.discount V₀ n).costate V₀)
      ≤ Real.toNNReal M.discount ^ n * distanceLyapunov (optimalValue M) V₀ := by
  rw [costate_greedyChain]
  exact (optimality_contractsToward M).iterate n V₀

end Optimal

/-! ### 4. A concrete instance: the two-state chain -/

/-- The supremum distance between two functions on two states is the larger of the two gaps. -/
theorem dist_fin_two (f g : Fin 2 → ℝ) : dist f g = max |f 0 - g 0| |f 1 - g 1| := by
  refine le_antisymm ((dist_pi_le_iff (le_max_of_le_left (abs_nonneg _))).2 fun s => ?_)
    (max_le (abs_sub_le_dist f g 0) (abs_sub_le_dist f g 1))
  rw [Real.dist_eq]
  fin_cases s
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **Sanity: the error is a non-constant Lyapunov function that drops by exactly `1/2`.** On
`chainMDP` (discount `1/2`, a nontrivial switch between two states) under `switchPolicy`, the
value is `V^π = (2/3, 4/3)`. The zero guess has error `4/3`. One backup sends it to `(0, 1)`,
whose error is `2/3`. So the error is not constant (it is `0` at `V^π`), the hypothesis
`K = 1/2 < 1` holds, and the contraction factor `1/2` is attained. -/
theorem chain_lyapunov_values :
    chainMDP.discount = 1 / 2 ∧
    distanceLyapunov (chainMDP.value switchPolicy) (chainMDP.value switchPolicy) = 0 ∧
    dist (0 : Fin 2 → ℝ) (chainMDP.value switchPolicy) = 4 / 3 ∧
    dist (bellmanOperator chainMDP switchPolicy chainMDP.discount 0)
      (chainMDP.value switchPolicy) = 2 / 3 := by
  have backup : bellmanOperator chainMDP switchPolicy chainMDP.discount 0
      = fun s => if s = 1 then 1 else 0 := by
    funext s
    rw [← costate_backupOptic]
    exact chain_backup_zero s
  refine ⟨rfl, nnDist_self _, ?_, ?_⟩
  · rw [dist_fin_two, chainMDP_value, chainMDP_value]
    norm_num
  · rw [backup, dist_fin_two, chainMDP_value, chainMDP_value]
    norm_num

/-- **Sanity: the error for the optimality operator is not constant.** On `chainMDP` the optimal
value is `V* = (1, 2)`, so the zero guess has error `2` while `V*` has error `0`. -/
theorem chain_optimal_lyapunov_values :
    distanceLyapunov (optimalValue chainMDP) (optimalValue chainMDP) = 0 ∧
    dist (0 : Fin 2 → ℝ) (optimalValue chainMDP) = 2 := by
  refine ⟨nnDist_self _, ?_⟩
  rw [dist_fin_two, chain_optimalValue, chain_optimalValue]
  norm_num

end LeanInterp.Bridges.CategoricalLyapunovMDP
