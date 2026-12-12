import LeanInterp.RLvsSFT.SFT

/-!
# KL-regularized SFT: when the optimum is a geometric mixture

SFT can be kept near the base model `π₀` by a KL penalty. Two natural objectives do this, and they
have different optima.

**Reverse form.** Minimize `(1 − κ) KL(π ‖ Q) + κ KL(π ‖ π₀)` over laws `π`, where `Q` is the data
law and `κ` sets the pull toward the base. We prove that the unique minimizer is the
**geometric mixture** `π ∝ Q^{1−κ} π₀^κ`. The objective is the negative of the KL-regularized RL
objective with KL weight `1` and the log-likelihood-ratio reward `r = (1 − κ) ln (Q / π₀)`, so the
Gibbs variational principle applies. This links SFT to RL: the reverse form is RL with a reward
read off the data.

**Forward form.** Minimize the cross-entropy plus a KL penalty, `CE(Q, π) + κ KL(π ‖ π₀)`. Its
optimum is in general no geometric mixture. We give a counterexample on two outputs with
`Q = (1, 0)`, `π₀ = (1/2, 1/2)` and `κ = 1`. Every geometric mixture of `Q` and `π₀` is `Q` or
`π₀`, both score `ln 2`, and the law `(3/4, 1/4)` scores `ln 2 − (1/4) ln 3`.

## Main declarations

* `geometricMixture`: `Q^α π₀^{1−α}`, normalized.
* `regSFTObjective`, `regSFTObjective_eq`: the reverse form is minus an RL objective.
* `geometricMixture_eq_gibbsPolicy`: the geometric mixture is the Gibbs policy of
  `(1 − κ) ln (Q / π₀)`.
* `geometricMixture_isUniqueMinimizer`: the geometric mixture is the unique minimizer.
* `forwardRegSFT`, `forwardRegSFT_not_geometric`: **counterexample** for the forward form.
-/

namespace LeanInterp.RLvsSFT

open Finset Real LeanInterp LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y]

/-- **The geometric mixture** `Q^α π₀^{1−α} / Z` of two laws, with weight `α` on `Q`. -/
noncomputable def geometricMixture (Q ref : Y → ℝ) (α : ℝ) (y : Y) : ℝ :=
  Q y ^ α * ref y ^ (1 - α) / ∑ z, Q z ^ α * ref z ^ (1 - α)

/-- **The reverse KL-regularized SFT objective** `(1 − κ) KL(π ‖ Q) + κ KL(π ‖ π₀)`. -/
noncomputable def regSFTObjective (Q ref : Y → ℝ) (κ : ℝ) (p : Y → ℝ) : ℝ :=
  (1 - κ) * klDiv p Q + κ * klDiv p ref

/-- The log-likelihood-ratio reward `(1 − κ) ln (Q / π₀)` that turns the reverse objective into
an RL objective. -/
noncomputable def logRatioReward (Q ref : Y → ℝ) (κ : ℝ) (y : Y) : ℝ := (1 - κ) * log (Q y / ref y)

/-- **The reverse objective is minus an RL objective**: for a law `π ≥ 0` and data and base laws
of full support, `(1 − κ) KL(π ‖ Q) + κ KL(π ‖ π₀) = −(E_π[r] − KL(π ‖ π₀))` with
`r = (1 − κ) ln (Q / π₀)`. -/
theorem regSFTObjective_eq {Q ref p : Y → ℝ} (hQ : ∀ y, 0 < Q y) (href : ∀ y, 0 < ref y)
    (hp : ∀ y, 0 ≤ p y) (κ : ℝ) :
    regSFTObjective Q ref κ p = -klRegularizedObjective ref (logRatioReward Q ref κ) 1 p := by
  have term : ∀ y, (1 - κ) * (p y * log (p y / Q y)) + κ * (p y * log (p y / ref y)) =
      -(p y * logRatioReward Q ref κ y) + p y * log (p y / ref y) := fun y => by
    rcases (hp y).eq_or_lt with h | h
    · simp [← h]
    · simp only [logRatioReward]
      rw [log_div h.ne' (hQ y).ne', log_div h.ne' (href y).ne', log_div (hQ y).ne' (href y).ne']
      ring
  simp only [regSFTObjective, klRegularizedObjective, klDiv, mul_sum, one_mul, neg_sub,
    ← sum_add_distrib, term]
  rw [sum_add_distrib, sum_neg_distrib]
  ring

/-- **The geometric mixture is a Gibbs policy**: `Q^{1−κ} π₀^κ / Z = π₀ e^{r} / Z` with
`r = (1 − κ) ln (Q / π₀)`. -/
theorem geometricMixture_eq_gibbsPolicy {Q ref : Y → ℝ} (hQ : ∀ y, 0 < Q y)
    (href : ∀ y, 0 < ref y) (κ : ℝ) :
    geometricMixture Q ref (1 - κ) = gibbsPolicy ref (logRatioReward Q ref κ) 1 := by
  have weight : ∀ y, ref y * exp (logRatioReward Q ref κ y / 1) =
      Q y ^ (1 - κ) * ref y ^ (1 - (1 - κ)) := fun y => by
    rw [div_one, logRatioReward, mul_comm (1 - κ), ← rpow_def_of_pos (div_pos (hQ y) (href y)),
      div_rpow (hQ y).le (href y).le, sub_sub_cancel, rpow_sub (href y), rpow_one]
    field_simp [(href y).ne']
  funext y
  simp only [geometricMixture, gibbsPolicy, partitionFunction, weight]

/-- **The reverse KL-regularized SFT objective has the geometric mixture as unique minimizer.**
Let `Q` and `π₀` be probability vectors of full support and `κ` any real number. The geometric
mixture `Q^{1−κ} π₀^κ / Z` is a probability vector, it minimizes
`(1 − κ) KL(π ‖ Q) + κ KL(π ‖ π₀)` over all probability vectors `π`, and only it attains the
minimum. -/
theorem geometricMixture_isUniqueMinimizer {Q ref : Y → ℝ} (hQ : IsProbabilityVector Q)
    (hQpos : ∀ y, 0 < Q y) (href : IsProbabilityVector ref) (hrpos : ∀ y, 0 < ref y) (κ : ℝ) :
    IsProbabilityVector (geometricMixture Q ref (1 - κ)) ∧
    ∀ p, IsProbabilityVector p →
      regSFTObjective Q ref κ (geometricMixture Q ref (1 - κ)) ≤ regSFTObjective Q ref κ p ∧
      (regSFTObjective Q ref κ p = regSFTObjective Q ref κ (geometricMixture Q ref (1 - κ)) ↔
        p = geometricMixture Q ref (1 - κ)) := by
  have _ := hQ
  rw [geometricMixture_eq_gibbsPolicy hQpos hrpos]
  obtain ⟨hprob, hval, hle, -⟩ :=
    gibbs_variational_principle (r := logRatioReward Q ref κ) href hrpos one_pos
  refine ⟨hprob, fun p hp => ?_⟩
  rw [regSFTObjective_eq hQpos hrpos hp.1, regSFTObjective_eq hQpos hrpos hprob.1, hval]
  refine ⟨neg_le_neg (hle p hp), ?_⟩
  rw [neg_inj]
  exact klRegularizedObjective_eq_max_iff href hrpos one_pos hp

/-! ### The forward form: a counterexample -/

/-- **The forward KL-regularized SFT objective** `CE(Q, π) + κ KL(π ‖ π₀)`. -/
noncomputable def forwardRegSFT (Q ref : Y → ℝ) (κ : ℝ) (p : Y → ℝ) : ℝ :=
  crossEntropy Q p + κ * klDiv p ref

/-- The data law `(1, 0)`: the data always show output `0`. -/
noncomputable def pointData : Fin 2 → ℝ := ![1, 0]

/-- Every geometric mixture of `(1, 0)` and `(1/2, 1/2)` is one of the two. A positive weight on
the data kills output `1`. (In Lean `0 ^ α = 0` for every `α ≠ 0`; for `α ∈ [0, 1]` this is the
usual convention.) -/
theorem geometricMixture_pointData (α : ℝ) :
    geometricMixture pointData halfHalf α = if α = 0 then halfHalf else pointData := by
  have hpos : (0 : ℝ) < 2⁻¹ ^ (1 - α) := rpow_pos_of_pos (by norm_num) _
  funext y
  split_ifs with hα
  · subst hα
    fin_cases y <;> simp [geometricMixture, pointData, halfHalf, Fin.sum_univ_two] <;> norm_num
  · fin_cases y <;>
      simp [geometricMixture, pointData, halfHalf, Fin.sum_univ_two, zero_rpow hα, hpos.ne']

/-- The law `(3/4, 1/4)` that beats every geometric mixture. -/
noncomputable def threeQuarter : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- The forward objective at `(1, 0)` is `ln 2`. -/
theorem forwardRegSFT_pointData : forwardRegSFT pointData halfHalf 1 pointData = log 2 := by
  simp only [forwardRegSFT, crossEntropy, klDiv, pointData, halfHalf, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The forward objective at `(1/2, 1/2)` is `ln 2`. -/
theorem forwardRegSFT_halfHalf : forwardRegSFT pointData halfHalf 1 halfHalf = log 2 := by
  simp only [forwardRegSFT, crossEntropy, klDiv, pointData, halfHalf, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [one_div, log_inv]
  norm_num

/-- The forward objective at `(3/4, 1/4)` is `ln 2 − (1/4) ln 3`. -/
theorem forwardRegSFT_threeQuarter :
    forwardRegSFT pointData halfHalf 1 threeQuarter = log 2 - 1 / 4 * log 3 := by
  simp only [forwardRegSFT, crossEntropy, klDiv, pointData, threeQuarter, halfHalf,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h34 : log (3 / 4 : ℝ) = log 3 - 2 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast; ring
  have h32 : log ((3 / 4 : ℝ) / (1 / 2)) = log 3 - log 2 := by
    rw [show (3 / 4 : ℝ) / (1 / 2) = 3 / 2 by norm_num, log_div (by norm_num) (by norm_num)]
  have h12 : log ((1 / 4 : ℝ) / (1 / 2)) = -log 2 := by
    rw [show (1 / 4 : ℝ) / (1 / 2) = 2⁻¹ by norm_num, log_inv]
  rw [h34, h32, h12]
  ring

/-- **Counterexample: the forward KL-regularized SFT optimum is no geometric mixture.** With data
`(1, 0)`, base `(1/2, 1/2)` and `κ = 1`, every geometric mixture of data and base is beaten by the
law `(3/4, 1/4)` in the objective `CE(Q, π) + KL(π ‖ π₀)`. So none of them is the minimizer. -/
theorem forwardRegSFT_not_geometric (α : ℝ) :
    forwardRegSFT pointData halfHalf 1 threeQuarter <
      forwardRegSFT pointData halfHalf 1 (geometricMixture pointData halfHalf α) := by
  have h3 : 0 < log (3 : ℝ) := log_pos (by norm_num)
  rw [geometricMixture_pointData, forwardRegSFT_threeQuarter]
  split_ifs
  · rw [forwardRegSFT_halfHalf]; linarith
  · rw [forwardRegSFT_pointData]; linarith

/-- The data law `(4/5, 1/5)`. -/
noncomputable def skewData : Fin 2 → ℝ := ![4 / 5, 1 / 5]

/-- The base law `(1/5, 4/5)`, the mirror image of `skewData`. -/
noncomputable def mirrorBase : Fin 2 → ℝ := ![1 / 5, 4 / 5]

/-- `√(4/5) · √(1/5) = 2/5`, written with real powers. -/
theorem rpow_half_mul_rpow_half :
    (4 / 5 : ℝ) ^ (1 / 2 : ℝ) * (1 / 5 : ℝ) ^ (1 / 2 : ℝ) = 2 / 5 := by
  rw [← mul_rpow (by norm_num) (by norm_num), ← sqrt_eq_rpow,
    show (4 / 5 : ℝ) * (1 / 5) = (2 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- **Sanity check for the reverse form.** With data `(4/5, 1/5)`, base `(1/5, 4/5)` and
`κ = 1/2`, both laws have full support, and the minimizer is `(1/2, 1/2)`, which differs from both
the data and the base. -/
theorem geometricMixture_sanity :
    (∀ y, 0 < skewData y ∧ 0 < mirrorBase y) ∧
    geometricMixture skewData mirrorBase (1 - 1 / 2) = halfHalf ∧
    halfHalf ≠ skewData ∧ halfHalf ≠ mirrorBase := by
  have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have key := rpow_half_mul_rpow_half
  have key' : (1 / 5 : ℝ) ^ (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ (1 / 2 : ℝ) = 2 / 5 := by
    rw [mul_comm]; exact key
  refine ⟨fun y => by fin_cases y <;> norm_num [skewData, mirrorBase], ?_, fun h => ?_,
    fun h => ?_⟩
  · funext y
    fin_cases y <;>
      simp only [geometricMixture, e1, Fin.sum_univ_two, skewData, mirrorBase, halfHalf,
        Matrix.cons_val_zero, Matrix.cons_val_one, key, key', Fin.zero_eta, Fin.mk_one] <;>
      norm_num
  · have := congrFun h 0
    norm_num [halfHalf, skewData] at this
  · have := congrFun h 0
    norm_num [halfHalf, mirrorBase] at this

end LeanInterp.RLvsSFT
