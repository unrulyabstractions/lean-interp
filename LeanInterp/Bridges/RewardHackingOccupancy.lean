import LeanInterp.RewardHacking.Laidlaw
import LeanInterp.RewardHacking.Skalse

/-!
# Bridge: Laidlaw's occupancy measures are the shared MDP's occupancy measures

`RewardHacking/Laidlaw.lean` states Theorem 5.1 for probability vectors on a finite type `X`.
This file instantiates `X = S × A` with the shared MDP of `Common/MDP.lean`. The occupancy of
that file sums to `1 / (1 - γ)`, so we rescale by `1 - γ` to get a probability vector.

* `normOcc`: the rescaled, flattened occupancy measure.
* `normOcc_isProbabilityVector`: it is a probability vector.
* `mean_normOcc`: its mean of a reward is `(1 - γ)` times the shared MDP's expected return.
  So the return gain of Laidlaw's `J(π, R)` is the mean gain of `normOcc`, up to the constant
  `1 - γ`, and Theorem 5.1 applies to policies of a finite MDP.
* `theorem5_1_mdp`: Theorem 5.1 for two stationary policies of a finite MDP.

This is a faithful instance, not an analogy. We do not relate Laidlaw's chi-squared regularizer
to the KL regularizer of `RLForLLM/Gibbs.lean`: both are divergences from a reference, but we
prove no inequality between them here, so we call that link an analogy.
-/

noncomputable section

open Finset LeanInterp

namespace RewardHacking

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- The occupancy measure of `π`, flattened to `S × A` and rescaled to total mass one. -/
def normOcc (M : FiniteMDP S A) (π : StationaryPolicy S A) (μ : S → ℝ) (x : S × A) : ℝ :=
  (1 - M.discount) * M.occupancy π μ x.1 x.2

/-- The rescaled occupancy measure is a probability vector. -/
theorem normOcc_isProbabilityVector (M : FiniteMDP S A) (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : IsProbabilityVector μ) : IsProbabilityVector (normOcc M π μ) := by
  refine ⟨fun x => mul_nonneg (sub_nonneg.2 M.discount_lt_one.le) (M.occupancy_nonneg π hμ _ _),
    ?_⟩
  have h1 : (1 - M.discount) ≠ 0 := (sub_pos.2 M.discount_lt_one).ne'
  rw [Fintype.sum_prod_type]
  simp only [normOcc, ← mul_sum]
  rw [M.occupancy_total π hμ, mul_inv_cancel₀ h1]

/-- The mean of a reward under `normOcc` is `(1 - γ)` times the expected return. -/
theorem mean_normOcc (M : FiniteMDP S A) (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : IsProbabilityVector μ) (R : S → A → ℝ) :
    mean (normOcc M π μ) (fun x => R x.1 x.2) = (1 - M.discount) * policyValue M μ R π := by
  rw [policyValue_eq_functional M hμ, rewardFunctional_apply, mean, Fintype.sum_prod_type]
  simp only [normOcc, mul_assoc, ← mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  ring

/-- **Theorem 5.1 for a finite MDP.** For a reference policy `πref` and a policy `π` whose
rescaled occupancy vanishes wherever the reference's does, the bound of Laidlaw et al. holds for
the rescaled occupancy measures of the shared MDP. By `mean_normOcc`, each mean is `1 - γ` times
a return. -/
theorem theorem5_1_mdp (M : FiniteMDP S A) (π πref : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : IsProbabilityVector μ) {R Rt : S → A → ℝ} {r : ℝ}
    (hc : IsCorrelatedProxy (normOcc M πref μ) (fun x => R x.1 x.2) (fun x => Rt x.1 x.2) r)
    (hac : ∀ x, normOcc M πref μ x = 0 → normOcc M π μ x = 0) :
    (1 / r) * ((mean (normOcc M π μ) (fun x => Rt x.1 x.2) -
        mean (normOcc M πref μ) (fun x => Rt x.1 x.2)) /
          stdDev (normOcc M πref μ) (fun x => Rt x.1 x.2) -
        √((1 - r ^ 2) * chiSq (normOcc M π μ) (normOcc M πref μ))) ≤
      (mean (normOcc M π μ) (fun x => R x.1 x.2) - mean (normOcc M πref μ) (fun x => R x.1 x.2)) /
        stdDev (normOcc M πref μ) (fun x => R x.1 x.2) :=
  theorem5_1 hc (normOcc_isProbabilityVector M π hμ) hac

end RewardHacking
