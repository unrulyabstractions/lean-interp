import LeanInterp.Common.MDP
import LeanInterp.RewardHacking.Impossibility
import LeanInterp.RewardHacking.FinitePolicySets

/-!
# Skalse et al. (2022) on a finite MDP

`Impossibility.lean` and `FinitePolicySets.lean` work on occupancy vectors. This file connects
them to the shared finite MDP of `LeanInterp.Common.MDP`.

A **rewardless MDP** `MDP \ R` is a `FiniteMDP` whose `reward` field we ignore. We swap
rewards with `withReward`. The value of a policy under reward `R` is its expected
return `J_R(π)`. By the occupancy identity of `Common.MDP`, `J_R(π) = ⟨R, ρ_π⟩`, the pairing
of `R` with the occupancy measure `ρ_π`. So `J_R` is a linear function of `ρ_π`, which is the
fact that every result of the paper uses.

Main declarations:

* `withReward`: swap the reward of an MDP.
* `rewardFunctional`: a reward as a linear function on occupancy vectors.
* `policyValue`, `policyValue_eq_functional`: `J_R(π) = ⟨R, ρ_π⟩`.
* `occupancyHull`: the affine hull of all occupancy vectors.
* `theorem1_mdp`: **Theorem 1** for a policy set whose occupancies fill a relatively open
  piece of `occupancyHull`.
* `AllPoliciesFillOpenPiece`: the claim that the set of all stationary policies does so. This
  is what the paper's Lemma 1 (invariance of domain) delivers, and we leave it open in
  general.
* `corollary1_mdp`: **Corollary 1**, assuming that claim.

The one-state MDP with two policies in which the printed Theorem 2 and Corollary 3 fail is
`oneStateMDP` in `SkalseSanity.lean`. `SkalseMDPSanity.lean` shows that the hypotheses of
`theorem1_mdp` hold there.
-/

open LeanInterp Finset

noncomputable section

namespace RewardHacking

variable {S A : Type*} [Fintype S] [Fintype A]

/-- The same MDP with the reward replaced by `R`. The paper's `MDP \ R` plus a reward. -/
def withReward (M : FiniteMDP S A) (R : S → A → ℝ) : FiniteMDP S A :=
  { M with reward := R }

/-- A reward `R` as a linear function on occupancy vectors: `ρ ↦ ∑ₛₐ R(s, a) ρ(s, a)`. -/
def rewardFunctional (R : S → A → ℝ) : (S → A → ℝ) →ₗ[ℝ] ℝ :=
  ∑ s, ∑ a, R s a • ((LinearMap.proj a : (A → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.proj s)

/-- Applying the reward functional to an occupancy vector is the pairing `⟨R, ρ⟩`. -/
theorem rewardFunctional_apply (R : S → A → ℝ) (ρ : S → A → ℝ) :
    rewardFunctional R ρ = ∑ s, ∑ a, R s a * ρ s a := by
  simp [rewardFunctional, LinearMap.sum_apply]

variable [DecidableEq S]

/-- The **value of a policy** `J_R(π)`: its expected return from the start distribution `μ`
when the MDP pays reward `R`. -/
def policyValue (M : FiniteMDP S A) (μ : S → ℝ) (R : S → A → ℝ)
    (π : StationaryPolicy S A) : ℝ :=
  (withReward M R).expectedReturn π μ

/-- **`J_R(π) = ⟨R, ρ_π⟩`.** The value of a policy is the reward functional applied to its
occupancy vector (the paper's Section 4.1). -/
theorem policyValue_eq_functional (M : FiniteMDP S A) {μ : S → ℝ} (hμ : IsProbabilityVector μ)
    (R : S → A → ℝ) (π : StationaryPolicy S A) :
    policyValue M μ R π = rewardFunctional R (M.occupancy π μ) := by
  rw [policyValue, (withReward M R).expectedReturn_eq_occupancy_dot_reward π hμ,
    rewardFunctional_apply]
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  exact mul_comm _ _

/-- The affine hull of the occupancy vectors of all stationary policies. -/
def occupancyHull (M : FiniteMDP S A) (μ : S → ℝ) : AffineSubspace ℝ (S → A → ℝ) :=
  affineSpan ℝ (Set.range fun π : StationaryPolicy S A => M.occupancy π μ)

/-- **Theorem 1** (Skalse et al. 2022) for a finite MDP. If the occupancy vectors of a policy
set `Pols` contain a relatively open piece of `occupancyHull`, then any two rewards that are
unhackable and non-trivial on `Pols` are equivalent on `Pols`. -/
theorem theorem1_mdp (M : FiniteMDP S A) {μ : S → ℝ} (hμ : IsProbabilityVector μ)
    {Pols : Set (StationaryPolicy S A)}
    (hopen : ContainsRelativelyOpen (occupancyHull M μ) ((fun π => M.occupancy π μ) '' Pols))
    {R₁ R₂ : S → A → ℝ}
    (h : Unhackable (policyValue M μ R₁) (policyValue M μ R₂) Pols)
    (t₁ : ¬ Trivial (policyValue M μ R₁) Pols) (t₂ : ¬ Trivial (policyValue M μ R₂) Pols) :
    Equivalent (policyValue M μ R₁) (policyValue M μ R₂) Pols := by
  set F : StationaryPolicy S A → (S → A → ℝ) := fun π => M.occupancy π μ with hF
  have hcomp : ∀ R, policyValue M μ R = (fun x => rewardFunctional R x) ∘ F := fun R =>
    funext fun π => policyValue_eq_functional M hμ R π
  simp only [hcomp] at h t₁ t₂ ⊢
  rw [equivalent_comp_iff]
  rw [unhackable_comp_iff] at h
  rw [trivial_comp_iff] at t₁ t₂
  refine unhackable_nontrivial_equivalent (L := occupancyHull M μ) ?_ hopen h t₁ t₂
  rintro _ ⟨π, -, rfl⟩
  exact subset_affineSpan ℝ _ ⟨π, rfl⟩

/-- **The claim behind Corollary 1.** The set of all stationary policies has occupancy vectors
that contain a relatively open piece of `occupancyHull`. The paper obtains this from its
Lemma 1: the occupancy map is injective and continuous on the open set of policies that take
every action with positive probability, so by invariance of domain it is an open map. We do
not prove it, so we keep it as a named hypothesis. -/
def AllPoliciesFillOpenPiece (M : FiniteMDP S A) (μ : S → ℝ) : Prop :=
  ContainsRelativelyOpen (occupancyHull M μ)
    ((fun π => M.occupancy π μ) '' (Set.univ : Set (StationaryPolicy S A)))

/-- **Corollary 1** (Skalse et al. 2022), assuming `AllPoliciesFillOpenPiece`. Any two rewards
that are unhackable and non-trivial on the set of all stationary policies are equivalent. -/
theorem corollary1_mdp (M : FiniteMDP S A) {μ : S → ℝ} (hμ : IsProbabilityVector μ)
    (hall : AllPoliciesFillOpenPiece M μ) {R₁ R₂ : S → A → ℝ}
    (h : Unhackable (policyValue M μ R₁) (policyValue M μ R₂) Set.univ)
    (t₁ : ¬ Trivial (policyValue M μ R₁) Set.univ)
    (t₂ : ¬ Trivial (policyValue M μ R₂) Set.univ) :
    Equivalent (policyValue M μ R₁) (policyValue M μ R₂) Set.univ :=
  theorem1_mdp M hμ hall h t₁ t₂

end RewardHacking

end
