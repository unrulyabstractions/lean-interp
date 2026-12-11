import LeanInterp.RewardHacking.Skalse

/-!
# The occupancy polytope (Karwowski et al. 2023, Section 2.1, Proposition 1)

Each reward `R` gives a **linear** function on occupancy vectors, `J_R(π) = ⟨ρ_π, R⟩`. Karwowski
et al. add a second fact. The set `Ω` of occupancy vectors of stationary policies is the convex
hull of the occupancy vectors of the finitely many deterministic policies. So `Ω` is a convex
polytope, and optimizing a reward is a linear program whose best vertex is a deterministic
policy.

**Proposition 1** of the paper rests on Puterman's theorem: every nonnegative solution of the
flow equations is the occupancy vector of some stationary policy. We do not formalize that
theorem. We state Proposition 1 as the named claim `OccupancyPolytopeClaim`, and we prove what
follows from it.

Main declarations:

* `detPolicy`: the deterministic policy for a map `f : S → A`.
* `OccupancyPolytopeClaim`: **Proposition 1**, stated and not proved in general.
* `exists_deterministic_optimal`: given the claim, some deterministic policy is optimal for
  every reward (`J_R(π) ≤ J_R(π_f)`). This is the linear programming fact the paper uses.
* `oneStateMDP_polytopeClaim`: the claim holds for the one-state MDP of `SkalseSanity.lean`,
  where `Ω` is a segment.
-/

open LeanInterp Finset

namespace RewardHacking

noncomputable section

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- The **deterministic policy** that takes action `f s` in state `s`. -/
def detPolicy (f : S → A) : StationaryPolicy S A where
  prob s a := if f s = a then 1 else 0
  prob_nonneg s a := by split_ifs <;> norm_num
  prob_sum s := by simp

/-- **Proposition 1** (Karwowski et al. 2023, via Puterman). The occupancy vectors of all
stationary policies form the convex hull of the occupancy vectors of the deterministic ones.
We state the claim and do not prove it. -/
def OccupancyPolytopeClaim (M : FiniteMDP S A) (μ : S → ℝ) : Prop :=
  Set.range (fun π : StationaryPolicy S A => M.occupancy π μ) =
    convexHull ℝ (Set.range fun f : S → A => M.occupancy (detPolicy f) μ)

/-- **Optimal policies can be deterministic.** If the occupancy set is the polytope of
Proposition 1, then for every reward some deterministic policy has a value at least that of any
stationary policy. A linear function on a polytope is maximized at a vertex. -/
theorem exists_deterministic_optimal [Nonempty A] (M : FiniteMDP S A) {μ : S → ℝ}
    (hμ : IsProbabilityVector μ) (hclaim : OccupancyPolytopeClaim M μ) (R : S → A → ℝ) :
    ∃ f : S → A, ∀ π : StationaryPolicy S A,
      policyValue M μ R π ≤ policyValue M μ R (detPolicy f) := by
  have hconv : ConvexOn ℝ Set.univ (rewardFunctional R) :=
    (rewardFunctional R).convexOn convex_univ
  obtain ⟨f₀, hf₀⟩ := Finite.exists_max
    (fun f : S → A => rewardFunctional R (M.occupancy (detPolicy f) μ))
  refine ⟨f₀, fun π => ?_⟩
  have hx : M.occupancy π μ ∈ convexHull ℝ
      (Set.range fun f : S → A => M.occupancy (detPolicy f) μ) := by
    rw [← hclaim]; exact ⟨π, rfl⟩
  obtain ⟨_, ⟨f, rfl⟩, hle⟩ := hconv.exists_ge_of_mem_convexHull (Set.subset_univ _) hx
  rw [policyValue_eq_functional M hμ, policyValue_eq_functional M hμ]
  exact hle.trans (hf₀ f)

end

end RewardHacking
