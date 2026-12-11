import LeanInterp.RewardHacking.KarwowskiPolytope
import LeanInterp.RewardHacking.SkalseSanity

/-!
# Sanity check for the occupancy polytope

In the one-state MDP `oneStateMDP` of `SkalseSanity.lean`, with start distribution `startUnit`,
the occupancy vector of a policy is `(2 π(0), 2 π(1))`. The occupancy set is the segment between
`(2, 0)` and `(0, 2)`, the convex hull of the two deterministic policies. So
`OccupancyPolytopeClaim` (Proposition 1 of Karwowski et al.) holds here, and
`exists_deterministic_optimal` applies to a real MDP.

* `occupancy_oneState`: the occupancy of every policy.
* `oneStateMDP_polytopeClaim`: Proposition 1 holds in `oneStateMDP`.
* `sanity_deterministic_optimal`: every reward has a deterministic optimal policy there.
-/

open LeanInterp Finset

namespace RewardHacking

noncomputable section

/-- In the one-state MDP, the occupancy of `π` on action `a` is `2 π(a)`. -/
theorem occupancy_oneState (π : StationaryPolicy Unit (Fin 2)) (a : Fin 2) :
    oneStateMDP.occupancy π startUnit () a = 2 * π.prob () a := by
  have hdist : ∀ t, oneStateMDP.stateDistribution π startUnit t () = 1 := by
    intro t
    simp [FiniteMDP.stateDistribution, oneStateMDP_stateKernel, startUnit]
  have hdisc : oneStateMDP.discount = 1 / 2 := rfl
  simp only [FiniteMDP.occupancy, hdist, mul_one, hdisc]
  rw [tsum_geometric_two, mul_comm]

/-- **Proposition 1 holds in `oneStateMDP`.** The occupancy set is the segment between the two
deterministic occupancy vectors. -/
theorem oneStateMDP_polytopeClaim : OccupancyPolytopeClaim oneStateMDP startUnit := by
  set e₀ : Unit → Fin 2 → ℝ := oneStateMDP.occupancy (detPolicy fun _ => 0) startUnit with he₀
  set e₁ : Unit → Fin 2 → ℝ := oneStateMDP.occupancy (detPolicy fun _ => 1) startUnit with he₁
  have hrange : (Set.range fun f : Unit → Fin 2 => oneStateMDP.occupancy (detPolicy f) startUnit)
      = {e₀, e₁} := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      have : f = (fun _ => 0) ∨ f = (fun _ => 1) := by
        rcases Fin.exists_fin_two.1 ⟨f (), rfl⟩ with h | h
        · exact Or.inl (funext fun _ => h)
        · exact Or.inr (funext fun _ => h)
      rcases this with rfl | rfl <;> simp [he₀, he₁]
    · rintro (rfl | rfl)
      · exact ⟨fun _ => 0, rfl⟩
      · exact ⟨fun _ => 1, rfl⟩
  unfold OccupancyPolytopeClaim
  rw [hrange, convexHull_pair]
  ext x
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨π.prob () 0, π.prob () 1, π.prob_nonneg () 0, π.prob_nonneg () 1, ?_, ?_⟩
    · simpa [Fin.sum_univ_two] using π.prob_sum ()
    · funext u a
      cases u
      change _ = oneStateMDP.occupancy π startUnit () a
      rw [he₀, he₁]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, occupancy_oneState]
      fin_cases a <;> simp [detPolicy, mul_comm]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨⟨fun _ i => if i = 0 then a else b, fun _ i => by split_ifs <;> assumption,
      fun _ => by simp [Fin.sum_univ_two, hab]⟩, ?_⟩
    funext u i
    cases u
    change oneStateMDP.occupancy _ startUnit () i = _
    rw [he₀, he₁]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, occupancy_oneState]
    fin_cases i <;> simp [detPolicy, mul_comm]

/-- Every reward has a deterministic optimal policy in `oneStateMDP`. -/
theorem sanity_deterministic_optimal (R : Unit → Fin 2 → ℝ) :
    ∃ f : Unit → Fin 2, ∀ π : StationaryPolicy Unit (Fin 2),
      policyValue oneStateMDP startUnit R π ≤
        policyValue oneStateMDP startUnit R (detPolicy f) :=
  exists_deterministic_optimal oneStateMDP startUnit_isProbabilityVector
    oneStateMDP_polytopeClaim R

end

end RewardHacking
