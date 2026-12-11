import LeanInterp.RewardHacking.PolytopeSanity

/-!
# Sanity check for Skalse et al., Theorem 1, in a finite MDP

`theorem1_mdp` assumes that the occupancy vectors of the policy set contain a relatively open
piece of their affine hull. This file shows that the assumption holds in a real MDP, with
rewards that are non-trivial and unhackable, so the theorem is not vacuous.

The MDP is `oneStateMDP`: one state, two actions, discount `1/2`. A stationary policy plays
action `0` with probability `p`, and its occupancy vector is `(2p, 2 - 2p)`. These vectors fill
the segment from `(2, 0)` to `(0, 2)`, which is a relatively open piece of the line
`x₀ + x₁ = 2`, the affine hull.

* `oneStateMDP_allPoliciesFillOpenPiece`: the open-piece claim holds for the set of all
  stationary policies, so `corollary1_mdp` applies here without further assumptions.
* `sanity_theorem1_mdp`: the reward `R₂ = 2 R₁` is unhackable with `R₁` and non-trivial on all
  stationary policies. `theorem1_mdp` then says that the two are equivalent, and we check that
  its hypotheses hold.
-/

open LeanInterp

namespace RewardHacking

noncomputable section

/-- The sum of the two coordinates of an occupancy vector, as a linear map. -/
def coordSum : (Unit → Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x () 0 + x () 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The line `x₀ + x₁ = 2` of the plane of occupancy vectors, as an affine subspace. -/
def occupancyLine : AffineSubspace ℝ (Unit → Fin 2 → ℝ) :=
  AffineSubspace.comap coordSum.toAffineMap (AffineSubspace.mk' (2 : ℝ) ⊥)

theorem mem_occupancyLine {x : Unit → Fin 2 → ℝ} : x ∈ occupancyLine ↔ x () 0 + x () 1 = 2 := by
  simp [occupancyLine, coordSum, AffineSubspace.mem_comap, AffineSubspace.mem_mk', sub_eq_zero]

/-- Every occupancy vector of `oneStateMDP` lies on the line `x₀ + x₁ = 2`, so the affine hull
of the occupancy vectors lies in that line. -/
theorem occupancyHull_le_line : occupancyHull oneStateMDP startUnit ≤ occupancyLine := by
  refine affineSpan_le.2 ?_
  rintro _ ⟨π, rfl⟩
  rw [SetLike.mem_coe, mem_occupancyLine]
  change oneStateMDP.occupancy π startUnit () 0 + oneStateMDP.occupancy π startUnit () 1 = 2
  rw [occupancy_oneState, occupancy_oneState]
  have := π.prob_sum ()
  simp at this
  linarith

/-- The policy that plays each action with probability `1/2`. -/
def uniformPolicy : StationaryPolicy Unit (Fin 2) where
  prob _ _ := 1 / 2
  prob_nonneg _ _ := by norm_num
  prob_sum _ := by simp

/-- The open set of vectors with both coordinates positive. -/
def openBox : Set (Unit → Fin 2 → ℝ) := {x | 0 < x () 0} ∩ {x | 0 < x () 1}

theorem isOpen_openBox : IsOpen openBox := by
  have h0 : Continuous fun x : Unit → Fin 2 → ℝ => x () 0 := by fun_prop
  have h1 : Continuous fun x : Unit → Fin 2 → ℝ => x () 1 := by fun_prop
  exact IsOpen.inter (isOpen_lt continuous_const h0) (isOpen_lt continuous_const h1)

/-- **The open-piece hypothesis holds in `oneStateMDP`.** Every point of the line with both
coordinates positive is the occupancy vector of a stationary policy. -/
theorem oneStateMDP_allPoliciesFillOpenPiece :
    AllPoliciesFillOpenPiece oneStateMDP startUnit := by
  refine ⟨openBox, isOpen_openBox, ⟨oneStateMDP.occupancy uniformPolicy startUnit, ?_, ?_⟩, ?_⟩
  · simp [openBox, occupancy_oneState, uniformPolicy]
  · exact subset_affineSpan ℝ _ ⟨uniformPolicy, rfl⟩
  · rintro x ⟨hx0, hx1⟩ hxL
    replace hx0 : 0 < x () 0 := hx0
    replace hx1 : 0 < x () 1 := hx1
    have hsum := mem_occupancyLine.1 (occupancyHull_le_line hxL)
    refine ⟨⟨fun _ a => x () a / 2, fun _ a => ?_, fun _ => ?_⟩, Set.mem_univ _, ?_⟩
    · fin_cases a <;> simp <;> linarith
    · simp only [Fin.sum_univ_two]; linarith
    · funext u a
      cases u
      change oneStateMDP.occupancy _ startUnit () a = x () a
      rw [occupancy_oneState]
      fin_cases a <;> simp <;> ring

/-- The reward that pays `1` for action `1`. -/
def payAction1 : Unit → Fin 2 → ℝ := fun _ a => if a = 1 then 1 else 0

/-- **Theorem 1 (Skalse et al.), non-degenerate instance in a finite MDP.** On the set of all
stationary policies of `oneStateMDP`, the rewards `R₁ = payAction1` and `R₂ = 2 R₁` are
non-trivial and unhackable, and `theorem1_mdp` applies: the open-piece hypothesis is
`oneStateMDP_allPoliciesFillOpenPiece`. The conclusion, equivalence, is as it should be. -/
theorem sanity_theorem1_mdp :
    Unhackable (policyValue oneStateMDP startUnit payAction1)
      (policyValue oneStateMDP startUnit (2 • payAction1)) Set.univ ∧
    ¬ Trivial (policyValue oneStateMDP startUnit payAction1) Set.univ ∧
    ¬ Trivial (policyValue oneStateMDP startUnit (2 • payAction1)) Set.univ ∧
    Equivalent (policyValue oneStateMDP startUnit payAction1)
      (policyValue oneStateMDP startUnit (2 • payAction1)) Set.univ := by
  have hdouble : ∀ π, policyValue oneStateMDP startUnit (2 • payAction1) π =
      2 * policyValue oneStateMDP startUnit payAction1 π := by
    intro π
    rw [policyValue_eq_functional _ startUnit_isProbabilityVector,
      policyValue_eq_functional _ startUnit_isProbabilityVector, rewardFunctional_apply,
      rewardFunctional_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [payAction1, Pi.smul_apply]
    ring
  have hnt : ¬ Trivial (policyValue oneStateMDP startUnit payAction1) Set.univ := by
    intro h
    have := h (alwaysTake 0) trivial (alwaysTake 1) trivial
    rw [policyValue_alwaysTake, policyValue_alwaysTake] at this
    simp [payAction1] at this
  have hnt₂ : ¬ Trivial (policyValue oneStateMDP startUnit (2 • payAction1)) Set.univ := by
    intro h
    apply hnt
    intro π _ π' _
    have := h π trivial π' trivial
    rw [hdouble, hdouble] at this
    linarith
  have hu : Unhackable (policyValue oneStateMDP startUnit payAction1)
      (policyValue oneStateMDP startUnit (2 • payAction1)) Set.univ := by
    rintro ⟨π, -, π', -, h₁, h₂⟩
    rw [hdouble, hdouble] at h₂
    linarith
  exact ⟨hu, hnt, hnt₂,
    theorem1_mdp oneStateMDP startUnit_isProbabilityVector
      oneStateMDP_allPoliciesFillOpenPiece hu hnt hnt₂⟩

end

end RewardHacking
