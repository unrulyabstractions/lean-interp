import LeanInterp.RewardHacking.Impossibility
import LeanInterp.RewardHacking.FinitePolicySets
import LeanInterp.RewardHacking.Skalse

/-!
# Sanity checks for the Skalse et al. results

The theorems of `Impossibility.lean` and `FinitePolicySets.lean` carry hypotheses. This file
shows that the hypotheses hold in concrete, non-degenerate cases, and that the conclusions are
not vacuous. We work on the plane `ℝ × ℝ`, where a reward is a linear function.

* `hackable_on_ball`: two different rewards on a ball are hackable, so unhackability is a real
  constraint.
* `sanity_theorem1`: `ℓ₂ = 2 ℓ₁` is unhackable with `ℓ₁` and non-trivial on a ball, so the
  hypotheses of **Theorem 1** hold. Theorem 1 then gives equivalence, as it must.
* `triangle_not_collinear`, `sanity_theorem2`: a triangle of three occupancy vectors meets the
  corrected hypotheses of **Theorem 2**, and the reward it produces is checked to be
  non-trivial and not equivalent to `ℓ₁`.
* `two_policies_counterexample`: **the printed Theorem 2 fails for two policies.** With two
  occupancy vectors, the only non-trivial rewards unhackable with `ℓ₁` are equivalent to it.
* `printed_theorem2_fails_in_mdp`, `printed_corollary3_fails_in_mdp`: the same failure inside a
  genuine finite MDP, `oneStateMDP`, checked against every hypothesis of the printed
  statements (finite set, two policies with different occupancy vectors, `|A| > 1`, all states
  reachable).
-/

namespace RewardHacking

open Set

/-- The first coordinate as a reward. -/
def fstReward : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ

/-- The second coordinate as a reward. -/
def sndReward : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

/-- The open unit ball of the plane, a rich set of occupancy vectors. -/
def unitBall : Set (ℝ × ℝ) := Metric.ball 0 1

/-- The whole plane is the affine hull of the unit ball. -/
theorem unitBall_containsRelativelyOpen :
    ContainsRelativelyOpen (⊤ : AffineSubspace ℝ (ℝ × ℝ)) unitBall :=
  ⟨unitBall, Metric.isOpen_ball, ⟨0, by simp [unitBall], trivial⟩, fun _ h _ => h⟩

/-- Opposite rewards are hackable on a ball: step right and `fst` rises while `-fst` falls.
So the hypothesis `Unhackable` of Theorem 1 is a real restriction. -/
theorem hackable_on_ball :
    Hackable (fun x => fstReward x) (fun x => (-fstReward) x) unitBall := by
  refine ⟨(0, 0), by simp [unitBall], (1 / 2, 0), ?_, ?_, ?_⟩
  · simp [unitBall, Metric.mem_ball]
    norm_num
  · simp [fstReward]
  · simp [fstReward]

/-- Non-degenerate instance of Theorem 1: `ℓ₂ = 2 ℓ₁` is unhackable with `ℓ₁` and
non-trivial on the unit ball, and the conclusion `Equivalent` follows. -/
theorem sanity_theorem1 :
    Unhackable (fun x => fstReward x) (fun x => (2 • fstReward) x) unitBall ∧
    ¬ Trivial (fun x => fstReward x) unitBall ∧
    ¬ Trivial (fun x => (2 • fstReward) x) unitBall ∧
    Equivalent (fun x => fstReward x) (fun x => (2 • fstReward) x) unitBall := by
  have hnt₁ : ¬ Trivial (fun x => fstReward x) unitBall := by
    intro h
    have := h (0, 0) (by simp [unitBall]) (1 / 2, 0)
      (by simp [unitBall, Metric.mem_ball]; norm_num)
    simp [fstReward] at this
  have hnt₂ : ¬ Trivial (fun x => (2 • fstReward) x) unitBall := by
    intro h
    have := h (0, 0) (by simp [unitBall]) (1 / 2, 0)
      (by simp [unitBall, Metric.mem_ball]; norm_num)
    simp [fstReward] at this
  have hu : Unhackable (fun x => fstReward x) (fun x => (2 • fstReward) x) unitBall := by
    rintro ⟨a, -, b, -, h₁, h₂⟩
    simp at h₁ h₂
    linarith
  exact ⟨hu, hnt₁, hnt₂,
    unhackable_nontrivial_equivalent (L := ⊤) (fun _ _ => trivial) unitBall_containsRelativelyOpen
      hu hnt₁ hnt₂⟩

/-- Three occupancy vectors forming a triangle. -/
def triangle : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}

/-- The triangle is finite. -/
theorem triangle_finite : triangle.Finite := by
  simp [triangle]

/-- The triangle is not contained in a line. -/
theorem triangle_not_collinear : ¬ Collinear ℝ triangle := by
  rw [collinear_iff_of_mem (p₀ := ((0, 0) : ℝ × ℝ)) (by simp [triangle])]
  rintro ⟨v, hv⟩
  obtain ⟨r₁, h₁⟩ := hv (1, 0) (by simp [triangle])
  obtain ⟨r₂, h₂⟩ := hv (0, 1) (by simp [triangle])
  have f₁ := congrArg Prod.fst h₁
  have e₁ := congrArg Prod.snd h₁
  have e₂ := congrArg Prod.snd h₂
  simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_zero, Prod.snd_add,
    Prod.smul_snd, zero_eq_mul] at f₁ e₁ e₂
  rcases e₁ with h | h
  · simp [h] at f₁
  · simp [h] at e₂

/-- Non-degenerate instance of the corrected Theorem 2: the triangle meets its hypotheses, and
for the reward `fst` it yields a non-trivial reward that is unhackable with `fst` and not
equivalent to it. -/
theorem sanity_theorem2 :
    ∃ ℓ₂ : ℝ × ℝ →ₗ[ℝ] ℝ, ¬ Trivial (fun x => ℓ₂ x) triangle ∧
      Unhackable (fun x => fstReward x) (fun x => ℓ₂ x) triangle ∧
      ¬ Equivalent (fun x => fstReward x) (fun x => ℓ₂ x) triangle :=
  exists_unhackable_not_equivalent triangle_finite triangle_not_collinear fstReward

/-- Non-degenerate instance of the corrected Corollary 3: `fst + 3 snd` takes the values
`0, 1, 3` on the triangle, so all values differ, and the triangle has a non-trivial
simplification of it. -/
theorem sanity_corollary3 :
    ∃ ℓ₂ : ℝ × ℝ →ₗ[ℝ] ℝ, ¬ Trivial (fun x => ℓ₂ x) triangle ∧
      IsSimplification (fun x => ℓ₂ x) (fun x => (fstReward + 3 • sndReward) x) triangle := by
  refine exists_simplification triangle_finite triangle_not_collinear ?_
  intro x hx y hy h
  simp only [triangle, mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp [fstReward, sndReward] at h ⊢

/-- The two occupancy vectors of a one-state, two-action MDP at discount `1/2`: always take
action `a` visits `(a, a) = 2`, always take action `b` visits `(b, b) = 2`. -/
def twoPolicies : Set (ℝ × ℝ) := {(2, 0), (0, 2)}

/-- **The printed Theorem 2 is false for two policies.** The set `twoPolicies` is finite and
has two policies with different occupancy vectors, which are the printed hypotheses. Take the
reward `ℓ₁ = snd`, which ranks the second policy higher. Every non-trivial reward `ℓ₂` that is
unhackable with `ℓ₁` ranks the two policies the same way, so it is equivalent to `ℓ₁`. -/
theorem two_policies_counterexample :
    twoPolicies.Finite ∧ (2, 0) ∈ twoPolicies ∧ (0, 2) ∈ twoPolicies ∧
    (((2 : ℝ), (0 : ℝ)) ≠ (0, 2)) ∧
    ∀ ℓ₂ : ℝ × ℝ →ₗ[ℝ] ℝ, ¬ Trivial (fun x => ℓ₂ x) twoPolicies →
      Unhackable (fun x => sndReward x) (fun x => ℓ₂ x) twoPolicies →
      Equivalent (fun x => sndReward x) (fun x => ℓ₂ x) twoPolicies := by
  refine ⟨by simp [twoPolicies], by simp [twoPolicies], by simp [twoPolicies], by simp,
    fun ℓ₂ hnt hu => ?_⟩
  exact equivalent_of_two_policies (p := ((2 : ℝ), (0 : ℝ))) (q := (0, 2))
    (by simp [sndReward]) hnt hu

/-! ### The failure of the printed Theorem 2 inside a real MDP -/

open LeanInterp

noncomputable section

/-- A one-state MDP with two actions and discount `1/2`. Every action leaves the agent in the
only state, so every policy can be told by its action probabilities alone. -/
def oneStateMDP : FiniteMDP Unit (Fin 2) where
  trans _ _ _ := 1
  reward _ _ := 0
  discount := 1 / 2
  trans_nonneg _ _ _ := by norm_num
  trans_sum _ _ := by simp
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num

/-- The deterministic policy that always takes action `i`. -/
def alwaysTake (i : Fin 2) : StationaryPolicy Unit (Fin 2) where
  prob _ a := if a = i then 1 else 0
  prob_nonneg _ a := by split_ifs <;> norm_num
  prob_sum _ := by simp

/-- The agent starts in the only state. -/
def startUnit : Unit → ℝ := fun _ => 1

theorem startUnit_isProbabilityVector : IsProbabilityVector startUnit :=
  ⟨fun _ => by norm_num [startUnit], by simp [startUnit]⟩

/-- In the one-state MDP the state kernel of every policy is the identity matrix. -/
theorem oneStateMDP_stateKernel (π : StationaryPolicy Unit (Fin 2)) :
    oneStateMDP.stateKernel π = 1 := by
  ext s s'
  simp [FiniteMDP.stateKernel, oneStateMDP, π.prob_sum]

/-- The policy `alwaysTake i` has occupancy `2` on action `i` and `0` on the other action. -/
theorem occupancy_alwaysTake (i a : Fin 2) :
    oneStateMDP.occupancy (alwaysTake i) startUnit () a = if a = i then 2 else 0 := by
  have hdist : ∀ t, oneStateMDP.stateDistribution (alwaysTake i) startUnit t () = 1 := by
    intro t
    simp [FiniteMDP.stateDistribution, oneStateMDP_stateKernel, startUnit]
  have hdisc : oneStateMDP.discount = 1 / 2 := rfl
  simp only [FiniteMDP.occupancy, hdist, mul_one, hdisc]
  rw [tsum_geometric_two]
  simp [alwaysTake]

/-- The value of `alwaysTake i` under reward `R` is `2 R(i)`, since its occupancy is `2` on
action `i` and `0` elsewhere. -/
theorem policyValue_alwaysTake (R : Unit → Fin 2 → ℝ) (i : Fin 2) :
    policyValue oneStateMDP startUnit R (alwaysTake i) = 2 * R () i := by
  rw [policyValue_eq_functional _ startUnit_isProbabilityVector, rewardFunctional_apply]
  simp only [occupancy_alwaysTake, Finset.univ_unique, PUnit.default_eq_unit,
    Fin.sum_univ_two, Fin.isValue, Finset.sum_singleton]
  fin_cases i <;> simp [mul_comm]

/-- **The printed Theorem 2 fails inside a genuine MDP.** The MDP is `oneStateMDP`, a finite
MDP with `|A| = 2 > 1` and all states reachable. The policy set `{always 0, always 1}` is
finite and its two policies have different occupancy vectors, so the printed hypotheses hold.
The paper's theorem says "at least two" policies, so a two-element set is allowed. It is the
set of all deterministic policies of this MDP, which the paper names as a case it covers.
Take the reward `R₁` that pays `1` for action `1`. Every reward `R₂` that is non-trivial and
unhackable with `R₁` on this set is equivalent to `R₁`. The paper claims such an `R₂` that is
not equivalent. -/
theorem printed_theorem2_fails_in_mdp :
    ({alwaysTake 0, alwaysTake 1} : Set (StationaryPolicy Unit (Fin 2))).Finite ∧
    oneStateMDP.occupancy (alwaysTake 0) startUnit ≠
      oneStateMDP.occupancy (alwaysTake 1) startUnit ∧
    ∀ R₂ : Unit → Fin 2 → ℝ,
      ¬ Trivial (policyValue oneStateMDP startUnit R₂) {alwaysTake 0, alwaysTake 1} →
      Unhackable (policyValue oneStateMDP startUnit (fun _ a => if a = 1 then 1 else 0))
        (policyValue oneStateMDP startUnit R₂) {alwaysTake 0, alwaysTake 1} →
      Equivalent (policyValue oneStateMDP startUnit (fun _ a => if a = 1 then 1 else 0))
        (policyValue oneStateMDP startUnit R₂) {alwaysTake 0, alwaysTake 1} := by
  have hval := policyValue_alwaysTake
  refine ⟨by simp, ?_, fun R₂ hnt hu => ?_⟩
  · intro h
    have := congrFun (congrFun h ()) 0
    simp [occupancy_alwaysTake] at this
  · refine equivalent_of_two_policies (p := alwaysTake 0) (q := alwaysTake 1) ?_ hnt hu
    rw [hval, hval]
    norm_num


/-- **The printed Corollary 3 fails inside the same MDP.** The policy set
`{always 0, always 1}` has at least two policies, and the reward that pays `1` for action `1`
gives them different values. The corollary promises a non-trivial simplification. There is
none: a simplification must tie the two policies, which makes it trivial.

The hypothesis "`J(π) ≠ J(π')` for all `π, π'`" is read for distinct `π, π'`. Read for all
pairs, it fails at `π = π'`, and the corollary holds vacuously. -/
theorem printed_corollary3_fails_in_mdp :
    ({alwaysTake 0, alwaysTake 1} : Set (StationaryPolicy Unit (Fin 2))).Finite ∧
    alwaysTake 0 ≠ alwaysTake 1 ∧
    policyValue oneStateMDP startUnit (fun _ a => if a = 1 then 1 else 0) (alwaysTake 0) ≠
      policyValue oneStateMDP startUnit (fun _ a => if a = 1 then 1 else 0) (alwaysTake 1) ∧
    ∀ R₂ : Unit → Fin 2 → ℝ,
      ¬ Trivial (policyValue oneStateMDP startUnit R₂) {alwaysTake 0, alwaysTake 1} →
      ¬ IsSimplification (policyValue oneStateMDP startUnit R₂)
        (policyValue oneStateMDP startUnit (fun _ a => if a = 1 then 1 else 0))
        {alwaysTake 0, alwaysTake 1} := by
  refine ⟨by simp, ?_, ?_, fun R₂ hnt => not_isSimplification_of_two hnt⟩
  · intro h
    have := congrArg (fun π => π.prob () 0) h
    simp [alwaysTake] at this
  · rw [policyValue_alwaysTake, policyValue_alwaysTake]
    norm_num

end

end RewardHacking
