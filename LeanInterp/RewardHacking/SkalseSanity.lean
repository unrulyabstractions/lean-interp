import LeanInterp.RewardHacking.Impossibility
import LeanInterp.RewardHacking.FinitePolicySets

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
  simp at f₁ e₁ e₂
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
  refine ⟨by simp [twoPolicies], by simp [twoPolicies], by simp [twoPolicies], by simp, ?_⟩
  intro ℓ₂ hnt hu
  have hne : ℓ₂ (2, 0) ≠ ℓ₂ (0, 2) := fun h => hnt (by
    intro a ha b hb
    simp only [twoPolicies, mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h])
  have hlt : ℓ₂ (2, 0) < ℓ₂ (0, 2) := by
    refine lt_of_le_of_ne (not_lt.1 fun h => hu ⟨(2, 0), by simp [twoPolicies], (0, 2),
      by simp [twoPolicies], by simp [sndReward], h⟩) hne
  intro a ha b hb
  simp only [twoPolicies, mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [sndReward, hlt.le, hlt.not_ge]

end RewardHacking
