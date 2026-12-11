import LeanInterp.RewardHacking.Impossibility
import LeanInterp.RewardHacking.KarwowskiGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The projected angle between rewards (Karwowski et al. 2023, Definition 2, Proposition 2)

Karwowski et al. measure how far a proxy reward is from the true reward by an angle. A reward
`r` only matters through the returns `⟪r, η⟫` of the occupancy vectors `η`, and differences
of two occupancy vectors lie in the **direction space** `D` of the affine hull of the occupancy
vectors. The **projected angle** is the angle between the orthogonal projections of the two
rewards onto `D`. The paper calls the projection `M_τ`.

**Our reading of `M_τ`.** The paper says `M_τ` projects onto "`span(Ω)`". We project onto the
direction space `D` of the affine hull, the span of the differences of occupancy vectors. This
is the only reading under which Proposition 2 holds. In an MDP with discount below one, every
occupancy vector has the same total mass, so adding a constant to a reward changes every return
by the same amount and leaves the policy order alone. The direction space ignores that shift.
The linear span of the occupancy vectors does not.

**Non-triviality.** Proposition 2 as printed needs both rewards to be non-constant on the
occupancy set. If both are constant, they induce the same ordering, but both projections are zero
and Mathlib's angle with `0` is `π/2`, not `0`. We add this hypothesis.

Main declarations:

* `direction`, `projectedAngle`: the direction space and the angle (Definition 2).
* `equivalent_of_projectedAngle_eq_zero`: angle `0` implies the same ordering of policies.
* `projectedAngle_eq_zero_of_equivalent`: for non-constant rewards on a set with a relatively
  open piece, the same ordering implies angle `0`. Together, **Proposition 2**.
-/

open InnerProductGeometry Real

namespace RewardHacking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **direction space** of the occupancy set `X`: the span of the differences of its points.
-/
def direction (X : Set E) : Submodule ℝ E := (affineSpan ℝ X).direction

/-- The **projected angle** `arg(R₀, R₁)` (Definition 2): the angle between the orthogonal
projections of the two rewards onto the direction space of `X`. -/
noncomputable def projectedAngle (X : Set E) (r₀ r₁ : E) : ℝ :=
  angle ((direction X).starProjection r₀) ((direction X).starProjection r₁)

/-- A reward and its projection onto the direction space agree on every vector of the space. -/
theorem inner_starProjection_eq {K : Submodule ℝ E} (r : E) {v : E} (hv : v ∈ K) :
    inner ℝ (K.starProjection r) v = inner ℝ r v := by
  have := K.starProjection_inner_eq_zero r v hv
  rw [inner_sub_left, sub_eq_zero] at this
  exact this.symm

/-- **Proposition 2, easy half.** If the projected angle is `0`, the two rewards order the
points of `X` the same way. -/
theorem equivalent_of_projectedAngle_eq_zero {X : Set E} {r₀ r₁ : E}
    (h : projectedAngle X r₀ r₁ = 0) :
    Equivalent (fun x => inner ℝ r₀ x) (fun x => inner ℝ r₁ x) X := by
  obtain ⟨-, c, hc, hcm⟩ := angle_eq_zero_iff.1 h
  intro x hx y hy
  have hv : x - y ∈ direction X := AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ X hx) (subset_affineSpan ℝ X hy)
  have h₀ := inner_starProjection_eq (K := direction X) r₀ hv
  have h₁ := inner_starProjection_eq (K := direction X) r₁ hv
  rw [hcm, real_inner_smul_left, h₀] at h₁
  simp only [inner_sub_right] at h₁
  constructor <;> intro hle <;> nlinarith

/-- **Proposition 2, hard half.** Suppose `X` contains a relatively open piece of its affine
hull, and both rewards are non-constant on `X`. If they order `X` the same way, the projected
angle is `0`. -/
theorem projectedAngle_eq_zero_of_equivalent {X : Set E} {r₀ r₁ : E}
    (hopen : ContainsRelativelyOpen (affineSpan ℝ X) X)
    (t₀ : ¬ Trivial (fun x => inner ℝ r₀ x) X) (t₁ : ¬ Trivial (fun x => inner ℝ r₁ x) X)
    (h : Equivalent (fun x => inner ℝ r₀ x) (fun x => inner ℝ r₁ x) X) :
    projectedAngle X r₀ r₁ = 0 := by
  obtain ⟨c, hc, hxy⟩ := unhackable_nontrivial_affine (ℓ₁ := innerₛₗ ℝ r₀) (ℓ₂ := innerₛₗ ℝ r₁)
    (subset_affineSpan ℝ X) hopen (unhackable_of_equivalent h) t₀ t₁
  set K := direction X with hK
  set w := r₁ - c • r₀ with hw
  have hker : K ≤ LinearMap.ker (innerₛₗ ℝ w) := by
    rw [hK, direction, direction_affineSpan, vectorSpan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have := hxy x hx y hy
    simp only [innerₛₗ_apply_apply] at this
    rw [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
    change inner ℝ w (x - y) = 0
    rw [hw, inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right]
    linarith
  -- the projection of `w` is orthogonal to `K` and lies in `K`, so it is zero
  have hm : K.starProjection w = 0 := by
    have hmem : K.starProjection w ∈ K := K.starProjection_apply_mem w
    have h0 := inner_starProjection_eq (K := K) w hmem
    have : inner ℝ w (K.starProjection w) = 0 := by simpa using hker hmem
    rw [this] at h0
    exact inner_self_eq_zero.1 h0
  have hP : K.starProjection r₁ = c • K.starProjection r₀ := by
    have := hm
    rw [hw, map_sub, map_smul, sub_eq_zero] at this
    exact this
  have hne : K.starProjection r₀ ≠ 0 := by
    intro h0
    refine t₀ fun x hx y hy => ?_
    have hv : x - y ∈ K := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ X hx) (subset_affineSpan ℝ X hy)
    have := inner_starProjection_eq (K := K) r₀ hv
    rw [h0, inner_zero_left, inner_sub_right] at this
    linarith
  change angle (K.starProjection r₀) (K.starProjection r₁) = 0
  rw [hP, angle_smul_right_of_pos _ _ hc, angle_self hne]

end RewardHacking
