import LeanInterp.RewardHacking.KarwowskiGeometry
import LeanInterp.RewardHacking.PolytopeSanity

/-!
# Karwowski et al., Theorem 1 fails above `π/2`, inside a real MDP

`KarwowskiGeometry.lean` shows that Theorem 1 (Optimal Stopping) needs `θ ≤ π/2`, but only
in the line `ℝ`. Here we build the counterexample in an actual MDP, the one-state MDP
`oneStateMDP` with two actions and discount `1/2`, so that every object is the paper's own.

The paper's setting, read in full:

* a finite MDP, with occupancy vectors `η π ∈ ℝ^{|S||A|}` and `J_R(π) = η π · R`;
* the set `Ω` of occupancy vectors of all stationary policies, and `Mτ`, the orthogonal
  projection onto `span Ω`;
* `arg(R₀, R₁)`, the angle between `Mτ R₀` and `Mτ R₁`;
* **Theorem 1.** For any reward `R₁`, any `θ ∈ [0, π]` and any two policies `πA`, `πB`, there
  is a reward `R₀` with `arg(R₀, R₁) ≤ θ` and `J_{R₀}(πA) > J_{R₀}(πB)` if and only if
  `(J_{R₁}(πB) - J_{R₁}(πA)) / ‖η πB - η πA‖ < sin θ ‖Mτ R₁‖`.

In `oneStateMDP` the occupancy of `alwaysTake i` is `2` on action `i` and `0` on the other, so
`span Ω` is the whole plane and `Mτ` is the identity. With `R₁` the unit vector along
`η πB - η πA` and any `θ ∈ (π/2, π]`, a reward exists that loses on the step, but the
inequality fails. The standing assumptions of the paper (finite MDP, `|A| > 1`, all states
reachable) all hold.

Main declarations:

* `occVec`, `occupancySet`, `occupancyProjection`: the paper's `η`, `Ω` and `Mτ`.
* `occupancyProjection_eq_self`: `Mτ` is the identity here.
* `karwowski_theorem1_fails_in_mdp`: the counterexample, for every `θ ∈ (π/2, π]`.

The paper's text names `span Ω` as the range of `Mτ`, and we use that. If `Mτ` projected onto
the direction space of the affine hull instead, this plane has a one-dimensional range and the
example would apply only at `θ = π`, where the right-hand side `sin π ‖Mτ R₁‖` is `0` for every
`Mτ`. We have not formalized that variant.
-/

open InnerProductGeometry Real LeanInterp

namespace RewardHacking

noncomputable section

/-- Reward vectors and occupancy vectors of `oneStateMDP`, as points of the plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The occupancy vector `η π` of a policy in `oneStateMDP`, as a point of the plane. -/
def occVec (pol : StationaryPolicy Unit (Fin 2)) : Plane :=
  !₂[oneStateMDP.occupancy pol startUnit () 0, oneStateMDP.occupancy pol startUnit () 1]

/-- The paper's `Ω`: occupancy vectors of all stationary policies of `oneStateMDP`. -/
def occupancySet : Set Plane := Set.range occVec

/-- The paper's `Mτ`: orthogonal projection onto `span Ω`. -/
def occupancyProjection : Plane →L[ℝ] Plane :=
  (Submodule.span ℝ occupancySet).starProjection

/-- A reward vector `R` as a reward function of `oneStateMDP`. -/
def toReward (R : Plane) : Unit → Fin 2 → ℝ := fun _ a => R a

/-- The paper's `J_R(π)` in `oneStateMDP`. -/
def returnOf (R : Plane) (pol : StationaryPolicy Unit (Fin 2)) : ℝ :=
  policyValue oneStateMDP startUnit (toReward R) pol

theorem occVec_alwaysTake_zero : occVec (alwaysTake 0) = !₂[2, 0] := by
  simp [occVec, occupancy_alwaysTake]

theorem occVec_alwaysTake_one : occVec (alwaysTake 1) = !₂[0, 2] := by
  simp [occVec, occupancy_alwaysTake]

theorem returnOf_alwaysTake (R : Plane) (i : Fin 2) : returnOf R (alwaysTake i) = 2 * R i :=
  policyValue_alwaysTake (toReward R) i

/-- Every point of the plane is a combination of the two deterministic occupancy vectors, so
`span Ω` is the whole plane. -/
theorem mem_span_occupancySet (v : Plane) : v ∈ Submodule.span ℝ occupancySet := by
  have h0 : !₂[(2 : ℝ), 0] ∈ Submodule.span ℝ occupancySet :=
    Submodule.subset_span ⟨alwaysTake 0, by simpa using occVec_alwaysTake_zero⟩
  have h1 : !₂[(0 : ℝ), 2] ∈ Submodule.span ℝ occupancySet :=
    Submodule.subset_span ⟨alwaysTake 1, occVec_alwaysTake_one⟩
  have hv : v = (v 0 / 2) • !₂[(2 : ℝ), 0] + (v 1 / 2) • !₂[(0 : ℝ), 2] := by
    ext i; fin_cases i <;> simp
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

/-- In `oneStateMDP` the projection `Mτ` is the identity. -/
theorem occupancyProjection_eq_self (v : Plane) : occupancyProjection v = v :=
  Submodule.starProjection_eq_self_iff.mpr (mem_span_occupancySet v)

/-- The proxy: a unit vector along the step `η(always 1) - η(always 0) = (-2, 2)`. -/
def proxyAlongStep : Plane := !₂[-(√2 / 2), √2 / 2]

/-- **Theorem 1 of Karwowski et al. fails for every `θ ∈ (π/2, π]`, in a real MDP.**
Take `oneStateMDP`, the policies `πA = always 0` and `πB = always 1`, and the proxy
`R₁ = (-√2/2, √2/2)`, which gains `2√2` along the step. The right-hand side of the printed
inequality is `1 < sin θ`, which is false. Yet the reward
`R₀ = cos θ · R₁ + sin θ · (√2/2, √2/2)` has `arg(R₀, R₁) = θ` and `J_{R₀}(πA) > J_{R₀}(πB)`.
So the "if" direction of the printed equivalence fails: a losing reward exists, and the
inequality does not hold. -/
theorem karwowski_theorem1_fails_in_mdp {θ : ℝ} (hθ : π / 2 < θ) (hθπ : θ ≤ π) :
    (∃ R₀ : Plane, angle (occupancyProjection R₀) (occupancyProjection proxyAlongStep) ≤ θ ∧
      returnOf R₀ (alwaysTake 1) < returnOf R₀ (alwaysTake 0)) ∧
    ¬ ((returnOf proxyAlongStep (alwaysTake 1) - returnOf proxyAlongStep (alwaysTake 0)) /
        ‖occVec (alwaysTake 1) - occVec (alwaysTake 0)‖ <
      Real.sin θ * ‖occupancyProjection proxyAlongStep‖) := by
  have hs2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcos : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ (by linarith [Real.pi_pos])
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hθπ
  have hnorm : ‖proxyAlongStep‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [proxyAlongStep, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp [hs2]
    norm_num
  refine ⟨⟨!₂[√2 / 2 * (Real.sin θ - Real.cos θ), √2 / 2 * (Real.sin θ + Real.cos θ)], ?_, ?_⟩, ?_⟩
  · rw [occupancyProjection_eq_self, occupancyProjection_eq_self, angle, hnorm]
    have hn0 : ‖(!₂[√2 / 2 * (Real.sin θ - Real.cos θ), √2 / 2 * (Real.sin θ + Real.cos θ)] :
        Plane)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sqrt_eq_one]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hin : inner ℝ (!₂[√2 / 2 * (Real.sin θ - Real.cos θ),
        √2 / 2 * (Real.sin θ + Real.cos θ)] : Plane) proxyAlongStep = Real.cos θ := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, proxyAlongStep]
      simp
      nlinarith [hs2]
    rw [hn0, hin, one_mul, div_one, Real.arccos_cos (by linarith [Real.pi_pos]) hθπ]
  · rw [returnOf_alwaysTake, returnOf_alwaysTake]
    simp
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  · intro h
    rw [occupancyProjection_eq_self, hnorm, mul_one, returnOf_alwaysTake, returnOf_alwaysTake,
      occVec_alwaysTake_zero, occVec_alwaysTake_one] at h
    have hd : ‖(!₂[(0 : ℝ), 2] - !₂[(2 : ℝ), 0] : Plane)‖ = 2 * √2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, zero_sub, even_two,
        Even.neg_pow, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
      rw [show ((2 : ℝ) ^ 2 + 2 ^ 2) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hd] at h
    have hsq : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    simp only [Fin.isValue, proxyAlongStep, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, mul_neg, sub_neg_eq_add] at h
    have hsin1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    rw [div_lt_iff₀ (by positivity)] at h
    nlinarith

end

end RewardHacking
