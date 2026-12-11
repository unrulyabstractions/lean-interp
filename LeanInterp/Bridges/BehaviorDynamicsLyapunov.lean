import LeanInterp.BehaviorDynamics.Xeno
import LeanInterp.CategoricalLyapunov.Discrete
import LeanInterp.Bridges.FunctorialDynamicsLyapunov
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Bridge: the mass off the argmax set is a categorical Lyapunov function

Theorem 4 of the behavior-dynamics layer (`BehaviorDynamics/Xeno.lean`) says that iterated
xenoreproduction has a Lyapunov function `V(q) = 1 - q(S)`. Ames, Moeller and Tabuada define a
Lyapunov morphism for the flow of a map `F` (`CategoricalLyapunov/Discrete.lean`): a function
squeezed between two order isomorphisms of the distance to the equilibrium, and not increasing
along `F`. This file shows that `V` meets that definition exactly.

The state space is the probability simplex with the `ℓ¹` metric, so that the distance to a point
mass is twice the mass off the point. The equilibrium is the point mass on the unique reward
maximizer `y₀`. The map `F` is one round of tilting.

* `Simplex`, `pointMass`, `tiltMap`: the state space, the equilibrium and the map.
* `dist_pointMass`: the `ℓ¹` distance to the point mass is `2 (1 - q y₀)`.
* `tiltMap_pointMass`: the point mass is an equilibrium.
* `xeno_discreteLyapunov`: **`V` is a `DiscreteLyapunov` function of `tiltMap` at `pointMass`,**
  with both squeezing isomorphisms equal to halving.

* `xeno_epsilon_delta_stable`: stability of the point mass in the metric neighbourhoods. Every
  `ε` has a `δ` such that a start within `δ` of the point mass stays within `ε` for all rounds.
  It follows from `xeno_discreteLyapunov` and the ball lemmas `sublevel_contains_ball` and
  `sublevel_inside_ball` of `FunctorialDynamicsLyapunov`. It does not use the sublevel filter.

We prove this for a unique maximizer, where the equilibrium is a point. For a larger argmax set the
equilibrium is a set, and the pointwise definition of `Discrete.lean` does not apply.
`Bridges/BehaviorDynamicsTies.lean` treats that case.
-/

open NNReal LeanInterp.CategoricalLyapunov.TypeSetting

namespace LeanInterp.Bridges

open Finset LeanInterp LeanInterp.BehaviorDynamics

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The probability simplex with the `ℓ¹` metric.** -/
abbrev Simplex (Y : Type) [Fintype Y] : Type :=
  {q : PiLp 1 (fun _ : Y => ℝ) // IsProbabilityVector q.ofLp}

/-- The point mass on `y₀`. -/
def pointMass (y₀ : Y) : Simplex Y :=
  ⟨WithLp.toLp 1 fun y => if y = y₀ then 1 else 0, by
    refine ⟨fun y => ?_, ?_⟩
    · simp only; split_ifs <;> norm_num
    · simp⟩

/-- **One round of xenoreproduction as a map on the simplex.** -/
noncomputable def tiltMap (r : Y → ℝ) (t : ℝ) (q : Simplex Y) : Simplex Y :=
  ⟨WithLp.toLp 1 (Bridges.tilt q.val.ofLp r t), by
    simpa only [WithLp.ofLp_toLp] using tilt_isProbabilityVector q.property r t⟩

/-- **The `ℓ¹` distance to a point mass** is twice the mass off the point. -/
theorem dist_pointMass (y₀ : Y) (q : Simplex Y) :
    dist q (pointMass y₀) = 2 * (1 - q.val.ofLp y₀) := by
  have hq := q.property
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  simp only [pointMass, WithLp.ofLp_toLp, Real.dist_eq]
  rw [← add_sum_erase univ _ (mem_univ y₀)]
  have h1 : |q.val.ofLp y₀ - 1| = 1 - q.val.ofLp y₀ := by
    rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hq.le_one y₀])
  have h2 : ∑ y ∈ univ.erase y₀, |q.val.ofLp y - if y = y₀ then 1 else 0| = 1 - q.val.ofLp y₀ := by
    have : ∀ y ∈ univ.erase y₀, |q.val.ofLp y - if y = y₀ then 1 else 0| = q.val.ofLp y := by
      intro y hy
      have hne := ne_of_mem_erase hy
      simp only [hne, ite_false, sub_zero]
      exact abs_of_nonneg (hq.1 y)
    rw [sum_congr rfl this]
    have := add_sum_erase univ q.val.ofLp (mem_univ y₀)
    linarith [hq.2]
  simp only [ite_true]
  rw [h1, h2]
  ring

variable {r : Y → ℝ} {t : ℝ} {y₀ : Y}

/-- **The point mass on the maximizer is an equilibrium of the tilt.** -/
theorem tiltMap_pointMass (r : Y → ℝ) (t : ℝ) (y₀ : Y) :
    tiltMap r t (pointMass y₀) = pointMass y₀ := by
  refine Subtype.ext (WithLp.ofLp_injective 1 (funext fun y => ?_))
  simp only [tiltMap, pointMass, WithLp.ofLp_toLp, tilt_eq, tiltNorm]
  by_cases h : y = y₀
  · subst h
    simp [Finset.sum_ite_eq']
  · simp [h]

/-- The Lyapunov function `V(q) = 1 - q(y₀)` as a nonnegative real. -/
noncomputable def lyapunovNN (y₀ : Y) (q : Simplex Y) : ℝ≥0 := Real.toNNReal (1 - q.val.ofLp y₀)

/-- **The mass off the argmax is a categorical Lyapunov function** (Theorem 4 meets Ames,
Moeller and Tabuada). Let `y₀` be the unique maximizer of `r` and `t ≥ 0`. Then `V(q) = 1 -
q(y₀)` is a `DiscreteLyapunov` function of the tilt map at the point mass on `y₀`. -/
theorem xeno_discreteLyapunov (hmax : ∀ y, y ≠ y₀ → r y < r y₀) (ht : 0 ≤ t) :
    DiscreteLyapunov (tiltMap r t) (pointMass y₀) (lyapunovNN y₀) := by
  have hhalf : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  let half : ℝ≥0 ≃o ℝ≥0 := OrderIso.mulRight₀ 2⁻¹ hhalf
  have hV : ∀ q : Simplex Y, (half (nnDist q (pointMass y₀)) : ℝ) = 1 - q.val.ofLp y₀ := by
    intro q
    have hd := dist_pointMass y₀ q
    have hle := q.property.le_one y₀
    change ((nnDist q (pointMass y₀) * 2⁻¹ : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, coe_nnDist, hd]
    simp only [NNReal.coe_inv, NNReal.coe_ofNat]
    ring
  refine ⟨half, half, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have : (half (nnDist q (pointMass y₀)) : ℝ) ≤ (lyapunovNN y₀ q : ℝ) := by
      rw [hV, lyapunovNN, Real.coe_toNNReal _ (by linarith [q.property.le_one y₀])]
    exact_mod_cast this
  · have : (lyapunovNN y₀ q : ℝ) ≤ (half (nnDist q (pointMass y₀)) : ℝ) := by
      rw [hV, lyapunovNN, Real.coe_toNNReal _ (by linarith [q.property.le_one y₀])]
    exact_mod_cast this
  · have hS : ∀ y, r y = r y₀ ↔ y = y₀ := fun y =>
      ⟨fun h => by_contra fun hne => absurd h (hmax y hne).ne, fun h => by rw [h]⟩
    have hle := BehaviorDynamics.lyapunov_tilt_le (r := r) (m := r y₀) q.property ht
      (fun y => by
        by_cases h : y = y₀
        · rw [h]
        · exact (hmax y h).le)
    have hfilter : (univ.filter fun y => r y = r y₀) = {y₀} := by
      ext y; simp [hS]
    simp only [BehaviorDynamics.lyapunov, BehaviorDynamics.argmaxMass, hfilter, sum_singleton]
      at hle
    unfold lyapunovNN
    refine Real.toNNReal_le_toNNReal ?_
    simpa only [tiltMap, WithLp.ofLp_toLp] using hle

/-- **The point mass is stable in the metric neighbourhoods.** For every `ε > 0` there is a
`δ > 0` such that every distribution within `δ` of the point mass on the unique maximizer stays
within `ε` of it after every number of tilting rounds. The statement is about metric balls, not
about the sublevel sets of `V`. It fails for a map that drifts away from its fixed point. -/
theorem xeno_epsilon_delta_stable (hmax : ∀ y, y ≠ y₀ → r y < r y₀) (ht : 0 ≤ t) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ q : Simplex Y, nnDist q (pointMass y₀) < δ →
      ∀ n : ℕ, nnDist ((tiltMap r t)^[n] q) (pointMass y₀) < ε := by
  have hV := xeno_discreteLyapunov hmax ht
  obtain ⟨ε', hε', hin⟩ := FunctorialDynamicsLyapunov.sublevel_inside_ball hV hε
  obtain ⟨δ, hδ, hball⟩ := FunctorialDynamicsLyapunov.sublevel_contains_ball hV hε'
  refine ⟨δ, hδ, fun q hq n => hin _ (lt_of_le_of_lt ?_ (hball q hq))⟩
  exact FunctorialDynamicsLyapunov.lyapunov_iterate_le hV n q

end LeanInterp.Bridges
