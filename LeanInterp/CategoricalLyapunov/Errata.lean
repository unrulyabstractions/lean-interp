import LeanInterp.CategoricalLyapunov.Discrete

/-!
# Errata: statements in the two papers that fail as written

Each theorem below is a Lean counterexample. It meets the papers' definitions: the setting is the
set-based setting of Paper I, Section 4 (`E` a metric space, `T = ℕ`, `R = ℝ≥0`).
The counterexamples are in discrete time. The corresponding continuous-time claims in the papers are not formalized.

1. **Positive definite is not the squeeze** (Paper I, Section 4.1, "Positive Definite Functions").
   Paper I says Definition 8 "is equivalent to `V` being positive
   definite in the usual sense" (`V ≥ 0`, `V = 0` only at `x*`). Definition 8 forces
   `V → ∞` as `‖x‖ → ∞`, because `α` is onto `ℝ≥0`. `bounded_not_posDef`: `V(x) = x² / (1 + x²)`
   is nonnegative, continuous, zero only at `0`, and has no class K lower bound.
2. **Proposition 2 needs the squeeze** (Paper I, Section 4.2). The statement asks only
   `V ≥ 0` and `V = 0` iff `x = x*`, together with `V (F x) ≤ V x`. `weak_lyapunov_not_stable`:
   `F x = 2 x` has a fixed point `0` that is not stable, yet `V 0 = 0`, `V x = 1 / (1 + x²)`
   elsewhere satisfies both conditions. With the squeeze of Definition 8 the proposition holds
   (`discreteStable_iff_exists_lyapunov`). Paper II Theorem 1.1 states the same
   conditions for continuous time. We do not formalize that case.
3. **Stability in the sense of Definition 11 is global** (Paper I, footnote 2: "These are actually
   equivalent", stated for continuous time). `eps_delta_not_stable` refutes the discrete-time
   analogue: `F x = x/2 + (3/2)(x - clamp x)` has `0` stable in the
   `ε`-`δ` sense, but no class K `α` bounds `‖Fᵏ x‖ ≤ α (‖x‖)`, since orbits from `x = 2` are
   unbounded. Definition 11 asks that every orbit be bounded in terms of its start.
4. **The order on the power set is not reflexive** (Paper II, Example 4.8, axiom D3;
   Examples 4.9 to 4.11 use related orders that we do not check).
   The relation `U ≤ V` iff `u ≤ v` for all `u ∈ U, v ∈ V` is not a partial order on `𝒫(ℝ≥0)`:
   `powerset_order_not_refl`. The examples only use sets with one element (deterministic
   systems), where it is the usual order.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory NNReal

namespace LeanInterp.CategoricalLyapunov.Errata

open TypeSetting

/-! ### 1. A positive definite function without class K bounds -/

/-- `V(x) = x² / (1 + x²)` as a function into `ℝ≥0`. -/
noncomputable def boundedV (y : ℝ) : ℝ≥0 := Real.toNNReal (y ^ 2 / (1 + y ^ 2))

/-- `boundedV` is positive definite in the usual sense: nonnegative, zero exactly at `0`. -/
theorem boundedV_usual : (∀ y, boundedV y = 0 ↔ y = 0) := fun y => by
  simp only [boundedV, Real.toNNReal_eq_zero]
  constructor
  · intro h
    have h1 : y ^ 2 / (1 + y ^ 2) = 0 :=
      le_antisymm h (div_nonneg (sq_nonneg y) (by positivity))
    have := (div_eq_zero_iff.1 h1).resolve_right (by positivity)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  · rintro rfl; simp

/-- `boundedV` stays below `1`. -/
theorem boundedV_lt_one (y : ℝ) : boundedV y < 1 := by
  rw [boundedV, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
  rw [NNReal.coe_one, div_lt_one (by positivity)]
  linarith

/-- **Erratum 1.** `boundedV` is not positive definite in the sense of Definition 8: no class K
morphism bounds it from below. -/
theorem bounded_not_posDef (x : 𝟙_ Type ⟶ ℝ) :
    ¬ Nonempty ((metricSetting ℕ ℝ).PosDef x (↾boundedV)) := by
  rintro ⟨hV⟩
  obtain ⟨r, hr⟩ := (classKToOrderIso hV.lower).surjective 1
  have h1 := hV.lower_le ((x PUnit.unit) + r)
  have h2 : (metricSetting ℕ ℝ).norm x ((x PUnit.unit) + r) = r := by
    rw [metricSetting_norm_apply]
    apply NNReal.eq
    simp [coe_nnDist, Real.dist_eq]
  have h3 : hV.lower.toHom r ≤ boundedV ((x PUnit.unit) + r) := by
    have h4 : hV.lower.toHom ((metricSetting ℕ ℝ).norm x ((x PUnit.unit) + r)) ≤
        boundedV ((x PUnit.unit) + r) := h1
    rwa [h2] at h4
  have hr' : hV.lower.toHom r = 1 := hr
  rw [hr'] at h3
  exact absurd (boundedV_lt_one _) (not_lt.2 h3)

/-! ### 2. Proposition 2 with only `V ≥ 0` and `V = 0` iff `x = x*` -/

/-- The map `F x = 2 x` of the line. Its fixed point `0` is unstable. -/
def doubleMap (y : ℝ) : ℝ := 2 * y

theorem doubleMap_iterate (k : ℕ) (y : ℝ) : doubleMap^[k] y = 2 ^ k * y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; simp only [doubleMap]; ring

/-- `0` is not stable for `F x = 2 x`, even in the `ε`-`δ` sense. -/
theorem double_not_epsDelta :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ (k : ℕ) (y : ℝ), dist y 0 < δ → dist (doubleMap^[k] y) 0 < ε := by
  intro h
  obtain ⟨δ, hδ, hδ'⟩ := h 1 one_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / δ) (by norm_num : (1 : ℝ) < 2)
  have := hδ' k (δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  rw [doubleMap_iterate, Real.dist_eq] at this
  have h2 : 1 ≤ 2 ^ k * (δ / 2) := by
    have h4 : 2 < 2 ^ k * δ := by rwa [div_lt_iff₀ hδ] at hk
    have h5 : (2 : ℝ) ^ k * (δ / 2) = 2 ^ k * δ / 2 := by ring
    rw [h5]; linarith
  have h3 : |2 ^ k * (δ / 2) - 0| = 2 ^ k * (δ / 2) := by
    rw [sub_zero]; exact abs_of_pos (by positivity)
  linarith

/-- A function with `V ≥ 0`, `V = 0` only at `0`, and `V (F x) ≤ V x`. -/
noncomputable def weakV (y : ℝ) : ℝ≥0 := if y = 0 then 0 else Real.toNNReal (1 / (1 + y ^ 2))

/-- **Erratum 2.** For `F x = 2 x`, the function `weakV` satisfies Proposition 2's conditions (i)
and (ii), but `0` is not a stable fixed point. -/
theorem weak_lyapunov_not_stable :
    (∀ y, weakV y = 0 ↔ y = 0) ∧ (∀ y, weakV (doubleMap y) ≤ weakV y) ∧
      ¬ TypeSetting.DiscreteStable doubleMap 0 := by
  refine ⟨fun y => ?_, fun y => ?_, fun h => ?_⟩
  · by_cases hy : y = 0
    · simp [weakV, hy]
    · simp only [weakV, hy, ite_false, Real.toNNReal_eq_zero, iff_false, not_le]
      positivity
  · by_cases hy : y = 0
    · simp [weakV, doubleMap, hy]
    · have h2 : doubleMap y ≠ 0 := by simp [doubleMap, hy]
      simp only [weakV, hy, h2, ite_false]
      refine Real.toNNReal_le_toNNReal ?_
      simp only [doubleMap]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg y])
  · exact double_not_epsDelta fun ε hε => eps_delta_of_stable h hε

/-! ### 3. `ε`-`δ` stability without a class K bound -/

/-- The piecewise linear map `F x = x/2` on `[-1, 1]` and `F x = 2x ∓ 3/2` outside. -/
noncomputable def clampMap (x : ℝ) : ℝ := x / 2 + 3 / 2 * (x - max (-1) (min 1 x))

theorem clampMap_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : clampMap x = x / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  simp [clampMap, min_eq_right h2, max_eq_right h1]

theorem clampMap_of_two_le {x : ℝ} (hx : 2 ≤ x) : clampMap x = 2 * x - 3 / 2 := by
  have h1 : (1 : ℝ) ≤ x := by linarith
  simp [clampMap, min_eq_left h1]
  ring

theorem clampMap_orbit_two (k : ℕ) : 2 + (k : ℝ) / 2 ≤ clampMap^[k] 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    rw [Function.iterate_succ_apply', clampMap_of_two_le (by linarith)]
    push_cast
    linarith

theorem clampMap_orbit_small {y : ℝ} (hy : |y| ≤ 1) (k : ℕ) : |clampMap^[k] y| ≤ |y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', clampMap_of_abs_le (ih.trans hy), abs_div]
    norm_num
    linarith [abs_nonneg (clampMap^[k] y)]

/-- **Erratum 3.** `0` is stable for `clampMap` in the `ε`-`δ` sense but not in the sense of
Definition 11, because the orbit of `2` is unbounded. -/
theorem eps_delta_not_stable :
    (∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ (k : ℕ) (y : ℝ), dist y 0 < δ →
        dist (clampMap^[k] y) 0 < ε) ∧ ¬ TypeSetting.DiscreteStable clampMap 0 := by
  refine ⟨fun ε hε => ⟨min ε 1, lt_min hε one_pos, fun k y hy => ?_⟩, ?_⟩
  · rw [Real.dist_eq, sub_zero] at hy ⊢
    exact (clampMap_orbit_small (lt_min_iff.1 hy).2.le k).trans_lt (lt_min_iff.1 hy).1
  · rintro ⟨-, α, hα⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * ((α (nnDist (2 : ℝ) 0) : ℝ)))
    have h1 := hα k 2
    have h2 : (nnDist (clampMap^[k] 2) 0 : ℝ) ≤ α (nnDist (2 : ℝ) 0) := by exact_mod_cast h1
    have h3 : 2 + (k : ℝ) / 2 ≤ (nnDist (clampMap^[k] 2) 0 : ℝ) := by
      rw [coe_nnDist, Real.dist_eq, sub_zero]
      exact (clampMap_orbit_two k).trans (le_abs_self _)
    linarith [(α (nnDist (2 : ℝ) 0)).property]

/-! ### 4. The order on the power set -/

/-- The relation of Paper II, Examples 4.8 to 4.11: `U ≤ V` iff every element of `U` is below
every element of `V`. -/
def setOrder (U V : Set ℝ≥0) : Prop := ∀ u ∈ U, ∀ v ∈ V, u ≤ v

/-- **Erratum 4.** `setOrder` is not reflexive, so it is not a partial order on `𝒫(ℝ≥0)`, which
Axiom D3 asks for. It fails at `{0, 1}`. -/
theorem powerset_order_not_refl : ¬ ∀ U : Set ℝ≥0, setOrder U U := by
  intro h
  have := h {0, 1} 1 (by simp) 0 (by simp)
  exact absurd this (by norm_num)

end LeanInterp.CategoricalLyapunov.Errata
