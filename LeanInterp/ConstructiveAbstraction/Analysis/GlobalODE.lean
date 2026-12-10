import Mathlib

/-!
# Global existence and uniqueness for ODEs with linear growth

Mathlib's Picard-Lindelöf theorem gives a solution of `x' = V(x)` on a short time interval only.
The interval shrinks when `V` is large, so a solution could in principle escape to infinity in
finite time. This file proves the classical fact that it cannot when `V` grows at most linearly,
`‖V x‖ ≤ a + b ‖x‖`. Then a locally Lipschitz `V` has a unique solution on every compact time
interval, in any finite-dimensional (more generally, proper) normed space.

The proof has three steps.

1. **A priori bound.** Gronwall's inequality bounds every solution by the Gronwall bound
   `‖x(t)‖ ≤ gronwallBound ‖x(t₀)‖ b a (t - t₀)`, which stays below some radius `R` on the
   interval.
2. **Truncation.** Replace `V` by `V ∘ r`, where `r` retracts space radially onto the ball of
   radius `R`. The truncated field is globally Lipschitz and bounded, so Picard-Lindelöf gives a
   solution on the whole interval at once.
3. **Removing the truncation.** The truncated field also grows at most linearly, so its solution
   obeys the same bound and never leaves the ball, where `V ∘ r = V`.

Uniqueness needs no growth bound: two solutions on a compact interval have compact images, and a
locally Lipschitz field is Lipschitz on a compact set.

## Main declarations

* `radialRetraction`, `lipschitzWith_radialRetraction`: the retraction onto a ball, 2-Lipschitz.
* `norm_le_gronwallBound_of_linearGrowth`: the a priori bound.
* `exists_hasDerivWithinAt_Icc_of_lipschitzWith`, `exists_truncation`: Picard-Lindelöf on a whole
  interval for a bounded, globally Lipschitz field, and the truncation that produces one.
* `exists_hasDerivWithinAt_Icc_of_linearGrowth`: global existence.
* `eqOn_Icc_of_locallyLipschitz`: uniqueness.
-/

namespace ConstructiveAbstraction

open Metric Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Derivatives within a closed interval -/

section Interval

/-- A derivative within `[a, b]` is a right derivative at every point of `[a, b)`. This is the
form the mean value lemmas and Gronwall's inequality in Mathlib take. -/
theorem hasDerivWithinAt_Ici_of_Icc {a b : ℝ} {φ d : ℝ → E}
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt φ (d t) (Icc a b) t) :
    ∀ t ∈ Ico a b, HasDerivWithinAt φ (d t) (Ici t) t := fun t ht ↦
  (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- A function with a derivative within `[a, b]` at every point of `[a, b]` is continuous there. -/
theorem continuousOn_of_hasDerivWithinAt_Icc {a b : ℝ} {φ d : ℝ → E}
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt φ (d t) (Icc a b) t) : ContinuousOn φ (Icc a b) :=
  fun t ht ↦ (h t ht).continuousWithinAt

end Interval

/-! ## The radial retraction onto a ball -/

section Retraction

/-- The **radial retraction** onto the closed ball of radius `R` about `0`. It fixes the ball and
pulls every point outside the ball back along its ray onto the sphere. -/
noncomputable def radialRetraction (R : ℝ) (x : E) : E := (R / max R ‖x‖) • x

variable {R : ℝ}

/-- The retraction fixes every point of the ball. -/
theorem radialRetraction_of_norm_le (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    radialRetraction R x = x := by
  rw [radialRetraction, max_eq_left hx, div_self hR.ne', one_smul]

/-- The retraction never increases the norm, and its values lie in the ball of radius `R`. -/
theorem norm_radialRetraction_le (hR : 0 < R) (x : E) :
    ‖radialRetraction R x‖ ≤ R ∧ ‖radialRetraction R x‖ ≤ ‖x‖ := by
  have hm : 0 < max R ‖x‖ := lt_max_of_lt_left hR
  have hfactor : 0 ≤ R / max R ‖x‖ := by positivity
  rw [radialRetraction, norm_smul, Real.norm_of_nonneg hfactor]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
  · exact mul_le_of_le_one_left (norm_nonneg x) ((div_le_one hm).mpr (le_max_left _ _))

/-- The radial retraction is 2-Lipschitz in every normed space. Write `λ(x) = R / max R ‖x‖`, so
that `r(x) = λ(x) x`. Then `r(x) - r(y) = λ(x) (x - y) + (λ(x) - λ(y)) y`, and each term has norm
at most `‖x - y‖`. -/
theorem lipschitzWith_radialRetraction (hR : 0 < R) :
    LipschitzWith 2 (radialRetraction (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  set mx := max R ‖x‖
  set my := max R ‖y‖
  have hmx : 0 < mx := lt_max_of_lt_left hR
  have hmy : 0 < my := lt_max_of_lt_left hR
  have hsplit : radialRetraction R x - radialRetraction R y =
      (R / mx) • (x - y) + (R / mx - R / my) • y := by
    simp only [radialRetraction, smul_sub, sub_smul, mx, my]
    abel
  -- The first term: `λ(x) ≤ 1`.
  have h1 : ‖(R / mx) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hmx).mpr (le_max_left _ _))
  -- The second term: `|λ(x) - λ(y)| ‖y‖ = λ(x) (‖y‖ / my) |my - mx| ≤ |‖y‖ - ‖x‖|`.
  have h2 : ‖(R / mx - R / my) • y‖ ≤ ‖x - y‖ := by
    have hdiff : R / mx - R / my = R / mx * ((my - mx) / my) := by field_simp
    have hy : ‖y‖ / my ≤ 1 := (div_le_one hmy).mpr (le_max_right _ _)
    have hx : R / mx ≤ 1 := (div_le_one hmx).mpr (le_max_left _ _)
    have hmax : |my - mx| ≤ ‖x - y‖ := by
      change |max R ‖y‖ - max R ‖x‖| ≤ ‖x - y‖
      rw [max_comm R, max_comm R, ← norm_sub_rev]
      exact (abs_max_sub_max_le_abs _ _ R).trans (abs_norm_sub_norm_le y x)
    rw [norm_smul, Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (div_pos hR hmx), abs_div,
      abs_of_pos hmy]
    calc R / mx * (|my - mx| / my) * ‖y‖ = R / mx * (‖y‖ / my) * |my - mx| := by ring
      _ ≤ 1 * 1 * ‖x - y‖ := by gcongr
      _ = ‖x - y‖ := by ring
  rw [dist_eq_norm, dist_eq_norm, hsplit, NNReal.coe_ofNat]
  linarith [norm_add_le ((R / mx) • (x - y)) ((R / mx - R / my) • y)]

end Retraction

/-! ## The a priori bound -/

/-- **A priori bound.** If `‖V x‖ ≤ a + b ‖x‖` and `x' = V(x)` on `[t₀, t₁]`, then
`‖x(t)‖ ≤ gronwallBound ‖x(t₀)‖ b a (t - t₀)` on `[t₀, t₁]`. For `b > 0` this is
`e^{b (t - t₀)} ‖x(t₀)‖ + (a / b) (e^{b (t - t₀)} - 1)`, the bound in the proof of Theorem 5 of
Zhu, Garrido Mejia and Janzing. -/
theorem norm_le_gronwallBound_of_linearGrowth {V : E → E} {a b t₀ t₁ : ℝ}
    (hgrowth : ∀ x, ‖V x‖ ≤ a + b * ‖x‖) {s : ℝ → E}
    (hs : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt s (V (s t)) (Icc t₀ t₁) t) :
    ∀ t ∈ Icc t₀ t₁, ‖s t‖ ≤ gronwallBound ‖s t₀‖ b a (t - t₀) :=
  norm_le_gronwallBound_of_norm_deriv_right_le (continuousOn_of_hasDerivWithinAt_Icc hs)
    (hasDerivWithinAt_Ici_of_Icc hs) le_rfl fun t _ ↦ by linarith [hgrowth (s t)]

/-! ## Global existence and uniqueness -/

section Global

/-- **Picard-Lindelöf for a bounded, globally Lipschitz field.** If `W` is `K`-Lipschitz on the
whole space and `‖W‖ ≤ L` everywhere, then `x' = W(x)`, `x(t₀) = x₀` has a solution on all of
`[t₀, t₁]`, however long the interval. -/
theorem exists_hasDerivWithinAt_Icc_of_lipschitzWith [CompleteSpace E] {W : E → E} {K : ℝ≥0}
    (hW : LipschitzWith K W) {L : ℝ} (hL : ∀ x, ‖W x‖ ≤ L) (x₀ : E) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    ∃ s : ℝ → E, s t₀ = x₀ ∧ ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt s (W (s t)) (Icc t₀ t₁) t := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hlen : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht
  -- The ball of radius `L (t₁ - t₀)` is large enough for the whole interval.
  have hPL : IsPicardLindelof (fun _ ↦ W) (⟨t₀, left_mem_Icc.mpr ht⟩ : Icc t₀ t₁) x₀
      ⟨L * (t₁ - t₀), by positivity⟩ 0 ⟨L, hL0⟩ K :=
    { lipschitzOnWith := fun _ _ ↦ hW.lipschitzOnWith
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ x _ ↦ hL x
      mul_max_le := by
        simp only [sub_self, NNReal.coe_zero, sub_zero]
        rw [max_eq_left hlen]
        exact le_rfl }
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- **Truncation.** A locally Lipschitz field `V` with `‖V x‖ ≤ a + b ‖x‖` agrees on the ball of
radius `R` with the field `W = V ∘ r`, where `r` is the radial retraction. The field `W` is
globally Lipschitz, bounded by `a + b R`, and still grows at most linearly. -/
theorem exists_truncation [ProperSpace E] {V : E → E} (hV : LocallyLipschitz V) {a b R : ℝ}
    (hb : 0 ≤ b) (hgrowth : ∀ x, ‖V x‖ ≤ a + b * ‖x‖) (hR : 0 < R) :
    ∃ (W : E → E) (K : ℝ≥0), LipschitzWith K W ∧ (∀ x, ‖W x‖ ≤ a + b * R) ∧
      (∀ x, ‖W x‖ ≤ a + b * ‖x‖) ∧ ∀ x, ‖x‖ ≤ R → W x = V x := by
  -- `V` is Lipschitz on the compact ball, and `r` maps everything into the ball.
  obtain ⟨K, hK⟩ := (hV.locallyLipschitzOn (s := closedBall 0 R)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)
  have hmaps : MapsTo (radialRetraction (E := E) R) univ (closedBall 0 R) := fun x _ ↦
    mem_closedBall_zero_iff.mpr (norm_radialRetraction_le hR x).1
  refine ⟨V ∘ radialRetraction R, K * 2, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · exact lipschitzOnWith_univ.mp (hK.comp (lipschitzWith_radialRetraction hR).lipschitzOnWith
      hmaps)
  · exact (hgrowth _).trans (by gcongr; exact (norm_radialRetraction_le hR x).1)
  · exact (hgrowth _).trans (by gcongr; exact (norm_radialRetraction_le hR x).2)
  · simp only [Function.comp_apply, radialRetraction_of_norm_le hR hx]

/-- **Global existence under linear growth.** Let `V` be locally Lipschitz on a proper normed space
(for example a finite-dimensional one) with `‖V x‖ ≤ a + b ‖x‖` and `b ≥ 0`. Then for every
initial value `x₀` and every interval `[t₀, t₁]` the problem `x' = V(x)`, `x(t₀) = x₀` has a
solution on `[t₀, t₁]`. -/
theorem exists_hasDerivWithinAt_Icc_of_linearGrowth [ProperSpace E] {V : E → E}
    (hV : LocallyLipschitz V) {a b : ℝ} (hb : 0 ≤ b) (hgrowth : ∀ x, ‖V x‖ ≤ a + b * ‖x‖)
    (x₀ : E) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    ∃ s : ℝ → E, s t₀ = x₀ ∧ ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt s (V (s t)) (Icc t₀ t₁) t := by
  have ha : 0 ≤ a := by
    have h0 := hgrowth 0
    rw [norm_zero, mul_zero, add_zero] at h0
    exact (norm_nonneg _).trans h0
  -- Step 1: a radius `R` strictly above the a priori bound on `[t₀, t₁]`.
  have hmono := gronwallBound_mono (norm_nonneg x₀) ha hb
  set R := gronwallBound ‖x₀‖ b a (t₁ - t₀) + 1
  have hR : 0 < R := by
    have h0 := hmono (sub_nonneg.mpr ht)
    rw [gronwallBound_x0] at h0
    linarith [norm_nonneg x₀]
  -- Step 2: solve the truncated problem on the whole interval.
  obtain ⟨W, K, hWlip, hWbound, hWgrowth, hWV⟩ := exists_truncation hV hb hgrowth hR
  obtain ⟨α, hα0, hα⟩ := exists_hasDerivWithinAt_Icc_of_lipschitzWith hWlip hWbound x₀ ht
  -- Step 3: by the a priori bound, the solution stays in the ball, where `W = V`.
  have hstay : ∀ t ∈ Icc t₀ t₁, W (α t) = V (α t) := fun t ht' ↦ by
    have hbound := norm_le_gronwallBound_of_linearGrowth hWgrowth hα t ht'
    rw [hα0] at hbound
    exact hWV _ (by linarith [hmono (show t - t₀ ≤ t₁ - t₀ by linarith [ht'.2])])
  refine ⟨α, hα0, fun t ht' ↦ ?_⟩
  rw [← hstay t ht']
  exact hα t ht'

/-- **Uniqueness.** A locally Lipschitz field has at most one solution on `[t₀, t₁]` with a given
initial value. The images of two solutions form a compact set, on which the field is Lipschitz, and
Mathlib's Gronwall-based uniqueness theorem applies there. -/
theorem eqOn_Icc_of_locallyLipschitz {V : E → E} (hV : LocallyLipschitz V) {t₀ t₁ : ℝ}
    {s s' : ℝ → E} (hs : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt s (V (s t)) (Icc t₀ t₁) t)
    (hs' : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt s' (V (s' t)) (Icc t₀ t₁) t) (h0 : s t₀ = s' t₀) :
    EqOn s s' (Icc t₀ t₁) := by
  have hcont := continuousOn_of_hasDerivWithinAt_Icc hs
  have hcont' := continuousOn_of_hasDerivWithinAt_Icc hs'
  set K := s '' Icc t₀ t₁ ∪ s' '' Icc t₀ t₁
  have hKc : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hcont).union (isCompact_Icc.image_of_continuousOn hcont')
  obtain ⟨L, hL⟩ := (hV.locallyLipschitzOn (s := K)).exists_lipschitzOnWith_of_compact hKc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ V) (s := fun _ ↦ K)
    (fun _ _ ↦ hL) hcont (hasDerivWithinAt_Ici_of_Icc hs)
    (fun t ht ↦ Or.inl (mem_image_of_mem s (Ico_subset_Icc_self ht))) hcont'
    (hasDerivWithinAt_Ici_of_Icc hs')
    (fun t ht ↦ Or.inr (mem_image_of_mem s' (Ico_subset_Icc_self ht))) h0

end Global

/-! ## Sanity check -/

/-- The hypotheses of global existence hold for the unbounded field `V(x) = x` on `ℝ`, whose
solutions `x₀ eᵗ` grow without bound but never blow up. -/
theorem linearGrowth_id_sanity :
    LocallyLipschitz (id : ℝ → ℝ) ∧ ∀ x : ℝ, ‖id x‖ ≤ 0 + 1 * ‖x‖ :=
  ⟨LipschitzWith.id.locallyLipschitz, fun x ↦ by simp⟩

end ConstructiveAbstraction
