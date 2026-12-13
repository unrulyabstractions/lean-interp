import LeanInterp.QueerSpectral.WaterFilling

/-!
# The archive loop: finite-time erasure, the whitening point, and the outside source

This file iterates the reverse water-filling code of `WaterFilling.lean` at a fixed rate `R`.

**Two components** (target T1b). Take variances `s₁ > s₂ > 0`. While both are kept, the water
level is `θ = √(s₁ s₂) e^{-R}`. One round subtracts `θ` from both. The ratio `r = s₁ / s₂` then
satisfies `r' - 1 ≥ (r - 1) / (1 - e^{-R})`. The excess of the ratio over `1` grows at least
geometrically, so after finitely many rounds the ratio reaches `e^{2R}`. At that point the
fainter component sits at or below the water and the code erases it.

**Relative weights** (target T1c). Weight each component by `1 / s i`. Every component is kept at
the level `e^{-2R/n}`, and one round multiplies every variance by the same factor
`1 - e^{-2R/n}`. The shape of the spectrum is kept exactly. This is the whitening point.

**An outside source** (target T1d). Mix a fraction `ρ` of a fresh source with variances `t i`
into each round. A fixed point `s*` of this loop at rate `R` keeps no component that the one-shot
code on `t` erases. A fresh source can slow the loop. It cannot restore what the one-shot archive
already drops.

## Main declarations

* `twoLevel`, `twoLevel_waterRate`, `twoLevel_ratio_gain`: the two-component level and the
  ratio gain (T1b).
* `twoStep`, `twoComponent_erased`: the second component is erased after finitely many rounds.
* `weightedArchiveStep`, `relativeWeights_level`, `relativeWeights_step`: the whitening point
  (T1c).
* `waterRate_lt_of_lt`, `outsideSource_kept_subset`: the outside source (T1d).
-/

namespace LeanInterp.QueerSpectral

open Finset Real

variable {n : ℕ}

/-! ### Two components -/

/-- **The two-component water level** at rate `R`: `θ = √(s₁ s₂) e^{-R}`. It solves the rate
equation `(1/2) log (s₁/θ) + (1/2) log (s₂/θ) = R` when both components are kept. -/
noncomputable def twoLevel (s₁ s₂ R : ℝ) : ℝ := √(s₁ * s₂) * exp (-R)

/-- The two-component level is positive for positive variances. -/
theorem twoLevel_pos {s₁ s₂ R : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) : 0 < twoLevel s₁ s₂ R :=
  mul_pos (sqrt_pos.mpr (mul_pos h₁ h₂)) (exp_pos _)

/-- Both components lie above the two-component level exactly when `s₁ / s₂ < e^{2R}`. -/
theorem twoLevel_lt {s₁ s₂ R : ℝ} (h₂ : 0 < s₂)
    (hr : s₁ / s₂ < exp (2 * R)) : twoLevel s₁ s₂ R < s₂ := by
  have hs1 : s₁ < s₂ * exp (2 * R) := by
    rw [div_lt_iff₀ h₂] at hr
    linarith
  have hsq : √(s₁ * s₂) < s₂ * exp R := by
    rw [sqrt_lt' (mul_pos h₂ (exp_pos R)), mul_pow, ← exp_natCast_mul]
    push_cast
    nlinarith
  rw [twoLevel, ← lt_div_iff₀ (exp_pos _), exp_neg, div_inv_eq_mul]
  exact hsq

/-- The level lies at or above `s₂ e^{-R}`, because `√(s₁ s₂) ≥ s₂`. -/
theorem le_twoLevel {s₁ s₂ R : ℝ} (h₂ : 0 < s₂) (h₁₂ : s₂ ≤ s₁) :
    s₂ * exp (-R) ≤ twoLevel s₁ s₂ R := by
  have : s₂ ≤ √(s₁ * s₂) := le_sqrt_of_sq_le (by nlinarith)
  exact mul_le_mul_of_nonneg_right this (exp_pos _).le

/-- **The two-component level is the water level** of the code at rate `R`: with both
components above it, the water rate of `(s₁, s₂)` at `twoLevel s₁ s₂ R` is exactly `R`. -/
theorem twoLevel_waterRate {s₁ s₂ R : ℝ} (h₂ : 0 < s₂) (h₁₂ : s₂ ≤ s₁)
    (hr : s₁ / s₂ < exp (2 * R)) : waterRate ![s₁, s₂] (twoLevel s₁ s₂ R) = R := by
  have h₁ : 0 < s₁ := h₂.trans_le h₁₂
  have hθ := twoLevel_lt h₂ hr
  have hK : keptSet ![s₁, s₂] (twoLevel s₁ s₂ R) = univ := by
    ext i
    fin_cases i <;> simp [mem_keptSet, hθ, hθ.trans_le h₁₂]
  have hlog : log (twoLevel s₁ s₂ R) = (log s₁ + log s₂) / 2 - R := by
    rw [twoLevel, log_mul (sqrt_pos.mpr (mul_pos h₁ h₂)).ne' (exp_pos _).ne', log_sqrt
      (mul_pos h₁ h₂).le, log_mul h₁.ne' h₂.ne', log_exp]
    ring
  rw [waterRate, hK, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [log_div h₁.ne' (twoLevel_pos h₁ h₂).ne', log_div h₂.ne' (twoLevel_pos h₁ h₂).ne', hlog]
  ring

/-- **The ratio gain** (target T1b). If `s₁ > s₂ > 0`, `R > 0` and `s₁ / s₂ < e^{2R}`, one round
of the two-component loop gives `r' - 1 ≥ (r - 1) / (1 - e^{-R})` with `r = s₁ / s₂` and
`r' = (s₁ - θ) / (s₂ - θ)`. -/
theorem twoLevel_ratio_gain {s₁ s₂ R : ℝ} (h₂ : 0 < s₂) (h₁₂ : s₂ < s₁) (hR : 0 < R)
    (hr : s₁ / s₂ < exp (2 * R)) :
    (s₁ / s₂ - 1) / (1 - exp (-R)) ≤
      (s₁ - twoLevel s₁ s₂ R) / (s₂ - twoLevel s₁ s₂ R) - 1 := by
  set θ := twoLevel s₁ s₂ R
  have hθ : θ < s₂ := twoLevel_lt h₂ hr
  have hlow : s₂ * exp (-R) ≤ θ := le_twoLevel h₂ h₁₂.le
  have he : exp (-R) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hR)
  have hgap : 0 < s₂ - θ := sub_pos.mpr hθ
  have hlhs : (s₁ / s₂ - 1) / (1 - exp (-R)) = (s₁ - s₂) / (s₂ * (1 - exp (-R))) := by
    field_simp
  have hrhs : (s₁ - θ) / (s₂ - θ) - 1 = (s₁ - s₂) / (s₂ - θ) := by
    field_simp
    ring
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_left (sub_pos.mpr h₁₂).le hgap (by nlinarith)

/-- **One round of the two-component loop** while both components are kept: subtract the
two-component level from each. -/
noncomputable def twoStep (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - twoLevel p.1 p.2 R, p.2 - twoLevel p.1 p.2 R)

/-- The ratio of the two components. -/
noncomputable def twoRatio (p : ℝ × ℝ) : ℝ := p.1 / p.2

/-- While the ratio stays below `e^{2R}`, the components stay ordered and positive, and the
excess ratio grows at least by the factor `q = 1 / (1 - e^{-R})` per round. -/
theorem twoStep_invariant {R : ℝ} (hR : 0 < R) {p : ℝ × ℝ} (h₂ : 0 < p.2) (h₁₂ : p.2 < p.1)
    (t : ℕ) (hbefore : ∀ k < t, twoRatio ((twoStep R)^[k] p) < exp (2 * R)) :
    0 < ((twoStep R)^[t] p).2 ∧ ((twoStep R)^[t] p).2 < ((twoStep R)^[t] p).1 ∧
      (twoRatio p - 1) * (1 / (1 - exp (-R))) ^ t ≤ twoRatio ((twoStep R)^[t] p) - 1 := by
  induction t with
  | zero => simpa using ⟨h₂, h₁₂⟩
  | succ t ih =>
    obtain ⟨hq₂, hq₁₂, hgain⟩ := ih fun k hk => hbefore k (hk.trans (Nat.lt_succ_self t))
    set q := (twoStep R)^[t] p
    have hrq : twoRatio q < exp (2 * R) := hbefore t (Nat.lt_succ_self t)
    have hθ := twoLevel_lt hq₂ hrq
    have he : 0 < 1 - exp (-R) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hR))
    have hstep := twoLevel_ratio_gain hq₂ hq₁₂ hR hrq
    rw [Function.iterate_succ_apply']
    refine ⟨sub_pos.mpr hθ, sub_lt_sub_right hq₁₂ _, ?_⟩
    change _ ≤ (q.1 - twoLevel q.1 q.2 R) / (q.2 - twoLevel q.1 q.2 R) - 1
    refine le_trans ?_ hstep
    rw [pow_succ, ← mul_assoc, mul_one_div]
    exact div_le_div_of_nonneg_right hgain he.le

/-- **Finite-time erasure** (target T1b, corollary). Start from `s₁ > s₂ > 0` at rate `R > 0`.
There is a first round `t` at which the ratio reaches `e^{2R}`. Before `t` both components are
kept and the loop is `twoStep`. At `t` the fainter component lies at or below the one-component
level `s₁ e^{-2R}` (`exp_two_mul_le_iff`), so the code erases it. -/
theorem twoComponent_erased {s₁ s₂ R : ℝ} (h₂ : 0 < s₂) (h₁₂ : s₂ < s₁) (hR : 0 < R) :
    ∃ t, exp (2 * R) ≤ twoRatio ((twoStep R)^[t] (s₁, s₂)) ∧
      0 < ((twoStep R)^[t] (s₁, s₂)).2 ∧
      ∀ k < t, twoRatio ((twoStep R)^[k] (s₁, s₂)) < exp (2 * R) := by
  have hex : ∃ t, exp (2 * R) ≤ twoRatio ((twoStep R)^[t] (s₁, s₂)) := by
    by_contra hne
    push Not at hne
    have he : 0 < 1 - exp (-R) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hR))
    have hq : 1 < 1 / (1 - exp (-R)) := by
      rw [lt_div_iff₀ he]
      linarith [exp_pos (-R)]
    have hr0 : 0 < twoRatio (s₁, s₂) - 1 := by
      rw [twoRatio, sub_pos, one_lt_div h₂]
      exact h₁₂
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (exp (2 * R) / (twoRatio (s₁, s₂) - 1)) hq
    have hinv := (twoStep_invariant hR h₂ h₁₂ t fun k _ => hne k).2.2
    have hbig : exp (2 * R) < (twoRatio (s₁, s₂) - 1) * (1 / (1 - exp (-R))) ^ t :=
      ((div_lt_iff₀ hr0).mp ht).trans_eq (mul_comm _ _)
    linarith [hne t]
  classical
  let t := Nat.find hex
  have hbefore : ∀ k < t, twoRatio ((twoStep R)^[k] (s₁, s₂)) < exp (2 * R) :=
    fun k hk => not_le.mp (Nat.find_min hex hk)
  exact ⟨t, Nat.find_spec hex, (twoStep_invariant hR h₂ h₁₂ t hbefore).1, hbefore⟩

/-- The exit condition `e^{2R} ≤ s₁ / s₂` says that `s₂` lies at or below the one-component
level `s₁ e^{-2R}`, the level at which `(1/2) log (s₁ / θ) = R`. -/
theorem exp_two_mul_le_iff {s₁ s₂ R : ℝ} (h₂ : 0 < s₂) :
    exp (2 * R) ≤ s₁ / s₂ ↔ s₂ ≤ s₁ * exp (-(2 * R)) := by
  rw [le_div_iff₀ h₂, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]

/-- Sanity for T1b: the pair `(2, 1)` at rate `1` meets every hypothesis of
`twoLevel_ratio_gain`, and its water rate at the two-component level is `1`. -/
theorem twoLevel_hypotheses :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) / 1 < exp (2 * 1) ∧
      waterRate ![(2 : ℝ), 1] (twoLevel 2 1 1) = 1 := by
  have h : (2 : ℝ) / 1 < exp (2 * 1) := by
    have := add_one_lt_exp (show (2 : ℝ) * 1 ≠ 0 by norm_num)
    norm_num at this ⊢
    linarith
  exact ⟨one_pos, one_lt_two, h, twoLevel_waterRate one_pos one_le_two h⟩

/-! ### Relative weights: the whitening point -/

/-- **One round of the weighted archive loop**: with weights `w`, a component keeps distortion
`min (θ / w i) (s i)`, so its variance becomes `s i - min (θ / w i) (s i)`. -/
noncomputable def weightedArchiveStep (θ : ℝ) (w s : Fin n → ℝ) (i : Fin n) : ℝ :=
  s i - min (θ / w i) (s i)

/-- **Relative weights keep everything** (target T1c, rate equation). With `w i = 1 / s i`,
`n > 0` and `R > 0`, the level `e^{-2R/n}` keeps every component and its weighted water rate is
`R`. -/
theorem relativeWeights_level {s : Fin n → ℝ} {R : ℝ} (hn : 0 < n) (hs : ∀ i, 0 < s i)
    (hR : 0 < R) :
    keptSet (fun i => 1 / s i * s i) (exp (-2 * R / n)) = univ ∧
      waterRate (fun i => 1 / s i * s i) (exp (-2 * R / n)) = R := by
  have hone : (fun i => 1 / s i * s i) = fun _ => (1 : ℝ) := by
    funext i
    rw [one_div_mul_cancel (hs i).ne']
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : exp (-2 * R / n) < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hnR)
  have hK : keptSet (fun _ : Fin n => (1 : ℝ)) (exp (-2 * R / n)) = univ := by
    ext i
    simpa [mem_keptSet] using hlt
  have hlog : log (1 / exp (-2 * R / n)) = 2 * R / n := by
    rw [one_div, log_inv, log_exp]
    ring
  refine ⟨hone ▸ hK, ?_⟩
  rw [hone, waterRate, hK, hlog, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Relative weights shrink every component by one factor** (target T1c, loop). With
`w i = 1 / s i`, one round of the weighted loop at level `e^{-2R/n}` maps `s` to
`(1 - e^{-2R/n}) s`. -/
theorem relativeWeights_step {s : Fin n → ℝ} {R : ℝ} (hn : 0 < n) (hs : ∀ i, 0 < s i)
    (hR : 0 < R) (i : Fin n) :
    weightedArchiveStep (exp (-2 * R / n)) (fun j => 1 / s j) s i =
      (1 - exp (-2 * R / n)) * s i := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : exp (-2 * R / n) < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hnR)
  have hmin : min (exp (-2 * R / n) / (1 / s i)) (s i) = exp (-2 * R / n) * s i := by
    rw [div_div_eq_mul_div, div_one, min_eq_left]
    nlinarith [hs i]
  rw [weightedArchiveStep, hmin]
  ring

/-- Sanity for T1c: two components `(4, 1)` at rate `1`. -/
theorem relativeWeights_hypotheses :
    weightedArchiveStep (exp (-2 * 1 / 2)) (fun j => 1 / ![(4 : ℝ), 1] j) ![4, 1] =
      fun i => (1 - exp (-2 * 1 / 2)) * ![(4 : ℝ), 1] i := by
  have hs : ∀ i, 0 < ![(4 : ℝ), 1] i := fun i => by fin_cases i <;> norm_num
  funext i
  exact relativeWeights_step (n := 2) two_pos hs one_pos i

/-! ### An outside source -/

/-- **A higher water level costs less rate**: if `0 < θ₁ < θ₂` and some component lies above
`θ₂`, the water rate at `θ₂` is strictly smaller than at `θ₁`. -/
theorem waterRate_lt_of_lt {t : Fin n → ℝ} {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (h : θ₁ < θ₂)
    (hne : (keptSet t θ₂).Nonempty) : waterRate t θ₂ < waterRate t θ₁ := by
  have hsub : keptSet t θ₂ ⊆ keptSet t θ₁ := fun i hi =>
    mem_keptSet.mpr (h.trans (mem_keptSet.mp hi))
  calc waterRate t θ₂ < ∑ i ∈ keptSet t θ₂, (1 / 2) * log (t i / θ₁) := by
        refine sum_lt_sum_of_nonempty hne fun i hi => ?_
        have hti := mem_keptSet.mp hi
        have hpos : 0 < t i := (hθ₁.trans h).trans hti
        exact mul_lt_mul_of_pos_left
          (log_lt_log (div_pos hpos (hθ₁.trans h)) (div_lt_div_of_pos_left hpos hθ₁ h))
          (by norm_num)
    _ ≤ waterRate t θ₁ := by
        refine sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => ?_
        have hti := mem_keptSet.mp hi
        have : 1 ≤ t i / θ₁ := (one_le_div hθ₁).mpr hti.le
        exact mul_nonneg (by norm_num) (log_nonneg this)

/-- **The outside source keeps only what the one-shot code keeps** (target T1d). Let `t i > 0`
be the variances of a fresh source and `θ₀` its one-shot water level at rate `R > 0`. Let
`s` be a fixed point of the loop that mixes a fraction `ρ ∈ (0, 1]` of the fresh source into each
round, `s i = ρ t i + (1 - ρ)(s i - min θ (s i))`, with water level `θ > 0` at the same rate.
Then every component the fixed point keeps is kept by the one-shot code. The proof shows that
the fixed point keeps exactly the components with `t i > θ / ρ`, compares rates to get
`θ / ρ ≥ θ₀`, and concludes. -/
theorem outsideSource_kept_subset {t s : Fin n → ℝ} {R θ₀ θ ρ : ℝ} (ht : ∀ i, 0 < t i)
    (hR₀ : waterRate t θ₀ = R) (hR : 0 < R) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hθ : 0 < θ) (hfix : ∀ i, s i = ρ * t i + (1 - ρ) * archiveStep θ s i)
    (hRs : waterRate s θ = R) : keptSet s θ ⊆ keptSet t θ₀ := by
  set θ' := θ / ρ with hθ'
  have hθ'pos : 0 < θ' := div_pos hθ hρ
  have hkept : keptSet s θ = keptSet t θ' := by
    ext i
    rw [mem_keptSet, mem_keptSet, hθ', div_lt_iff₀ hρ]
    have hi := hfix i
    rw [archiveStep] at hi
    constructor
    · intro h
      rw [min_eq_left h.le] at hi
      nlinarith
    · intro h
      by_contra hle
      rw [not_lt] at hle
      rw [min_eq_right hle, sub_self, mul_zero, add_zero] at hi
      linarith
  have hratio : ∀ i ∈ keptSet t θ', t i / θ' ≤ s i / θ := fun i hi => by
    have hsi : θ < s i := mem_keptSet.mp (hkept ▸ hi)
    have hfi := hfix i
    rw [archiveStep, min_eq_left hsi.le] at hfi
    rw [hθ', div_div_eq_mul_div, div_le_div_iff_of_pos_right hθ]
    nlinarith
  have hrate : waterRate t θ' ≤ R := by
    rw [← hRs, waterRate, waterRate, hkept]
    refine sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (log_le_log (div_pos (ht i) hθ'pos) (hratio i hi))
      (by norm_num)
  have hne : (keptSet t θ₀).Nonempty := by
    refine nonempty_of_ne_empty fun h => ?_
    rw [waterRate, h, sum_empty] at hR₀
    linarith
  have hle : θ₀ ≤ θ' := by
    by_contra hlt
    rw [not_le] at hlt
    have := waterRate_lt_of_lt hθ'pos hlt hne
    linarith
  rw [hkept]
  exact fun i hi => mem_keptSet.mpr (hle.trans_lt (mem_keptSet.mp hi))

/-- Sanity for T1d: the fresh source `(4, 1)`, mixing fraction `ρ = 1/2`, fixed point `(3, 1/2)`
at level `θ = 1`, and the common rate `(1/2) log 3`, whose one-shot level is `θ₀ = 4/3`. Every
hypothesis of `outsideSource_kept_subset` holds, and the fixed point keeps the first component
and erases the second. -/
theorem outsideSource_hypotheses :
    waterRate ![(4 : ℝ), 1] (4 / 3) = (1 / 2) * log 3 ∧
      (∀ i, ![(3 : ℝ), 1 / 2] i =
        1 / 2 * ![(4 : ℝ), 1] i + (1 - 1 / 2) * archiveStep 1 ![(3 : ℝ), 1 / 2] i) ∧
      waterRate ![(3 : ℝ), 1 / 2] 1 = (1 / 2) * log 3 ∧ keptSet ![(3 : ℝ), 1 / 2] 1 = {0} := by
  have hK₀ : keptSet ![(4 : ℝ), 1] (4 / 3) = {0} := by
    ext i
    fin_cases i <;> norm_num [keptSet]
  have hK : keptSet ![(3 : ℝ), 1 / 2] 1 = {0} := by
    ext i
    fin_cases i <;> norm_num [keptSet]
  refine ⟨?_, fun i => ?_, ?_, hK⟩
  · rw [waterRate, hK₀, sum_singleton]
    norm_num
  · fin_cases i <;> norm_num [archiveStep]
  · rw [waterRate, hK, sum_singleton]
    norm_num

end LeanInterp.QueerSpectral
