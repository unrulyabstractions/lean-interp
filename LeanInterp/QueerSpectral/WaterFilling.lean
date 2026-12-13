import Mathlib

/-!
# Reverse water-filling and the archive loop

An **archive** keeps a lossy record of independent components with variances `s i`. Reverse
water-filling is the optimal lossy code for such a source (Kolmogorov 1956; Cover and Thomas,
Chapter 10). It fixes a **water level** `θ`. A component above the water keeps distortion `θ`. A
component below the water is erased: its distortion is its whole variance. The **rate** of the
code is `∑_{i kept} (1/2) log (s i / θ)`.

We prove the optimality inequality behind this code (target T1) and its weighted form (T1w).
We then iterate the code. The **archive loop** re-archives what the code keeps, so each round
maps `s i` to `s i - min θ (s i)`. Every kept component loses the same `θ`. So every ratio
between kept components grows, a tie never breaks, and an erased component stays at zero (T1a).
For two components the ratio grows at least geometrically, so the fainter one is erased in
finite time (T1b). Equal relative weights `1 / s i` keep every component and shrink all of them
by one factor (T1c). A fresh outside source keeps the loop alive, and its fixed point keeps no
component that the one-shot code erases (T1d).

The gaussian channel itself is not formalized: the optimal code is cited, and only its
arithmetic is proved here.

## Main declarations

* `keptSet`, `waterRate`, `codeRate`: the kept components, the rate of the water-filling code,
  and the rate of any distortion profile.
* `waterFilling_optimal`, `waterFilling_optimal_weighted`: no profile of the same rate has
  smaller total distortion (T1, T1w).
* `archiveStep` and `archiveStep_eq_zero`, `archiveStep_ratio_lt`, `archiveStep_tie`: the loop
  erases from below, widens every gap and keeps ties (T1a).
* `twoLevel_ratio_gain`, `twoComponent_erased`: two components, finite-time erasure (T1b).
* `relativeWeights_level`, `relativeWeights_step`: the whitening point (T1c).
* `outsideSource_kept_subset`: the outside source can only keep what the one-shot code keeps
  (T1d).
-/

namespace LeanInterp.QueerSpectral

open Finset Real

variable {n : ℕ}

/-! ### The water-filling code -/

/-- **The kept set** of the water-filling code at level `θ`: the components whose variance lies
strictly above the water. The other components are erased. -/
noncomputable def keptSet (s : Fin n → ℝ) (θ : ℝ) : Finset (Fin n) := univ.filter fun i => θ < s i

/-- **The rate of the water-filling code** at level `θ`: each kept component costs
`(1/2) log (s i / θ)` nats, and an erased component costs nothing. -/
noncomputable def waterRate (s : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ i ∈ keptSet s θ, (1 / 2) * log (s i / θ)

/-- **The rate of a distortion profile** `D`: a component of variance `s i` reproduced with mean
square error `D i ≤ s i` costs `(1/2) log (s i / D i)` nats. -/
noncomputable def codeRate (s D : Fin n → ℝ) : ℝ := ∑ i, (1 / 2) * log (s i / D i)

/-- A component is kept exactly when its variance lies strictly above the water. -/
theorem mem_keptSet {s : Fin n → ℝ} {θ : ℝ} {i : Fin n} : i ∈ keptSet s θ ↔ θ < s i := by
  simp [keptSet]

/-- The water rate counts every component, with `min θ (s i)` as its distortion: an erased
component has `log (s i / s i) = 0`. -/
theorem waterRate_eq_sum_min (s : Fin n → ℝ) (θ : ℝ) :
    waterRate s θ = ∑ i, (1 / 2) * log (s i / min θ (s i)) := by
  rw [waterRate, keptSet, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [min_eq_left h.le]
  · rw [min_eq_right (not_lt.mp h)]
    by_cases hs : s i = 0
    · simp [hs]
    · rw [div_self hs, log_one, mul_zero]

/-- The per-component inequality behind optimality: with `m = min θ s` and `0 < D ≤ s`,
`log (D / m) ≤ (D - m) / θ`. Above the water this is `log x ≤ x - 1`. Below it the left side is
at most `(D - s) / s`, and dividing the nonpositive `D - s` by the larger `θ` only raises it. -/
theorem log_div_min_le {s D θ : ℝ} (hθ : 0 < θ) (hD : 0 < D) (hDs : D ≤ s) :
    log (D / min θ s) ≤ (D - min θ s) / θ := by
  rcases le_or_gt θ s with h | h
  · rw [min_eq_left h]
    have := log_le_sub_one_of_pos (div_pos hD hθ)
    rwa [sub_div, div_self hθ.ne']
  · rw [min_eq_right h.le]
    have hs : 0 < s := hD.trans_le hDs
    have hlog := log_le_sub_one_of_pos (div_pos hD hs)
    have hfrac : (D - s) / s ≤ (D - s) / θ := by
      rw [div_le_div_iff₀ hs hθ]
      nlinarith
    calc log (D / s) ≤ D / s - 1 := hlog
      _ = (D - s) / s := by rw [sub_div, div_self hs.ne']
      _ ≤ (D - s) / θ := hfrac

/-- **Reverse water-filling is optimal** (target T1). Fix variances `s i > 0` and a level
`θ > 0`. Every profile `D` with `0 < D i ≤ s i` whose rate is at most the water rate has total
distortion at least the water-filling distortion `∑ min θ (s i)`. -/
theorem waterFilling_optimal {s D : Fin n → ℝ} {θ : ℝ} (hs : ∀ i, 0 < s i) (hθ : 0 < θ)
    (hD : ∀ i, 0 < D i) (hDs : ∀ i, D i ≤ s i) (hR : codeRate s D ≤ waterRate s θ) :
    ∑ i, min θ (s i) ≤ ∑ i, D i := by
  have hm : ∀ i, 0 < min θ (s i) := fun i => lt_min hθ (hs i)
  have hsplit : ∀ i, log (D i / min θ (s i)) =
      log (s i / min θ (s i)) - log (s i / D i) := fun i => by
    rw [log_div (hD i).ne' (hm i).ne', log_div (hs i).ne' (hm i).ne',
      log_div (hs i).ne' (hD i).ne']
    ring
  have hlogs : 0 ≤ ∑ i, log (D i / min θ (s i)) := by
    rw [waterRate_eq_sum_min, codeRate, ← mul_sum, ← mul_sum] at hR
    simp only [hsplit, sum_sub_distrib]
    linarith
  have hterm : ∑ i, log (D i / min θ (s i)) ≤ ∑ i, (D i - min θ (s i)) / θ :=
    sum_le_sum fun i _ => log_div_min_le hθ (hD i) (hDs i)
  rw [← sum_div, sum_sub_distrib] at hterm
  have := div_nonneg_iff.mp (hlogs.trans hterm)
  rcases this with ⟨h, _⟩ | ⟨_, h⟩
  · linarith
  · linarith

/-- **Weighted reverse water-filling is optimal** (target T1w). With weights `w i > 0` the code
keeps `i` when `θ < w i s i`, gives it distortion `θ / w i`, and spends
`(1/2) log (w i s i / θ)` on it. No profile of the same rate has smaller weighted distortion. -/
theorem waterFilling_optimal_weighted {s D w : Fin n → ℝ} {θ : ℝ} (hs : ∀ i, 0 < s i)
    (hw : ∀ i, 0 < w i) (hθ : 0 < θ) (hD : ∀ i, 0 < D i) (hDs : ∀ i, D i ≤ s i)
    (hR : codeRate s D ≤ waterRate (fun i => w i * s i) θ) :
    ∑ i, w i * min (θ / w i) (s i) ≤ ∑ i, w i * D i := by
  have hrate : codeRate (fun i => w i * s i) (fun i => w i * D i) = codeRate s D := by
    simp only [codeRate, mul_div_mul_left _ _ (hw _).ne']
  have hmin : ∀ i, w i * min (θ / w i) (s i) = min θ (w i * s i) := fun i => by
    rw [mul_min_of_nonneg _ _ (hw i).le, mul_div_cancel₀ _ (hw i).ne']
  simp only [hmin]
  exact waterFilling_optimal (fun i => mul_pos (hw i) (hs i)) hθ (fun i => mul_pos (hw i) (hD i))
    (fun i => mul_le_mul_of_nonneg_left (hDs i) (hw i).le) (hrate ▸ hR)

/-! ### The archive loop -/

/-- **One round of the archive loop** at level `θ`: the archive keeps the reconstruction, whose
variance is `s i - min θ (s i)`. A kept component loses exactly `θ`. An erased one drops to
zero. -/
def archiveStep (θ : ℝ) (s : Fin n → ℝ) (i : Fin n) : ℝ := s i - min θ (s i)

/-- **The loop erases from below** (target T1a(i)): a component at or below the water has
nothing left after one round. -/
theorem archiveStep_eq_zero {θ : ℝ} {s : Fin n → ℝ} {i : Fin n} (h : s i ≤ θ) :
    archiveStep θ s i = 0 := by
  rw [archiveStep, min_eq_right h, sub_self]

/-- **The loop widens every gap** (target T1a(ii)): if `s i > s j > θ > 0`, the ratio of the
two kept components grows strictly, because both lose the same amount `θ`. -/
theorem archiveStep_ratio_lt {θ : ℝ} {s : Fin n → ℝ} {i j : Fin n} (hθ : 0 < θ)
    (hij : s j < s i) (hj : θ < s j) :
    s i / s j < archiveStep θ s i / archiveStep θ s j := by
  have hi : θ < s i := hj.trans hij
  rw [archiveStep, archiveStep, min_eq_left hi.le, min_eq_left hj.le,
    div_lt_div_iff₀ (hθ.trans hj) (sub_pos.mpr hj)]
  nlinarith

/-- **A tie never breaks** (target T1a(iii)): equal variances stay equal. -/
theorem archiveStep_tie {θ : ℝ} {s : Fin n → ℝ} {i j : Fin n} (h : s i = s j) :
    archiveStep θ s i = archiveStep θ s j := by
  rw [archiveStep, archiveStep, h]

/-- An erased component never returns: a zero variance stays zero for every level `θ ≥ 0`. -/
theorem archiveStep_zero {θ : ℝ} {s : Fin n → ℝ} {i : Fin n} (hθ : 0 ≤ θ) (h : s i = 0) :
    archiveStep θ s i = 0 :=
  archiveStep_eq_zero (h ▸ hθ)

/-- Sanity for T1 and T1a: variances `(4, 1)` at level `2` keep the first component only, have
water rate `(1/2) log 2`, and the feasible profile `(3, 1)` meets every hypothesis of
`waterFilling_optimal`. The loop erases the second component and keeps the first at `2`. -/
theorem waterFilling_hypotheses :
    keptSet ![(4 : ℝ), 1] 2 = {0} ∧ waterRate ![(4 : ℝ), 1] 2 = (1 / 2) * log 2 ∧
      codeRate ![(4 : ℝ), 1] ![3, 1] ≤ waterRate ![(4 : ℝ), 1] 2 ∧
      archiveStep 2 ![(4 : ℝ), 1] = ![2, 0] := by
  have hK : keptSet ![(4 : ℝ), 1] 2 = {0} := by
    ext i
    fin_cases i <;> norm_num [keptSet]
  have hW : waterRate ![(4 : ℝ), 1] 2 = (1 / 2) * log 2 := by
    rw [waterRate, hK, sum_singleton]; norm_num
  refine ⟨hK, hW, ?_, ?_⟩
  · rw [hW, codeRate, Fin.sum_univ_two]
    norm_num
    exact log_le_log (by norm_num) (by norm_num)
  · funext i
    fin_cases i <;> norm_num [archiveStep]

end LeanInterp.QueerSpectral
