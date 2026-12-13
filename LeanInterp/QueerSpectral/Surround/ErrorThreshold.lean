import Mathlib

/-!
# The error threshold of the norm (merged model M5) and the supply window (LT12)

The norm is one label in the surround. Its share is `x`. Selection favors it by the factor
`1 + s` per generation, with `s > 0`: we call this **normalization**. Each offspring of the norm
leaves it with probability `u`, by implantation of a fresh label. Without capture, the norm's share
follows the deterministic map

  `x ↦ (1 + s)(1 - u) x / (1 + s x)`   (`eigenMap`).

This is Eigen's quasispecies map (Eigen 1971) on two classes.

* The map fixes `0` (the norm is lost) and `x* = 1 - u (1 + s)/s` (the norm persists)
  (`eigenMap_zero`, `eigenMap_eigenFixed`). These are its only fixed points with `1 + s x ≠ 0`
  (`eq_zero_or_eq_eigenFixed`).
* `x*` lies in `(0, 1]` exactly when `u < s/(1 + s)` (`eigenFixed_mem_Ioc_iff`).
* The slope at `0` is `(1 + s)(1 - u)` and the slope at `x*` is `1/((1 + s)(1 - u))`
  (`hasDerivAt_eigenMap_zero`, `hasDerivAt_eigenMap_eigenFixed`). So `x*` attracts exactly when
  `u < s/(1 + s)`, and `0` attracts exactly when `u > s/(1 + s)`
  (`abs_deriv_eigenFixed_lt_one_iff`, `abs_deriv_zero_lt_one_iff`). The two fixed points exchange
  stability at the **error threshold** `u = s/(1 + s)`.

Read through the sources, this is a statement about supply against normalization. Above the
threshold the surround overruns the norm. We keep that reading as interpretation.

**The supply window (LT12).** Design A paired the threshold with a drift edge `1/(2M)`. The window
between them is nonempty exactly when `s (2M - 1) > 1` (`window_nonempty_iff`). The two edges come
from different models, so this is arithmetic only. The merged model keeps it as arithmetic and
drops it as an ideal.

## Main declarations

* `eigenMap`, `eigenFixed`, `eigenMap_zero`, `eigenMap_eigenFixed`, `eq_zero_or_eq_eigenFixed`.
* `eigenFixed_mem_Ioc_iff`, `hasDerivAt_eigenMap`, `hasDerivAt_eigenMap_zero`,
  `hasDerivAt_eigenMap_eigenFixed`, `abs_deriv_eigenFixed_lt_one_iff`,
  `abs_deriv_zero_lt_one_iff` (LT5).
* `window_nonempty_iff` (LT12).
* `errorThreshold_hypotheses`: a non-degenerate instance.
-/

namespace LeanInterp.QueerSpectral.Surround

/-! ### The map and its fixed points -/

/-- **One generation of the norm's share** `x ↦ (1 + s)(1 - u) x / (1 + s x)`. Here `s` is the
norm's selective advantage and `u` the rate at which its offspring take fresh labels. -/
noncomputable def eigenMap (s u x : ℝ) : ℝ := (1 + s) * (1 - u) * x / (1 + s * x)

/-- **The persistent share of the norm** `x* = 1 - u (1 + s)/s`. -/
noncomputable def eigenFixed (s u : ℝ) : ℝ := 1 - u * (1 + s) / s

/-- At the persistent share, `1 + s x* = (1 + s)(1 - u)`. -/
theorem one_add_mul_eigenFixed {s : ℝ} (hs : s ≠ 0) (u : ℝ) :
    1 + s * eigenFixed s u = (1 + s) * (1 - u) := by
  unfold eigenFixed
  field_simp
  ring

/-- **A lost norm stays lost**: the map fixes `0`. -/
theorem eigenMap_zero (s u : ℝ) : eigenMap s u 0 = 0 := by
  simp [eigenMap]

/-- **`x*` is a fixed point** whenever `s ≠ 0` and `(1 + s)(1 - u) ≠ 0`. -/
theorem eigenMap_eigenFixed {s u : ℝ} (hs : s ≠ 0) (hk : (1 + s) * (1 - u) ≠ 0) :
    eigenMap s u (eigenFixed s u) = eigenFixed s u := by
  rw [eigenMap, one_add_mul_eigenFixed hs, mul_div_right_comm, div_self hk, one_mul]

/-- **The only fixed points are `0` and `x*`** among shares with `1 + s x ≠ 0`. -/
theorem eq_zero_or_eq_eigenFixed {s u x : ℝ} (hs : s ≠ 0) (hx : 1 + s * x ≠ 0)
    (h : eigenMap s u x = x) : x = 0 ∨ x = eigenFixed s u := by
  rw [eigenMap, div_eq_iff hx] at h
  have hfac : x * ((1 + s) * (1 - u) - (1 + s * x)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 hfac with h0 | h0
  · exact Or.inl h0
  · right
    unfold eigenFixed
    field_simp
    linear_combination -h0

/-- **The persistent share is a share** exactly below the error threshold: for `s > 0` and
`u ≥ 0`, `x* ∈ (0, 1]` iff `u < s/(1 + s)`. -/
theorem eigenFixed_mem_Ioc_iff {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    eigenFixed s u ∈ Set.Ioc 0 1 ↔ u < s / (1 + s) := by
  have hs1 : 0 < 1 + s := by linarith
  have hle : eigenFixed s u ≤ 1 := by
    unfold eigenFixed
    have : 0 ≤ u * (1 + s) / s := by positivity
    linarith
  have hpos : 0 < eigenFixed s u ↔ u < s / (1 + s) := by
    unfold eigenFixed
    rw [sub_pos, div_lt_one hs, lt_div_iff₀ hs1]
  rw [Set.mem_Ioc, hpos]
  exact ⟨fun h => h.1, fun h => ⟨h, hle⟩⟩

/-! ### Slopes and stability -/

/-- **The slope of the map** at a share with `1 + s x ≠ 0` is `(1 + s)(1 - u)/(1 + s x)²`. -/
theorem hasDerivAt_eigenMap (s u : ℝ) {x : ℝ} (hx : 1 + s * x ≠ 0) :
    HasDerivAt (eigenMap s u) ((1 + s) * (1 - u) / (1 + s * x) ^ 2) x := by
  have hnum : HasDerivAt (fun y => (1 + s) * (1 - u) * y) ((1 + s) * (1 - u)) x := by
    simpa using (hasDerivAt_id x).const_mul ((1 + s) * (1 - u))
  have hden : HasDerivAt (fun y => 1 + s * y) s x := by
    simpa using ((hasDerivAt_id x).const_mul s).const_add 1
  have hf : eigenMap s u = (fun y => (1 + s) * (1 - u) * y) / fun y => 1 + s * y := rfl
  have hval : (1 + s) * (1 - u) / (1 + s * x) ^ 2 =
      ((1 + s) * (1 - u) * (1 + s * x) - (1 + s) * (1 - u) * x * s) / (1 + s * x) ^ 2 := by
    congr 1
    ring
  rw [hf, hval]
  exact hnum.div hden hx

/-- **The slope at the lost norm** is `(1 + s)(1 - u)`. -/
theorem hasDerivAt_eigenMap_zero (s u : ℝ) :
    HasDerivAt (eigenMap s u) ((1 + s) * (1 - u)) 0 := by
  have h := hasDerivAt_eigenMap s u (x := 0) (by norm_num)
  simpa using h

/-- **The slope at the persistent share** is `1/((1 + s)(1 - u))`. -/
theorem hasDerivAt_eigenMap_eigenFixed {s u : ℝ} (hs : s ≠ 0) (hk : (1 + s) * (1 - u) ≠ 0) :
    HasDerivAt (eigenMap s u) (1 / ((1 + s) * (1 - u))) (eigenFixed s u) := by
  have hx : 1 + s * eigenFixed s u ≠ 0 := by rw [one_add_mul_eigenFixed hs]; exact hk
  have h := hasDerivAt_eigenMap s u hx
  rw [one_add_mul_eigenFixed hs] at h
  convert h using 1
  field_simp

/-- **The persistent share attracts exactly below the threshold**: for `s > 0` and `u < 1`,
`|1/((1 + s)(1 - u))| < 1` iff `u < s/(1 + s)`. -/
theorem abs_deriv_eigenFixed_lt_one_iff {s u : ℝ} (hs : 0 < s) (hu1 : u < 1) :
    |1 / ((1 + s) * (1 - u))| < 1 ↔ u < s / (1 + s) := by
  have hs1 : 0 < 1 + s := by linarith
  have hk : 0 < (1 + s) * (1 - u) := mul_pos hs1 (by linarith)
  rw [abs_of_pos (one_div_pos.2 hk), div_lt_one hk, lt_div_iff₀ hs1]
  constructor <;> intro h <;> nlinarith

/-- **The lost norm attracts exactly above the threshold**: for `s > 0` and `u < 1`,
`|(1 + s)(1 - u)| < 1` iff `s/(1 + s) < u`. -/
theorem abs_deriv_zero_lt_one_iff {s u : ℝ} (hs : 0 < s) (hu1 : u < 1) :
    |(1 + s) * (1 - u)| < 1 ↔ s / (1 + s) < u := by
  have hs1 : 0 < 1 + s := by linarith
  have hk : 0 < (1 + s) * (1 - u) := mul_pos hs1 (by linarith)
  rw [abs_of_pos hk, div_lt_iff₀ hs1]
  constructor <;> intro h <;> nlinarith

/-! ### The supply window -/

/-- **The supply window is nonempty** exactly when `s (2M - 1) > 1` (LT12). The window runs from
the drift edge `1/(2M)` to the error threshold `s/(1 + s)`. -/
theorem window_nonempty_iff {M s : ℝ} (hM : 0 < M) (hs : 0 < s) :
    1 / (2 * M) < s / (1 + s) ↔ 1 < s * (2 * M - 1) := by
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  constructor <;> intro h <;> linarith

/-! ### Sanity check -/

/-- **Sanity check** (non-degenerate case). With `s = 1` the threshold is `1/2`. At `u = 1/4`
the persistent share is `1/2`, its slope `2/3` attracts, and the slope `3/2` at `0` repels. With
`M = 10` and `s = 1/5` the window is nonempty. -/
theorem errorThreshold_hypotheses :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (1 / 4 : ℝ) < 1 / (1 + 1) ∧
      eigenFixed 1 (1 / 4) = 1 / 2 ∧ 1 / ((1 + 1) * (1 - 1 / 4) : ℝ) = 2 / 3 ∧
      (1 + 1) * (1 - 1 / 4 : ℝ) = 3 / 2 ∧
      1 / (2 * 10 : ℝ) < (1 / 5) / (1 + 1 / 5) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [eigenFixed],
    by norm_num, by norm_num, ?_⟩
  rw [window_nonempty_iff (by norm_num) (by norm_num)]
  norm_num

end LeanInterp.QueerSpectral.Surround
