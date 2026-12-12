import Mathlib

/-!
# A finite fit-and-sample chain: two points, two samples

Shumailov et al., *The Curse of Recursion* (arXiv 2305.17493v3), Sections 4.2 and 4.3.

Sections 4.2 and 4.3 fit a mean and a variance to the data of each generation and sample the
next generation from the fitted model. The Gaussian laws make every step an integral. We replace
the Gaussian by the simplest law with a given mean `μ` and standard deviation `σ`: the
**two-point law** with mass `1/2` at `μ - σ` and at `μ + σ`. Each generation draws `M = 2`
samples and fits the sample mean and the unbiased sample variance (`fitTwo`). Then every
expectation is a finite sum.

The two draws are `μ - σ` twice, `μ + σ` twice, or one of each, with probabilities `1/4`, `1/4`
and `1/2`. The fit is `(μ - σ, 0)`, `(μ + σ, 0)` or `(μ, √2 σ)` (`twoPointStep_eq`). A model with
`σ = 0` is a delta function and never moves (`twoPointStep_delta`).

This chain meets the assumptions of Section 4.3 with no extra noise (`ε = 0`): the next mean is
the sample mean, and `E[σ²_{i+1}] = σ²_i`. We compute its moments exactly.

* `E[μ_k] = μ₀` and `E[σ_k²] = σ₀²` at every generation (`twoPoint_mean`, `twoPoint_var`).
* `E[(μ_k - a)²] = (μ₀ - a)² + k σ₀²/2` (`twoPoint_meanSqErr`), the analogue of Eq. 4.
* `E[σ_k] = (√2/2)^k σ₀` (`twoPoint_sd`).
* The model is a delta function at generation `k` with probability `1 - 2⁻ᵏ`
  (`twoPoint_notCollapsed`). This is the collapse of Theorem 3.1 of the Nature version.
* `E|μ_k - a| ≤ |μ₀ - a| + (1 + √2/2) σ₀` at every generation (`twoPoint_absErr_le`).

`TwoPointDistance.lean` turns these into a statement about the distance to the original law.
-/

namespace LeanInterp.ModelCollapse

open Finset Filter Topology

/-- A model is a pair `(μ, σ)`: the two-point law with mass `1/2` at `μ - σ` and at `μ + σ`. -/
abbrev TwoPointModel := ℝ × ℝ

/-- **The fit from two samples** `x, y`: the sample mean `(x + y)/2` and the square root of the
unbiased sample variance `((x - x̄)² + (y - x̄)²)/(2 - 1)`. -/
noncomputable def fitTwo (x y : ℝ) : TwoPointModel :=
  ((x + y) / 2, Real.sqrt ((x - (x + y) / 2) ^ 2 + (y - (x + y) / 2) ^ 2))

/-- The two atoms of the model `s`: `μ - σ` for `false` and `μ + σ` for `true`. -/
def atom (s : TwoPointModel) (b : Bool) : ℝ := if b then s.1 + s.2 else s.1 - s.2

/-- **One generation**, acting on an observable `f` of the model: draw two atoms independently
and uniformly, fit, and average `f` over the four equally likely draws. This is
`E[f(s₁) | s₀ = s]`. -/
noncomputable def twoPointStep (f : TwoPointModel → ℝ) (s : TwoPointModel) : ℝ :=
  (1 / 4) * ∑ a : Bool, ∑ b : Bool, f (fitTwo (atom s a) (atom s b))

/-- **The expected value of `f` after `k` generations**: `E[f(s_k) | s₀ = s]`. -/
noncomputable def twoPointExpect (k : ℕ) (f : TwoPointModel → ℝ) : TwoPointModel → ℝ :=
  twoPointStep^[k] f

/-- After no generations the expected value is the value at the start. -/
@[simp] theorem twoPointExpect_zero (f : TwoPointModel → ℝ) : twoPointExpect 0 f = f := rfl

/-- Two equal samples fit their common value with standard deviation `0`. -/
theorem fitTwo_self (x : ℝ) : fitTwo x x = (x, 0) := by
  simp only [fitTwo, Prod.mk.injEq]
  constructor
  · ring
  · rw [show x - (x + x) / 2 = 0 by ring]
    norm_num

/-- Two different atoms fit the mean `μ` and the standard deviation `√2 |σ|`. -/
theorem fitTwo_atoms (μ σ : ℝ) : fitTwo (μ - σ) (μ + σ) = (μ, Real.sqrt 2 * |σ|) ∧
    fitTwo (μ + σ) (μ - σ) = (μ, Real.sqrt 2 * |σ|) := by
  have hroot : Real.sqrt (2 * σ ^ 2) = Real.sqrt 2 * |σ| := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  simp only [fitTwo, Prod.mk.injEq]
  refine ⟨⟨by ring, ?_⟩, ⟨by ring, ?_⟩⟩
  · rw [← hroot]; congr 1; ring
  · rw [← hroot]; congr 1; ring

/-- **One generation in closed form**:
`E[f(s₁)] = f(μ - σ, 0)/4 + f(μ, √2 |σ|)/2 + f(μ + σ, 0)/4`. -/
theorem twoPointStep_eq (f : TwoPointModel → ℝ) (s : TwoPointModel) :
    twoPointStep f s = f (s.1 - s.2, 0) / 4 + f (s.1, Real.sqrt 2 * |s.2|) / 2 +
      f (s.1 + s.2, 0) / 4 := by
  obtain ⟨μ, σ⟩ := s
  obtain ⟨h1, h2⟩ := fitTwo_atoms μ σ
  simp only [twoPointStep, Fintype.sum_bool, atom, ite_true, Bool.false_eq_true, ite_false,
    fitTwo_self, h1, h2]
  ring

/-- **A delta function never moves**: from `σ = 0` every observable keeps its value. -/
theorem twoPointStep_delta (f : TwoPointModel → ℝ) (μ : ℝ) : twoPointStep f (μ, 0) = f (μ, 0) := by
  rw [twoPointStep_eq]
  simp only [sub_zero, add_zero, abs_zero, mul_zero]
  ring

/-! ### Linearity and monotonicity -/

/-- One generation is additive in the observable. -/
theorem twoPointStep_add (f g : TwoPointModel → ℝ) :
    twoPointStep (fun s => f s + g s) = fun s => twoPointStep f s + twoPointStep g s := by
  funext s
  simp only [twoPointStep_eq]
  ring

/-- One generation passes through a constant factor. -/
theorem twoPointStep_const_mul (c : ℝ) (f : TwoPointModel → ℝ) :
    twoPointStep (fun s => c * f s) = fun s => c * twoPointStep f s := by
  funext s
  simp only [twoPointStep_eq]
  ring

/-- One generation keeps a constant. -/
theorem twoPointStep_const (c : ℝ) : twoPointStep (fun _ => c) = fun _ => c := by
  funext s
  simp only [twoPointStep_eq]
  ring

/-- One generation is monotone in the observable. -/
theorem twoPointStep_mono {f g : TwoPointModel → ℝ} (h : ∀ s, f s ≤ g s) (s : TwoPointModel) :
    twoPointStep f s ≤ twoPointStep g s := by
  simp only [twoPointStep_eq]
  linarith [h (s.1 - s.2, 0), h (s.1, Real.sqrt 2 * |s.2|), h (s.1 + s.2, 0)]

/-- Generation `k + 1` is generation `k` of the one-step observable. -/
theorem twoPointExpect_succ (k : ℕ) (f : TwoPointModel → ℝ) :
    twoPointExpect (k + 1) f = twoPointExpect k (twoPointStep f) :=
  Function.iterate_succ_apply _ _ _

/-- Generation `k + 1` is one step of generation `k`. -/
theorem twoPointExpect_succ' (k : ℕ) (f : TwoPointModel → ℝ) :
    twoPointExpect (k + 1) f = twoPointStep (twoPointExpect k f) :=
  Function.iterate_succ_apply' _ _ _

/-- The expected value is additive in the observable. -/
theorem twoPointExpect_add (k : ℕ) (f g : TwoPointModel → ℝ) :
    twoPointExpect k (fun s => f s + g s) =
      fun s => twoPointExpect k f s + twoPointExpect k g s := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [twoPointExpect_succ, twoPointStep_add, ih, twoPointExpect_succ,
      twoPointExpect_succ]

/-- The expected value passes through a constant factor. -/
theorem twoPointExpect_const_mul (k : ℕ) (c : ℝ) (f : TwoPointModel → ℝ) :
    twoPointExpect k (fun s => c * f s) = fun s => c * twoPointExpect k f s := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [twoPointExpect_succ, twoPointStep_const_mul, ih, twoPointExpect_succ]

/-- The expected value of a constant is the constant. -/
theorem twoPointExpect_const (k : ℕ) (c : ℝ) : twoPointExpect k (fun _ => c) = fun _ => c :=
  Function.iterate_fixed (twoPointStep_const c) k

/-- The expected value is monotone in the observable. -/
theorem twoPointExpect_mono (k : ℕ) {f g : TwoPointModel → ℝ} (h : ∀ s, f s ≤ g s)
    (s : TwoPointModel) : twoPointExpect k f s ≤ twoPointExpect k g s := by
  induction k generalizing s with
  | zero => exact h s
  | succ k ih =>
    rw [twoPointExpect_succ', twoPointExpect_succ']
    exact twoPointStep_mono ih s

/-- **A bound that one step cannot raise bounds every generation.** If `f ≤ g` and
`step g ≤ g`, then `E[f(s_k)] ≤ g(s₀)` for every `k`. -/
theorem twoPointExpect_le_of_super {f g : TwoPointModel → ℝ} (hfg : ∀ s, f s ≤ g s)
    (hg : ∀ s, twoPointStep g s ≤ g s) (k : ℕ) (s : TwoPointModel) :
    twoPointExpect k f s ≤ g s := by
  induction k generalizing s with
  | zero => exact hfg s
  | succ k ih =>
    rw [twoPointExpect_succ']
    exact (twoPointStep_mono ih s).trans (hg s)

/-! ### Exact moments -/

/-- **The fitted mean is a martingale**: `E[μ_k] = μ₀`. -/
theorem twoPoint_mean (k : ℕ) (s : TwoPointModel) : twoPointExpect k (fun s => s.1) s = s.1 := by
  have hfix : twoPointStep (fun s : TwoPointModel => s.1) = fun s => s.1 := by
    funext s
    rw [twoPointStep_eq]
    ring
  rw [twoPointExpect, Function.iterate_fixed hfix]

/-- **The fitted variance is a martingale**: `E[σ_k²] = σ₀²`, since the unbiased sample variance
of the two-point law has mean `σ²`. -/
theorem twoPoint_var (k : ℕ) (s : TwoPointModel) :
    twoPointExpect k (fun s => s.2 ^ 2) s = s.2 ^ 2 := by
  have hfix : twoPointStep (fun s : TwoPointModel => s.2 ^ 2) = fun s => s.2 ^ 2 := by
    funext s
    rw [twoPointStep_eq, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    ring
  rw [twoPointExpect, Function.iterate_fixed hfix]

/-- One step of the squared distance of the mean to `a`: it grows by `σ²/2` on average. -/
theorem twoPointStep_meanSq (a : ℝ) :
    twoPointStep (fun s => (s.1 - a) ^ 2) = fun s => (s.1 - a) ^ 2 + 1 / 2 * s.2 ^ 2 := by
  funext s
  rw [twoPointStep_eq]
  ring

/-- **The mean squared error of the fitted mean grows linearly**:
`E[(μ_k - a)²] = (μ₀ - a)² + k σ₀²/2`. This is Eq. 4 for this chain, with `M = 2`. -/
theorem twoPoint_meanSqErr (a : ℝ) (k : ℕ) (s : TwoPointModel) :
    twoPointExpect k (fun s => (s.1 - a) ^ 2) s = (s.1 - a) ^ 2 + k / 2 * s.2 ^ 2 := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [twoPointExpect_succ, twoPointStep_meanSq, twoPointExpect_add, twoPointExpect_const_mul]
    simp only [ih, twoPoint_var]
    push_cast
    ring

/-- **The fitted standard deviation shrinks on average**: `E[|σ_k|] = (√2/2)^k |σ₀|`. -/
theorem twoPoint_sd (k : ℕ) (s : TwoPointModel) :
    twoPointExpect k (fun s => |s.2|) s = (Real.sqrt 2 / 2) ^ k * |s.2| := by
  have hstep : twoPointStep (fun s : TwoPointModel => |s.2|) =
      fun s => Real.sqrt 2 / 2 * |s.2| := by
    funext s
    rw [twoPointStep_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_abs]
    simp only [abs_zero]
    ring
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [twoPointExpect_succ, hstep, twoPointExpect_const_mul]
    simp only [ih]
    ring

open scoped Classical in
/-- **The indicator of a model that is not a delta function**: `1` when `σ ≠ 0`. -/
noncomputable def notDelta (s : TwoPointModel) : ℝ := if s.2 = 0 then 0 else 1

/-- **Collapse to a delta function** (Theorem 3.1 of the Nature version). From `σ₀ ≠ 0` the
model is not a delta function at generation `k` with probability `2⁻ᵏ`. A delta function never
moves, so the model collapses with probability tending to `1`. -/
theorem twoPoint_notCollapsed (k : ℕ) {s : TwoPointModel} (hs : s.2 ≠ 0) :
    twoPointExpect k notDelta s = (1 / 2) ^ k := by
  have hstep : twoPointStep notDelta = fun s => 1 / 2 * notDelta s := by
    funext s
    rw [twoPointStep_eq]
    by_cases h : s.2 = 0
    · simp [notDelta, h]
    · have hne : Real.sqrt 2 * |s.2| ≠ 0 := mul_ne_zero (by positivity) (abs_ne_zero.2 h)
      simp only [notDelta, ite_true, hne, h, ite_false]
      norm_num
  have hval : notDelta s = 1 := ite_eq_right hs
  induction k generalizing s with
  | zero => simp [hval]
  | succ k ih =>
    rw [twoPointExpect_succ, hstep, twoPointExpect_const_mul]
    simp only [ih hs hval]
    ring

/-- The constant `K = 1 + √2/2` of the bound on the mean absolute error. It solves
`1/2 + K √2/2 = K`. -/
noncomputable def absErrConst : ℝ := 1 + Real.sqrt 2 / 2

/-- One step does not raise `|μ - a| + K |σ|`. -/
theorem twoPointStep_absBound (a : ℝ) (s : TwoPointModel) :
    twoPointStep (fun s => |s.1 - a| + absErrConst * |s.2|) s ≤
      |s.1 - a| + absErrConst * |s.2| := by
  rw [twoPointStep_eq]
  have h1 : |s.1 - s.2 - a| ≤ |s.1 - a| + |s.2| := by
    rw [show s.1 - s.2 - a = (s.1 - a) + -s.2 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  have h2 : |s.1 + s.2 - a| ≤ |s.1 - a| + |s.2| := by
    rw [show s.1 + s.2 - a = (s.1 - a) + s.2 by ring]
    exact abs_add_le _ _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hK : absErrConst * (Real.sqrt 2 * |s.2|) / 2 = (absErrConst - 1 / 2) * |s.2| := by
    simp only [absErrConst]
    linear_combination (|s.2| / 4) * hsq
  simp only [abs_zero, mul_zero, add_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_abs]
  rw [add_div, hK]
  linarith

/-- **The mean absolute error of the fitted mean stays bounded**:
`E|μ_k - a| ≤ |μ₀ - a| + (1 + √2/2) |σ₀|` at every generation `k`. -/
theorem twoPoint_absErr_le (a : ℝ) (k : ℕ) (s : TwoPointModel) :
    twoPointExpect k (fun s => |s.1 - a|) s ≤ |s.1 - a| + absErrConst * |s.2| :=
  twoPointExpect_le_of_super (fun s => le_add_of_nonneg_right
    (mul_nonneg (by simp only [absErrConst]; positivity) (abs_nonneg _)))
    (twoPointStep_absBound a) k s

/-- **Sanity check for the two-point chain**: from the non-degenerate model `(0, 1)` one step
keeps the mean and the variance on average (the assumptions of Section 4.3 with `ε = 0`), and
the model survives one step with probability `1/2`. -/
theorem twoPoint_hypotheses :
    twoPointStep (fun s => s.1) (0, 1) = 0 ∧ twoPointStep (fun s => s.2 ^ 2) (0, 1) = 1 ∧
      twoPointStep notDelta (0, 1) = 1 / 2 := by
  have h1 := twoPoint_mean 1 (0, 1)
  have h2 := twoPoint_var 1 (0, 1)
  have h3 := twoPoint_notCollapsed 1 (s := (0, 1)) one_ne_zero
  simp only [twoPointExpect, Function.iterate_one] at h1 h2 h3
  exact ⟨h1, by rw [h2]; norm_num, by rw [h3]; norm_num⟩

end LeanInterp.ModelCollapse
