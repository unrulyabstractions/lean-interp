import LeanInterp.BehaviorDynamics.StoppingTime
import LeanInterp.BehaviorDynamics.Maximal
import LeanInterp.BehaviorDynamics.Supermartingale

/-!
# Optional stopping on a finite text tree

A martingale is a fair game: its expected value never changes. The **optional stopping theorem**
says that a rule for when to stop keeps the expected value fixed, as long as the rule cannot see
the future and stops by a fixed horizon. Here the rule is a bounded stopping time `τ`
(`StoppingTime.lean`).

Notation. `Ω` is a finite set of finished texts with weights `P`. We write `E[f]` for the sum
`∑ y, P y * f y`. It is an expectation when `P` is a probability vector. `M_τ` is the function
`y ↦ M (τ y) y`. A function `g` is **known at `τ`** when, on the event `{τ = t}`, it depends only
on the prefix of length `t`. `λ` is written `lam` in the code.

* `IsMartingale.sum_mul_final_eq_stopped`: **the conditional form.** For every `g` known at `τ`,
  `E[M_N g] = E[M_τ g]`. So `E[M_N | F_τ] = M_τ` in integrated form.
* `IsMartingale.condExpAt_final_eq_stopped`: the same, text by text, when every text has
  positive weight: `E[M_N | F_τ](y) = M_τ(y)`.
* `IsMartingale.optional_sampling`: for stopping times `σ ≤ τ` and `g` known at `σ`,
  `E[M_τ g] = E[M_σ g]`.
* `IsMartingale.optional_stopping`: **`E[M_τ] = E[M_0]`.**
* `IsSupermartingale.optional_sampling_le`, `IsSupermartingale.optional_stopping_le`: for a
  supermartingale and nonnegative weights, `E[X_τ g] ≤ E[X_σ g]` for `g ≥ 0` known at `σ`, and
  `E[X_τ] ≤ E[X_0]`.
* `maximal_inequality_stopping`: **Ville's and Doob's maximal inequality from a stopping time.**
  For a nonnegative martingale, nonnegative weights and `g ≥ 0` known at `τ`,
  `λ E[g · 1{M reaches λ in [τ, N]}] ≤ E[g M_τ]`.

The proofs split every sum by the value of `τ` (`sum_stopped_split`). On `{τ = t}` a function
known at `τ` is known at time `t`, so the fixed-time results of `Martingale.lean` and
`Maximal.lean` apply to each piece.
-/

namespace LeanInterp.BehaviorDynamics

open Finset PrefixFiltration

variable {Ω S : Type*} [Fintype Ω] {F : PrefixFiltration Ω S} {P : Ω → ℝ} {τ σ : Ω → ℕ} {N : ℕ}

/-! ### Martingales -/

namespace IsMartingale

variable {M : ℕ → Ω → ℝ}

/-- **Optional stopping, conditional form.** Let `τ ≤ N` be a stopping time. Against every
function `g` known at `τ`, the final value `M_N` and the stopped value `M_τ` have the same
`P`-weighted sum: `E[M_N g] = E[M_τ g]`. This is `E[M_N | F_τ] = M_τ` in integrated form. No sign
condition on `P` is needed. -/
theorem sum_mul_final_eq_stopped (hM : IsMartingale F P M) (hτ : F.IsStoppingTime τ N)
    {g : Ω → ℝ} (hg : F.KnownAt τ g) :
    ∑ y, P y * M N y * g y = ∑ y, P y * M (τ y) y * g y := by
  -- On `{τ = t}` the increment from `t` to `N` is orthogonal to `g`.
  have hpiece : ∀ t ∈ range (N + 1),
      ∑ y, (if τ y = t then 1 else 0) * (P y * (M N y - M t y) * g y) = 0 := fun t ht => by
    have h := hM.multi_step (hg.mul_indicator_eq hτ t) N (Nat.lt_succ_iff.1 (mem_range.1 ht))
    exact (sum_congr rfl fun y _ => by ring).trans h
  have hdiff : ∑ y, P y * (M N y - M (τ y) y) * g y = 0 := by
    rw [sum_stopped_split hτ.le_bound fun t y => P y * (M N y - M t y) * g y]
    exact sum_eq_zero hpiece
  rw [← sub_eq_zero, ← sum_sub_distrib, ← hdiff]
  exact sum_congr rfl fun y _ => by ring

/-- **Optional stopping, text by text.** If every text has positive weight, the conditional
expectation of the final value given what is known at `τ` is the stopped value:
`E[M_N | F_τ](y) = M_τ(y)`. -/
theorem condExpAt_final_eq_stopped (hM : IsMartingale F P M) (hP : ∀ y, 0 < P y)
    (hτ : F.IsStoppingTime τ N) (y : Ω) : F.condExpAt P (M N) τ y = M (τ y) y := by
  classical
  set t := τ y
  -- The indicator of the cell of `y` at time `t` is known at time `t`.
  set h : Ω → ℝ := fun z => if F.pre t z = F.pre t y then 1 else 0 with hh
  have hknown : F.Known t h := known_indicator _ fun a b hab => by rw [hab]
  have hcell : ∀ f : Ω → ℝ, ∑ z, P z * f z * h z = ∑ z ∈ F.cell t y, P z * f z := fun f => by
    rw [cell, sum_filter]
    exact sum_congr rfl fun z _ => by simp only [hh]; split_ifs <;> ring
  have hmart := hM.multi_step hknown N (hτ.le_bound y)
  have hsame : ∑ z ∈ F.cell t y, P z * M N z = ∑ z ∈ F.cell t y, P z * M t z := by
    rw [← hcell, ← hcell, ← sub_eq_zero, ← sum_sub_distrib, ← hmart]
    exact sum_congr rfl fun z _ => by ring
  have hconst : ∑ z ∈ F.cell t y, P z * M t z = M t y * ∑ z ∈ F.cell t y, P z := by
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have hz' : F.pre t z = F.pre t y := by
      simpa only [cell, mem_filter, mem_univ, true_and] using hz
    rw [hM.adapted t z y hz']
    ring
  have hpos : 0 < ∑ z ∈ F.cell t y, P z := sum_pos (fun z _ => hP z) ⟨y, F.mem_cell_self t y⟩
  change (∑ z ∈ F.cell t y, P z * M N z) / ∑ z ∈ F.cell t y, P z = M t y
  rw [hsame, hconst, mul_div_cancel_right₀ _ hpos.ne']

/-- **Optional sampling.** For stopping times `σ ≤ τ ≤ N` and every `g` known at `σ`,
`E[M_τ g] = E[M_σ g]`. Both equal `E[M_N g]`. -/
theorem optional_sampling (hM : IsMartingale F P M) (hσ : F.IsStoppingTime σ N)
    (hτ : F.IsStoppingTime τ N) (hστ : ∀ y, σ y ≤ τ y) {g : Ω → ℝ} (hg : F.KnownAt σ g) :
    ∑ y, P y * M (τ y) y * g y = ∑ y, P y * M (σ y) y * g y := by
  rw [← hM.sum_mul_final_eq_stopped hτ (hg.mono hστ), hM.sum_mul_final_eq_stopped hσ hg]

/-- **The optional stopping theorem.** For a martingale `M` and a stopping time `τ ≤ N`,
`E[M_τ] = E[M_0]`. A stopping rule that cannot see the future cannot change the expected value of
a fair game. -/
theorem optional_stopping (hM : IsMartingale F P M) (hτ : F.IsStoppingTime τ N) :
    ∑ y, P y * M (τ y) y = ∑ y, P y * M 0 y := by
  have h := hM.optional_sampling (IsStoppingTime.const (Nat.zero_le N)) hτ
    (fun y => Nat.zero_le (τ y)) (knownAt_const 1)
  simpa only [mul_one] using h

end IsMartingale

/-! ### A telescoping sum -/

/-- **A telescoping sum over a window.** For `a ≤ b ≤ N`, the steps `f(t+1) - f(t)` with
`a ≤ t < b` add up to `f b - f a`. -/
theorem sum_range_window (f : ℕ → ℝ) {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    ∑ t ∈ range N, (if a ≤ t then 1 else 0) * (if t < b then 1 else 0) * (f (t + 1) - f t)
      = f b - f a := by
  have hprefix : ∀ c, c ≤ N →
      ∑ t ∈ range N, (if t < c then 1 else 0) * (f (t + 1) - f t) = f c - f 0 := fun c hc => by
    rw [← sum_range_sub f c]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_range]
    omega
  have hsplit : ∀ t, (if a ≤ t then (1 : ℝ) else 0) * (if t < b then 1 else 0)
      = (if t < b then 1 else 0) - (if t < a then 1 else 0) := fun t => by
    by_cases h1 : t < a
    · simp [h1, show ¬ a ≤ t by omega, show t < b by omega]
    · by_cases h2 : t < b <;> simp [h1, h2, show a ≤ t by omega]
  simp only [hsplit, sub_mul, sum_sub_distrib, hprefix b hbN, hprefix a (hab.trans hbN)]
  ring

/-! ### Supermartingales -/

namespace IsSupermartingale

variable {X : ℕ → Ω → ℝ}

/-- **Optional sampling for a supermartingale.** For stopping times `σ ≤ τ ≤ N`, and a weight
`g ≥ 0` known at `σ`, `E[X_τ g] ≤ E[X_σ g]`. On average a supermartingale can only fall, and a
rule for when to stop that cannot see the future does not change this. The weights `P` are
nonnegative. -/
theorem optional_sampling_le (hX : IsSupermartingale F P X) (hP : ∀ y, 0 ≤ P y)
    (hσ : F.IsStoppingTime σ N) (hτ : F.IsStoppingTime τ N) (hστ : ∀ y, σ y ≤ τ y)
    {g : Ω → ℝ} (hg : F.KnownAt σ g) (hg0 : ∀ y, 0 ≤ g y) :
    ∑ y, P y * X (τ y) y * g y ≤ ∑ y, P y * X (σ y) y * g y := by
  -- The weight of step `t`: `g` on the window `σ ≤ t < τ`. It is known at time `t`.
  set w : ℕ → Ω → ℝ := fun t y =>
    (if σ y ≤ t then 1 else 0) * g y * (if t < τ y then 1 else 0) with hw
  have hwknown : ∀ t, F.Known t (w t) := fun t =>
    (hg.mul_indicator_le hσ t).mul (hτ.known_lt t)
  have hw0 : ∀ t y, 0 ≤ w t y := fun t y => by
    simp only [hw]
    split_ifs <;> simp [hg0 y]
  have hstep : ∀ t ∈ range N, ∑ y, P y * (X (t + 1) y - X t y) * w t y ≤ 0 := fun t _ => by
    have h := hX.sum_mul_le hP (hwknown t) (hw0 t)
    have hsplit_step : ∑ y, P y * (X (t + 1) y - X t y) * w t y
        = ∑ y, P y * X (t + 1) y * w t y - ∑ y, P y * X t y * w t y := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    linarith
  have htele : ∀ y, ∑ t ∈ range N, P y * (X (t + 1) y - X t y) * w t y
      = P y * (X (τ y) y - X (σ y) y) * g y := fun y => by
    have h := sum_range_window (fun t => X t y) (hστ y) (hτ.le_bound y)
    rw [← h, mul_sum, sum_mul]
    exact sum_congr rfl fun t _ => by simp only [hw]; ring
  have hall : ∑ y, P y * (X (τ y) y - X (σ y) y) * g y ≤ 0 := by
    rw [← sum_congr rfl fun y _ => htele y, sum_comm]
    exact sum_nonpos hstep
  have hsplit_all : ∑ y, P y * (X (τ y) y - X (σ y) y) * g y
      = ∑ y, P y * X (τ y) y * g y - ∑ y, P y * X (σ y) y * g y := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  linarith

/-- **Optional stopping for a supermartingale.** For a stopping time `τ ≤ N`,
`E[X_τ] ≤ E[X_0]`, for nonnegative weights `P`. -/
theorem optional_stopping_le (hX : IsSupermartingale F P X) (hP : ∀ y, 0 ≤ P y)
    (hτ : F.IsStoppingTime τ N) : ∑ y, P y * X (τ y) y ≤ ∑ y, P y * X 0 y := by
  have h := hX.optional_sampling_le hP (IsStoppingTime.const (Nat.zero_le N)) hτ
    (fun y => Nat.zero_le (τ y)) (knownAt_const 1) fun _ => zero_le_one
  simpa only [mul_one] using h

end IsSupermartingale

/-! ### The maximal inequality from a stopping time -/

/-- **Ville's and Doob's maximal inequality from a stopping time.** Let `M` be a nonnegative
martingale, `P ≥ 0`, `τ ≤ N` a stopping time and `g ≥ 0` known at `τ`. Then
`λ E[g · 1{M_t ≥ λ for some t ∈ [τ, N]}] ≤ E[g M_τ]`. With `τ` constant this is
`maximal_inequality`. -/
theorem maximal_inequality_stopping {M : ℕ → Ω → ℝ} (hM : IsMartingale F P M)
    (hP : ∀ y, 0 ≤ P y) (hM0 : ∀ t y, 0 ≤ M t y) {lam : ℝ} (hτ : F.IsStoppingTime τ N)
    {g : Ω → ℝ} (hg : F.KnownAt τ g) (hg0 : ∀ y, 0 ≤ g y) :
    lam * ∑ y, P y * g y * reaches M lam (τ y) N y ≤ ∑ y, P y * g y * M (τ y) y := by
  -- The weight `g` cut down to `{τ = t}`, known at time `t`.
  set h : ℕ → Ω → ℝ := fun t y => (if τ y = t then 1 else 0) * g y with hh
  have hh0 : ∀ t y, 0 ≤ h t y := fun t y => by
    simp only [hh]
    split_ifs <;> simp [hg0 y]
  have hpiece : ∀ t ∈ range (N + 1),
      lam * ∑ y, P y * h t y * reaches M lam t N y ≤ ∑ y, P y * h t y * M t y := fun t ht =>
    maximal_inequality hM hP hM0 (Nat.lt_succ_iff.1 (mem_range.1 ht))
      (hg.mul_indicator_eq hτ t) (hh0 t)
  have hleft : lam * ∑ y, P y * g y * reaches M lam (τ y) N y
      = ∑ t ∈ range (N + 1), lam * ∑ y, P y * h t y * reaches M lam t N y := by
    rw [← mul_sum, sum_stopped_split hτ.le_bound fun t y => P y * g y * reaches M lam t N y]
    congr 1
    exact sum_congr rfl fun t _ => sum_congr rfl fun y _ => by simp only [hh]; ring
  have hright : ∑ y, P y * g y * M (τ y) y = ∑ t ∈ range (N + 1), ∑ y, P y * h t y * M t y := by
    rw [sum_stopped_split hτ.le_bound fun t y => P y * g y * M t y]
    exact sum_congr rfl fun t _ => sum_congr rfl fun y _ => by simp only [hh]; ring
  rw [hleft, hright]
  exact sum_le_sum hpiece

end LeanInterp.BehaviorDynamics
