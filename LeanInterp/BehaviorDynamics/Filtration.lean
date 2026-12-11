import LeanInterp.Common.Information

/-!
# Prefix filtrations and conditional expectation on a finite text tree

The first layer of the behavior-dynamics program. A behavior `b : Y → [0,1]` scores a finished
text. Generation reveals a text one token at a time, so at time `t` we know only a **prefix** of
the final text. We model this without any measure theory.

* `PrefixFiltration Ω S`: for each time `t`, a map `pre t : Ω → S` sending a finished text to
  its prefix of length `t`. A longer prefix determines the shorter one (`coarser`).
* `Known t f`: the function `f` depends on the text only through its prefix of length `t`.
* `condExp P f t y`: the expected value of `f` given the prefix of `y` of length `t`, under the
  weights `P`. The "default behavior at a prefix" of the Homogenization paper
  (`textDefault` in `Bridges/HomogenizationGeneration.lean`) is this at every prefix of positive
  probability: `textDefault_eq_condExp` in `Bridges/BehaviorDynamicsTextDefault.lean`.
* `condExp_mul`: the defining property of conditional expectation, tested against every
  function known at time `t`.

Everything is a finite sum, so each proof is a direct computation.
-/

namespace LeanInterp.BehaviorDynamics

open Finset

/-- **A prefix filtration** on a finite set `Ω` of finished texts. It records what is known at
each time. Time `t` knows `pre t y`, the intended first `t` tokens of the text `y`, with values in
a type `S` of prefixes. Knowledge grows: texts that time `t + 1` cannot tell apart, time `t`
cannot either. The structure does not force `pre t y` to be a prefix, and some theorems also
assume that `pre 0` is constant. -/
structure PrefixFiltration (Ω S : Type*) where
  /-- The prefix of length `t` of a text. -/
  pre : ℕ → Ω → S
  /-- Longer prefixes determine shorter ones. -/
  coarser : ∀ t y z, pre (t + 1) y = pre (t + 1) z → pre t y = pre t z

namespace PrefixFiltration

variable {Ω S : Type*} (F : PrefixFiltration Ω S)

/-- Texts that share a prefix of length `t` share every shorter prefix. -/
theorem coarser_of_le {s t : ℕ} (h : s ≤ t) {y z : Ω} (hyz : F.pre t y = F.pre t z) :
    F.pre s y = F.pre s z := by
  induction h with
  | refl => exact hyz
  | step _ ih => exact ih (F.coarser _ _ _ hyz)

/-- **`f` is known at time `t`**: its value on a text depends only on the text's prefix of
length `t`. -/
def Known (t : ℕ) (f : Ω → ℝ) : Prop := ∀ y z, F.pre t y = F.pre t z → f y = f z

variable {F}

/-- What is known at time `s` is known at every later time `t`. -/
theorem Known.mono {f : Ω → ℝ} {s t : ℕ} (hst : s ≤ t) (hf : F.Known s f) : F.Known t f :=
  fun y z hyz => hf y z (F.coarser_of_le hst hyz)

/-- A constant is known at every time. -/
theorem known_const (t : ℕ) (c : ℝ) : F.Known t (fun _ => c) := fun _ _ _ => rfl

/-- Sums of known functions are known. -/
theorem Known.add {f g : Ω → ℝ} {t : ℕ} (hf : F.Known t f) (hg : F.Known t g) :
    F.Known t (fun y => f y + g y) := fun y z h => by
  change f y + g y = f z + g z
  rw [hf y z h, hg y z h]

/-- Products of known functions are known. -/
theorem Known.mul {f g : Ω → ℝ} {t : ℕ} (hf : F.Known t f) (hg : F.Known t g) :
    F.Known t (fun y => f y * g y) := fun y z h => by
  change f y * g y = f z * g z
  rw [hf y z h, hg y z h]

/-- The indicator of a property of the prefix is known. -/
theorem known_indicator {t : ℕ} (Q : Ω → Prop) [DecidablePred Q]
    (hQ : ∀ y z, F.pre t y = F.pre t z → (Q y ↔ Q z)) :
    F.Known t (fun y => if Q y then (1 : ℝ) else 0) := fun y z h => by
  by_cases hy : Q y
  · simp [hy, (hQ y z h).1 hy]
  · have : ¬ Q z := fun hz => hy ((hQ y z h).2 hz)
    simp [hy, this]

section CondExp

variable [Fintype Ω]

open Classical in
/-- **The cell of `y` at time `t`**: the finished texts that share `y`'s prefix of length `t`. -/
noncomputable def cell (F : PrefixFiltration Ω S) (t : ℕ) (y : Ω) : Finset Ω :=
  univ.filter fun z => F.pre t z = F.pre t y

/-- A text lies in its own cell. -/
theorem mem_cell_self (t : ℕ) (y : Ω) : y ∈ F.cell t y := by
  classical
  simp [cell]

/-- Texts with the same prefix have the same cell. -/
theorem cell_eq {t : ℕ} {y z : Ω} (h : F.pre t y = F.pre t z) : F.cell t y = F.cell t z := by
  classical
  ext w
  simp [cell, h]

/-- **Conditional expectation given the prefix of length `t`.** Given weights `P`
(usually a probability vector), it averages `f` over the cell of `y`, the texts that share `y`'s
prefix of length `t`. It takes a whole text `y` but depends only on its prefix
(`condExp_known`). When the cell has no mass, Lean's convention `x / 0 = 0` gives the value `0`. -/
noncomputable def condExp (P f : Ω → ℝ) (t : ℕ) (y : Ω) : ℝ :=
  (∑ z ∈ F.cell t y, P z * f z) / ∑ z ∈ F.cell t y, P z

/-- The conditional expectation at time `t` is known at time `t`. -/
theorem condExp_known (P f : Ω → ℝ) (t : ℕ) : F.Known t (F.condExp P f t) := by
  intro y z h
  simp only [condExp, cell_eq h]

/-- **The defining property of conditional expectation.** Against every function `g` known at
time `t`, the conditional expectation of `f` has the same `P`-weighted sum as `f`. -/
theorem condExp_mul {P : Ω → ℝ} (hP : ∀ y, 0 ≤ P y) (f : Ω → ℝ) {t : ℕ} {g : Ω → ℝ}
    (hg : F.Known t g) :
    ∑ y, P y * F.condExp P f t y * g y = ∑ y, P y * f y * g y := by
  classical
  set den : Ω → ℝ := fun y => ∑ z ∈ F.cell t y, P z with hden
  have step1 : ∑ y, P y * F.condExp P f t y * g y
      = ∑ y, ∑ z ∈ F.cell t y, (P y / den y) * g y * (P z * f z) := by
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum, condExp]
    change _ = P y / den y * g y * (∑ z ∈ F.cell t y, P z * f z)
    ring
  have step2 : ∑ y, ∑ z ∈ F.cell t y, (P y / den y) * g y * (P z * f z)
      = ∑ z, ∑ y ∈ F.cell t z, (P y / den y) * g y * (P z * f z) := by
    refine sum_comm' fun y z => ?_
    simp only [cell, mem_filter, mem_univ, true_and, and_true]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have step3 : ∀ z, ∑ y ∈ F.cell t z, (P y / den y) * g y * (P z * f z)
      = den z / den z * g z * (P z * f z) := by
    intro z
    have hy : ∀ y ∈ F.cell t z, (P y / den y) * g y * (P z * f z)
        = P y / den z * g z * (P z * f z) := by
      intro y hy
      have hyz : F.pre t y = F.pre t z := by
        simpa only [cell, mem_filter, mem_univ, true_and] using hy
      rw [hg y z hyz, hden]
      simp only [cell_eq hyz]
    rw [sum_congr rfl hy]
    simp only [div_mul_eq_mul_div, ← sum_div, ← sum_mul, hden]
  rw [step1, step2, sum_congr rfl fun z _ => step3 z]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : den z = 0
  · have hPz : P z = 0 := by
      have hnn : ∀ w ∈ F.cell t z, 0 ≤ P w := fun w _ => hP w
      exact (sum_eq_zero_iff_of_nonneg hnn).1 hz z (mem_cell_self t z)
    simp [hPz]
  · rw [div_self hz]; ring

end CondExp

end PrefixFiltration

end LeanInterp.BehaviorDynamics
