import LeanInterp.BehaviorDynamics.OptionalStopping
import LeanInterp.BehaviorDynamics.Examples

/-!
# Optional stopping on two coin flips

The two-flip tree of `Martingale.lean` with uniform weights `1/4` and the behavior "both flips came
up heads" (base rate `1/4`). `M_t` is its conditional probability given the first `t` flips.

* `firstHeads`: stop after the first flip if it is heads, else after the second. It is a
  stopping time that is not constant.
* `twoFlips_optional_stopping`: every hypothesis of the optional stopping theorems holds. The
  stopped value is `1/2` after heads and `0` after tails, so it is not constant, and its mean
  is the base rate `1/4`.
* `optional_stopping_needs_stopping_time`: **the hypothesis is needed.** The time `peekTime`
  stops early exactly when the second flip will be tails. It looks one flip ahead, so it is not a
  stopping time, and the mean of the value at `peekTime` is `3/8`, not `1/4`.
* `twoFlips_supermartingale_stopping`: `X_t = M_t - t` is a supermartingale, and stopping at
  `firstHeads` lowers its mean strictly, from `1/4` to `-5/4`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset PrefixFiltration

/-- Uniform weights on the four outcomes of two flips. -/
local notation "quarter" => fun _ : TwoFlips => (1 / 4 : ℝ)

/-- The conditional probability of "both heads" given the first `t` flips. -/
local notation "headsMart" => twoFlipsFiltration.condExp (fun _ => (1 / 4 : ℝ)) bothHeads

/-- **Stop at the first head.** Stop after the first flip if it came up heads, else after the
second flip. -/
def firstHeads (y : TwoFlips) : ℕ := if y.1 = true then 1 else 2

/-- **Peek ahead.** Stop after the first flip exactly when the first is heads and the second will
be tails, else after the second flip. The rule needs the second flip to decide at time `1`. -/
def peekTime (y : TwoFlips) : ℕ := if y.1 = true ∧ y.2 = false then 1 else 2

/-- `firstHeads` is a stopping time bounded by `2`: the first flip decides whether to stop at
time `1`. -/
theorem firstHeads_isStoppingTime : twoFlipsFiltration.IsStoppingTime firstHeads 2 where
  le_bound y := by unfold firstHeads; split_ifs <;> norm_num
  eq_of_pre t y z h hy := by
    obtain ⟨a, b⟩ := y
    obtain ⟨c, d⟩ := z
    rcases t with _ | _ | t
    · cases a <;> simp [firstHeads] at hy
    · have hac : a = c := by simpa [twoFlipsFiltration] using h
      subst hac
      exact hy
    · have hyz : (a, b) = (c, d) := h
      rw [← hyz]
      exact hy

/-- `peekTime` is not a stopping time: heads-tails and heads-heads share their first flip, yet
`peekTime` stops the first at time `1` and the second at time `2`. -/
theorem peekTime_not_isStoppingTime : ¬ twoFlipsFiltration.IsStoppingTime peekTime 2 := by
  intro h
  have := h.eq_of_pre 1 (true, false) (true, true) rfl (by simp [peekTime])
  simp [peekTime] at this

/-- After two flips the conditional probability is the behavior itself. -/
private theorem headsMart_two (y : TwoFlips) : headsMart 2 y = bothHeads y :=
  twoFlipsFiltration.condExp_of_known (fun _ => by norm_num) (fun y z h => by
    have : y = z := h
    rw [this]) y

/-- Before any flip the conditional probability is the base rate `1/4`. -/
private theorem headsMart_zero (y : TwoFlips) : headsMart 0 y = 1 / 4 := by
  rw [twoFlipsFiltration.condExp_zero (fun _ _ => rfl) (by simp [Fintype.card_prod])]
  simp [bothHeads, Fintype.sum_prod_type]

/-- **The stopped conditional probability.** At the first head, the conditional probability of
"both heads" is `1/2` after a first head and `0` after a first tail. -/
theorem twoFlips_condExp_firstHeads (y : TwoFlips) :
    headsMart (firstHeads y) y = if y.1 = true then 1 / 2 else 0 := by
  obtain ⟨a, b⟩ := y
  cases a
  · simp only [firstHeads, Bool.false_eq_true, ite_false]
    rw [headsMart_two]
    simp [bothHeads]
  · simp only [firstHeads, ite_true]
    rw [twoFlips_condExp_one]
    simp

/-- The value at `peekTime`: `1/2` after heads-tails, else the behavior itself. -/
private theorem headsMart_peekTime (y : TwoFlips) :
    headsMart (peekTime y) y = if y.1 = true ∧ y.2 = false then 1 / 2 else bothHeads y := by
  obtain ⟨a, b⟩ := y
  by_cases hab : a = true ∧ b = false
  · obtain ⟨rfl, rfl⟩ := hab
    simp only [peekTime, and_self, ite_true]
    rw [twoFlips_condExp_one]
    simp
  · simp only [peekTime, hab, ite_false]
    exact headsMart_two _

/-- **Sanity for optional stopping.** On two fair flips every hypothesis holds: the weights are
positive and add up to `1`, `M` is a martingale, and `firstHeads` is a stopping time that is not
constant. The stopped value `M_τ` is `1/2` after heads and `0` after tails, it equals
`E[M_2 | F_τ]`, and its mean is the base rate `1/4 = E[M_0]`. -/
theorem twoFlips_optional_stopping :
    (∀ y, 0 < quarter y) ∧ ∑ y, quarter y = 1 ∧
      IsMartingale twoFlipsFiltration quarter headsMart ∧
      twoFlipsFiltration.IsStoppingTime firstHeads 2 ∧
      firstHeads (true, true) ≠ firstHeads (false, true) ∧
      (∀ y, headsMart (firstHeads y) y = if y.1 = true then 1 / 2 else 0) ∧
      (∀ y, twoFlipsFiltration.condExpAt quarter (headsMart 2) firstHeads y
        = headsMart (firstHeads y) y) ∧
      ∑ y, quarter y * headsMart (firstHeads y) y = 1 / 4 := by
  have hP : ∀ y, 0 < quarter y := fun _ => by norm_num
  have hM : IsMartingale twoFlipsFiltration quarter headsMart :=
    twoFlipsFiltration.isMartingale_condExp (fun y => (hP y).le) bothHeads
  refine ⟨hP, by simp [Fintype.card_prod], hM, firstHeads_isStoppingTime, by decide,
    twoFlips_condExp_firstHeads, hM.condExpAt_final_eq_stopped hP firstHeads_isStoppingTime, ?_⟩
  rw [hM.optional_stopping firstHeads_isStoppingTime]
  simp only [headsMart_zero]
  simp

/-- **Optional stopping needs a stopping time.** `peekTime` is bounded by `2` but looks one flip
ahead, so it is not a stopping time. The mean of `M` at `peekTime` is `3/8`, while the mean of
`M_0` is `1/4`. -/
theorem optional_stopping_needs_stopping_time :
    (∀ y, peekTime y ≤ 2) ∧ ¬ twoFlipsFiltration.IsStoppingTime peekTime 2 ∧
      ∑ y, quarter y * headsMart (peekTime y) y = 3 / 8 ∧
      ∑ y, quarter y * headsMart 0 y = 1 / 4 := by
  refine ⟨fun y => by unfold peekTime; split_ifs <;> norm_num, peekTime_not_isStoppingTime, ?_, ?_⟩
  · simp only [headsMart_peekTime]
    simp [Fintype.sum_prod_type, bothHeads]
    norm_num
  · simp only [headsMart_zero]
    simp

/-- A martingale minus the time: `X_t = M_t - t`. -/
local notation "headsDrift" => fun (t : ℕ) (y : TwoFlips) => headsMart t y - (t : ℝ)

/-- **Sanity for supermartingale optional stopping.** `X_t = M_t - t` is a supermartingale on two
fair flips, and stopping at `firstHeads` lowers its mean strictly: `E[X_τ] = -5/4 < 1/4 = E[X_0]`.
-/
theorem twoFlips_supermartingale_stopping :
    IsSupermartingale twoFlipsFiltration quarter headsDrift ∧
      ∑ y, quarter y * headsDrift (firstHeads y) y = -5 / 4 ∧
      ∑ y, quarter y * headsDrift 0 y = 1 / 4 := by
  have hP : ∀ y, 0 < quarter y := fun _ => by norm_num
  have hM : IsMartingale twoFlipsFiltration quarter headsMart :=
    twoFlipsFiltration.isMartingale_condExp (fun y => (hP y).le) bothHeads
  refine ⟨⟨fun t y z h => ?_, fun t y => ?_⟩, ?_, ?_⟩
  · change headsMart t y - t = headsMart t z - t
    rw [hM.adapted t y z h]
  · have hconst : twoFlipsFiltration.condExp quarter (fun _ => ((t + 1 : ℕ) : ℝ)) t y
        = ((t + 1 : ℕ) : ℝ) := condExp_of_known hP (known_const t _) y
    change twoFlipsFiltration.condExp quarter (fun z => headsMart (t + 1) z - ((t + 1 : ℕ) : ℝ))
      t y ≤ headsMart t y - t
    rw [condExp_sub, hM.condExp_succ hP, hconst]
    push_cast
    linarith
  · simp only [twoFlips_condExp_firstHeads]
    simp [Fintype.sum_prod_type, firstHeads]
    norm_num
  · simp only [headsMart_zero, Nat.cast_zero, sub_zero]
    simp

end LeanInterp.BehaviorDynamics
