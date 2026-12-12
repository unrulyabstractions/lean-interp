import LeanInterp.BehaviorDynamics.Martingale

/-!
# Forking mass when some texts have probability zero

Theorem 1 of the behavior-dynamics program (`Martingale.lean`) assumes that every finished text has
positive probability. A model of agents often gives some runs probability zero: a policy may never
take some action. This file drops the hypothesis. The weights need only be nonnegative and add up
to `1`.

* `PrefixFiltration.condExp_of_known_of_pos`: at a text of positive weight, the conditional
  expectation of a function known at time `t` is the function itself.
* `forking_mass_eq_of_nonneg`, `forking_mass_le_of_nonneg`: the expected squared steps add up to
  `E[b²] - p² ≤ p (1 - p)`.
* `expected_forkCount_le_of_nonneg`: the expected number of steps that move the conditional
  expectation by at least `δ` is at most `p (1 - p) / δ²`.
* `forkingSupport_hypotheses`: a weight vector with a zero entry that meets every hypothesis.

The full-support theorems are the special case `0 < P y ⇒ 0 ≤ P y`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset

variable {Ω S : Type*} [Fintype Ω] {F : PrefixFiltration Ω S} {P : Ω → ℝ} {b : Ω → ℝ} {N : ℕ}

/-- **Known functions are their own conditional expectation at texts of positive weight.** The
weights may vanish elsewhere. The cell of `y` then still has positive mass. -/
theorem PrefixFiltration.condExp_of_known_of_pos (hP : ∀ z, 0 ≤ P z) {f : Ω → ℝ} {t : ℕ}
    (hf : F.Known t f) {y : Ω} (hy : 0 < P y) : F.condExp P f t y = f y := by
  have hcell : ∀ z ∈ F.cell t y, f z = f y := fun z hz =>
    hf z y (by simpa only [PrefixFiltration.cell, mem_filter, mem_univ, true_and] using hz)
  have hpos : 0 < ∑ z ∈ F.cell t y, P z :=
    hy.trans_le (single_le_sum (fun z _ => hP z) (F.mem_cell_self t y))
  rw [PrefixFiltration.condExp, sum_congr rfl fun z hz => by rw [hcell z hz], ← sum_mul]
  exact mul_div_cancel_left₀ _ hpos.ne'

/-- **Forking mass with nonnegative weights** (Theorem 1 without full support). Let `P` be a
probability vector, every text have the same prefix at time `0`, and the prefix of length `N`
determine `b`. With `p = E[b]` and `M_t` the conditional expectation of `b` given the prefix of
length `t`, the expected squared steps add up to `E[b²] - p²`. -/
theorem forking_mass_eq_of_nonneg (hP : ∀ y, 0 ≤ P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hb : F.Known N b) :
    ∑ t ∈ range N, ∑ y, P y * (F.condExp P b (t + 1) y - F.condExp P b t y) ^ 2
      = ∑ y, P y * b y ^ 2 - (∑ y, P y * b y) ^ 2 := by
  rw [(F.isMartingale_condExp hP b).sum_sq_increments N]
  set p := ∑ z, P z * b z with hp
  have h0 : ∀ y, F.condExp P b 0 y = p := F.condExp_zero hroot hP1 b
  -- A text of weight zero adds nothing; elsewhere `M_N` is `b`.
  have hterm : ∀ y, P y * (F.condExp P b N y - F.condExp P b 0 y) ^ 2
      = P y * b y ^ 2 - 2 * p * (P y * b y) + p ^ 2 * P y := by
    intro y
    rcases (hP y).lt_or_eq with hy | hy
    · rw [F.condExp_of_known_of_pos hP hb hy, h0 y]
      ring
    · rw [← hy]
      ring
  rw [sum_congr rfl fun y _ => hterm y, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    hP1, ← hp]
  ring

/-- **Forking mass is at most `p (1 - p)`** for a behavior with values in `[0, 1]`, with
nonnegative weights. -/
theorem forking_mass_le_of_nonneg (hP : ∀ y, 0 ≤ P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hb : F.Known N b)
    (hb01 : ∀ y, 0 ≤ b y ∧ b y ≤ 1) :
    ∑ t ∈ range N, ∑ y, P y * (F.condExp P b (t + 1) y - F.condExp P b t y) ^ 2
      ≤ (∑ y, P y * b y) * (1 - ∑ y, P y * b y) := by
  rw [forking_mass_eq_of_nonneg hP hP1 hroot hb]
  have : ∑ y, P y * b y ^ 2 ≤ ∑ y, P y * b y :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (by nlinarith [(hb01 y).1, (hb01 y).2]) (hP y)
  nlinarith

/-- **The expected number of forking steps is at most `p (1 - p) / δ²`**, with nonnegative
weights. A forking step moves the conditional expectation by at least `δ`. -/
theorem expected_forkCount_le_of_nonneg (hP : ∀ y, 0 ≤ P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) (hb : F.Known N b)
    (hb01 : ∀ y, 0 ≤ b y ∧ b y ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∑ y, P y * forkCount (F.condExp P b) δ N y
      ≤ (∑ y, P y * b y) * (1 - ∑ y, P y * b y) / δ ^ 2 :=
  (IsMartingale.expected_forkCount_le_sum_sq hP hδ N).trans
    (div_le_div_of_nonneg_right (forking_mass_le_of_nonneg hP hP1 hroot hb hb01)
      (by positivity))

/-- Weights on two flips with a zero: heads-heads `1/2`, heads-tails `0`, and `1/4` each for the
two outcomes with a first tail. -/
noncomputable def lopsidedFlips (y : TwoFlips) : ℝ :=
  if y = (true, true) then 1 / 2 else if y = (true, false) then 0 else 1 / 4

/-- **Sanity for the nonnegative-weight theorems.** The weights `lopsidedFlips` are nonnegative,
add up to `1` and vanish at heads-tails, so the full-support theorems do not apply. Every
hypothesis of `expected_forkCount_le_of_nonneg` holds for `b` = "both heads", whose base rate
`1/2` is strictly between `0` and `1`. -/
theorem forkingSupport_hypotheses :
    (∀ y, 0 ≤ lopsidedFlips y) ∧ ∑ y, lopsidedFlips y = 1 ∧ lopsidedFlips (true, false) = 0 ∧
      (∀ y z, twoFlipsFiltration.pre 0 y = twoFlipsFiltration.pre 0 z) ∧
      twoFlipsFiltration.Known 2 bothHeads ∧ (∀ y, 0 ≤ bothHeads y ∧ bothHeads y ≤ 1) ∧
      ∑ y, lopsidedFlips y * bothHeads y = 1 / 2 := by
  refine ⟨fun y => by unfold lopsidedFlips; split_ifs <;> norm_num, ?_, by simp [lopsidedFlips],
    fun _ _ => rfl, fun y z h => by
      have : y = z := h
      rw [this], fun y => by unfold bothHeads; split_ifs <;> norm_num, ?_⟩
  · simp [lopsidedFlips, Fintype.sum_prod_type]
    norm_num
  · simp [lopsidedFlips, bothHeads, Fintype.sum_prod_type]

end LeanInterp.BehaviorDynamics
