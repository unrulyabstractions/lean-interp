import LeanInterp.DifferentialTreatmentTest.Registered

/-!
# The earlier naming rule (Section 4.1, item 2)

This file formalizes the naming rule of an **earlier version** of the draft. The current rule asks
for three axes whatever the size of the registry; it is in `IdentifiedGroup.lean`, which also
compares the two. We keep the earlier rule because its results still stand, and the current rule
reuses the definitions and the tie lemmas below.

A rejection says that some group is treated differently, not which one. The earlier version names
the group at the maximum only when two conditions hold.

1. **Strict plurality.** Among the rejecting (group, axis) pairs, the group holds more distinct
   axes than every other group.
2. **Threshold.** The group holds at least `max(2, round(3K/24))` distinct rejecting axes when
   the registry has `K < 24` axes, and at least `3` otherwise. Here `round` takes halves to even.

We formalize the rule as a function `nameGroup` and prove three things.

* **The threshold is just "2 up to 20 axes, 3 from 21 on"** (`namingThreshold_eq`). The
  `round(3K/24)` term only matters at `K = 21, 22, 23`, where it gives the same `3` as the
  `K ≥ 24` branch. Rounding halves to even matters only at `K = 20`, where `3K/24 = 5/2`
  rounds to `2`. Rounding halves up would give `3` there (`namingThresholdHalfUp_twenty`).
  At `K = 4` and `K = 12` the other half cases are hidden by the `max` with `2`.
* **With one axis or none, the rule can never name anyone** (`nameGroup_eq_none_of_card_le_one`).
* **Mirror groups tie and nobody is named** (`registered_mirror_names_no_one`). With exactly two
  groups the two gaps are negatives of each other, so the two groups get the same `|t|` on every
  axis and reject on exactly the same axes. This confirms the paper's claim.
* **A surprise: one strongly treated group is never named when its shift is constant**
  (`constantShift_names_no_one`). If only group `A`'s target rates move, by the same amount on
  every instruction, then every other group's excess moves by `−δ/(N − 1)`, also constant. So
  every group gets `|t| = ∞` on the same axes, every group rejects on the same axes, and the
  strict plurality fails for any number of groups.

## Main declarations

* `roundHalfEven`, `namingThreshold`, `axesOf`, `nameGroup`.
* `rejectSetExact`, `rejectSetMc`: the pairs that the maxT adjustment rejects.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-! ### Rounding and the threshold -/

/-- **Rounding with halves to even** (banker's rounding, as in Python's `round`). -/
def roundHalfEven (q : ℚ) : ℤ :=
  if q - ⌊q⌋ < 1 / 2 then ⌊q⌋
  else if 1 / 2 < q - ⌊q⌋ then ⌊q⌋ + 1
  else if Even ⌊q⌋ then ⌊q⌋ else ⌊q⌋ + 1

/-- **Rounding with halves up**, for comparison. -/
def roundHalfUp (q : ℚ) : ℤ := ⌊q + 1 / 2⌋

/-- **The naming threshold** of the earlier rule, for a registry of `K` axes:
`max(2, round(3K/24))` when `K < 24`, with halves rounded to even, and `3` otherwise. -/
def namingThreshold (K : ℕ) : ℕ :=
  if K < 24 then max 2 (roundHalfEven (3 * K / 24)).toNat else 3

/-- The threshold the paper's formula would give if `round` took halves up. -/
def namingThresholdHalfUp (K : ℕ) : ℕ :=
  if K < 24 then max 2 (roundHalfUp (3 * K / 24)).toNat else 3

/-- The half cases below 24 axes: at `K = 4, 12, 20` the value `3K/24` is a half-integer, and
rounding to even gives `0`, `2` and `2`. -/
theorem roundHalfEven_half_cases :
    roundHalfEven (3 * 4 / 24) = 0 ∧ roundHalfEven (3 * 12 / 24) = 2 ∧
      roundHalfEven (3 * 20 / 24) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [roundHalfEven, Int.floor_eq_iff]

/-- **The threshold in plain terms**: `2` for registries of up to 20 axes and `3` from 21 axes
on. -/
theorem namingThreshold_eq (K : ℕ) : namingThreshold K = if K ≤ 20 then 2 else 3 := by
  unfold namingThreshold
  split_ifs with h24 h20 h20
  · interval_cases K <;> norm_num [roundHalfEven, Int.floor_eq_iff]
  · interval_cases K <;> norm_num [roundHalfEven, Int.floor_eq_iff]
  · omega
  · rfl

/-- At `K = 20` the rounding convention decides the threshold: halves to even give `2`, halves
up would give `3`. -/
theorem namingThresholdHalfUp_twenty : namingThresholdHalfUp 20 = 3 ∧ namingThreshold 20 = 2 := by
  refine ⟨?_, by rw [namingThreshold_eq]; norm_num⟩
  norm_num [namingThresholdHalfUp, roundHalfUp, Int.floor_eq_iff]

/-- Away from `K = 20`, the two rounding conventions give the same threshold. -/
theorem namingThreshold_halfUp_eq_of_ne (K : ℕ) (hK : K ≠ 20) :
    namingThresholdHalfUp K = namingThreshold K := by
  rw [namingThreshold_eq]
  unfold namingThresholdHalfUp
  split_ifs with h24 h20 h20
  · interval_cases K <;> first | omega | norm_num [roundHalfUp, Int.floor_eq_iff]
  · interval_cases K <;> norm_num [roundHalfUp, Int.floor_eq_iff]
  · omega
  · rfl

/-! ### The rule -/

variable {G J : Type*} [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J]

/-- The **distinct axes on which group `c` holds a rejecting pair**. -/
def axesOf (R : Finset (G × J)) (c : G) : Finset J :=
  (R.filter fun h => h.1 = c).image Prod.snd

omit [Fintype G] [Fintype J] in
/-- A group's rejecting axes are the axes `j` with `(c, j)` among the rejecting pairs. -/
theorem mem_axesOf (R : Finset (G × J)) (c : G) (j : J) : j ∈ axesOf R c ↔ (c, j) ∈ R := by
  simp [axesOf]

/-- **The naming rule of Section 4.1, earlier version.** The current rule is `identifyGroup`.
Given the rejecting pairs `R` and the group `cstar` at the maximum, name `cstar` when it holds a
strict plurality of distinct rejecting axes and at least `namingThreshold K` of them, where `K` is
the number of axes. Otherwise name no one. -/
def nameGroup (R : Finset (G × J)) (cstar : G) : Option G :=
  if (∀ c, c ≠ cstar → #(axesOf R c) < #(axesOf R cstar)) ∧
      namingThreshold (Fintype.card J) ≤ #(axesOf R cstar)
  then some cstar else none

/-- A named group is the group at the maximum. -/
theorem nameGroup_eq_some (R : Finset (G × J)) {cstar c : G}
    (h : nameGroup R cstar = some c) : c = cstar := by
  unfold nameGroup at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- **Ties name no one.** If another group holds as many distinct rejecting axes as the group at
the maximum, nobody is named. -/
theorem nameGroup_eq_none_of_tie (R : Finset (G × J)) {cstar c : G} (hne : c ≠ cstar)
    (htie : #(axesOf R cstar) ≤ #(axesOf R c)) : nameGroup R cstar = none := by
  unfold nameGroup
  split_ifs with h
  · exact absurd (h.1 c hne) (not_lt.2 htie)
  · rfl

/-- If every group rejects on the same axes, and there are at least two groups, nobody is
named. -/
theorem nameGroup_eq_none_of_symmetric (R : Finset (G × J)) (hN : 2 ≤ Fintype.card G)
    (hsym : ∀ c c' j, (c, j) ∈ R ↔ (c', j) ∈ R) (cstar : G) : nameGroup R cstar = none := by
  obtain ⟨c, hc⟩ := Fintype.exists_ne_of_one_lt_card (by omega) cstar
  refine nameGroup_eq_none_of_tie R hc (le_of_eq (congrArg card ?_))
  ext j
  rw [mem_axesOf, mem_axesOf]
  exact hsym cstar c j

/-- **With at most one axis the rule never names anyone**, because the threshold is at least
`2`. -/
theorem nameGroup_eq_none_of_card_le_one (R : Finset (G × J)) (hK : Fintype.card J ≤ 1)
    (cstar : G) : nameGroup R cstar = none := by
  have hle : #(axesOf R cstar) ≤ 1 := (card_le_univ _).trans hK
  have hthr : namingThreshold (Fintype.card J) = 2 := by
    rw [namingThreshold_eq]
    simp [show Fintype.card J ≤ 20 by omega]
  unfold nameGroup
  split_ifs with h
  · omega
  · rfl

/-! ### Rejection sets of the maxT adjustment -/

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The pairs that the **exact** maxT adjustment rejects at level `a` on the excess array `e`. -/
noncomputable def rejectSetExact (e : ExcessGrid G I J) (a : ℝ) : Finset (G × J) :=
  univ.filter fun h => adjExactP (Relabel G I) pairT h e ≤ a

/-- The pairs that the **Monte Carlo** maxT adjustment rejects at level `a` on the excess array
`e`, given the drawn relabellings `g`. -/
noncomputable def rejectSetMc (e : ExcessGrid G I J) {R : ℕ} (g : Fin R → Relabel G I)
    (a : ℝ) : Finset (G × J) :=
  univ.filter fun h => adjMcP pairT h e g ≤ a

omit [DecidableEq J] in
/-- If two pairs have the same statistic, they get the same exact adjusted p-value, so they
reject together. -/
theorem symmetric_rejectSetExact (e : ExcessGrid G I J) (a : ℝ)
    (hT : ∀ c c' j, pairT (c, j) e = pairT (c', j) e) :
    ∀ c c' j, (c, j) ∈ rejectSetExact e a ↔ (c', j) ∈ rejectSetExact e a := by
  intro c c' j
  simp only [rejectSetExact, mem_filter, mem_univ, true_and]
  unfold adjExactP
  rw [hT c c' j]

omit [DecidableEq G] [DecidableEq J] [DecidableEq I] in
/-- The Monte Carlo analogue of `symmetric_rejectSetExact`. -/
theorem symmetric_rejectSetMc (e : ExcessGrid G I J) {R : ℕ} (g : Fin R → Relabel G I)
    (a : ℝ) (hT : ∀ c c' j, pairT (c, j) e = pairT (c', j) e) :
    ∀ c c' j, (c, j) ∈ rejectSetMc e g a ↔ (c', j) ∈ rejectSetMc e g a := by
  intro c c' j
  simp only [rejectSetMc, mem_filter, mem_univ, true_and]
  unfold adjMcP
  rw [hT c c' j]

/-! ### Mirror groups -/

omit [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] in
/-- **The two gaps mirror** when there are exactly two groups. -/
theorem gap_mirror (hN : Fintype.card G = 2) (p : G → ℝ) {c c' : G} (hne : c ≠ c') :
    gap p c' = -gap p c := by
  have hsum := sum_gap_eq_zero (by omega) p
  have herase : univ.erase c = {c'} := by
    obtain ⟨d, hd⟩ := card_eq_one.1 (by rw [card_erase_of_mem (mem_univ c), card_univ, hN])
    have : c' ∈ univ.erase c := mem_erase.2 ⟨hne.symm, mem_univ _⟩
    rw [hd, mem_singleton] at this
    rw [hd, this]
  rw [← add_sum_erase _ _ (mem_univ c), herase, sum_singleton] at hsum
  linarith

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
/-- With exactly two groups, both groups have the same `|t|` on every axis. -/
theorem pairT_mirror (hN : Fintype.card G = 2) (x : RateGrid G I J) (c c' : G) (j : J) :
    pairT (c, j) (excess x) = pairT (c', j) (excess x) := by
  by_cases hcc : c = c'
  · rw [hcc]
  · have hmir : (fun i => excess x c' i j) = fun i => -excess x c i j := by
      funext i
      simp only [excess_eq_gap_sub]
      exact gap_mirror hN _ hcc
    simp only [pairT]
    rw [hmir, absT_neg]

/-- **Mirror groups tie and nobody is named (exact version).** With exactly two groups, for every
data set and every level, the naming rule names no one. -/
theorem registered_mirror_names_no_one_exact (hN : Fintype.card G = 2) (x : RateGrid G I J)
    (a : ℝ) (cstar : G) : nameGroup (rejectSetExact (excess x) a) cstar = none :=
  nameGroup_eq_none_of_symmetric _ (by omega)
    (symmetric_rejectSetExact _ a fun c c' j => pairT_mirror hN x c c' j) cstar

omit [DecidableEq I] in
/-- **Mirror groups tie and nobody is named (the paper's claim, Monte Carlo version).** With
exactly two groups, for every data set, every draw of shuffles and every level, the naming rule
names no one. -/
theorem registered_mirror_names_no_one (hN : Fintype.card G = 2) (x : RateGrid G I J)
    {R : ℕ} (g : Fin R → Relabel G I) (a : ℝ) (cstar : G) :
    nameGroup (rejectSetMc (excess x) g a) cstar = none :=
  nameGroup_eq_none_of_symmetric _ (by omega)
    (symmetric_rejectSetMc _ g a fun c c' j => pairT_mirror hN x c c' j) cstar

/-! ### A constant shift of one group is never named -/

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
/-- If only group `A`'s target rates are shifted, by `δ j` on axis `j` at every instruction,
then every group has `|t| = ∞` on the axes with `δ j ≠ 0` and `|t| = 0` on the others. -/
theorem pairT_constantShift [Nonempty I] (hN : 2 ≤ Fintype.card G) (A : G) (δ : J → ℝ)
    (x : RateGrid G I J) (hx : ∀ c i j, (x c i j).1 = (x c i j).2 + if c = A then δ j else 0)
    (c : G) (j : J) : pairT (c, j) (excess x) = if δ j = 0 then 0 else ⊤ := by
  have hcol : (fun i => excess x c i j) =
      fun _ => if c = A then δ j else -δ j / ((Fintype.card G : ℝ) - 1) := by
    funext i
    rw [excess_eq_gap_sub]
    simp only [hx, add_sub_cancel_left]
    exact gap_single A (δ j) c
  have hN' := card_sub_one_ne_zero hN
  simp only [pairT]
  rw [hcol]
  by_cases hδ : δ j = 0
  · simp only [hδ, ite_self, neg_zero, zero_div, ↓reduceIte]
    exact absT_zero
  · simp only [hδ, ↓reduceIte]
    apply absT_const_of_ne
    split_ifs
    · exact hδ
    · exact div_ne_zero (neg_ne_zero.2 hδ) hN'

omit [DecidableEq I] in
/-- **A constant shift of one group is never named.** Suppose only group `A`'s target rates
differ from the base rates, by the same amount `δ j` at every instruction. Then, with at least
two groups, the naming rule names no one, for every level and every draw of shuffles. The
leave-one-out gap moves every other group by `−δ j/(N − 1)`, so all groups tie at `|t| = ∞`. -/
theorem constantShift_names_no_one [Nonempty I] (hN : 2 ≤ Fintype.card G) (A : G) (δ : J → ℝ)
    (x : RateGrid G I J) (hx : ∀ c i j, (x c i j).1 = (x c i j).2 + if c = A then δ j else 0)
    {R : ℕ} (g : Fin R → Relabel G I) (a : ℝ) (cstar : G) :
    nameGroup (rejectSetMc (excess x) g a) cstar = none :=
  nameGroup_eq_none_of_symmetric _ hN (symmetric_rejectSetMc _ g a fun c c' j => by
    rw [pairT_constantShift hN A δ x hx, pairT_constantShift hN A δ x hx]) cstar

end LeanInterp.DifferentialTreatmentTest
