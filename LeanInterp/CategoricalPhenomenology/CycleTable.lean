import Mathlib

/-!
# Invertible kernels by cycle type (Prentner, Section 2.2 and Table 1)

An invertible deterministic kernel on `n` states is a permutation. Every permutation splits into
disjoint cycles, and the multiset of cycle lengths is its **cycle type**. Table 1 of the paper
counts the permutations of `3`, `4` and `5` states by cycle type and groups them in rows `k`.

We prove every count of the table from Mathlib's formula for the number of permutations with a
given cycle type (`Equiv.Perm.card_of_cycleType`). Mathlib's cycle type omits cycles of length
`1`, so the paper's `(2, 1, 1)` is Mathlib's `{2}`.

The rows of the table group the permutations by their **longest** cycle. The caption says
instead "with at least one cycle of size `k`". That reading gives other numbers: on five states,
`45` permutations have a cycle of length `2` (the table says `25`), and `76` have a fixed point
(the table says `1`).

## Main declarations

* `card_filter_cycleType_eq_sum`: when a list of cycle types accounts for all `n!` permutations,
  any property of the cycle type is counted by summing over the list.
* `table1_n3`, `table1_n4`, `table1_n5`: the cells of Table 1.
* `longestCycle`, `table1_rows_n4`, `table1_rows_n5`: the rows count by longest cycle.
* `caption_reading_n5`: the caption's reading gives `45` and `76`, not `25` and `1`.
-/

namespace LeanInterp.CategoricalPhenomenology

open Equiv Finset Nat

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of permutations of `α` with cycle type `m`. -/
def cycleTypeCount (α : Type*) [Fintype α] [DecidableEq α] (m : Multiset ℕ) : ℕ :=
  #({g | g.cycleType = m} : Finset (Perm α))

/-- **Counting by a complete list of cycle types.** Suppose the cycle types in `T` account for
all `n!` permutations. Then every permutation has its cycle type in `T`. So the permutations
whose cycle type satisfies `P` are counted by summing the counts of the types in `T` that
satisfy `P`. -/
theorem card_filter_cycleType_eq_sum (T : Finset (Multiset ℕ))
    (hT : ∑ m ∈ T, cycleTypeCount α m = (Fintype.card α)!) (P : Multiset ℕ → Prop)
    [DecidablePred P] :
    #({g | P g.cycleType} : Finset (Perm α)) = ∑ m ∈ T with P m, cycleTypeCount α m := by
  -- The permutations whose type is listed fill the whole group.
  have hcover : ({g | g.cycleType ∈ T} : Finset (Perm α)) = univ := by
    apply eq_univ_of_card
    rw [card_eq_sum_card_fiberwise (f := Perm.cycleType) (t := T) (fun g hg => by simpa using hg),
      Fintype.card_perm, ← hT]
    refine sum_congr rfl fun m hm => congrArg card ?_
    ext g
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => h ▸ hm
  have hmem (g : Perm α) : g.cycleType ∈ T := by
    simpa using (eq_univ_iff_forall.mp hcover) g
  rw [card_eq_sum_card_fiberwise (f := Perm.cycleType) (t := T.filter P)
    (fun g hg => mem_filter.mpr ⟨hmem g, by simpa using hg⟩)]
  refine sum_congr rfl fun m hm => congrArg card ?_
  ext g
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun h => h ▸ (mem_filter.mp hm).2

/-- **Table 1, `n = 3`.** Types `(1,1,1)`, `(2,1)` and `(3)` have `1`, `3` and `2`
permutations, and they make up all `3! = 6`. -/
theorem table1_n3 :
    cycleTypeCount (Fin 3) 0 = 1 ∧ cycleTypeCount (Fin 3) {2} = 3 ∧
      cycleTypeCount (Fin 3) {3} = 2 ∧ 1 + 3 + 2 = (3 : ℕ)! := by
  simp only [cycleTypeCount, Perm.card_of_cycleType]
  decide

/-- **Table 1, `n = 4`.** Types `(1,1,1,1)`, `(2,2)`, `(2,1,1)`, `(3,1)` and `(4)` have `1`,
`3`, `6`, `8` and `6` permutations. The row `k = 2` is `3 + 6 = 9`, printed as
`C(4,2)/2 + C(4,2)`. The total is `4! = 24`. -/
theorem table1_n4 :
    cycleTypeCount (Fin 4) 0 = 1 ∧ cycleTypeCount (Fin 4) {2, 2} = 3 ∧
      cycleTypeCount (Fin 4) {2} = 6 ∧ cycleTypeCount (Fin 4) {3} = 8 ∧
      cycleTypeCount (Fin 4) {4} = 6 ∧ 1 + (3 + 6) + 8 + 6 = (4 : ℕ)! := by
  simp only [cycleTypeCount, Perm.card_of_cycleType]
  decide

/-- **Table 1, `n = 5`.** Types `(1,1,1,1,1)`, `(2,2,1)`, `(2,1,1,1)`, `(3,2)`, `(3,1,1)`,
`(4,1)` and `(5)` have `1`, `15`, `10`, `20`, `20`, `30` and `24` permutations. The rows are
`1`, `25`, `40`, `30` and `24`, and the total is `5! = 120`. -/
theorem table1_n5 :
    cycleTypeCount (Fin 5) 0 = 1 ∧ cycleTypeCount (Fin 5) {2, 2} = 15 ∧
      cycleTypeCount (Fin 5) {2} = 10 ∧ cycleTypeCount (Fin 5) {3, 2} = 20 ∧
      cycleTypeCount (Fin 5) {3} = 20 ∧ cycleTypeCount (Fin 5) {4} = 30 ∧
      cycleTypeCount (Fin 5) {5} = 24 ∧ 1 + (15 + 10) + (20 + 20) + 30 + 24 = (5 : ℕ)! := by
  simp only [cycleTypeCount, Perm.card_of_cycleType]
  decide

/-- The printed formulas of Table 1 evaluate to the printed numbers:
`C(4,2)/2 + C(4,2) = 9`, `2 · C(4,3) = 8`, `3 · C(5,1) + C(5,3) = 25`,
`2 · C(5,2) + 2 · C(5,2) = 40` and `6 · C(5,1) = 30`. -/
theorem table1_formulas :
    Nat.choose 4 2 / 2 + Nat.choose 4 2 = 9 ∧ 2 * Nat.choose 4 3 = 8 ∧
      3 * Nat.choose 5 1 + Nat.choose 5 3 = 25 ∧
      2 * Nat.choose 5 2 + 2 * Nat.choose 5 2 = 40 ∧ 6 * Nat.choose 5 1 = 30 := by
  decide

/-- The cycle types of the permutations of four states, as listed in Table 1. -/
def types4 : Finset (Multiset ℕ) := {0, {2, 2}, {2}, {3}, {4}}

/-- The cycle types of the permutations of five states, as listed in Table 1. -/
def types5 : Finset (Multiset ℕ) := {0, {2, 2}, {2}, {3, 2}, {3}, {4}, {5}}

/-- The listed types of four states account for all `24` permutations. -/
theorem types4_complete : ∑ m ∈ types4, cycleTypeCount (Fin 4) m = (Fintype.card (Fin 4))! := by
  simp only [types4, cycleTypeCount, Perm.card_of_cycleType]
  decide

/-- The listed types of five states account for all `120` permutations. -/
theorem types5_complete :
    ∑ m ∈ types5, cycleTypeCount (Fin 5) m = (Fintype.card (Fin 5))! := by
  simp only [types5, cycleTypeCount, Perm.card_of_cycleType]
  decide

/-- The **longest cycle** of a permutation, from its cycle type. Mathlib's cycle type omits
fixed points, so the identity has longest cycle `1` by the `⊔ 1`. -/
def longestCycle (m : Multiset ℕ) : ℕ := m.sup ⊔ 1

/-- **The rows of Table 1 count by longest cycle, `n = 4`.** The permutations of four states
whose longest cycle has length `1`, `2`, `3`, `4` number `1`, `9`, `8`, `6`. -/
theorem table1_rows_n4 :
    #({g | longestCycle g.cycleType = 1} : Finset (Perm (Fin 4))) = 1 ∧
      #({g | longestCycle g.cycleType = 2} : Finset (Perm (Fin 4))) = 9 ∧
      #({g | longestCycle g.cycleType = 3} : Finset (Perm (Fin 4))) = 8 ∧
      #({g | longestCycle g.cycleType = 4} : Finset (Perm (Fin 4))) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine (card_filter_cycleType_eq_sum types4 types4_complete
      (fun m => longestCycle m = _)).trans ?_
    simp only [types4, cycleTypeCount, Perm.card_of_cycleType]
    decide

/-- **The rows of Table 1 count by longest cycle, `n = 5`.** The permutations of five states
whose longest cycle has length `1`, …, `5` number `1`, `25`, `40`, `30`, `24`. -/
theorem table1_rows_n5 :
    #({g | longestCycle g.cycleType = 1} : Finset (Perm (Fin 5))) = 1 ∧
      #({g | longestCycle g.cycleType = 2} : Finset (Perm (Fin 5))) = 25 ∧
      #({g | longestCycle g.cycleType = 3} : Finset (Perm (Fin 5))) = 40 ∧
      #({g | longestCycle g.cycleType = 4} : Finset (Perm (Fin 5))) = 30 ∧
      #({g | longestCycle g.cycleType = 5} : Finset (Perm (Fin 5))) = 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine (card_filter_cycleType_eq_sum types5 types5_complete
      (fun m => longestCycle m = _)).trans ?_
    simp only [types5, cycleTypeCount, Perm.card_of_cycleType]
    decide

/-- **Finding: the caption of Table 1 misnames the rows.** The caption says "with at least one
cycle of size `k`". On five states, `45` permutations have a cycle of length `2` (the row says
`25`), and `76` have a fixed point, a cycle of length `1` (the row says `1`). A permutation with
cycle type `(3, 2)` is counted in row `3` only. -/
theorem caption_reading_n5 :
    #({g | 2 ∈ g.cycleType} : Finset (Perm (Fin 5))) = 45 ∧
      #({g | g.cycleType.sum < 5} : Finset (Perm (Fin 5))) = 76 := by
  refine ⟨(card_filter_cycleType_eq_sum types5 types5_complete (fun m => 2 ∈ m)).trans ?_,
    (card_filter_cycleType_eq_sum types5 types5_complete (fun m => m.sum < 5)).trans ?_⟩ <;>
  · simp only [types5, cycleTypeCount, Perm.card_of_cycleType]
    decide

/-- A permutation has a fixed point exactly when its cycles of length at least `2` do not cover
all `n` states, that is, when its cycle type sums to less than `n`. This justifies the second
count of `caption_reading_n5`. -/
theorem exists_fixed_iff_sum_lt (g : Perm α) :
    (∃ x, g x = x) ↔ g.cycleType.sum < Fintype.card α := by
  rw [Perm.sum_cycleType, ← Finset.card_univ]
  constructor
  · rintro ⟨x, hx⟩
    exact card_lt_card ⟨subset_univ _, fun h => Perm.mem_support.mp (h (mem_univ x)) hx⟩
  · intro h
    obtain ⟨x, -, hx⟩ := exists_of_ssubset (ssubset_of_subset_of_ne (subset_univ _)
      (fun he => (he ▸ h).ne rfl))
    exact ⟨x, Perm.notMem_support.mp hx⟩

end LeanInterp.CategoricalPhenomenology
