import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Deleting inner entries of a tuple (combinatorics for Section 3.13)

The differential of the magnitude complex deletes one entry of a tuple `(y₀, …, y_k)` at a
time, with alternating signs, and never deletes the two ends `y₀` and `y_k`. This file holds
the purely combinatorial facts behind it, for tuples with values in any type.

The main fact is the usual reason that "a boundary has no boundary". Deleting two inner
entries in either order gives the same tuple. The two orders carry opposite signs, so in the
double sum every term cancels against its partner.

Main declarations:

* `IsInnerIndex`: an index other than the first and the last.
* `removeNth_removeNth_of_le`: deleting two entries in either order gives the same tuple.
* `sum_sum_inner_removeNth_eq_zero`: the signed double sum over pairs of inner deletions is
  zero.
-/

namespace TextMagnitude

/-- **An inner index** of a tuple `(y₀, …, y_m)`: an index `i` with `0 < i < m`. The
differential of Section 3.13 deletes only entries at inner indices. -/
def IsInnerIndex {m : ℕ} (i : Fin (m + 1)) : Prop := 0 < (i : ℕ) ∧ (i : ℕ) < m

/-- Whether an index is inner can be decided by comparing numbers. -/
instance {m : ℕ} (i : Fin (m + 1)) : Decidable (IsInnerIndex i) := by
  unfold IsInnerIndex
  infer_instance

/-- Unfold `IsInnerIndex`. -/
theorem isInnerIndex_iff {m : ℕ} {i : Fin (m + 1)} :
    IsInnerIndex i ↔ 0 < (i : ℕ) ∧ (i : ℕ) < m := Iff.rfl

variable {α : Type*} {k : ℕ}

/-- **Deleting two entries commutes.** Let `i ≤ j`. Deleting entry `j + 1` and then entry `i`
removes the original entries `i` and `j + 1`. So does deleting entry `i` and then entry
`j`. -/
theorem removeNth_removeNth_of_le (y : Fin (k + 3) → α) {i j : Fin (k + 2)} (hij : i ≤ j) :
    i.removeNth (j.succ.removeNth y) = j.removeNth (i.castSucc.removeNth y) := by
  funext m
  simp only [Fin.removeNth]
  congr 1
  rw [Fin.le_def] at hij
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- **The partner of a pair of deletions.** For outer index `i` (deleted first) and inner
index `j` (deleted second), the partner deletes the same two original entries in the other
order: `(i, j) ↦ (j + 1, i)` when `i ≤ j`, and `(i, j) ↦ (j, i - 1)` when `j < i`. -/
def swapDeletions (ij : Fin (k + 3) × Fin (k + 2)) : Fin (k + 3) × Fin (k + 2) :=
  if h : (ij.1 : ℕ) ≤ ij.2 then (⟨ij.2 + 1, by omega⟩, ⟨ij.1, by omega⟩)
  else (⟨ij.2, by omega⟩, ⟨ij.1 - 1, by omega⟩)

/-- The partner of `(i, j)` with `i ≤ j` is `(j + 1, i)`. -/
theorem swapDeletions_of_le {ij : Fin (k + 3) × Fin (k + 2)} (h : (ij.1 : ℕ) ≤ ij.2) :
    swapDeletions ij = (⟨ij.2 + 1, by omega⟩, ⟨ij.1, by omega⟩) := dite_eq_left h

/-- The partner of `(i, j)` with `j < i` is `(j, i - 1)`. -/
theorem swapDeletions_of_lt {ij : Fin (k + 3) × Fin (k + 2)} (h : (ij.2 : ℕ) < ij.1) :
    swapDeletions ij = (⟨ij.2, by omega⟩, ⟨ij.1 - 1, by omega⟩) := dite_eq_right (by omega)

/-- `swapDeletions` is an involution. -/
theorem swapDeletions_swapDeletions (ij : Fin (k + 3) × Fin (k + 2)) :
    swapDeletions (swapDeletions ij) = ij := by
  rcases le_or_gt (ij.1 : ℕ) ij.2 with h | h
  · rw [swapDeletions_of_le h, swapDeletions_of_lt (by simp; omega)]
    ext <;> simp
  · rw [swapDeletions_of_lt h, swapDeletions_of_le (by simp; omega)]
    ext <;> simp; omega

/-- `swapDeletions` moves every pair. -/
theorem swapDeletions_ne (ij : Fin (k + 3) × Fin (k + 2)) : swapDeletions ij ≠ ij := by
  intro heq
  rcases le_or_gt (ij.1 : ℕ) ij.2 with h | h
  · rw [swapDeletions_of_le h] at heq
    have := congrArg (fun x => (x.1 : ℕ)) heq
    simp only at this
    omega
  · rw [swapDeletions_of_lt h] at heq
    have := congrArg (fun x => (x.1 : ℕ)) heq
    simp only at this
    omega

variable {M : Type*} [AddCommGroup M]

/-- The signed term of the double sum for the pair of deletions `ij`: delete inner entry
`ij.1` of `y`, then inner entry `ij.2` of the result, and apply `F`, with sign
`(-1)^(ij.1 + ij.2)`. Pairs that touch an end give `0`. -/
def deletionTerm (F : (Fin (k + 1) → α) → M) (y : Fin (k + 3) → α)
    (ij : Fin (k + 3) × Fin (k + 2)) : M :=
  ((-1 : ℤ) ^ ((ij.1 : ℕ) + ij.2)) •
    if IsInnerIndex ij.1 ∧ IsInnerIndex ij.2 then F (ij.2.removeNth (ij.1.removeNth y)) else 0

/-- A pair `(i, j)` with `i ≤ j` and its partner `(j + 1, i)` give opposite terms. -/
theorem deletionTerm_add_swap_of_le (F : (Fin (k + 1) → α) → M) (y : Fin (k + 3) → α)
    {ij : Fin (k + 3) × Fin (k + 2)} (h : (ij.1 : ℕ) ≤ ij.2) :
    deletionTerm F y ij + deletionTerm F y (swapDeletions ij) = 0 := by
  obtain ⟨i, j⟩ := ij
  simp only at h
  rw [swapDeletions_of_le h]
  have hinner : (IsInnerIndex i ∧ IsInnerIndex j) ↔
      (IsInnerIndex (⟨j + 1, by omega⟩ : Fin (k + 3)) ∧
        IsInnerIndex (⟨i, by omega⟩ : Fin (k + 2))) := by
    simp only [isInnerIndex_iff]
    omega
  have hdel : (⟨i, by omega⟩ : Fin (k + 2)).removeNth
      ((⟨j + 1, by omega⟩ : Fin (k + 3)).removeNth y) = j.removeNth (i.removeNth y) := by
    have := removeNth_removeNth_of_le y (i := ⟨i, by omega⟩) (j := j) (Fin.le_def.2 h)
    exact this
  have hsign : ((-1 : ℤ) ^ ((j : ℕ) + 1 + i)) = -(-1) ^ ((i : ℕ) + j) := by
    ring
  simp only [deletionTerm, hinner, hdel, hsign, neg_zsmul, add_neg_cancel]

/-- **A boundary has no boundary, combinatorially.** Delete an inner entry `i` of a tuple
`y`, then an inner entry `j` of the result, and weight the outcome by `(-1)^(i + j)`. The sum
over all pairs `(i, j)` is zero, since each outcome arises twice with opposite signs. -/
theorem sum_sum_inner_removeNth_eq_zero (F : (Fin (k + 1) → α) → M) (y : Fin (k + 3) → α) :
    ∑ i : Fin (k + 3), ∑ j : Fin (k + 2), ((-1 : ℤ) ^ ((i : ℕ) + j)) •
      (if IsInnerIndex i ∧ IsInnerIndex j then F (j.removeNth (i.removeNth y)) else 0) = 0 := by
  change ∑ i, ∑ j, deletionTerm F y (i, j) = 0
  rw [← Fintype.sum_prod_type' (f := fun i j => deletionTerm F y (i, j))]
  refine Finset.sum_ninvolution swapDeletions (fun ij => ?_) (fun ij _ => swapDeletions_ne ij)
    (fun _ => Finset.mem_univ _) swapDeletions_swapDeletions
  rcases le_or_gt (ij.1 : ℕ) ij.2 with h | h
  · exact deletionTerm_add_swap_of_le F y h
  · have h' : ((swapDeletions ij).1 : ℕ) ≤ (swapDeletions ij).2 := by
      rw [swapDeletions_of_lt h]
      simp only
      omega
    have := deletionTerm_add_swap_of_le F y h'
    rwa [swapDeletions_swapDeletions, add_comm] at this

/-! ### Inserting a second entry -/

/-- **Insert `v` as the second entry**: `(y₀, y₁, …, y_m) ↦ (y₀, v, y₁, …, y_m)`. The
contracting homotopy of `Vanishing` uses it. -/
def insertSecond {m : ℕ} (v : α) (y : Fin (m + 2) → α) : Fin (m + 3) → α :=
  Fin.insertNth (α := fun _ => α) 1 v y

variable {m : ℕ} (v : α) (y : Fin (m + 2) → α)

/-- The first entry stays first. -/
@[simp] theorem insertSecond_zero : insertSecond v y 0 = y 0 := by
  simpa [insertSecond] using
    Fin.insertNth_apply_below (α := fun _ => α) (i := 1) (j := 0) Fin.zero_lt_one v y

/-- The inserted entry is second. -/
@[simp] theorem insertSecond_one : insertSecond v y 1 = v :=
  Fin.insertNth_apply_same (α := fun _ => α) 1 v y

/-- The old entries from the second on move up by one place. -/
@[simp] theorem insertSecond_succ_succ (i : Fin (m + 1)) :
    insertSecond v y i.succ.succ = y i.succ := by
  have h : (1 : Fin (m + 3)).succAbove i.succ = i.succ.succ :=
    Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp)
  rw [← h]
  exact Fin.insertNth_apply_succAbove (α := fun _ => α) 1 v y i.succ

/-- The last entry stays last. -/
@[simp] theorem insertSecond_last :
    insertSecond v y (Fin.last (m + 2)) = y (Fin.last (m + 1)) := by
  simpa using insertSecond_succ_succ v y (Fin.last m)

/-- Deleting the inserted second entry gives back the tuple. -/
@[simp] theorem removeNth_one_insertSecond :
    (1 : Fin (m + 3)).removeNth (insertSecond v y) = y :=
  Fin.removeNth_insertNth (α := fun _ => α) 1 v y

/-- Inserting the second entry of a tuple after deleting it gives back the tuple. -/
theorem insertSecond_removeNth_one (y : Fin (m + 3) → α) :
    insertSecond (y 1) ((1 : Fin (m + 3)).removeNth y) = y :=
  Fin.insertNth_self_removeNth (α := fun _ => α) 1 y

/-- **Inserting and deleting commute** away from the front: deleting entry `j + 2` after
inserting `v` second is inserting `v` second after deleting entry `j + 1`. -/
theorem removeNth_insertSecond (v : α) (y : Fin (m + 3) → α) (j : Fin (m + 2)) :
    j.succ.succ.removeNth (insertSecond v y) = insertSecond v (j.succ.removeNth y) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have h : j.succ.succ.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)
    simp [Fin.removeNth, h, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      have h : j.succ.succ.succAbove 1 = 1 :=
        Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)
      simp [Fin.removeNth, h]
    | succ i =>
      rw [insertSecond_succ_succ]
      simp only [Fin.removeNth, Fin.succ_succAbove_succ]
      exact insertSecond_succ_succ v y _

end TextMagnitude
