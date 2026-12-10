import Mathlib

/-!
# Bubble sort on lists (Geiger et al., Section 2.7)

Section 2.7 builds a causal model that runs the **bubble sort** algorithm. One **pass** of bubble
sort walks along the list once. It carries the largest value seen so far. At each step it
compares the carried value with the next element, leaves the smaller one behind, and carries the
larger one on. At the end of the list it drops the carried value into the last slot. After `k`
passes, a list of length `k` is sorted.

This file proves these facts about plain lists of natural numbers. The causal models of
Section 2.7 live in `BubbleSortModel.lean`, `BubbleSortPrinted.lean` and
`BubbleSortMarginal.lean`; they use the results here.

## Main declarations

* `bubblePass`: one pass of bubble sort.
* `bubblePass_perm`: a pass only reorders the list.
* `bubblePass_of_sorted`: a pass leaves a sorted list unchanged.
* `bubblePass_iterate_sorted`: after `l.length` passes, the list is sorted.
* `bubblePass_iterate_eq_insertionSort`: from then on, every row equals the sorted list.
* `runningMax`, `bubblePass_getElem`: the entry at position `i` after one pass is
  `min (x_{i+1}, max (x_0, …, x_i))`.
-/

namespace CausalAbstraction.Examples.BubbleSort

open List

/-! ## One pass -/

/-- The rest of a pass while carrying the value `c` over the list `t`: leave the smaller of `c`
and the next element behind, carry the larger one on, and drop the carried value at the end. -/
def passCarrying (c : ℕ) : List ℕ → List ℕ
  | [] => [c]
  | b :: t => min c b :: passCarrying (max c b) t

/-- **One pass of bubble sort.** Start by carrying the first element. -/
def bubblePass : List ℕ → List ℕ
  | [] => []
  | a :: t => passCarrying a t

/-- A pass on the empty list does nothing. -/
@[simp] theorem bubblePass_nil : bubblePass [] = [] := rfl

/-- A pass on a one-element list does nothing. -/
@[simp] theorem bubblePass_singleton (a : ℕ) : bubblePass [a] = [a] := rfl

/-- A pass on `a :: b :: t` leaves `min a b` in front and carries `max a b` on. -/
@[simp] theorem bubblePass_cons_cons (a b : ℕ) (t : List ℕ) :
    bubblePass (a :: b :: t) = min a b :: bubblePass (max a b :: t) := rfl

/-- The pair `min a b, max a b` is a reordering of the pair `a, b`. -/
theorem min_max_perm (a b : ℕ) (t : List ℕ) : min a b :: max a b :: t ~ a :: b :: t := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    exact Perm.swap a b t

/-- **A pass only reorders the list.** -/
theorem bubblePass_perm (a : ℕ) (t : List ℕ) : bubblePass (a :: t) ~ a :: t := by
  induction t generalizing a with
  | nil => simp
  | cons b t ih =>
    rw [bubblePass_cons_cons]
    exact ((ih (max a b)).cons (min a b)).trans (min_max_perm a b t)

/-- A pass keeps the length of the list. -/
theorem length_bubblePass (l : List ℕ) : (bubblePass l).length = l.length := by
  cases l with
  | nil => simp
  | cons a t => exact (bubblePass_perm a t).length_eq

/-- **A pass leaves a sorted list unchanged.** -/
theorem bubblePass_of_sorted (a : ℕ) (t : List ℕ) (h : (a :: t).Pairwise (· ≤ ·)) :
    bubblePass (a :: t) = a :: t := by
  induction t generalizing a with
  | nil => simp
  | cons b t ih =>
    have hab : a ≤ b := rel_of_pairwise_cons h mem_cons_self
    rw [bubblePass_cons_cons, min_eq_left hab, max_eq_right hab, ih b h.of_cons]

/-- **A sorted tail does not change a pass.** If every element of `a :: t` is at most every
element of the sorted list `s`, then the pass over `a :: t ++ s` passes over `a :: t` and leaves
`s` alone. -/
theorem bubblePass_append_sorted (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (a : ℕ) (t : List ℕ)
    (hle : ∀ x ∈ a :: t, ∀ y ∈ s, x ≤ y) :
    bubblePass (a :: t ++ s) = bubblePass (a :: t) ++ s := by
  induction t generalizing a with
  | nil =>
    have hsorted : (a :: s).Pairwise (· ≤ ·) :=
      pairwise_cons.2 ⟨fun y hy ↦ hle a mem_cons_self y hy, hs⟩
    simpa using bubblePass_of_sorted a s hsorted
  | cons b t ih =>
    have hmax : ∀ x ∈ max a b :: t, ∀ y ∈ s, x ≤ y := by
      intro x hx y hy
      rcases mem_cons.1 hx with rfl | hx
      · exact max_le (hle a (by simp) y hy) (hle b (by simp) y hy)
      · exact hle x (by simp [hx]) y hy
    rw [cons_append, cons_append, bubblePass_cons_cons, ← cons_append, ih (max a b) hmax,
      bubblePass_cons_cons, cons_append]

/-- **A pass moves the maximum to the end.** The result of a pass over a nonempty list is some
list `q` followed by one last element `m`, and every element of `q` is at most `m`. -/
theorem bubblePass_eq_append_max (a : ℕ) (t : List ℕ) :
    ∃ q m, bubblePass (a :: t) = q ++ [m] ∧ ∀ x ∈ q, x ≤ m := by
  induction t generalizing a with
  | nil => exact ⟨[], a, by simp, by simp⟩
  | cons b t ih =>
    obtain ⟨q, m, hqm, hle⟩ := ih (max a b)
    have hmem : max a b ∈ q ++ [m] :=
      hqm ▸ (bubblePass_perm (max a b) t).symm.subset mem_cons_self
    have hmax : max a b ≤ m := by
      rcases mem_append.1 hmem with h | h
      · exact hle _ h
      · exact (mem_singleton.1 h).le
    refine ⟨min a b :: q, m, by rw [bubblePass_cons_cons, hqm, cons_append], ?_⟩
    intro x hx
    rcases mem_cons.1 hx with rfl | hx
    · exact (min_le_max).trans hmax
    · exact hle x hx

/-! ## Repeated passes sort the list -/

/-- Repeated passes keep the length of the list. -/
theorem length_iterate_bubblePass (l : List ℕ) (n : ℕ) :
    (bubblePass^[n] l).length = l.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', length_bubblePass, ih]

/-- The shape of the list after `n` passes: an unsorted front `p` and a sorted back `s` of length
at least `min n (length)`, with every element of `p` at most every element of `s`. -/
def SortedSuffix (l : List ℕ) (n k : ℕ) : Prop :=
  ∃ p s, l = p ++ s ∧ s.Pairwise (· ≤ ·) ∧ (∀ x ∈ p, ∀ y ∈ s, x ≤ y) ∧ min n k ≤ s.length

/-- After `n` passes, the last `min n (length)` elements are the largest ones, in sorted order. -/
theorem sortedSuffix_iterate (l : List ℕ) (n : ℕ) :
    SortedSuffix (bubblePass^[n] l) n l.length := by
  induction n with
  | zero => exact ⟨bubblePass^[0] l, [], by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p, s, hps, hs, hle, hlen⟩ := ih
    rw [Function.iterate_succ_apply', hps]
    cases p with
    | nil =>
      -- The whole list is already sorted, so the pass changes nothing.
      have hsame : bubblePass ([] ++ s) = [] ++ s := by
        cases s with
        | nil => simp
        | cons a t => rw [nil_append, bubblePass_of_sorted a t hs]
      have hlen_s : l.length = s.length := by
        rw [← length_iterate_bubblePass l n, hps, nil_append]
      exact ⟨[], s, hsame, hs, by simp, by omega⟩
    | cons a t =>
      obtain ⟨q, m, hqm, hqle⟩ := bubblePass_eq_append_max a t
      have hperm : q ++ [m] ~ a :: t := hqm ▸ bubblePass_perm a t
      have hm_mem : m ∈ a :: t := hperm.subset (by simp)
      refine ⟨q, m :: s, ?_, ?_, ?_, ?_⟩
      · rw [bubblePass_append_sorted s hs a t hle, hqm, append_assoc, singleton_append]
      · exact pairwise_cons.2 ⟨fun y hy ↦ hle m hm_mem y hy, hs⟩
      · intro x hx y hy
        rcases mem_cons.1 hy with rfl | hy
        · exact hqle x hx
        · exact hle x (hperm.subset (by simp [hx])) y hy
      · have htotal : (a :: t).length + s.length = l.length := by
          rw [← length_iterate_bubblePass l n, hps, length_append]
        have hq : q.length + 1 = (a :: t).length := by
          simpa using hperm.length_eq
        simp only [length_cons]
        omega

/-- Repeated passes only reorder the list. -/
theorem iterate_bubblePass_perm (l : List ℕ) (n : ℕ) : bubblePass^[n] l ~ l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases h : bubblePass^[n] l with
    | nil => simpa [h] using ih
    | cons a t => exact (bubblePass_perm a t).trans (h ▸ ih)

/-- **Bubble sort is correct.** After at least `l.length` passes the list is sorted. -/
theorem bubblePass_iterate_sorted (l : List ℕ) {n : ℕ} (hn : l.length ≤ n) :
    (bubblePass^[n] l).Pairwise (· ≤ ·) := by
  obtain ⟨p, s, hps, hs, -, hlen⟩ := sortedSuffix_iterate l n
  have hp : p = [] := by
    have htotal := congrArg length hps
    rw [length_append, length_iterate_bubblePass] at htotal
    exact length_eq_zero_iff.1 (by omega)
  rw [hps, hp, nil_append]
  exact hs

/-- **After `l.length` passes, every row is the sorted list.** -/
theorem bubblePass_iterate_eq_insertionSort (l : List ℕ) {n : ℕ} (hn : l.length ≤ n) :
    bubblePass^[n] l = l.insertionSort (· ≤ ·) :=
  Perm.eq_of_pairwise' (bubblePass_iterate_sorted l hn) (pairwise_insertionSort _ l)
    ((iterate_bubblePass_perm l n).trans (perm_insertionSort _ l).symm)

/-- Sanity check: three passes sort `[3, 1, 2]`, and one pass already gives `[1, 2, 3]`. -/
example : bubblePass [3, 1, 2] = [1, 2, 3] ∧ bubblePass^[3] [3, 1, 2] = [1, 2, 3] := by
  decide

/-! ## The entries of one pass -/

/-- The largest of the first `i + 1` entries `x_0, …, x_i` of a sequence. -/
def runningMax (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => s 0
  | i + 1 => max (runningMax s i) (s (i + 1))

/-- **One pass, entry by entry.** Position `i` of the passed list holds the smaller of the next
element `x_{i+1}` and the largest of `x_0, …, x_i`. This is the corrected form of the recursive
mechanism printed for Figure 5b. -/
theorem bubblePass_getElem (l : List ℕ) (i : ℕ) (hi : i + 1 < l.length) :
    (bubblePass l)[i]? = some (min (runningMax (l.getD · 0) i) (l.getD (i + 1) 0)) := by
  induction i generalizing l with
  | zero =>
    match l, hi with
    | a :: b :: t, _ => simp [runningMax]
  | succ i ih =>
    match l, hi with
    | a :: b :: t, hi =>
      have hlen : i + 1 < (max a b :: t).length := by simp at hi ⊢; omega
      have hrun : ∀ j, runningMax ((max a b :: t).getD · 0) j =
          runningMax ((a :: b :: t).getD · 0) (j + 1) := by
        intro j
        induction j with
        | zero => simp [runningMax]
        | succ j ihj =>
          change max (runningMax _ j) _ = max (runningMax _ (j + 1)) _
          rw [ihj]
          simp
      rw [bubblePass_cons_cons, getElem?_cons_succ, ih _ hlen, hrun]
      simp

end CausalAbstraction.Examples.BubbleSort
