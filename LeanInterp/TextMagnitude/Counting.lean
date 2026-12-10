import LeanInterp.TextMagnitude.Texts
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Counting texts (Sections 2.1 and Example 3.4)

The poset `L = L≤N` is finite. This file counts its texts and some of its parts, in terms of
the number `#A` of tokens.

The key fact is simple. A text is determined by its tokens and by whether it is finished. So
the texts with `i` tokens and a fixed finished flag are in bijection with the strings `A^i`,
as long as the text fits under the cutoff. There are `#A^i` of them. All counts below follow
by adding up such blocks.

* `Text.card_text`: `#ob(L) = ∑_{i < N} #A^i + ∑_{i < N - 1} #A^i`. The first sum counts
  unfinished texts and the second counts finished ones.
* `Text.card_layer`: `#L^(i) = #A^i + #A^(i-1)` for `1 ≤ i ≤ N - 1` (Example 3.4), where
  `L^(i)` is the set of texts of length `1 + i` (Section 2.1).
* `Text.card_text_eq_sum_layers`: `#ob(L) = 1 + ∑_{i = 1}^{N - 1} #L^(i)` (Example 3.4).
* `Text.card_terminal`: `#T(⊥) = #A^(N-1) + ∑_{i < N - 1} #A^i`.
* `Text.card_nonterminal`: `#(ob(L) \ T(⊥)) = ∑_{i ≤ N - 2} #A^i`.
* `Text.card_text_closed_form`, `Text.card_nonterminal_mul_closed_form`: the two closed forms
  of Example 3.4. Their difference is `1`, which is how the paper computes `Mag(L) = 1`.
-/

namespace TextMagnitude

open Finset

namespace Text

variable {A : Type*} {N : ℕ}

/-! ### Texts with a fixed number of tokens -/

/-- **Texts with `i` tokens and a fixed finished flag are strings in `A^i`.** The bijection
keeps the tokens. It needs the text to fit under the cutoff: `i + 1` symbols for `⊥a`, one
more for `⊥a†`. -/
def fiberEquiv (f : Bool) (i : ℕ) (h : i + 1 + f.toNat ≤ N) :
    {x : Text A N // x.finished = f ∧ x.body.length = i} ≃ List.Vector A i where
  toFun x := ⟨x.val.body, x.property.2⟩
  invFun v := ⟨⟨v.val, f, by simpa [stringLength, v.property] using h⟩, rfl, v.property⟩
  left_inv x := Subtype.ext (Text.ext rfl x.property.1.symm)
  right_inv _ := rfl

/-- An unfinished text has at most `N - 1` tokens; a finished one has at most `N - 2`. -/
theorem body_length_lt (x : Text A N) : x.body.length + x.finished.toNat < N := by
  have := x.length_le_cutoff
  rw [length_eq] at this
  omega

/-- An unfinished text `⊥a` has `|a| < N`. -/
theorem body_length_lt_of_unfinished {x : Text A N} (hx : x.finished = false) :
    x.body.length < N := by
  simpa [hx] using x.body_length_lt

/-- A finished text `⊥a†` has `|a| + 1 < N`. -/
theorem body_length_add_one_lt_of_finished {x : Text A N} (hx : x.finished = true) :
    x.body.length + 1 < N := by
  simpa [hx] using x.body_length_lt

/-- A text is unfinished or finished, so we count each kind separately. -/
theorem card_filter_split (s : Finset (Text A N)) :
    #s = #{x ∈ s | x.finished = false} + #{x ∈ s | x.finished = true} := by
  rw [← card_filter_add_card_filter_not (p := fun x : Text A N => x.finished = false)]
  simp only [Bool.not_eq_false]

/-- **`ob(L) = T(⊥) ⊔ (ob(L) \ T(⊥))`**, counted: `#ob(L) = #(ob(L) \ T(⊥)) + #T(⊥)`. -/
theorem card_text_eq_nonterminal_add_terminal [Finite A] (hN : 1 ≤ N) :
    Fintype.card (Text A N) =
      #(nonterminal : Finset (Text A N)) + #(root hN : Text A N).terminatingStates := by
  rw [root_terminatingStates_eq hN, nonterminal, ← card_univ, add_comm,
    card_filter_add_card_filter_not]

variable [Fintype A]

/-- There are `#A^i` texts with `i` tokens and a given finished flag, if they fit under the
cutoff. -/
theorem card_fiber (f : Bool) (i : ℕ) (h : i + 1 + f.toNat ≤ N) :
    #{x : Text A N | x.finished = f ∧ x.body.length = i} = Fintype.card A ^ i := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fiberEquiv f i h), card_vector]

/-- There are `∑_{i < m} #A^i` texts with fewer than `m` tokens and a given finished flag, if
they all fit under the cutoff. -/
theorem card_fiber_lt (f : Bool) (m : ℕ) (hm : m + f.toNat ≤ N) :
    #{x : Text A N | x.finished = f ∧ x.body.length < m} =
      ∑ i ∈ range m, Fintype.card A ^ i := by
  rw [card_eq_sum_card_fiberwise (f := fun x => x.body.length) (t := range m)
    (fun x hx => by simpa using (mem_filter.1 hx).2.2)]
  refine sum_congr rfl fun i hi => ?_
  have him : i < m := mem_range.1 hi
  rw [← card_fiber (A := A) (N := N) f i (by omega), filter_filter]
  congr 1
  refine filter_congr fun x _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ him⟩, h.2⟩⟩

/-! ### All texts and the layers `L^(i)` -/

/-- **The number of texts.** `#ob(L) = ∑_{i < N} #A^i + ∑_{i < N - 1} #A^i`: unfinished
texts `⊥a` have `|a| ≤ N - 1`, and finished texts `⊥a†` have `|a| ≤ N - 2`. -/
theorem card_text (hN : 1 ≤ N) :
    Fintype.card (Text A N) =
      ∑ i ∈ range N, Fintype.card A ^ i + ∑ i ∈ range (N - 1), Fintype.card A ^ i := by
  rw [← card_univ, card_filter_split, ← card_fiber_lt (A := A) (N := N) false N (by simp),
    ← card_fiber_lt (A := A) (N := N) true (N - 1) (by simp; omega)]
  congr 1 <;> congr 1 <;> refine filter_congr fun x _ => ⟨fun h => ⟨h, ?_⟩, And.left⟩
  · exact body_length_lt_of_unfinished h
  · have := body_length_add_one_lt_of_finished h; omega

/-- **The layer `L^(i)`** (Section 2.1): the texts of length `1 + i`, that is, at distance
`i` from `⊥` in the tree `L`. -/
noncomputable def layer (i : ℕ) : Finset (Text A N) := {x | x.length = i + 1}

/-- A text is in the layer `L^(i)` exactly when its length is `i + 1`. -/
theorem mem_layer {i : ℕ} {x : Text A N} : x ∈ layer i ↔ x.length = i + 1 := by
  simp [layer]

/-- **`#L^(i) = #A^i + #A^(i-1)` for `1 ≤ i ≤ N - 1`** (Example 3.4). The layer holds the
unfinished texts `⊥a` with `a ∈ A^i` and the finished texts `⊥a'†` with `a' ∈ A^(i-1)`. The
paper writes "for each `i ≤ 1`"; it means `i ≥ 1`. -/
theorem card_layer {i : ℕ} (hi : 1 ≤ i) (hiN : i < N) :
    #(layer i : Finset (Text A N)) = Fintype.card A ^ i + Fintype.card A ^ (i - 1) := by
  rw [card_filter_split, layer, filter_filter, filter_filter,
    ← card_fiber (A := A) (N := N) false i (by simp; omega),
    ← card_fiber (A := A) (N := N) true (i - 1) (by simp; omega)]
  congr 1 <;> congr 1 <;> refine filter_congr fun x _ => ?_ <;> rw [length_eq] <;>
    cases x.finished
  · simp
  · simp
  · simp
  · simp only [Bool.toNat_true, Nat.add_right_cancel_iff, and_true, true_and]
    omega

/-- The layer `L^(0)` is `{⊥}`, with one text. -/
theorem card_layer_zero (hN : 1 ≤ N) : #(layer 0 : Finset (Text A N)) = 1 := by
  rw [← pow_zero (Fintype.card A), ← card_fiber (A := A) (N := N) false 0 (by simpa using hN)]
  congr 1
  refine filter_congr fun x _ => ?_
  rw [length_eq]
  cases x.finished <;> simp

/-- **`#ob(L) = 1 + ∑_{i = 1}^{N - 1} (#A^i + #A^(i-1))`** (Example 3.4). This is the count
of `L = ⨆_{i < N} L^(i)` layer by layer. -/
theorem card_text_eq_sum_layers (hN : 1 ≤ N) :
    Fintype.card (Text A N) =
      1 + ∑ i ∈ Ico 1 N, (Fintype.card A ^ i + Fintype.card A ^ (i - 1)) := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun x : Text A N => x.length - 1)
    (t := range N) (fun x _ => by have := x.length_le_cutoff; simp; omega)]
  have hfib (i : ℕ) :
      #{x ∈ (univ : Finset (Text A N)) | x.length - 1 = i} = #(layer i : Finset (Text A N)) := by
    congr 1
    refine filter_congr fun x _ => ?_
    have : 1 ≤ x.length := by rw [length_eq]; omega
    omega
  simp only [hfib]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), card_layer_zero hN]
  congr 1
  exact sum_congr rfl fun i hi => card_layer (mem_Ico.1 hi).1 (mem_Ico.1 hi).2

/-! ### Terminal and non-terminal texts -/

/-- **`#T(⊥) = #A^(N-1) + ∑_{i < N - 1} #A^i`.** The terminal texts are the unfinished texts
of length `N`, one for each string in `A^(N-1)`, and all finished texts. -/
theorem card_terminal (hN : 1 ≤ N) :
    #(root hN : Text A N).terminatingStates =
      Fintype.card A ^ (N - 1) + ∑ i ∈ range (N - 1), Fintype.card A ^ i := by
  rw [root_terminatingStates_eq, card_filter_split,
    ← card_fiber (A := A) (N := N) false (N - 1) (by simp; omega),
    ← card_fiber_lt (A := A) (N := N) true (N - 1) (by simp; omega), filter_filter,
    filter_filter]
  congr 1 <;> congr 1 <;> refine filter_congr fun x _ => ?_ <;>
    have := body_length_lt x <;> rw [IsTerminal, length_eq] <;>
    cases hf : x.finished <;> rw [hf] at this
  · simp only [Bool.false_eq_true, Bool.toNat_false, add_zero, false_or, and_true, true_and]
    omega
  · simp
  · simp
  · simp only [Bool.toNat_true, true_or, and_self, true_and, true_iff] at this ⊢
    omega

/-- **`#(ob(L) \ T(⊥)) = ∑_{i ≤ N - 2} #A^i`.** The non-terminal texts are the unfinished
texts `⊥a` with `|a| ≤ N - 2`. -/
theorem card_nonterminal :
    #(nonterminal : Finset (Text A N)) = ∑ i ∈ range (N - 1), Fintype.card A ^ i := by
  rw [← card_fiber_lt (A := A) (N := N) false (N - 1) (by simp)]
  congr 1
  refine filter_congr fun x _ => ?_
  rw [not_isTerminal_iff, length_eq]
  cases x.finished <;> simp
  omega

/-! ### The closed forms of Example 3.4 -/

/-- `(∑_{i < m} a^i)(a + 1) + 1 = a^m + 2 ∑_{i < m} a^i`. -/
theorem geomSum_mul_succ_add_one (a m : ℕ) :
    (∑ i ∈ range m, a ^ i) * (a + 1) + 1 = a ^ m + 2 * ∑ i ∈ range m, a ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    calc (∑ i ∈ range m, a ^ i + a ^ m) * (a + 1) + 1
        = ((∑ i ∈ range m, a ^ i) * (a + 1) + 1) + a ^ m * (a + 1) := by ring
      _ = a ^ m * a + 2 * (∑ i ∈ range m, a ^ i + a ^ m) := by rw [ih]; ring

/-- `∑_{i < m} a^i = 1 + ∑_{i = 1}^{m - 1} a^i` for `m ≥ 1`. -/
theorem sum_range_pow_eq_one_add (a : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ range m, a ^ i = 1 + ∑ i ∈ Ico 1 m, a ^ i := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), pow_zero]

/-- **The first closed form of Example 3.4.** For `N ≥ 2`,
`#ob(L) = #A^(N-1) + 2(#A^(N-2)) + ⋯ + 2(#A) + 2`. -/
theorem card_text_closed_form (hN : 2 ≤ N) :
    Fintype.card (Text A N) =
      Fintype.card A ^ (N - 1) + 2 * ∑ i ∈ Ico 1 (N - 1), Fintype.card A ^ i + 2 := by
  have hsplit : ∑ i ∈ range N, Fintype.card A ^ i =
      ∑ i ∈ range (N - 1), Fintype.card A ^ i + Fintype.card A ^ (N - 1) := by
    rw [← sum_range_succ, Nat.sub_add_cancel (by omega)]
  rw [card_text (by omega), hsplit, sum_range_pow_eq_one_add _ (by omega : 1 ≤ N - 1)]
  ring

/-- **The second closed form of Example 3.4.** For `N ≥ 2`,
`#{⊥a : a ∈ A^0 ∪ ⋯ ∪ A^(N-2)} · (#A + 1) = #A^(N-1) + 2(#A^(N-2)) + ⋯ + 2(#A) + 1`. The left
side counts the arrows `x → xa₁` of `L` between distinct texts. -/
theorem card_nonterminal_mul_closed_form (hN : 2 ≤ N) :
    #(nonterminal : Finset (Text A N)) * (Fintype.card A + 1) =
      Fintype.card A ^ (N - 1) + 2 * ∑ i ∈ Ico 1 (N - 1), Fintype.card A ^ i + 1 := by
  have h := geomSum_mul_succ_add_one (Fintype.card A) (N - 1)
  rw [card_nonterminal]
  rw [sum_range_pow_eq_one_add _ (by omega : 1 ≤ N - 1)] at h ⊢
  omega

/-- **The two closed forms differ by one** (Example 3.4): `#ob(L) = #(ob(L) \ T(⊥)) (#A + 1) + 1`.
This holds for every `N ≥ 1`. It is the count behind `Mag(L) = 1`. -/
theorem card_text_eq_card_nonterminal_mul_add_one (hN : 1 ≤ N) :
    Fintype.card (Text A N) = #(nonterminal : Finset (Text A N)) * (Fintype.card A + 1) + 1 := by
  have hsplit : ∑ i ∈ range N, Fintype.card A ^ i =
      ∑ i ∈ range (N - 1), Fintype.card A ^ i + Fintype.card A ^ (N - 1) := by
    rw [← sum_range_succ, Nat.sub_add_cancel hN]
  rw [card_text hN, card_nonterminal, geomSum_mul_succ_add_one, hsplit]
  ring

/-! ### A concrete check -/

/-- **Sanity check** with two tokens and cutoff `3`. There are `10` texts: `⊥`, `⊥a`, `⊥ab`
(`1 + 2 + 4`) and `⊥†`, `⊥a†` (`1 + 2`). Seven are terminal and three are not. -/
theorem card_text_bool_three :
    Fintype.card (Text Bool 3) = 10 ∧
      #(root (by decide) : Text Bool 3).terminatingStates = 7 ∧
      #(nonterminal : Finset (Text Bool 3)) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_text (by decide)]; simp [sum_range_succ]
  · rw [card_terminal]; simp [sum_range_succ]
  · rw [card_nonterminal]; simp [sum_range_succ]

/-- **Sanity check of the layers and closed forms** with two tokens and cutoff `3`. The layer
`L^(1)` holds `⊥a` and `⊥†` (`2 + 1`), and `L^(2)` holds `⊥ab` and `⊥a†` (`4 + 2`). The
closed forms of Example 3.4 give `2^2 + 2 · 2 + 2 = 10` and `3 · 3 = 2^2 + 2 · 2 + 1`. -/
theorem card_layer_bool_three :
    #(layer 1 : Finset (Text Bool 3)) = 3 ∧ #(layer 2 : Finset (Text Bool 3)) = 6 ∧
      Fintype.card (Text Bool 3) = 2 ^ 2 + 2 * 2 + 2 ∧
      #(nonterminal : Finset (Text Bool 3)) * (2 + 1) = 2 ^ 2 + 2 * 2 + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_layer (by decide) (by decide)]; simp
  · rw [card_layer (by decide) (by decide)]; simp
  · rw [card_text_closed_form (by decide)]; simp
  · rw [← Fintype.card_bool, card_nonterminal_mul_closed_form (by decide)]; simp

end Text

end TextMagnitude
