import LeanInterp.TextMagnitude.LanguageModel
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Generation: `π(- | x)` is a probability on the outputs (Section 2.2)

A language model grows a prompt `x` one symbol at a time until it writes `†` or reaches the
cutoff `N`. The texts where this stops are the **terminating states** `T(x)` (Definition 2.7).
This file proves that the numbers `π(y | x)` of Definition 2.8 add up to one over `T(x)`
(Proposition 2.9). So `π(- | x)` is a probability distribution on the possible outputs of the
model.

Notation. A text starts with `⊥` and may end with `†`. In Lean a text stores its tokens
(`body : List A`) and whether it ends with `†` (`finished`). Its length `|x|` counts `⊥` and
`†`. The probability that the model, prompted with `x`, writes `y` is `π(y | x)`. We write
`xc` for `x` followed by one symbol `c ∈ A ∪ {†}`. In Lean `c : Option A`, where `some a` is
the token `a` and `none` is `†`. The model's probability of `c` after `x` is `p(c | x)`.
Equation 6 says that `π(z | x) = π(y | x) π(z | y)` for `x ≤ y ≤ z` (`prob_mul`).

The proof follows the paper. If `x` is terminal, then `T(x) = {x}` and `π(x | x) = 1`.
Otherwise every terminating state of `x` passes through exactly one child `xc` of `x`, so
`T(x)` splits into the sets `T(xc)`. Equation 6 turns `π(y | x)` into `p(c | x) π(y | xc)`,
and induction on `N - |x|` finishes the proof.

Main declarations:

* `LanguageModel.prob_eq_prod`: Definition 2.8 in the paper's product form (Equation 1).
* `Text.mem_terminatingStates_iff`: Definition 2.7 unpacked into its two cases.
* `Text.terminatingStates_extend`: `T(xc)` is the part of `T(x)` whose next symbol is `c`.
* `LanguageModel.sum_prob_terminatingStates`: Proposition 2.9.
* `LanguageModel.outputPMF`: Proposition 2.9 as a Mathlib probability mass function on `T(x)`.

`GenerationKernel.lean` reads the same distribution as an iterated composite of one Markov
kernel, the model's generation step, in the shared category `DStoch`.
-/

namespace TextMagnitude

open Finset

namespace Text

variable {A : Type*} {N : ℕ}

/-! ### Children and terminating states -/

/-- The child `xc` is a prefix of `y` exactly when `y` properly extends `x` and the symbol of `y`
right after `x` is `c`. We read that symbol as `y.body[|x.body|]?`: it is `some a` for a token
`a`, and `none` when `y` has no token there, which happens only when `y = x†`. -/
theorem extend_le_iff {x y : Text A N} {c : Option A} {hx : x.finished = false}
    {hlen : x.length < N} :
    x.extend c hx hlen ≤ y ↔ x < y ∧ y.body[x.body.length]? = c := by
  constructor
  · intro h
    have hxc : x < x.extend c hx hlen :=
      (covBy_iff_exists_extend.2 ⟨c, hx, hlen, rfl⟩).lt
    refine ⟨hxc.trans_le h, ?_⟩
    cases c with
    | none =>
      -- `c = †`: the child `x†` is finished, so `x† ≤ y` forces `y = x†`.
      have hfin : (x.extend none hx hlen).finished = true := rfl
      have heq : x.extend none hx hlen = y := by
        rcases le_iff.1 h with heq | ⟨hf, -⟩
        · exact heq
        · rw [hfin] at hf; exact absurd hf (by decide)
      subst heq
      simp [extend]
    | some a =>
      -- `c = a`: the tokens of `y` start with `x.body ++ [a]`.
      obtain ⟨r, hr⟩ := body_prefix_of_le h
      rw [← hr]
      simp [extend]
  · rintro ⟨hlt, hc⟩
    obtain ⟨r, hr⟩ := body_prefix_of_le hlt.le
    cases r with
    | nil =>
      -- `y` has the tokens of `x` and no more, so `c = †` and `y = x†`.
      rw [List.append_nil] at hr
      rw [← hr, List.getElem?_eq_none le_rfl] at hc
      subst hc
      have hy : y.finished = true := by
        by_contra hy
        exact hlt.ne (Text.ext hr (hx.trans (Bool.eq_false_iff.2 hy).symm))
      exact le_of_eq (Text.ext (by simp [extend, hr]) (by simp [extend, hy]))
    | cons b r =>
      -- The token of `y` right after `x` is `b`, so `c = b`.
      rw [← hr] at hc
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hc
      subst hc
      exact (le_iff_of_unfinished rfl).2 ⟨r, by simp [extend, ← hr]⟩

/-- A terminal text is its own only terminating state: `T(x) = {x}`. This is the base case
of Proposition 2.9 (the case `m = 0` in the paper's proof). -/
theorem terminatingStates_of_isTerminal [Finite A] {x : Text A N} (h : x.IsTerminal) :
    x.terminatingStates = {x} := by
  ext y
  rw [mem_terminatingStates, mem_singleton]
  constructor
  · rintro ⟨hxy, -⟩
    exact (le_antisymm hxy (isTerminal_iff_isMax.1 h hxy)).symm
  · rintro rfl
    exact ⟨le_rfl, h⟩

/-- **Terminating states split along children.** For a non-terminal text `x`, the
terminating states of the child `xc` are the terminating states of `x` whose symbol right
after `x` is `c`. So `T(x)` is the disjoint union of the sets `T(xc)`, `c ∈ A ∪ {†}`. -/
theorem terminatingStates_extend [Finite A] [DecidableEq A] {x : Text A N}
    (hx : x.finished = false) (hlen : x.length < N) (c : Option A) :
    (x.extend c hx hlen).terminatingStates =
      {y ∈ x.terminatingStates | y.body[x.body.length]? = c} := by
  have hnt : ¬ x.IsTerminal := not_isTerminal_iff.2 ⟨hx, hlen⟩
  ext y
  simp only [mem_filter, mem_terminatingStates, extend_le_iff]
  constructor
  · rintro ⟨⟨hlt, hc⟩, hy⟩
    exact ⟨⟨hlt.le, hy⟩, hc⟩
  · rintro ⟨⟨hxy, hy⟩, hc⟩
    have hne : x ≠ y := by rintro rfl; exact hnt hy
    exact ⟨⟨lt_of_le_of_ne hxy hne, hc⟩, hy⟩

/-- **Definition 2.7, unpacked.** For an unfinished text `x`, a text `y` is a terminating
state of `x` exactly in one of two cases.

* `y = x a'` is unfinished and has reached the cutoff: `|a'| = N - |x|`.
* `y = x a'' †` is finished, with `|a''| ≤ N - |x| - 1` (so that `|y| ≤ N`).

Here `a'` and `a''` are the tokens that the model appends to the prompt `x`. The names follow
the paper. -/
theorem mem_terminatingStates_iff [Finite A] {x y : Text A N} (hx : x.finished = false) :
    y ∈ x.terminatingStates ↔
      (y.finished = false ∧
        ∃ a' : List A, y.body = x.body ++ a' ∧ a'.length = N - x.length) ∨
      (y.finished = true ∧ ∃ a'' : List A, y.body = x.body ++ a'' ∧
        a''.length ≤ N - x.length - 1) := by
  have hyN := y.length_le_cutoff
  have hxl : x.length = x.body.length + 1 := by simp [length_eq, hx]
  -- Appending `a` to the tokens of `x` adds `|a|` to their number.
  have hadd (a : List A) (h : x.body ++ a = y.body) :
      y.body.length = x.body.length + a.length := by rw [← h, List.length_append]
  rw [mem_terminatingStates, le_iff_of_unfinished hx, IsTerminal]
  cases hy : y.finished
  · have hyl : y.length = y.body.length + 1 := by simp [length_eq, hy]
    simp only [Bool.false_eq_true, false_or, true_and, false_and, or_false]
    constructor
    · rintro ⟨⟨a', ha'⟩, hlen⟩
      have := hadd a' ha'
      exact ⟨a', ha'.symm, by omega⟩
    · rintro ⟨a', ha', hlen⟩
      have := hadd a' ha'.symm
      exact ⟨⟨a', ha'.symm⟩, by omega⟩
  · have hyl : y.length = y.body.length + 2 := by simp [length_eq, hy]
    simp only [true_or, and_true, Bool.true_eq_false, false_and, false_or, true_and]
    constructor
    · rintro ⟨a'', ha''⟩
      have := hadd a'' ha''
      exact ⟨a'', ha''.symm, by omega⟩
    · rintro ⟨a'', ha'', -⟩
      exact ⟨a'', ha''.symm⟩

/-- **Sanity check of Definition 2.7** with two tokens and cutoff `3`. Both cases occur: the
unfinished `⊥ true false` has reached the cutoff, and the finished `⊥ true †` stopped early. The
prompt `⊥ true` itself is not a terminating state of `⊥`. -/
theorem terminatingStates_root_bool_three :
    (⟨[true, false], false, by decide⟩ : Text Bool 3) ∈ (root (by decide)).terminatingStates ∧
      (⟨[true], true, by decide⟩ : Text Bool 3) ∈ (root (by decide)).terminatingStates ∧
      (⟨[true], false, by decide⟩ : Text Bool 3) ∉ (root (by decide)).terminatingStates := by
  refine ⟨(mem_terminatingStates_iff rfl).2 (Or.inl ⟨rfl, [true, false], rfl, rfl⟩),
    (mem_terminatingStates_iff rfl).2 (Or.inr ⟨rfl, [true], rfl, by decide⟩), fun h => ?_⟩
  rcases (mem_terminatingStates_iff rfl).1 h with ⟨-, a', ha', hlen⟩ | ⟨hf, -⟩
  · have := congrArg List.length ha'
    simp only [root, List.length_cons, List.length_nil, List.nil_append] at this hlen
    rw [length_eq] at hlen
    simp at hlen
    omega
  · exact absurd hf (by decide)

end Text

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-! ### Definition 2.8 as a product -/

/-- `pathProb a b` as a product over the appended tokens. The `i`-th factor is the
probability of the token `(a ++ b)[|a| + i]` given the prompt made of the first `|a| + i`
tokens. -/
theorem pathProb_eq_prod (a b : List A) :
    p.pathProb a b = ∏ i ∈ range b.length,
      p.next ((a ++ b).take (a.length + i)) (a ++ b)[a.length + i]? := by
  induction b generalizing a with
  | nil => simp
  | cons c rest ih =>
    rw [pathProb_cons, ih, List.length_cons, prod_range_succ', mul_comm]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      have hidx : (a ++ [c]).length + i = a.length + (i + 1) := by simp; omega
      rw [hidx, List.append_assoc, List.singleton_append]
    · simp

/-- **Definition 2.8 in the paper's product form** (Equation 1). The paper writes
`π(y | x) = ∏_{i = 1}^{k} p(a_{t+i} | y_{<t+i})`, where `x = ⊥a₁ ⋯ a_t` is a prefix of `y`,
`k = |y| - |x|` is the number of new symbols, and `y_{<t+i}` is `y` cut before its symbol
`a_{t+i}`.

In Lean we count from `0`. Let `t = |x.body|`. The `i`-th factor, for `i < k`, is the
probability of the new symbol `y.body[t + i]?` after the prompt made of the first `t + i`
tokens of `y`. The new symbol is a token `some a`, or `none` (that is, `†`) for the last
symbol of a finished `y`. When `x = y` the product is empty and equals `1`, the first case of
Equation 1. -/
theorem prob_eq_prod {x y : Text A N} (h : x ≤ y) :
    p.prob y x = ∏ i ∈ range (y.length - x.length),
      p.next (y.body.take (x.body.length + i)) y.body[x.body.length + i]? := by
  -- A finished prefix of `y` is `y` itself: both sides are `1`.
  rcases Text.le_iff.1 h with rfl | ⟨hx, -⟩
  · simp
  obtain ⟨u, hu⟩ := Text.body_prefix_of_le h
  have hdrop : y.body.drop x.body.length = u := by rw [← hu]; simp
  have hylen : y.body.length = x.body.length + u.length := by rw [← hu, List.length_append]
  rw [p.prob_of_unfinished h hx, hdrop, pathProb_eq_prod, hu, Text.length_eq, Text.length_eq,
    hx, hylen]
  cases hy : y.finished
  · simp [stopFactor, hy]
  · simp only [stopFactor, hy, ↓reduceIte, Bool.toNat_true, Bool.toNat_false]
    rw [show x.body.length + u.length + 1 + 1 - (x.body.length + 1 + 0) = u.length + 1 by omega,
      prod_range_succ]
    congr 1
    rw [← hylen, List.take_length, List.getElem?_eq_none le_rfl]

/-- **A small example of Definition 2.8**, with cutoff `N = 3` and tokens in `Bool`.
Generating the finished text `⊥ true †` from `⊥` has probability
`p(true | ⊥) · p(† | ⊥ true)`. The text is written with its tokens `[true]` and the flag
`finished = true`. -/
theorem prob_true_stop_from_root (p : LanguageModel Bool) :
    p.prob (⟨[true], true, by decide⟩ : Text Bool 3) (Text.root (by decide)) =
      p.next [] (some true) * p.next [true] none := by
  rw [p.prob_eq_prod (Text.root_le _ _)]
  simp [Text.root, Text.length_eq, prod_range_succ]

@[deprecated (since := "2026-12-10")] alias prob_root_eq_example := prob_true_stop_from_root

/-! ### Proposition 2.9 -/

/-- **Proposition 2.9.** For every text `x`, the probabilities `π(y | x)` of the terminating
states `y ∈ T(x)` add up to one. The paper states this for unfinished `x`. For a finished `x`
it also holds, because then `T(x) = {x}`.

The proof is by induction on `N - |x|`. For a non-terminal `x`, the set `T(x)` is the
disjoint union of the sets `T(xc)` over `c ∈ A ∪ {†}`, and
Equation 6 gives `π(y | x) = p(c | x) π(y | xc)` for `y ∈ T(xc)`. -/
theorem sum_prob_terminatingStates (x : Text A N) :
    ∑ y ∈ x.terminatingStates, p.prob y x = 1 := by
  classical
  by_cases hterm : x.IsTerminal
  · rw [Text.terminatingStates_of_isTerminal hterm, sum_singleton, prob_self]
  obtain ⟨hx, hlen⟩ := Text.not_isTerminal_iff.1 hterm
  have hchild (c : Option A) :
      ∑ y ∈ (x.extend c hx hlen).terminatingStates, p.prob y x = p.next x.body c := by
    -- Used by `termination_by`: the child `xc` is one step closer to the cutoff.
    have hdec : N - (x.extend c hx hlen).length < N - x.length := by
      rw [Text.extend_length]; omega
    calc ∑ y ∈ (x.extend c hx hlen).terminatingStates, p.prob y x
        = ∑ y ∈ (x.extend c hx hlen).terminatingStates,
            p.prob (x.extend c hx hlen) x * p.prob y (x.extend c hx hlen) :=
          sum_congr rfl fun y hy =>
            (p.prob_mul (Text.le_extend c) (Text.mem_terminatingStates.1 hy).1).symm
      _ = p.next x.body c := by
          rw [← mul_sum, sum_prob_terminatingStates, mul_one, prob_extend]
  -- Split `T(x)` by the symbol right after `x`: the part with symbol `c` is `T(xc)`.
  have hsplit : ∑ y ∈ x.terminatingStates, p.prob y x =
      ∑ c, ∑ y ∈ (x.extend c hx hlen).terminatingStates, p.prob y x := by
    rw [← sum_fiberwise x.terminatingStates (fun y => y.body[x.body.length]?)]
    simp only [Text.terminatingStates_extend hx hlen]
  rw [hsplit]
  simp only [hchild, p.sum_next]
termination_by N - x.length

/-- **Proposition 2.9 as a probability mass function.** The model, prompted with `x`, defines
a Mathlib `PMF` on the set `T(x)` of its possible outputs. The mass of `y` is `π(y | x)`. -/
noncomputable def outputPMF (x : Text A N) : PMF x.terminatingStates :=
  PMF.ofFintype (fun y => ENNReal.ofReal (p.prob y x)) (by
    rw [sum_coe_sort x.terminatingStates fun y => ENNReal.ofReal (p.prob y x),
      ← ENNReal.ofReal_sum_of_nonneg fun y _ => p.prob_nonneg y x,
      sum_prob_terminatingStates, ENNReal.ofReal_one])

/-- The mass of a terminating state `y` under `outputPMF` is `π(y | x)`. -/
theorem outputPMF_apply (x : Text A N) (y : x.terminatingStates) :
    (p.outputPMF x y).toReal = p.prob y x := by
  rw [outputPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (p.prob_nonneg _ _)]

end LanguageModel

end TextMagnitude
