import LeanInterp.TextMagnitude.LanguageModel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Examples of language models (Examples 2.3, 2.4 and 2.5)

Section 2.2 lists common kinds of autoregressive language models. This file defines each kind
as a property of a `LanguageModel`, gives a constructor, and checks a concrete model of each
kind on the two-token alphabet `Bool`.

Notation. A text starts with the symbol `⊥` and may end with the stop symbol `†`. A
`LanguageModel A` gives, for each prompt `a : List A` (the text `⊥a`), a probability
`p.next a c` for each next symbol `c : Option A`. Here `some x` is the token `x` and `none`
is `†`. The paper writes `p_x(c)` or `p(c | x)` for this number, with `x = ⊥a`.

* `LanguageModel.IsDeterministic` (Example 2.3): every prompt has a next symbol of probability
  one. `LanguageModel.ofChoice` builds one from a choice of next symbol.
* `LanguageModel.uniform`: the "completely random" model of the Introduction. Every
  next-symbol distribution is uniform on `A ∪ {†}`.
* `LanguageModel.IsMarkov` (Example 2.4): the next-symbol distribution after `⊥a₁ ⋯ aₙ`
  depends only on the position `n` and the last token `aₙ`. `MarkovChain` holds an initial
  distribution and stochastic matrices `Pₙ`, and `MarkovChain.toLanguageModel` turns them into
  a model. `LanguageModel.isMarkov_iff` says that every Markov model arises this way.
* `LanguageModel.IsNGram` (Example 2.5): the distribution depends only on the position and the
  last `n - 1` symbols of the prompt. `LanguageModel.isNGram_two_iff_isMarkov` says that the
  `2`-gram models are the Markov models.

Two items of Section 2.2 are out of scope.

* Example 2.6 (large language models as neural networks) describes real systems. It makes no
  mathematical claim beyond "a function from prompts to probability distributions", which is
`LanguageModel` itself.
* The remark on stationary distributions of homogeneous irreducible chains (Example 2.4)
  cites standard Markov chain theory and claims nothing new about language models.

The paper says that `Pₙ` "has positive entries". It means nonnegative entries, since a
stochastic matrix may have zeros (the paper's own `Pₙ(†, a) = 0`). We require nonnegative
entries.
-/

namespace TextMagnitude

open Finset

namespace LanguageModel

variable {A : Type*} [Fintype A]

/-! ### Example 2.3: deterministic models -/

/-- **A deterministic language model** (Example 2.3). For every prompt `⊥a` there is a next
symbol `c(a) ∈ A ∪ {†}` with probability one. -/
def IsDeterministic (p : LanguageModel A) : Prop :=
  ∀ prompt, ∃ c, p.next prompt c = 1

/-- **A deterministic model has one sure symbol and all others impossible** (Example 2.3:
"and therefore `pₓ(a') = 0` for any `a' ≠ a`"). After each prompt there is a symbol `c` with
`p.next prompt c = 1`, and every other symbol `c'` has `p.next prompt c' = 0`. -/
theorem IsDeterministic.next_eq_zero {p : LanguageModel A}
    (h : p.IsDeterministic) (prompt : List A) :
    ∃ c, p.next prompt c = 1 ∧ ∀ c' ≠ c, p.next prompt c' = 0 := by
  classical
  obtain ⟨c, hc⟩ := h prompt
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have hsum := p.sum_next prompt
  rw [← add_sum_erase _ _ (mem_univ c), hc, add_eq_left] at hsum
  exact (sum_eq_zero_iff_of_nonneg fun b _ => p.next_nonneg prompt b).1 hsum c'
    (mem_erase.2 ⟨hc', mem_univ c'⟩)

/-- In a deterministic model, `∑_c pₓ(c)^t = 1` for every `t ≠ 0`: one term is `1^t = 1`
and the others are `0^t = 0`. -/
theorem IsDeterministic.sum_rpow {p : LanguageModel A}
    (h : p.IsDeterministic) (prompt : List A) {t : ℝ} (ht : t ≠ 0) :
    ∑ c, p.next prompt c ^ t = 1 := by
  obtain ⟨c, hc, hzero⟩ := h.next_eq_zero prompt
  rw [sum_eq_single c (fun b _ hb => by rw [hzero b hb, Real.zero_rpow ht])
    (fun hc' => absurd (mem_univ c) hc'), hc, Real.one_rpow]

/-- **The deterministic model that picks `choose a` after the prompt `⊥a`.** -/
def ofChoice [DecidableEq A] (choose : List A → Option A) : LanguageModel A where
  next prompt c := if c = choose prompt then 1 else 0
  next_nonneg prompt c := by split_ifs <;> norm_num
  sum_next prompt := by rw [sum_ite_eq' univ (choose prompt), ite_eq_left (mem_univ _)]

/-- The model `ofChoice choose` is deterministic: after `⊥a` it writes `choose a` for sure. -/
theorem isDeterministic_ofChoice [DecidableEq A] (choose : List A → Option A) :
    (ofChoice choose).IsDeterministic :=
  fun prompt => ⟨choose prompt, ite_eq_left rfl⟩

/-- **Every deterministic model is `ofChoice`** of its preferred next symbols. -/
theorem isDeterministic_iff [DecidableEq A] (p : LanguageModel A) :
    p.IsDeterministic ↔ ∃ choose, (ofChoice choose).next = p.next := by
  constructor
  · intro h
    choose choice hchoice using fun prompt => h.next_eq_zero prompt
    refine ⟨choice, funext fun prompt => funext fun c => ?_⟩
    change (if c = choice prompt then (1 : ℝ) else 0) = _
    split_ifs with hc
    · rw [hc, (hchoice prompt).1]
    · rw [(hchoice prompt).2 c hc]
  · rintro ⟨choose, hchoose⟩ prompt
    exact ⟨choose prompt, by rw [← hchoose]; exact ite_eq_left rfl⟩

/-- **A concrete deterministic model** on `Bool`: it writes `true` after a prompt of even
length and `false` after a prompt of odd length. -/
def alternating : LanguageModel Bool := ofChoice fun a => some (decide (a.length % 2 = 0))

/-- **Sanity check for Example 2.3.** `alternating` is deterministic, and its preferred symbol
really changes with the prompt. -/
theorem alternating_sanity :
    alternating.IsDeterministic ∧ alternating.next [] (some true) = 1 ∧
      alternating.next [true] (some true) = 0 :=
  ⟨isDeterministic_ofChoice _, by simp [alternating, ofChoice],
    by simp [alternating, ofChoice]⟩

@[deprecated (since := "2026-12-10")] alias alternating_isDeterministic := alternating_sanity

/-! ### The completely random model -/

/-- **The completely random language model** (Introduction). After every prompt, the next
symbol is uniform on `A ∪ {†}`: each of the `#A + 1` symbols has probability `1/(#A + 1)`. -/
noncomputable def uniform (A : Type*) [Fintype A] : LanguageModel A where
  next _ _ := 1 / (Fintype.card A + 1)
  next_nonneg _ _ := by positivity
  sum_next _ := by
    rw [sum_const, card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_one_div_cancel (by positivity)]

/-- Every next symbol has probability `1/(#A + 1)` under the completely random model. -/
theorem uniform_next (prompt : List A) (c : Option A) :
    (uniform A).next prompt c = 1 / (Fintype.card A + 1) := rfl

/-- The uniform model on `Bool` gives each of `true`, `false`, `†` probability `1/3`. It is
not deterministic. -/
theorem uniform_bool_not_isDeterministic : ¬ (uniform Bool).IsDeterministic := by
  intro h
  obtain ⟨c, hc⟩ := h []
  rw [uniform_next, Fintype.card_bool] at hc
  norm_num at hc

/-! ### Example 2.4: Markov models -/

/-- **A Markov language model** (Example 2.4). The next-symbol distribution after `⊥a₁ ⋯ aₙ`
depends only on the position `n` and the last token `aₙ`. So two prompts of the same length
with the same last token get the same distribution. This definition puts no condition on the
distribution after `⊥` alone. -/
def IsMarkov (p : LanguageModel A) : Prop :=
  ∀ a b : List A, a.length = b.length → a.getLast? = b.getLast? → p.next a = p.next b

/-- **The data of a Markov chain on the states `A ∪ {†}`** (Example 2.4): the first
distribution `p_⊥` and, for each position `n ≥ 1`, the rows `Pₙ(a, -)` of a stochastic matrix
for the tokens `a ∈ A`. The paper fixes the row of `†` by a convention: `†` is absorbing (see
`MarkovChain.matrix`). Prompts never contain `†`, so a model never reads that row. The row
`step 0` is never read either, since a prompt with a last token has length at least `1`. -/
structure MarkovChain (A : Type*) [Fintype A] where
  /-- The distribution `p_⊥` of the first symbol. -/
  init : Option A → ℝ
  /-- The first distribution is nonnegative. -/
  init_nonneg : ∀ c, 0 ≤ init c
  /-- The first distribution sums to one. -/
  sum_init : ∑ c, init c = 1
  /-- `step n a c = Pₙ(a, c)`: the probability of `c` after a prompt of `n` tokens ending in
  `a`. -/
  step : ℕ → A → Option A → ℝ
  /-- The matrix entries are nonnegative. -/
  step_nonneg : ∀ n a c, 0 ≤ step n a c
  /-- Each row sums to one: `Pₙ` is stochastic. -/
  sum_step : ∀ n a, ∑ c, step n a c = 1

namespace MarkovChain

/-- **The full matrix `Pₙ : Ã × Ã → [0, 1]`** of Example 2.4, with the convention
`Pₙ(†, †) = 1` and `Pₙ(†, a) = 0`. Here `none` is `†`. -/
def matrix (M : MarkovChain A) (n : ℕ) : Option A → Option A → ℝ
  | none, none => 1
  | none, some _ => 0
  | some a, c => M.step n a c

/-- **`Pₙ` is stochastic** (Example 2.4): each row sums to one. -/
theorem sum_matrix (M : MarkovChain A) (n : ℕ) (s : Option A) : ∑ c, M.matrix n s c = 1 := by
  cases s with
  | none => simp [Fintype.sum_option, matrix]
  | some a => exact M.sum_step n a

/-- **`†` is absorbing** (Example 2.4): `Pₙ(†, †) = 1`. -/
theorem matrix_none_none (M : MarkovChain A) (n : ℕ) : M.matrix n none none = 1 := rfl

/-- **The language model of a Markov chain** (Example 2.4). After `⊥` it uses `p_⊥`. After
`⊥a₁ ⋯ aₙ` with `n ≥ 1` it uses the row `Pₙ(aₙ, -)`. -/
def toLanguageModel (M : MarkovChain A) : LanguageModel A where
  next prompt := match prompt.getLast? with
    | none => M.init
    | some a => M.step prompt.length a
  next_nonneg prompt c := by
    cases prompt.getLast? with
    | none => exact M.init_nonneg c
    | some a => exact M.step_nonneg _ a c
  sum_next prompt := by
    cases prompt.getLast? with
    | none => exact M.sum_init
    | some a => exact M.sum_step _ a

/-- The model of a Markov chain is a Markov model. -/
theorem toLanguageModel_isMarkov (M : MarkovChain A) : M.toLanguageModel.IsMarkov := by
  intro a b hlen hlast
  change (match a.getLast? with | none => M.init | some x => M.step a.length x) =
    (match b.getLast? with | none => M.init | some x => M.step b.length x)
  rw [hlast, hlen]

end MarkovChain

/-- **Every Markov model comes from a Markov chain** (Example 2.4). The row `Pₙ(a, -)` is
read off the prompt `⊥a ⋯ a` of `n` copies of `a`. -/
theorem isMarkov_iff (p : LanguageModel A) :
    p.IsMarkov ↔ ∃ M : MarkovChain A, M.toLanguageModel.next = p.next := by
  constructor
  · intro h
    let M : MarkovChain A :=
      { init := p.next [], init_nonneg := p.next_nonneg [], sum_init := p.sum_next []
        step := fun n a => p.next (List.replicate n a)
        step_nonneg := fun n a => p.next_nonneg _
        sum_step := fun n a => p.sum_next _ }
    refine ⟨M, funext fun prompt => ?_⟩
    change (match prompt.getLast? with
      | none => p.next [] | some a => p.next (List.replicate prompt.length a)) = _
    cases hlast : prompt.getLast? with
    | none => rw [List.getLast?_eq_none_iff.1 hlast]
    | some a =>
      have hne : prompt.length ≠ 0 := by
        intro h0
        rw [List.length_eq_zero_iff.1 h0] at hlast
        exact absurd hlast (by simp)
      exact h _ _ (List.length_replicate) (by rw [List.getLast?_replicate, ite_eq_right hne, hlast])
  · rintro ⟨M, hM⟩ a b hlen hlast
    rw [← hM]
    exact M.toLanguageModel_isMarkov a b hlen hlast

/-- **A concrete Markov chain** on `Bool`, the same at every position. After `⊥` it writes
`true` or `false` with probability `1/2` each. After a token it repeats that token with
probability `1/2`, switches with probability `1/4`, and stops with probability `1/4`. -/
noncomputable def stickyChain : MarkovChain Bool where
  init c := if c = none then 0 else 1 / 2
  init_nonneg c := by split_ifs <;> norm_num
  sum_init := by norm_num [Fintype.sum_option]
  step _ a c := if c = some a then 1 / 2 else 1 / 4
  step_nonneg _ _ c := by split_ifs <;> norm_num
  sum_step _ a := by cases a <;> norm_num [Fintype.sum_option]

/-- **Sanity check for Example 2.4.** The sticky chain gives a Markov model whose next
distribution really depends on the last token, and which is not deterministic. -/
theorem stickyChain_sanity :
    stickyChain.toLanguageModel.IsMarkov ∧
      stickyChain.toLanguageModel.next [true] ≠ stickyChain.toLanguageModel.next [false] ∧
      ¬ stickyChain.toLanguageModel.IsDeterministic := by
  refine ⟨stickyChain.toLanguageModel_isMarkov, fun h => ?_, fun h => ?_⟩
  · have := congrFun h (some true)
    norm_num [MarkovChain.toLanguageModel, stickyChain] at this
  · obtain ⟨c, hc⟩ := h [true]
    cases c with
    | none => norm_num [MarkovChain.toLanguageModel, stickyChain] at hc
    | some b => cases b <;> norm_num [MarkovChain.toLanguageModel, stickyChain] at hc

/-! ### Example 2.5: `n`-gram models -/

/-- **The last `k` symbols of the prompt `⊥a`**, most recent first. When `⊥a` has fewer than
`k` symbols this is all of `⊥a`, reversed. A symbol is `Symbol.bos` (that is, `⊥`) or
`Symbol.token x` for a token `x`. -/
def recentSymbols (k : ℕ) (a : List A) : List (Symbol A) :=
  (Symbol.bos :: a.map Symbol.token).reverse.take k

/-- **An `n`-gram language model** (Example 2.5). The next-symbol distribution after `⊥a`
depends only on the position `|a|` and on the last `n - 1` symbols of `⊥a`. When the prompt
is shorter, they are all of `⊥a`. Following the paper, an `n`-gram model is a Markov chain
"with memory" `n - 1`. Like the chains of Example 2.4, it may depend on the position. -/
def IsNGram (n : ℕ) (p : LanguageModel A) : Prop :=
  ∀ a b : List A, a.length = b.length → recentSymbols (n - 1) a = recentSymbols (n - 1) b →
    p.next a = p.next b

omit [Fintype A] in
/-- The last symbol of `⊥a` is the last token of `a`, or `⊥` when `a` is empty. -/
theorem recentSymbols_one (a : List A) :
    recentSymbols 1 a = [(a.getLast?.map Symbol.token).getD Symbol.bos] := by
  rw [recentSymbols, List.take_one, List.head?_reverse, List.getLast?_cons, List.getLast?_map]
  rfl

omit [Fintype A] in
/-- Two prompts have the same last symbol exactly when they have the same last token (or are
both empty). -/
theorem recentSymbols_one_eq_iff (a b : List A) :
    recentSymbols 1 a = recentSymbols 1 b ↔ a.getLast? = b.getLast? := by
  rw [recentSymbols_one, recentSymbols_one, List.cons.injEq, and_iff_left rfl]
  cases a.getLast? <;> cases b.getLast? <;> simp

/-- **A Markov model is a `2`-gram model, and conversely** (Examples 2.4 and 2.5). -/
theorem isNGram_two_iff_isMarkov (p : LanguageModel A) : p.IsNGram 2 ↔ p.IsMarkov := by
  unfold IsNGram IsMarkov
  simp only [show 2 - 1 = 1 from rfl, recentSymbols_one_eq_iff]

/-- Whether the last two symbols of a prompt are equal tokens. It is `false` when the prompt
has fewer than two tokens, since then one of the two symbols is `⊥`. -/
def lastTwoAgree : List (Symbol Bool) → Bool
  | [Symbol.token x, Symbol.token y] => x == y
  | _ => false

/-- **A concrete `3`-gram model** on `Bool`. If the last two tokens agree, it stops with
probability `1/2` and writes each token with probability `1/4`. Otherwise each of `true`,
`false`, `†` has probability `1/3`. -/
noncomputable def repeatStopper : LanguageModel Bool where
  next a c :=
    if lastTwoAgree (recentSymbols 2 a) then (if c = none then 1 / 2 else 1 / 4) else 1 / 3
  next_nonneg a c := by split_ifs <;> norm_num
  sum_next a := by split_ifs <;> norm_num [Fintype.sum_option]

/-- **Sanity check for Example 2.5.** `repeatStopper` is a `3`-gram model but not a Markov
model: the prompts `⊥ true true` and `⊥ false true` have the same length and the same last
token, but different next-symbol distributions. -/
theorem repeatStopper_sanity : repeatStopper.IsNGram 3 ∧ ¬ repeatStopper.IsMarkov := by
  refine ⟨fun a b _ hab => ?_, fun h => ?_⟩
  · change (fun c => if lastTwoAgree (recentSymbols 2 a) then _ else _) =
      fun c => if lastTwoAgree (recentSymbols 2 b) then _ else _
    rw [show 3 - 1 = 2 from rfl] at hab
    rw [hab]
  · have := congrFun (h [true, true] [false, true] rfl rfl) none
    norm_num [repeatStopper, recentSymbols, lastTwoAgree] at this

end LanguageModel

end TextMagnitude
