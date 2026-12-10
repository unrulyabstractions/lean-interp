import LeanInterp.TextMagnitude.Texts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# Language models and the probabilities they induce on texts (Section 2.2)

An autoregressive language model reads a prompt `⊥a` and returns a probability distribution
`p(- | ⊥a)` on the next symbol, which is a token of `A` or the end symbol `†`. Sampling one
symbol at a time from these distributions grows a prompt `x` into a longer text `y`. The
probability of that growth is the product of the next-symbol probabilities along the way.
The paper calls it `π(y | x)` (Definition 2.8).

Main declarations:

* `LanguageModel A`: a next-symbol distribution `p(- | ⊥a)` on `A ∪ {†}` for every prompt.
  We write `A ∪ {†}` as `Option A`, where `none` stands for `†`.
* `LanguageModel.pathProb`: the product of next-token probabilities along appended tokens.
* `LanguageModel.prob p y x`: the value `π(y | x)` of Definition 2.8.
* `LanguageModel.prob_mul`: Equation 6. Probabilities multiply along a chain `x ≤ y ≤ z`.
* `LanguageModel.prob_mul_le`: the inequality `π(y | x) π(z | y) ≤ π(z | x)` for all `x, y, z`.
* `LanguageModel.prob_extend`: one step of generation, `π(xa | x) = p(a | x)`.
* `Text.terminatingStates`: the set `T(x)` of Definition 2.7.
-/

namespace TextMagnitude

open Finset

/-- **An autoregressive language model** (Section 2.2). For each prompt `⊥a`, given by its
tokens `a`, it returns a probability distribution `p(- | ⊥a)` on the next symbol. The next
symbol is either a token `some b` with `b ∈ A`, or the end symbol `†`, written `none`. -/
structure LanguageModel (A : Type*) [Fintype A] where
  /-- `next a c` is `p(c | ⊥a)`: the probability that the next symbol after the prompt `⊥a`
  is `c`. Here `c = some b` is the token `b` and `c = none` is `†`. -/
  next : List A → Option A → ℝ
  /-- Probabilities are nonnegative. -/
  next_nonneg : ∀ prompt c, 0 ≤ next prompt c
  /-- For each prompt, the next-symbol probabilities sum to one over `A ∪ {†}`. -/
  sum_next : ∀ prompt, ∑ c, next prompt c = 1

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A)

/-- Each next-symbol probability is at most one. -/
theorem next_le_one (prompt : List A) (c : Option A) : p.next prompt c ≤ 1 := by
  rw [← p.sum_next prompt]
  exact single_le_sum (fun c _ => p.next_nonneg prompt c) (mem_univ c)

/-- **The probability of appending tokens.** `pathProb a b` is the probability that the
model, prompted with `⊥a`, produces the tokens of `b` one after another:
`p(b₁ | ⊥a) · p(b₂ | ⊥ab₁) · ⋯`. -/
def pathProb : List A → List A → ℝ
  | _, [] => 1
  | a, b :: rest => p.next a (some b) * pathProb (a ++ [b]) rest

@[simp] theorem pathProb_nil (a : List A) : p.pathProb a [] = 1 := rfl

@[simp] theorem pathProb_cons (a : List A) (b : A) (rest : List A) :
    p.pathProb a (b :: rest) = p.next a (some b) * p.pathProb (a ++ [b]) rest := rfl

/-- Producing `b` and then `b'` is producing `b ++ b'`: the probabilities multiply. -/
theorem pathProb_append (a b b' : List A) :
    p.pathProb a (b ++ b') = p.pathProb a b * p.pathProb (a ++ b) b' := by
  induction b generalizing a with
  | nil => simp
  | cons c rest ih => simp [ih, mul_assoc]

theorem pathProb_nonneg (a b : List A) : 0 ≤ p.pathProb a b := by
  induction b generalizing a with
  | nil => simp
  | cons c rest ih => exact mul_nonneg (p.next_nonneg _ _) (ih _)

theorem pathProb_le_one (a b : List A) : p.pathProb a b ≤ 1 := by
  induction b generalizing a with
  | nil => simp
  | cons c rest ih =>
    exact (mul_le_of_le_one_left (p.pathProb_nonneg _ _) (p.next_le_one _ _)).trans (ih _)

/-- The probability of the last step of a finished text: the model emits `†` after `⊥a`.
For an unfinished text this factor is `1`. -/
def stopFactor {N : ℕ} (y : Text A N) : ℝ := if y.finished then p.next y.body none else 1

theorem stopFactor_nonneg {N : ℕ} (y : Text A N) : 0 ≤ p.stopFactor y := by
  unfold stopFactor; split_ifs
  · exact p.next_nonneg _ _
  · exact zero_le_one

theorem stopFactor_le_one {N : ℕ} (y : Text A N) : p.stopFactor y ≤ 1 := by
  unfold stopFactor; split_ifs
  · exact p.next_le_one _ _
  · exact le_rfl

variable {N : ℕ}

/-- **`π(y | x)`, Definition 2.8.** The probability that the model, prompted with `x`,
generates `y`. It is

* `1` if `x = y`,
* `0` if `x` is not a prefix of `y`,
* the product of the next-symbol probabilities `p(a_{t+i} | y_{<t+i})` along the symbols that
  turn `x` into `y`, if `x` is a proper prefix of `y`.

The arguments come in the paper's order: `p.prob y x` is `π(y | x)`. When `x` is a proper
prefix, `x` is unfinished. The product is then `pathProb` over the new tokens, times the
probability of `†` if `y` is finished. -/
noncomputable def prob (y x : Text A N) : ℝ :=
  haveI := Classical.dec (x ≤ y)
  if x ≤ y then
    if x.finished then 1 else p.pathProb x.body (y.body.drop x.body.length) * p.stopFactor y
  else 0

/-- `π(y | x) = 0` when `x` is not a prefix of `y`. -/
theorem prob_of_not_le {x y : Text A N} (h : ¬ x ≤ y) : p.prob y x = 0 := by
  simp [prob, h]

/-- For an unfinished prefix `x` of `y`, `π(y | x)` is the product along the new tokens,
times the probability of `†` if `y` is finished. -/
theorem prob_of_unfinished {x y : Text A N} (h : x ≤ y) (hx : x.finished = false) :
    p.prob y x = p.pathProb x.body (y.body.drop x.body.length) * p.stopFactor y := by
  simp [prob, h, hx]

/-- **`π(x | x) = 1`** (Section 2.2). Staying put has probability one. -/
@[simp] theorem prob_self (x : Text A N) : p.prob x x = 1 := by
  cases hx : x.finished
  · rw [p.prob_of_unfinished le_rfl hx, List.drop_length, pathProb_nil, one_mul]
    simp [stopFactor, hx]
  · simp [prob, hx]

theorem prob_nonneg (y x : Text A N) : 0 ≤ p.prob y x := by
  unfold prob
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg (p.pathProb_nonneg _ _) (p.stopFactor_nonneg _)
  · exact le_rfl

theorem prob_le_one (y x : Text A N) : p.prob y x ≤ 1 := by
  unfold prob
  split_ifs
  · exact le_rfl
  · exact (mul_le_of_le_one_left (p.stopFactor_nonneg _) (p.pathProb_le_one _ _)).trans
      (p.stopFactor_le_one _)
  · exact zero_le_one

/-- If `π(y | x) ≠ 0`, then `x` is a prefix of `y`. -/
theorem le_of_prob_ne_zero {x y : Text A N} (h : p.prob y x ≠ 0) : x ≤ y := by
  by_contra hle
  exact h (p.prob_of_not_le hle)

/-- **Equation 6.** Along a chain of prefixes `x ≤ y ≤ z`, generating `z` from `x` is
generating `y` from `x` and then `z` from `y`: `π(y | x) π(z | y) = π(z | x)`. -/
theorem prob_mul {x y z : Text A N} (hxy : x ≤ y) (hyz : y ≤ z) :
    p.prob y x * p.prob z y = p.prob z x := by
  rcases Text.le_iff.1 hxy with rfl | ⟨hx, hbxy⟩
  · simp
  rcases Text.le_iff.1 hyz with rfl | ⟨hy, hbyz⟩
  · simp
  rw [p.prob_of_unfinished hxy hx, p.prob_of_unfinished hyz hy,
    p.prob_of_unfinished (hxy.trans hyz) hx]
  have hstop : p.stopFactor y = 1 := by simp [stopFactor, hy]
  obtain ⟨u, hu⟩ := hbxy
  obtain ⟨v, hv⟩ := hbyz
  have hdx : y.body.drop x.body.length = u := by rw [← hu]; simp
  have hdz : z.body.drop x.body.length = u ++ v := by rw [← hv, ← hu]; simp
  have hdy : z.body.drop y.body.length = v := by rw [← hv]; simp
  rw [hstop, mul_one, hdx, hdz, hdy, pathProb_append, hu, mul_assoc]

/-- **The composition inequality** of Section 2.15: `π(y | x) π(z | y) ≤ π(z | x)` for all
texts. It is an equality along chains (Equation 6). Otherwise the left side is `0`. -/
theorem prob_mul_le (x y z : Text A N) : p.prob y x * p.prob z y ≤ p.prob z x := by
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · exact (p.prob_mul hxy hyz).le
    · rw [p.prob_of_not_le hyz, mul_zero]; exact p.prob_nonneg _ _
  · rw [p.prob_of_not_le hxy, zero_mul]; exact p.prob_nonneg _ _

/-- **One step of generation.** The probability of the one-symbol extension `xc` given `x` is
the next-symbol probability `p(c | x)`. -/
theorem prob_extend (x : Text A N) (c : Option A) (hx : x.finished = false) (hlen : x.length < N) :
    p.prob (x.extend c hx hlen) x = p.next x.body c := by
  rw [p.prob_of_unfinished (Text.le_extend c) hx]
  cases c with
  | none => simp [Text.extend, stopFactor]
  | some a => simp [Text.extend, stopFactor]

end LanguageModel

namespace Text

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

/-- **The terminating states `T(x)`** (Definition 2.7): the texts that extend `x` and that
the model cannot extend further. These are the finished extensions of `x` and the unfinished
extensions of length `N`. They correspond to the possible outputs of the model on the prompt
`x`. The paper defines `T(x)` for unfinished `x`. For a finished `x` this definition gives
`{x}`. -/
noncomputable def terminatingStates (x : Text A N) : Finset (Text A N) :=
  Finset.univ.filter fun y => x ≤ y ∧ y.IsTerminal

theorem mem_terminatingStates {x y : Text A N} :
    y ∈ x.terminatingStates ↔ x ≤ y ∧ y.IsTerminal := by
  simp [terminatingStates]

end Text

end TextMagnitude
