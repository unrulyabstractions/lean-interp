import LeanInterp.BehaviorDynamics.Maximal
import LeanInterp.Bridges.BehaviorDynamics

/-!
# Bridge: the default behavior at a prefix is a conditional expectation

Rios-Sialer, *The Homogenization Problem in LLMs*, Section 6 and Appendix B.7, measures the
default behavior `⟨B⟩(x)` at every prefix `x` of a generation. The behavior-dynamics layer
(`LeanInterp/BehaviorDynamics/`) works with the conditional expectation `condExp` of a score
given the prefix of length `t`. This file proves that the two agree at every prefix of positive
probability. It then restates Theorems 1 and 2 of the program (`BehaviorDynamics/STATUS.md`) on
`textDefault`.

Notation. `⊥` is the empty prompt `Text.root`, and `†` is the end symbol. `π(y | x)` is
`p.prob y x`, the probability that the model grows `x` into `y`. `T(x)` is
`x.terminatingStates`, the **outputs** below `x`: the finished texts that extend `x`, and the
unfinished ones cut off at the length limit `N`. `⟨B⟩(x)` is `textDefault p x B`, the
`π(· | x)`-average of the score `B` over `T(x)`. We write `#x` for the number of tokens of `x`,
`x.body.length`. It does not count `⊥` or `†`.

The sample space is `T(⊥)`, weighted by `π(y | ⊥)`. The prefix filtration `textFiltration`
reveals the first `t` tokens of an output.

* `textDefault_eq_condExp`: **the identity.** For an unfinished text `x` that the model reaches
  with positive probability, and any output `y` extending `x`, the default `⟨B⟩(x)` equals the
  conditional expectation of `B` given the first `#x` tokens of `y`.
* `condExp_eq_zero_of_prob_eq_zero`: if `π(x | ⊥) = 0`, the cell of `x` has no mass and the
  conditional expectation is `0` by Lean's convention `0 / 0 = 0`.
* `textDefaultIsCondExp_iff`: the literal statement `TextDefaultIsCondExp` holds exactly when every
  unfinished text has positive probability. So the literal statement is false for some models
  (see the Fig. B.14 model in `BehaviorDynamicsTextDefaultToy.lean`), and true for every model
  with positive next-symbol probabilities (`textDefaultIsCondExp_of_next_pos`).
* `textPrefix`, `textDefaultProcess`, `textDefaultProcess_eq_condExp`: the text generated after
  `t` tokens, the defaults along a generation, and the identity at every time.
* `isMartingale_textDefault`, `textDefault_forking_mass_le`, `textDefault_ever_reaches_le`:
  Theorems 1 and 2 of the behavior-dynamics program stated on `textDefault` itself.

The extra hypothesis for the identity is positive probability of the prefix, `π(x | ⊥) ≠ 0`.
The corollaries need every output to have positive probability, as the layer's theorems do.
-/

namespace LeanInterp.Bridges

open Finset LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics TextMagnitude

variable {A : Type*} {N : ℕ} {n : ℕ}

/-! ### Texts with the same tokens -/

/-- **Two terminal texts with the same tokens are equal.** A finished text has at most `N - 2`
tokens and an unfinished terminal text has exactly `N - 1`, so the tokens fix the flag. -/
theorem Text.eq_of_isTerminal_of_body_eq {y z : Text A N} (hy : y.IsTerminal)
    (hz : z.IsTerminal) (h : y.body = z.body) : y = z := by
  refine Text.ext h ?_
  have ly := y.length_le_cutoff
  have lz := z.length_le_cutoff
  rw [Text.length_eq] at ly lz
  unfold Text.IsTerminal at hy hz
  rw [Text.length_eq] at hy hz
  rw [h] at ly hy
  cases hfy : y.finished <;> cases hfz : z.finished <;> simp_all

/-- For an unfinished `x`, the first `#x` tokens of a text are those of `x` exactly when the
text extends `x`. -/
theorem Text.take_body_eq_iff {x z : Text A N} (hx : x.finished = false) :
    z.body.take x.body.length = x.body ↔ x ≤ z := by
  rw [Text.le_iff_of_unfinished hx, List.prefix_iff_eq_take, eq_comm]

/-- Every text has a terminal extension: itself if it has reached the cutoff or is finished,
and otherwise the text closed by `†`. -/
theorem Text.exists_terminal_ge (x : Text A N) : ∃ y, x ≤ y ∧ y.IsTerminal := by
  by_cases hx : x.IsTerminal
  · exact ⟨x, le_rfl, hx⟩
  · obtain ⟨hf, hlen⟩ := Text.not_isTerminal_iff.1 hx
    exact ⟨x.extend none hf hlen, Text.le_extend none, Or.inl rfl⟩

variable [Fintype A]

/-- **Factor `π(x | ⊥)` out of a sum over `T(x)`.** Summing `π(w | ⊥) f(w)` over `T(x)` gives
`π(x | ⊥)` times the sum of `π(w | x) f(w)`. The step is `π(w | ⊥) = π(x | ⊥) π(w | x)`
(`LanguageModel.prob_mul`). -/
theorem sum_terminatingStates_prob_root (p : LanguageModel A) (hN : 1 ≤ N) (x : Text A N)
    (f : Text A N → ℝ) :
    ∑ w ∈ x.terminatingStates, p.prob w (Text.root hN) * f w
      = p.prob x (Text.root hN) * ∑ w ∈ x.terminatingStates, p.prob w x * f w := by
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [← p.prob_mul (Text.root_le hN x) (Text.mem_terminatingStates.1 hw).1, mul_assoc]

/-! ### The cell of a prefix is `T(x)` -/

section Cell

omit [Fintype A] in
open Classical in
/-- A sum over the outputs in `T(⊥)` that extend `x` is a sum over `T(x)`. The left side runs over
the subtype of `T(⊥)`, the right side over the finite set `T(x)`. -/
theorem sum_filter_le_eq_sum_terminatingStates [Finite A] (hN : 1 ≤ N) (x : Text A N)
    (g : Text A N → ℝ) :
    ∑ z ∈ (univ : Finset (Text.root (A := A) hN).terminatingStates).filter (fun z => x ≤ z.val),
        g z.val = ∑ w ∈ x.terminatingStates, g w := by
  classical
  rw [sum_filter,
    sum_coe_sort (Text.root hN).terminatingStates (fun w => if x ≤ w then g w else 0),
    ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext w
  simp [Text.mem_terminatingStates, Text.root_le, and_comm]

open Classical in
/-- **The cell of `y` at time `#x` is `T(x)`.** For an unfinished `x` below an output `y`, the
outputs that share `y`'s first `#x` tokens are exactly those that extend `x`. -/
theorem textFiltration_cell (hN : 1 ≤ N) {x : Text A N} (hx : x.finished = false)
    {y : (Text.root (A := A) hN).terminatingStates} (hxy : x ≤ y.val) :
    (textFiltration (A := A) hN).cell x.body.length y = univ.filter fun z => x ≤ z.val := by
  classical
  have hy : y.val.body.take x.body.length = x.body := (Text.take_body_eq_iff hx).2 hxy
  ext z
  simp only [PrefixFiltration.cell, textFiltration, mem_filter, mem_univ, true_and, hy,
    Text.take_body_eq_iff hx]

variable (p : LanguageModel A)

/-- The conditional expectation at time `#x` is the `π(· | ⊥)`-average of the score over `T(x)`,
written as a ratio. We keep `π(x | ⊥)` in the numerator and the denominator, so that the case
`π(x | ⊥) = 0` follows from the same lemma. -/
theorem condExp_textFiltration_eq (hN : 1 ≤ N) (f : Text A N → ℝ) {x : Text A N}
    (hx : x.finished = false) {y : (Text.root (A := A) hN).terminatingStates} (hxy : x ≤ y.val) :
    (textFiltration (A := A) hN).condExp (fun z => p.prob z.val (Text.root hN))
        (fun z => f z.val) x.body.length y
      = (p.prob x (Text.root hN) * ∑ w ∈ x.terminatingStates, p.prob w x * f w)
          / p.prob x (Text.root hN) := by
  rw [PrefixFiltration.condExp, textFiltration_cell hN hx hxy,
    sum_filter_le_eq_sum_terminatingStates hN x (fun w => p.prob w (Text.root hN) * f w),
    sum_filter_le_eq_sum_terminatingStates hN x (fun w => p.prob w (Text.root hN)),
    sum_terminatingStates_prob_root p hN x f]
  have hmass := sum_terminatingStates_prob_root p hN x (fun _ => 1)
  simp only [mul_one] at hmass
  rw [hmass, p.sum_prob_terminatingStates x, mul_one]

end Cell

/-! ### The identity -/

section Identity

variable (p : LanguageModel A)

/-- **The default behavior is a conditional expectation** (the corrected `TextDefaultIsCondExp`).
Let `x` be an unfinished text that the model reaches with positive probability, `π(x | ⊥) ≠ 0`.
For every output `y` that extends `x`, the default behavior `⟨B_i⟩(x)` equals the conditional
expectation of `B_i`, under `π(· | ⊥)`, given the first `#x` tokens of `y`. This holds for
every axis `i`. -/
theorem textDefault_eq_condExp (hN : 1 ≤ N) (B : BehaviorCharacterization (Text A N) n)
    (i : Fin n) {x : Text A N} (hx : x.finished = false)
    (hreach : p.prob x (Text.root hN) ≠ 0) {y : (Text.root (A := A) hN).terminatingStates}
    (hxy : x ≤ y.val) :
    textDefault p x B i
      = (textFiltration (A := A) hN).condExp (fun z => p.prob z.val (Text.root hN))
          (fun z => B.score z.val i) x.body.length y := by
  rw [condExp_textFiltration_eq p hN (fun w => B.score w i) hx hxy, mul_div_cancel_left₀ _ hreach,
    textDefault_eq_sum]

/-- **Off the support the conditional expectation is `0`.** If `π(x | ⊥) = 0`, the outputs
extending `x` have no mass, and `condExp` returns `0 / 0 = 0` whatever the score. -/
theorem condExp_eq_zero_of_prob_eq_zero (hN : 1 ≤ N) (f : Text A N → ℝ) {x : Text A N}
    (hx : x.finished = false) (hzero : p.prob x (Text.root hN) = 0)
    {y : (Text.root (A := A) hN).terminatingStates} (hxy : x ≤ y.val) :
    (textFiltration (A := A) hN).condExp (fun z => p.prob z.val (Text.root hN))
        (fun z => f z.val) x.body.length y = 0 := by
  rw [condExp_textFiltration_eq p hN f hx hxy, hzero, div_zero]

/-- **If the model emits `c₀` next with probability one, the default is the default one symbol
later.** Here `c₀ = some a` is the token `a`, and `c₀ = none` is the end symbol `†`. -/
theorem textDefault_of_next_certain [DecidableEq A] (x : Text A N) (hx : x.finished = false)
    (hlen : x.length < N) (c₀ : Option A) (hnext : ∀ c, p.next x.body c = if c = c₀ then 1 else 0)
    (B : BehaviorCharacterization (Text A N) n) (i : Fin n) :
    textDefault p x B i = textDefault p (x.extend c₀ hx hlen) B i := by
  rw [textDefault_tower p x hx hlen]
  simp [hnext]

/-- The constant one-axis characterization `B = 1`. -/
def constOneCharacterization : BehaviorCharacterization (Text A N) 1 where
  score _ _ := 1
  score_mem _ _ := ⟨zero_le_one, le_rfl⟩

/-- **When `TextDefaultIsCondExp` holds.** The literal statement holds exactly when every
unfinished text has positive probability under the model. If some unfinished `x` has
`π(x | ⊥) = 0`, the constant score `1` has default `1` at `x` but conditional expectation `0`. -/
theorem textDefaultIsCondExp_iff (hN : 1 ≤ N) :
    TextDefaultIsCondExp p hN ↔
      ∀ x : Text A N, x.finished = false → p.prob x (Text.root hN) ≠ 0 := by
  constructor
  · intro h x hx hzero
    obtain ⟨y, hxy, hy⟩ := Text.exists_terminal_ge x
    have hyT : y ∈ (Text.root (A := A) hN).terminatingStates :=
      Text.mem_terminatingStates.2 ⟨Text.root_le hN y, hy⟩
    have heq := h constOneCharacterization x hx ⟨y, hyT⟩ hxy
    rw [condExp_eq_zero_of_prob_eq_zero p hN (fun w => constOneCharacterization.score w 0) hx hzero
      hxy, textDefault_eq_sum] at heq
    simp only [constOneCharacterization, mul_one, p.sum_prob_terminatingStates x] at heq
    exact one_ne_zero heq
  · intro h B x hx y hxy
    exact textDefault_eq_condExp p hN B 0 hx (h x hx) hxy

/-- If every next-symbol probability is positive, `π(y | x) > 0` for every extension `y ≥ x`. -/
theorem prob_pos_of_next_pos (hp : ∀ a c, 0 < p.next a c) {x y : Text A N} (hxy : x ≤ y) :
    0 < p.prob y x := by
  have hpath : ∀ a b : List A, 0 < p.pathProb a b := by
    intro a b
    induction b generalizing a with
    | nil => simp
    | cons c rest ih => exact mul_pos (hp _ _) (ih _)
  have hstop : 0 < p.stopFactor y := by
    unfold LanguageModel.stopFactor; split_ifs
    · exact hp _ _
    · exact zero_lt_one
  cases hx : x.finished
  · rw [p.prob_of_unfinished hxy hx]
    exact mul_pos (hpath _ _) hstop
  · simp [LanguageModel.prob, hxy, hx]

/-- **The literal statement for a model with positive next-symbol probabilities**, for example a
softmax over finite logits. -/
theorem textDefaultIsCondExp_of_next_pos (hN : 1 ≤ N) (hp : ∀ a c, 0 < p.next a c) :
    TextDefaultIsCondExp p hN :=
  (textDefaultIsCondExp_iff p hN).2 fun _ _ =>
    (prob_pos_of_next_pos p hp (Text.root_le hN _)).ne'

end Identity

/-! ### The default behavior along a whole generation -/

section Process

/-- **The text generated after `t` tokens.** While `t` is at most the number of tokens of `y`,
it is the unfinished text `⊥ y₁ ⋯ y_t`. After that it is `y` itself. For a finished `y` the
next step adds `†`. A cut-off `y` has already stopped. Nothing changes afterwards. -/
def textPrefix (y : Text A N) (t : ℕ) : Text A N :=
  if t ≤ y.body.length then
    ⟨y.body.take t, false, by
      have := y.length_le
      unfold stringLength at this ⊢
      simp only [List.length_take, Bool.toNat_false, add_zero]
      omega⟩
  else y

omit [Fintype A] in
/-- The text generated after `t` tokens is a prefix of the whole text. -/
theorem textPrefix_le (y : Text A N) (t : ℕ) : textPrefix y t ≤ y := by
  unfold textPrefix
  split_ifs
  · exact (Text.le_iff_of_unfinished rfl).2 (List.take_prefix t y.body)
  · exact le_rfl

omit [Fintype A] in
/-- After `0` tokens the generated text is the root `⊥`. -/
theorem textPrefix_zero (hN : 1 ≤ N) (y : Text A N) : textPrefix y 0 = Text.root hN := by
  simp [textPrefix, Text.root]

variable (p : LanguageModel A)

/-- **The identity along a generation, before the last token.** For `t` at most the number of
tokens of an output `y`, the conditional expectation at time `t` is the default at
`⊥ y₁ ⋯ y_t`, if that prefix has positive probability. -/
theorem condExp_eq_textDefault_of_le (hN : 1 ≤ N) (B : BehaviorCharacterization (Text A N) n)
    (i : Fin n) (y : (Text.root (A := A) hN).terminatingStates) {t : ℕ}
    (ht : t ≤ y.val.body.length) (hreach : p.prob (textPrefix y.val t) (Text.root hN) ≠ 0) :
    (textFiltration (A := A) hN).condExp (fun z => p.prob z.val (Text.root hN))
        (fun z => B.score z.val i) t y = textDefault p (textPrefix y.val t) B i := by
  have hfin : (textPrefix y.val t).finished = false := by simp [textPrefix, ht]
  have hlen : (textPrefix y.val t).body.length = t := by
    simp only [textPrefix, ht, ite_true, List.length_take]
    exact min_eq_left ht
  have heq := textDefault_eq_condExp p hN B i hfin hreach (textPrefix_le y.val t)
  rw [hlen] at heq
  exact heq.symm

/-- After the last token, the cell of an output `y` is `{y}`: no other output has the same
tokens. -/
theorem textFiltration_cell_of_lt (hN : 1 ≤ N) (y : (Text.root (A := A) hN).terminatingStates)
    {t : ℕ} (ht : y.val.body.length < t) : (textFiltration (A := A) hN).cell t y = {y} := by
  classical
  have hy : y.val.body.take t = y.val.body := List.take_of_length_le ht.le
  ext z
  simp only [PrefixFiltration.cell, textFiltration, mem_filter, mem_univ, true_and, hy,
    mem_singleton]
  constructor
  · intro hz
    have hzlen : z.val.body.length ≤ t := by
      have := congrArg List.length hz
      rw [List.length_take] at this
      omega
    rw [List.take_of_length_le hzlen] at hz
    exact Subtype.ext (Text.eq_of_isTerminal_of_body_eq
      (Text.mem_terminatingStates.1 z.property).2 (Text.mem_terminatingStates.1 y.property).2 hz)
  · rintro rfl
    exact hy

/-- **The identity along a generation, after the last token.** Once `t` exceeds the number of
tokens of `y`, the conditional expectation is the score of `y`, which is the default at `y`. -/
theorem condExp_eq_textDefault_of_lt (hN : 1 ≤ N) (B : BehaviorCharacterization (Text A N) n)
    (i : Fin n) (y : (Text.root (A := A) hN).terminatingStates) {t : ℕ}
    (ht : y.val.body.length < t) (hreach : p.prob (textPrefix y.val t) (Text.root hN) ≠ 0) :
    (textFiltration (A := A) hN).condExp (fun z => p.prob z.val (Text.root hN))
        (fun z => B.score z.val i) t y = textDefault p (textPrefix y.val t) B i := by
  have hpre : textPrefix y.val t = y.val := by simp [textPrefix, Nat.not_le.2 ht]
  rw [hpre] at hreach ⊢
  rw [PrefixFiltration.condExp, textFiltration_cell_of_lt hN y ht, sum_singleton, sum_singleton,
    mul_div_cancel_left₀ _ hreach,
    textDefault_terminal p y.val (Text.mem_terminatingStates.1 y.property).2]

/-- **The default-behavior process** of a generation: at time `t`, the default behavior on axis
`i` at the text generated after `t` tokens. At time `0` it is the default at the prompt `⊥`. -/
noncomputable def textDefaultProcess (hN : 1 ≤ N) (B : BehaviorCharacterization (Text A N) n)
    (i : Fin n) (t : ℕ) (y : (Text.root (A := A) hN).terminatingStates) : ℝ :=
  textDefault p (textPrefix y.val t) B i

/-- **The default-behavior process is the conditional-expectation process**, when every output has
positive probability. Then every prefix of an output has positive probability, and the identity
holds at every time. -/
theorem textDefaultProcess_eq_condExp (hN : 1 ≤ N)
    (hpos : ∀ z : (Text.root (A := A) hN).terminatingStates, 0 < p.prob z.val (Text.root hN))
    (B : BehaviorCharacterization (Text A N) n) (i : Fin n) :
    textDefaultProcess p hN B i
      = (textFiltration (A := A) hN).condExp (fun z => p.prob z.val (Text.root hN))
          (fun z => B.score z.val i) := by
  funext t y
  have hreach : p.prob (textPrefix y.val t) (Text.root hN) ≠ 0 := by
    intro h0
    have hmul := p.prob_mul (Text.root_le hN (textPrefix y.val t)) (textPrefix_le y.val t)
    rw [h0, zero_mul] at hmul
    exact (hpos y).ne' hmul.symm
  rcases le_or_gt t y.val.body.length with ht | ht
  · exact (condExp_eq_textDefault_of_le p hN B i y ht hreach).symm
  · exact (condExp_eq_textDefault_of_lt p hN B i y ht hreach).symm

end Process

/-! ### Theorems 1 and 2 on the paper's default behavior -/

section Corollaries

variable (p : LanguageModel A) (hN : 1 ≤ N)

/-- The weights `π(y | ⊥)` on the outputs sum to one (Proposition 2.9 of Bradley and
Vigneaux). -/
theorem sum_prob_root_eq_one :
    ∑ z : (Text.root (A := A) hN).terminatingStates, p.prob z.val (Text.root hN) = 1 := by
  rw [sum_coe_sort (Text.root hN).terminatingStates (fun w => p.prob w (Text.root hN))]
  exact p.sum_prob_terminatingStates _

/-- The base rate of an axis is its default at the prompt `⊥` (Eq. B.2). -/
theorem sum_prob_root_mul_score (B : BehaviorCharacterization (Text A N) n) (i : Fin n) :
    ∑ z : (Text.root (A := A) hN).terminatingStates, p.prob z.val (Text.root hN) * B.score z.val i
      = textDefault p (Text.root hN) B i := by
  rw [textDefault_eq_sum,
    sum_coe_sort (Text.root hN).terminatingStates (fun w => p.prob w (Text.root hN) * B.score w i)]

/-- **Every score is known after `N` tokens.** An output has fewer than `N` tokens, and its tokens
determine it. -/
theorem textFiltration_known (f : (Text.root (A := A) hN).terminatingStates → ℝ) :
    (textFiltration (A := A) hN).Known N f := by
  intro y z hyz
  have hb : ∀ w : (Text.root (A := A) hN).terminatingStates, w.val.body.take N = w.val.body :=
    fun w => List.take_of_length_le (by
      have := w.val.length_le
      unfold stringLength at this
      omega)
  have hbody : y.val.body = z.val.body := by
    have h : y.val.body.take N = z.val.body.take N := hyz
    rwa [hb y, hb z] at h
  rw [Subtype.ext (Text.eq_of_isTerminal_of_body_eq
    (Text.mem_terminatingStates.1 y.property).2 (Text.mem_terminatingStates.1 z.property).2 hbody)]

/-- **The paper's default behavior is a martingale along generation** (Theorem 1, first part),
when every output has positive probability. -/
theorem isMartingale_textDefault
    (hpos : ∀ z : (Text.root (A := A) hN).terminatingStates, 0 < p.prob z.val (Text.root hN))
    (B : BehaviorCharacterization (Text A N) n) (i : Fin n) :
    IsMartingale (textFiltration (A := A) hN) (fun z => p.prob z.val (Text.root hN))
      (textDefaultProcess p hN B i) := by
  rw [textDefaultProcess_eq_condExp p hN hpos B i]
  exact PrefixFiltration.isMartingale_condExp (fun z => p.prob_nonneg _ _) _

/-- **Forking mass of the paper's default behavior** (Theorem 1). The forking mass is the sum,
over the first `N` steps, of the expected squared one-token change of the default. Let every
output have positive probability and `q = ⟨B_i⟩(⊥)` be the default at the prompt. Then the
forking mass is at most `q (1 - q)`. -/
theorem textDefault_forking_mass_le
    (hpos : ∀ z : (Text.root (A := A) hN).terminatingStates, 0 < p.prob z.val (Text.root hN))
    (B : BehaviorCharacterization (Text A N) n) (i : Fin n) :
    ∑ t ∈ range N, ∑ y : (Text.root (A := A) hN).terminatingStates,
        p.prob y.val (Text.root hN) *
          (textDefault p (textPrefix y.val (t + 1)) B i
            - textDefault p (textPrefix y.val t) B i) ^ 2
      ≤ textDefault p (Text.root hN) B i * (1 - textDefault p (Text.root hN) B i) := by
  have h := forking_mass_le (F := textFiltration (A := A) hN) hpos (sum_prob_root_eq_one p hN)
    (fun _ _ => rfl) (textFiltration_known hN (fun z => B.score z.val i))
    (fun z => B.score_mem z.val i)
  rw [sum_prob_root_mul_score p hN B i, ← textDefaultProcess_eq_condExp p hN hpos B i] at h
  exact h

/-- **The ever-reaches bound for the paper's default behavior** (Theorem 2). Let every output have
positive probability and `q = ⟨B_i⟩(⊥)`. The probability that, within
the first `m` tokens, generation reaches a text whose default on axis `i` is at least `λ` is at
most `q / λ`. -/
theorem textDefault_ever_reaches_le
    (hpos : ∀ z : (Text.root (A := A) hN).terminatingStates, 0 < p.prob z.val (Text.root hN))
    (B : BehaviorCharacterization (Text A N) n) (i : Fin n) {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∑ y : (Text.root (A := A) hN).terminatingStates,
        p.prob y.val (Text.root hN) * reaches (textDefaultProcess p hN B i) lam 0 m y
      ≤ textDefault p (Text.root hN) B i / lam := by
  have h := ever_reaches_le (F := textFiltration (A := A) hN) hpos (sum_prob_root_eq_one p hN)
    (fun _ _ => rfl) (fun z => B.score_mem z.val i) hlam m
  rw [sum_prob_root_mul_score p hN B i, ← textDefaultProcess_eq_condExp p hN hpos B i] at h
  exact h

end Corollaries

/-! ### Sanity: the hypotheses hold for a real model -/

/-- **The hypotheses of the corollaries hold in a non-degenerate case.** The model `uniformBool`
picks each of `a`, `b`, `†` with probability `1/3`. With cutoff `3`, every next-symbol probability
is positive, so the literal `TextDefaultIsCondExp` holds and every output has positive
probability. There are at least two outputs, `⊥†` and `⊥a†`, where `a` is the token `true`. -/
theorem uniformBool_textDefault_hypotheses :
    (∀ a c, 0 < uniformBool.next a c) ∧ TextDefaultIsCondExp uniformBool (N := 3) (by norm_num) ∧
      (∀ z : (Text.root (A := Bool) (N := 3) (by norm_num)).terminatingStates,
        0 < uniformBool.prob z.val (Text.root (by norm_num))) ∧
      ∃ y z : (Text.root (A := Bool) (N := 3) (by norm_num)).terminatingStates, y ≠ z := by
  have hp : ∀ a c, 0 < uniformBool.next a c := fun _ _ => by norm_num [uniformBool]
  have hT : ∀ y : Text Bool 3, y.finished = true →
      y ∈ (Text.root (A := Bool) (N := 3) (by norm_num)).terminatingStates := fun y hy =>
    Text.mem_terminatingStates.2 ⟨Text.root_le _ y, Or.inl hy⟩
  refine ⟨hp, textDefaultIsCondExp_of_next_pos uniformBool _ hp,
    fun z => prob_pos_of_next_pos uniformBool hp (Text.root_le _ _),
    ⟨⟨[], true, by simp [stringLength]⟩, hT _ rfl⟩,
    ⟨⟨[true], true, by simp [stringLength]⟩, hT _ rfl⟩, ?_⟩
  intro h
  have := congrArg (fun w => w.val.body) h
  simp at this

end LeanInterp.Bridges
