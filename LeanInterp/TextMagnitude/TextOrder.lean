import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Cover
import Mathlib.Data.Finset.Filter
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tokens, texts and the prefix order (Section 2.1)

A language model reads and writes **texts**: finite strings of tokens. The paper fixes a
finite alphabet `A` of ordinary tokens and adds two special symbols. The symbol `⊥` begins
every text. The symbol `†` may end it. A text that ends with `†` is **finished**. Any other
text is **unfinished**. A cutoff `N` bounds the length of every text.

So the objects of the paper's category `L = L≤N` are the strings

* `⊥a` with `a ∈ A*` and `|a| ≤ N - 1` (unfinished texts), and
* `⊥a†` with `a ∈ A*` and `|a| < N - 1` (finished texts).

Equivalently, a text is any such string of length at most `N`, where `⊥` and `†` count as one
symbol each. The order is the prefix order: `x ≤ y` when `x` is a prefix of `y`. This file
builds that poset and shows it is finite. `Texts.lean` adds its tree structure.

Main declarations:

* `Symbol`: the extended alphabet `A ∪ {⊥, †}`.
* `Text A N`: the objects of `L≤N`. A text stores its ordinary tokens (`body`) and whether
  it ends with `†` (`finished`). This layout keeps `†` out of the middle of a text.
* `Text.toSymbols`: the string of symbols that a text stands for.
* The `PartialOrder` on `Text A N`: the prefix order on symbol strings, as in the paper.
  `Text.le_iff` unpacks it.
* The `Fintype` instance: `L≤N` is finite when `A` is.
-/

namespace TextMagnitude

/-- **The extended alphabet** `A ∪ {⊥, †}` (Section 2.1). -/
inductive Symbol (A : Type*) where
  /-- The beginning-of-sentence symbol `⊥`. It starts every text. -/
  | bos : Symbol A
  /-- An ordinary token `a ∈ A`. -/
  | token : A → Symbol A
  /-- The end-of-sentence symbol `†`. It ends every finished text. -/
  | eos : Symbol A
  deriving DecidableEq

/-- Different tokens give different symbols. -/
theorem Symbol.token_injective {A : Type*} : Function.Injective (Symbol.token : A → Symbol A) :=
  fun _ _ h => by injection h

/-- The length of the string `⊥ body` (if `finished` is false) or `⊥ body †` (if it is
true). The symbols `⊥` and `†` count as one each, so `|⊥| = 1` as in the paper. -/
def stringLength {A : Type*} (body : List A) (finished : Bool) : ℕ :=
  body.length + 1 + finished.toNat

/-- **A text of the category `L≤N`** (Section 2.1). It stands for the string `⊥ body` when
`finished` is false and for `⊥ body †` when `finished` is true. Its length is at most the
cutoff `N`. -/
@[ext]
structure Text (A : Type*) (N : ℕ) where
  /-- The ordinary tokens of the text, in order, without `⊥` and `†`. -/
  body : List A
  /-- Whether the text ends with the end-of-sentence symbol `†`. -/
  finished : Bool
  /-- The text respects the cutoff: its length is at most `N`. -/
  length_le : stringLength body finished ≤ N

namespace Text

variable {A : Type*} {N : ℕ}

/-- Equality of texts is decidable when equality of tokens is. -/
instance [DecidableEq A] : DecidableEq (Text A N) := fun x y =>
  decidable_of_iff (x.body = y.body ∧ x.finished = y.finished) (by
    constructor
    · rintro ⟨h₁, h₂⟩; exact Text.ext h₁ h₂
    · rintro rfl; exact ⟨rfl, rfl⟩)

/-- The length `|x|` of a text, counting `⊥` and `†` as one symbol each. -/
def length (x : Text A N) : ℕ := stringLength x.body x.finished

/-- A text is no longer than the cutoff `N`. -/
theorem length_le_cutoff (x : Text A N) : x.length ≤ N := x.length_le

/-- The length of a text: its tokens, plus one for `⊥`, plus one for `†` if finished. -/
theorem length_eq (x : Text A N) : x.length = x.body.length + 1 + x.finished.toNat := rfl

/-- The string of symbols that a text stands for: `⊥ body` or `⊥ body †`. -/
def toSymbols (x : Text A N) : List (Symbol A) :=
  Symbol.bos :: (x.body.map Symbol.token ++ if x.finished then [Symbol.eos] else [])

/-- The symbol string of a text has the length of the text. -/
theorem toSymbols_length (x : Text A N) : x.toSymbols.length = x.length := by
  unfold toSymbols length stringLength
  cases x.finished <;> simp

/-! ### The prefix order -/

/-- A list of ordinary tokens is a prefix of a list of tokens followed by `†` marks exactly
when it is a prefix of the tokens alone. So a trailing `†` does not change which token lists
are prefixes. -/
theorem map_token_prefix_iff {l m : List A} {e : List (Symbol A)}
    (he : ∀ s ∈ e, s = Symbol.eos) :
    l.map Symbol.token <+: m.map Symbol.token ++ e ↔ l <+: m := by
  constructor
  · rintro ⟨r, hr⟩
    rcases List.append_eq_append_iff.1 hr with ⟨a', hm, -⟩ | ⟨c', hl, hc⟩
    · obtain ⟨l₁, l₂, rfl, h₁, -⟩ := List.map_eq_append_iff.1 hm
      rw [(List.map_injective_iff.2 Symbol.token_injective) h₁]
      exact List.prefix_append l l₂
    · cases c' with
      | nil =>
        rw [List.append_nil] at hl
        rw [(List.map_injective_iff.2 Symbol.token_injective) hl]
      | cons s c'' =>
        have hs : s = Symbol.eos := he s (by rw [hc]; simp)
        have hmem : Symbol.eos ∈ l.map Symbol.token := by rw [hl, ← hs]; simp
        simp at hmem
  · intro h
    exact (h.map Symbol.token).trans (List.prefix_append _ _)

/-- **The prefix order of Section 2.1.** `x ≤ y` when the symbol string of `x` is a prefix of
the symbol string of `y`. This is the order of `(A ∪ {⊥, †})*` restricted to `L`. -/
instance : LE (Text A N) := ⟨fun x y => x.toSymbols <+: y.toSymbols⟩

/-- `x ≤ y` unfolds to the prefix relation on symbol strings. -/
theorem le_def {x y : Text A N} : x ≤ y ↔ x.toSymbols <+: y.toSymbols := Iff.rfl

/-- The body of a finished text, followed by `†`, is a prefix of another body followed by
`†` only when the two bodies are equal. If `a` were shorter than `b`, the `†` after `a` would
face a token of `b`. -/
theorem body_eq_of_finished_prefix {a b : List A}
    (h : a.map Symbol.token ++ [Symbol.eos] <+: b.map Symbol.token ++ [Symbol.eos]) :
    a = b := by
  have hab : a <+: b :=
    (map_token_prefix_iff (by simp)).1 ((List.prefix_append _ _).trans h)
  by_contra hne
  have hlt : a.length < b.length := by
    rcases Nat.lt_or_ge a.length b.length with hlt | hge
    · exact hlt
    · exact absurd (hab.eq_of_length (le_antisymm hab.length_le hge)) hne
  have htake := List.prefix_iff_eq_take.1 h
  rw [List.take_append_of_le_length (by simp; omega)] at htake
  have hmem : Symbol.eos ∈
      (b.map Symbol.token).take (a.map Symbol.token ++ [Symbol.eos]).length := by
    rw [← htake]; simp
  have := List.mem_of_mem_take hmem
  simp at this

/-- **The prefix order, unpacked.** `x ≤ y` exactly when `x = y`, or `x` is unfinished and its
tokens are a prefix of the tokens of `y`. A finished text is a prefix only of itself. -/
theorem le_iff {x y : Text A N} :
    x ≤ y ↔ x = y ∨ (x.finished = false ∧ x.body <+: y.body) := by
  rw [le_def]
  unfold toSymbols
  rw [List.cons_prefix_cons]
  simp only [true_and]
  constructor
  · intro h
    cases hx : x.finished
    · right
      simp only [hx, Bool.false_eq_true, ↓reduceIte, List.append_nil] at h
      refine ⟨rfl, (map_token_prefix_iff ?_).1 h⟩
      cases y.finished <;> simp
    · left
      simp only [hx, ↓reduceIte] at h
      have hmem : Symbol.eos ∈
          y.body.map Symbol.token ++ if y.finished then [Symbol.eos] else [] :=
        h.subset (by simp)
      cases hy : y.finished
      · rw [hy] at hmem; simp at hmem
      · simp only [hy, ↓reduceIte] at h
        exact Text.ext (body_eq_of_finished_prefix h) (hx.trans hy.symm)
  · rintro (rfl | ⟨hx, hb⟩)
    · exact List.prefix_refl _
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact (map_token_prefix_iff (by cases y.finished <;> simp)).2 hb

/-- **`L` is a poset** (Section 2.1): the prefix order is reflexive, transitive and
antisymmetric. -/
instance : PartialOrder (Text A N) where
  le_refl x := List.prefix_refl _
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm x y hxy hyx := by
    rcases le_iff.1 hxy with h | ⟨hx, hb⟩
    · exact h
    · rcases le_iff.1 hyx with h | ⟨hy, hb'⟩
      · exact h.symm
      · exact Text.ext (hb.eq_of_length (le_antisymm hb.length_le hb'.length_le))
          (hx.trans hy.symm)

/-- The prefix order is decidable when equality of tokens is. -/
instance [DecidableEq A] : DecidableLE (Text A N) := fun x y =>
  decidable_of_iff (x.toSymbols <+: y.toSymbols) Iff.rfl

/-- Only unfinished texts have proper extensions: if `x < y`, then `x` is unfinished. -/
theorem finished_eq_false_of_lt {x y : Text A N} (h : x < y) : x.finished = false := by
  rcases le_iff.1 h.le with heq | ⟨hx, -⟩
  · exact absurd heq h.ne
  · exact hx

/-- If `x ≤ y`, then the tokens of `x` are a prefix of the tokens of `y`. -/
theorem body_prefix_of_le {x y : Text A N} (h : x ≤ y) : x.body <+: y.body := by
  rcases le_iff.1 h with rfl | ⟨-, hb⟩
  · exact List.prefix_refl _
  · exact hb

/-- An unfinished text `x` is below `y` exactly when its tokens are a prefix of those of `y`. -/
theorem le_iff_of_unfinished {x y : Text A N} (hx : x.finished = false) :
    x ≤ y ↔ x.body <+: y.body :=
  ⟨body_prefix_of_le, fun hb => le_iff.2 (Or.inr ⟨hx, hb⟩)⟩

/-- Length grows along the order. -/
theorem length_le_length {x y : Text A N} (h : x ≤ y) : x.length ≤ y.length := by
  rw [← toSymbols_length, ← toSymbols_length]
  exact (le_def.1 h).length_le

/-- Length grows strictly along the strict order. -/
theorem length_lt_length {x y : Text A N} (h : x < y) : x.length < y.length := by
  rcases Nat.lt_or_ge x.length y.length with hlt | hge
  · exact hlt
  · rw [← toSymbols_length, ← toSymbols_length] at hge
    have heq := (le_def.1 h.le).eq_of_length (le_antisymm (le_def.1 h.le).length_le hge)
    have hyx : y ≤ x := by rw [le_def, heq]
    exact absurd (le_antisymm h.le hyx) h.ne

/-! ### Finiteness -/

/-- A text as a pair: its tokens, which still have length at most `N`, and its finished
flag. This map is injective, so finitely many such pairs give finitely many texts. -/
def toPair (x : Text A N) : {l : List A // l.length ≤ N} × Bool :=
  (⟨x.body, by have := x.length_le; unfold stringLength at this; omega⟩, x.finished)

/-- Two texts with the same tokens and the same finished flag are equal. -/
theorem toPair_injective : Function.Injective (toPair : Text A N → _) := by
  intro x y h
  simp only [toPair, Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Text.ext h.1 h.2

/-- There are finitely many texts: their token lists have bounded length. -/
instance [Finite A] : Finite (Text A N) :=
  haveI : Finite {l : List A // l.length ≤ N} := (List.finite_length_le A N).to_subtype
  Finite.of_injective _ toPair_injective

/-- **`L≤N` is finite** (Section 2.15: "the finite category"). -/
noncomputable instance [Finite A] : Fintype (Text A N) := Fintype.ofFinite _

end Text

end TextMagnitude
