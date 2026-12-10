import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Cover
import Mathlib.Data.Finset.Filter

/-!
# Tokens and texts (Section 2.1)

A language model reads and writes **texts**: finite strings of tokens. The paper fixes a
finite alphabet `A` of ordinary tokens and adds two special symbols. The symbol `⊥` begins
every text. The symbol `†` may end it. A text that ends with `†` is **finished**; any other
text is **unfinished**. A cutoff `N` bounds the length of every text.

So the objects of the paper's category `L = L≤N` are the strings

* `⊥a` with `a ∈ A*` and `|a| ≤ N - 1` (unfinished texts), and
* `⊥a†` with `a ∈ A*` and `|a| < N - 1` (finished texts).

Equivalently, a text is any such string of length at most `N`, where `⊥` and `†` count as one
symbol each. The order is the prefix order: `x ≤ y` when `x` is a prefix of `y`. This file
builds that poset.

Main declarations:

* `Symbol`: the extended alphabet `A ∪ {⊥, †}`.
* `Text A N`: the objects of `L≤N`. A text stores its ordinary tokens (`body`) and whether
  it ends with `†` (`finished`).
* `Text.toSymbols`: the string of symbols that a text stands for.
* The `PartialOrder` on `Text A N`: the prefix order on symbol strings, as in the paper.
  `Text.le_iff` unpacks it.
* `Text.root`: the text `⊥`, the least element (an initial object of `L`).
* `Text.parent`: a text with its last symbol removed. `Text.le_parent_of_lt` says the poset
  is a tree.
* `Text.extend`: a text with one more symbol. `Text.covBy_iff_exists_extend` says the
  covering relation of the poset is "add one symbol".
* `Text.IsTerminal`, `Text.extensions`: terminal texts and the up-set `L_x` of Section 2.1.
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

instance [DecidableEq A] : DecidableEq (Text A N) := fun x y =>
  decidable_of_iff (x.body = y.body ∧ x.finished = y.finished) (by
    constructor
    · rintro ⟨h₁, h₂⟩; exact Text.ext h₁ h₂
    · rintro rfl; exact ⟨rfl, rfl⟩)

/-- The length `|x|` of a text, counting `⊥` and `†` as one symbol each. -/
def length (x : Text A N) : ℕ := stringLength x.body x.finished

theorem length_le_cutoff (x : Text A N) : x.length ≤ N := x.length_le

theorem length_eq (x : Text A N) : x.length = x.body.length + 1 + x.finished.toNat := rfl

/-- The string of symbols that a text stands for: `⊥ body` or `⊥ body †`. -/
def toSymbols (x : Text A N) : List (Symbol A) :=
  Symbol.bos :: (x.body.map Symbol.token ++ if x.finished then [Symbol.eos] else [])

theorem toSymbols_length (x : Text A N) : x.toSymbols.length = x.length := by
  unfold toSymbols length stringLength
  cases x.finished <;> simp

/-! ### The prefix order -/

/-- A list of ordinary tokens is a prefix of a list of tokens followed by `†` marks exactly
when it is a prefix of the tokens alone. This is the reason `†` never sits inside a text. -/
theorem map_token_prefix_iff {l m : List A} {e : List (Symbol A)}
    (he : ∀ s ∈ e, s = Symbol.eos) :
    l.map Symbol.token <+: m.map Symbol.token ++ e ↔ l <+: m := by
  constructor
  · rintro ⟨r, hr⟩
    rcases List.append_eq_append_iff.1 hr with ⟨a', hm, -⟩ | ⟨c', hl, hc⟩
    · obtain ⟨l₁, l₂, rfl, h₁, -⟩ := List.map_eq_append_iff.1 hm
      have hinj : Function.Injective (Symbol.token : A → Symbol A) := fun _ _ h => by
        injection h
      rw [(List.map_injective_iff.2 hinj) h₁]
      exact List.prefix_append l l₂
    · cases c' with
      | nil =>
        have hinj : Function.Injective (Symbol.token : A → Symbol A) := fun _ _ h => by
          injection h
        rw [List.append_nil] at hl
        rw [(List.map_injective_iff.2 hinj) hl]
      | cons s c'' =>
        have hs : s = Symbol.eos := he s (by rw [hc]; simp)
        have hmem : Symbol.eos ∈ l.map Symbol.token := by rw [hl, ← hs]; simp
        simp at hmem
  · intro h
    exact (h.map Symbol.token).trans (List.prefix_append _ _)

/-- **The prefix order of Section 2.1.** `x ≤ y` when the symbol string of `x` is a prefix of
the symbol string of `y`. This is the order of `(A ∪ {⊥, †})*` restricted to `L`. -/
instance : LE (Text A N) := ⟨fun x y => x.toSymbols <+: y.toSymbols⟩

theorem le_def {x y : Text A N} : x ≤ y ↔ x.toSymbols <+: y.toSymbols := Iff.rfl

/-- The body of a finished text, followed by `†`, is a prefix of another body followed by
`†` only when the two bodies are equal. -/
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

/-- Forget the length bound: a text as a pair (tokens, finished). This map is injective. -/
def toPair (x : Text A N) : {l : List A // l.length ≤ N} × Bool :=
  (⟨x.body, by have := x.length_le; unfold stringLength at this; omega⟩, x.finished)

theorem toPair_injective : Function.Injective (toPair : Text A N → _) := by
  intro x y h
  simp only [toPair, Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Text.ext h.1 h.2

instance [Finite A] : Finite (Text A N) :=
  haveI : Finite {l : List A // l.length ≤ N} := (List.finite_length_le A N).to_subtype
  Finite.of_injective _ toPair_injective

/-- **`L≤N` is finite** (Section 2.15: "the finite category"). -/
noncomputable instance [Finite A] : Fintype (Text A N) := Fintype.ofFinite _

/-! ### The root, parents and one-symbol extensions -/

/-- **The text `⊥`** (Section 2.1). It exists once the cutoff is at least `1`. -/
def root (hN : 1 ≤ N) : Text A N := ⟨[], false, by simpa [stringLength] using hN⟩

/-- **`⊥` is the least text**: it is a prefix of every text. So `⊥` is an initial object of
`L` (Section 2.1). -/
theorem root_le (hN : 1 ≤ N) (x : Text A N) : root hN ≤ x :=
  le_iff.2 (Or.inr ⟨rfl, List.nil_prefix⟩)

theorem root_length (hN : 1 ≤ N) : (root hN : Text A N).length = 1 := rfl

/-- **The parent of a text**: the text with its last symbol removed. The parent of `⊥a†` is
`⊥a`, and the parent of `⊥ab` is `⊥a`. The parent of `⊥` is `⊥` itself. -/
def parent (y : Text A N) : Text A N where
  body := if y.finished then y.body else y.body.dropLast
  finished := false
  length_le := by
    have := y.length_le
    unfold stringLength at this ⊢
    cases y.finished <;> simp at this ⊢ <;> omega

theorem parent_finished (y : Text A N) : y.parent.finished = false := rfl

theorem parent_body (y : Text A N) :
    y.parent.body = if y.finished then y.body else y.body.dropLast := rfl

theorem parent_body_prefix (y : Text A N) : y.parent.body <+: y.body := by
  rw [parent_body]
  split_ifs
  · exact List.prefix_refl _
  · exact List.dropLast_prefix y.body

/-- A text extends its parent. -/
theorem parent_le (y : Text A N) : y.parent ≤ y :=
  (le_iff_of_unfinished rfl).2 y.parent_body_prefix

/-- **`L` is a tree** (Section 2.1, Example 3.3). Every proper prefix of `y` is a prefix of
the parent of `y`. -/
theorem le_parent_of_lt {x y : Text A N} (h : x < y) : x ≤ y.parent := by
  have hx := finished_eq_false_of_lt h
  have hb := body_prefix_of_le h.le
  rw [le_iff_of_unfinished hx, parent_body]
  cases hy : y.finished
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.dropLast_eq_take, List.prefix_take_iff]
    refine ⟨hb, ?_⟩
    have hne : x.body ≠ y.body := fun heq => h.ne (Text.ext heq (hx.trans hy.symm))
    have := hb.length_le
    have : x.body.length ≠ y.body.length := fun hl => hne (hb.eq_of_length hl)
    omega
  · simpa using hb

/-- A text other than `⊥` is one symbol longer than its parent. -/
theorem parent_length {y : Text A N} (hy : 2 ≤ y.length) : y.parent.length + 1 = y.length := by
  unfold length stringLength at *
  rw [parent_body, parent_finished]
  cases hf : y.finished
  · simp only [hf, Bool.toNat_false, Bool.false_eq_true, ↓reduceIte,
      List.length_dropLast] at hy ⊢
    omega
  · simp

/-- A text with a proper prefix is strictly above its parent. -/
theorem parent_lt_of_lt {x y : Text A N} (h : x < y) : y.parent < y := by
  have hlen : 2 ≤ y.length := by
    have := length_lt_length h
    have : 1 ≤ x.length := by unfold length stringLength; omega
    omega
  refine lt_of_le_of_ne y.parent_le fun heq => ?_
  have := parent_length hlen
  rw [heq] at this
  omega

/-- **One more symbol.** The extension of an unfinished text `x` shorter than the cutoff by
`c`, where `c = some a` appends the token `a` and `c = none` appends `†`. These are the texts
`xa` with `a ∈ A ∪ {†}` that make up the layer `L_x^(1)` of Section 2.1. -/
def extend (x : Text A N) (c : Option A) (hx : x.finished = false) (hlen : x.length < N) :
    Text A N where
  body := x.body ++ c.toList
  finished := c.isNone
  length_le := by
    unfold length stringLength at hlen
    unfold stringLength
    rw [hx] at hlen
    cases c <;> simp at hlen ⊢ <;> omega

variable {x : Text A N} {hx : x.finished = false} {hlen : x.length < N}

theorem extend_length (c : Option A) : (x.extend c hx hlen).length = x.length + 1 := by
  unfold extend length stringLength
  rw [hx]
  cases c <;> simp

theorem le_extend (c : Option A) : x ≤ x.extend c hx hlen :=
  (le_iff_of_unfinished hx).2 (List.prefix_append _ _)

theorem parent_extend (c : Option A) : (x.extend c hx hlen).parent = x := by
  ext1
  · cases c <;> simp [parent, extend]
  · simp [parent, hx]

theorem extend_injective : Function.Injective (fun c => x.extend c hx hlen) := by
  intro c c' h
  have hb := congrArg Text.body h
  have hf := congrArg Text.finished h
  simp only [extend, List.append_cancel_left_eq] at hb hf
  cases c <;> cases c' <;> simp_all

/-- **Covering is parenthood.** `x ⋖ y` (no text lies strictly between) exactly when
`x < y` and `x` is the parent of `y`. -/
theorem covBy_iff_eq_parent {x y : Text A N} : x ⋖ y ↔ x < y ∧ x = y.parent := by
  constructor
  · intro h
    refine ⟨h.lt, ?_⟩
    rcases (le_parent_of_lt h.lt).lt_or_eq with hlt | heq
    · exact absurd (parent_lt_of_lt h.lt) (h.2 hlt)
    · exact heq
  · rintro ⟨hlt, rfl⟩
    exact ⟨hlt, fun z hz hzy => absurd (le_parent_of_lt hzy) (not_le_of_gt hz)⟩

/-- **The covers of a text are its one-symbol extensions** (the layer `L_x^(1)` of Section
2.1). `x ⋖ y` exactly when `y = xa` for some `a ∈ A ∪ {†}`. -/
theorem covBy_iff_exists_extend {x y : Text A N} :
    x ⋖ y ↔ ∃ (c : Option A) (hx : x.finished = false) (hlen : x.length < N),
      y = x.extend c hx hlen := by
  constructor
  · intro h
    obtain ⟨hlt, hpar⟩ := covBy_iff_eq_parent.1 h
    have hx := finished_eq_false_of_lt hlt
    have hlen' : x.length + 1 = y.length := by
      have hxl := length_lt_length hlt
      have hx1 : 1 ≤ x.length := by unfold length stringLength; omega
      rw [hpar]
      exact parent_length (by omega)
    have hlen : x.length < N := by have := y.length_le_cutoff; omega
    refine ⟨if y.finished then none else y.body.getLast?, hx, hlen, ?_⟩
    have hb := body_prefix_of_le hlt.le
    subst hpar
    ext1
    · cases hy : y.finished
      · simp only [extend, parent, hy, Bool.false_eq_true, ↓reduceIte]
        have hne : y.body ≠ [] := by
          intro hnil
          unfold length stringLength at hlen'
          simp [parent, hy, hnil] at hlen'
        rw [← Option.some_get (List.getLast?_isSome.2 hne)]
        simp [List.getLast?_eq_some_getLast hne, List.dropLast_append_getLast hne]
      · simp [extend, parent, hy]
    · cases hy : y.finished
      · have hne : y.body ≠ [] := by
          intro hnil
          unfold length stringLength at hlen'
          simp [parent, hy, hnil] at hlen'
        simp [extend, List.getLast?_eq_some_getLast hne]
      · simp [extend]
  · rintro ⟨c, hx, hlen, rfl⟩
    rw [covBy_iff_eq_parent, parent_extend]
    exact ⟨lt_of_le_of_ne (le_extend c) fun h => by
      have := congrArg Text.length h
      rw [extend_length] at this
      omega, rfl⟩

/-! ### Terminal texts and up-sets -/

/-- **A terminal text** (Definition 2.7): a text that the model cannot extend. Either it is
finished, or it is unfinished and has reached the cutoff length `N`. -/
def IsTerminal (y : Text A N) : Prop := y.finished = true ∨ y.length = N

instance (y : Text A N) : Decidable y.IsTerminal := instDecidableOr

/-- A text is not terminal exactly when it is unfinished and shorter than the cutoff, which
is what `extend` needs. -/
theorem not_isTerminal_iff {y : Text A N} :
    ¬ y.IsTerminal ↔ y.finished = false ∧ y.length < N := by
  unfold IsTerminal
  have := y.length_le_cutoff
  constructor
  · intro h
    rw [not_or] at h
    exact ⟨by simpa using h.1, lt_of_le_of_ne this h.2⟩
  · rintro ⟨hf, hl⟩ (h | h)
    · simp [hf] at h
    · omega

/-- Terminal texts are exactly the maximal elements of `L`: nothing extends them. -/
theorem isTerminal_iff_isMax {y : Text A N} : y.IsTerminal ↔ IsMax y := by
  constructor
  · rintro hy z hyz
    by_contra hzy
    have hlt : y < z := lt_of_le_not_ge hyz hzy
    rcases hy with hf | hl
    · rw [finished_eq_false_of_lt hlt] at hf; exact Bool.false_ne_true hf
    · have := length_lt_length hlt
      have := z.length_le_cutoff
      omega
  · intro hmax
    by_contra hy
    obtain ⟨hf, hl⟩ := not_isTerminal_iff.1 hy
    have hle := le_extend (x := y) (hx := hf) (hlen := hl) none
    have := length_le_length (hmax hle)
    rw [extend_length] at this
    omega

variable [Finite A] [DecidableEq A]

/-- **The up-set `L_x`** (Section 2.1): the texts that extend `x` on the right. -/
noncomputable def extensions (x : Text A N) : Finset (Text A N) :=
  Finset.univ.filter (x ≤ ·)

theorem mem_extensions {x y : Text A N} : y ∈ x.extensions ↔ x ≤ y := by
  simp [extensions]

end Text

end TextMagnitude
