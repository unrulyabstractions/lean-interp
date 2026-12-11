import LeanInterp.TextMagnitude.TextOrder
import Mathlib.Order.Cover
import Mathlib.Data.Finset.Filter
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The tree of texts (Section 2.1)

`TextOrder.lean` builds the poset `L≤N` of texts under the prefix order. This file shows that
it is a tree rooted at `⊥` and names the sets of texts that the paper uses.

Notation. A next symbol `a ∈ A ∪ {†}` is a term `c : Option A`: `some a` is the token `a` and
`none` is `†`. We write `x ⋖ y` (`x` is covered by `y`) when `x < y` and no text lies strictly
between them.

Main declarations:

* `Text.root`: the text `⊥`. Every text extends it.
* `Text.parent`: a text with its last symbol removed. `Text.le_parent_of_lt` says every proper
  prefix of `y` lies below the parent of `y`. `Text.isChain_Iic` says the prefixes of a text
  form a chain, so `L` is a tree.
* `Text.extend`: a text with one more symbol. `Text.covBy_iff_exists_extend` says `x ⋖ y`
  exactly when `y` is `x` with one more symbol.
* `Text.IsTerminal`, `Text.terminatingStates`: terminal texts and the set `T(x)` of
  Definition 2.7.
* `Text.extensions`, `Text.children`: the up-set `L_x` and the layer `L_x^(1)` (Section 2.1).
* `Text.nonterminal`: the set `ob(L) \ T(⊥)` of Proposition 3.10, the prompts on which the
  model still samples a next symbol.
-/

namespace TextMagnitude

namespace Text

variable {A : Type*} {N : ℕ}

/-! ### The root, parents and one-symbol extensions -/

/-- **The text `⊥`** (Section 2.1). It exists once the cutoff is at least `1`. -/
def root (hN : 1 ≤ N) : Text A N := ⟨[], false, by simpa [stringLength] using hN⟩

/-- **`⊥` is the least text**: it is a prefix of every text (Section 2.1). -/
theorem root_le (hN : 1 ≤ N) (x : Text A N) : root hN ≤ x :=
  le_iff.2 (Or.inr ⟨rfl, List.nil_prefix⟩)

/-- The text `⊥` has length one. -/
theorem root_length (hN : 1 ≤ N) : (root hN : Text A N).length = 1 := rfl

/-- Every text has length at least one, since it starts with `⊥`. -/
theorem one_le_length (x : Text A N) : 1 ≤ x.length := by
  rw [length_eq]
  omega

/-- **The parent of a text**: the text with its last symbol removed. The parent of `⊥a†` is
`⊥a`, and the parent of `⊥ab` is `⊥a`. The parent of `⊥` is `⊥` itself. -/
def parent (y : Text A N) : Text A N where
  body := if y.finished then y.body else y.body.dropLast
  finished := false
  length_le := by
    have := y.length_le
    unfold stringLength at this ⊢
    cases y.finished <;> simp at this ⊢ <;> omega

/-- A parent is always unfinished. -/
theorem parent_finished (y : Text A N) : y.parent.finished = false := rfl

/-- The tokens of the parent: all tokens of a finished text, all but the last otherwise. -/
theorem parent_body (y : Text A N) :
    y.parent.body = if y.finished then y.body else y.body.dropLast := rfl

/-- The tokens of the parent are a prefix of the tokens of the text. -/
theorem parent_body_prefix (y : Text A N) : y.parent.body <+: y.body := by
  rw [parent_body]
  split_ifs
  · exact List.prefix_refl _
  · exact List.dropLast_prefix y.body

/-- A text extends its parent. -/
theorem parent_le (y : Text A N) : y.parent ≤ y :=
  (le_iff_of_unfinished rfl).2 y.parent_body_prefix

/-- Every proper prefix of `y` lies below the parent of `y` (Section 2.1, Example 3.3). This is
the step that makes `L` a tree. -/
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
    have := one_le_length x
    omega
  refine lt_of_le_of_ne y.parent_le fun heq => ?_
  have := parent_length hlen
  rw [heq] at this
  omega

/-- **`L` is a tree** (Section 2.1). The prefixes of a text form a chain: any two of them are
comparable. -/
theorem isChain_Iic (y : Text A N) : IsChain (· ≤ ·) (Set.Iic y) := by
  intro x hx z hz _
  have hxy : x ≤ y := hx
  have hzy : z ≤ y := hz
  rcases hxy.lt_or_eq with hxlt | rfl
  · rcases hzy.lt_or_eq with hzlt | rfl
    · change x ≤ z ∨ z ≤ x
      rw [le_iff_of_unfinished (finished_eq_false_of_lt hxlt),
        le_iff_of_unfinished (finished_eq_false_of_lt hzlt)]
      exact List.prefix_or_prefix_of_prefix (body_prefix_of_le hxy) (body_prefix_of_le hzy)
    · exact Or.inl hxy
  · exact Or.inr hzy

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

/-- A text other than `⊥` is its parent extended by its last symbol. The last symbol is `†`
for a finished text and the last token otherwise. -/
theorem eq_extend_parent {y : Text A N} (hy : 2 ≤ y.length) :
    y = y.parent.extend (if y.finished then none else y.body.getLast?) (parent_finished y)
      (by have := parent_length hy; have := y.length_le_cutoff; omega) := by
  -- An unfinished text other than `⊥` has at least one token.
  have hne : y.finished = false → y.body ≠ [] := fun hf hnil => by
    unfold length stringLength at hy
    simp [hf, hnil] at hy
  ext1
  · cases hf : y.finished
    · simp only [extend, parent, hf, Bool.false_eq_true, ↓reduceIte]
      rw [← Option.some_get (List.getLast?_isSome.2 (hne hf))]
      simp [List.getLast?_eq_some_getLast (hne hf), List.dropLast_append_getLast (hne hf)]
    · simp [extend, parent, hf]
  · cases hf : y.finished
    · simp [extend, List.getLast?_eq_some_getLast (hne hf)]
    · simp [extend]

variable {x : Text A N} {hx : x.finished = false} {hlen : x.length < N}

/-- Extending by one symbol adds one to the length. -/
theorem extend_length (c : Option A) : (x.extend c hx hlen).length = x.length + 1 := by
  unfold extend length stringLength
  rw [hx]
  cases c <;> simp

/-- A text is a prefix of each of its one-symbol extensions. -/
theorem le_extend (c : Option A) : x ≤ x.extend c hx hlen :=
  (le_iff_of_unfinished hx).2 (List.prefix_append _ _)

/-- Removing the symbol just added gives back the text. -/
theorem parent_extend (c : Option A) : (x.extend c hx hlen).parent = x := by
  ext1
  · cases c <;> simp [parent, extend]
  · simp [parent, hx]

/-- Different next symbols give different extensions. -/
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
    obtain ⟨hlt, rfl⟩ := covBy_iff_eq_parent.1 h
    have hy : 2 ≤ y.length := by
      have := length_lt_length hlt
      have := one_le_length y.parent
      omega
    exact ⟨_, parent_finished y, _, eq_extend_parent hy⟩
  · rintro ⟨c, hx, hlen, rfl⟩
    rw [covBy_iff_eq_parent, parent_extend]
    exact ⟨lt_of_le_of_ne (le_extend c) fun h => by
      have := congrArg Text.length h
      rw [extend_length] at this
      omega, rfl⟩

/-! ### Terminal texts and up-sets -/

/-- **A terminal text** (Definition 2.7): a text that no longer text extends. Either it is
finished, or it is unfinished and has reached the cutoff length `N`. The paper does not name
this predicate. It defines only the sets `T(x)`. -/
def IsTerminal (y : Text A N) : Prop := y.finished = true ∨ y.length = N

/-- Being terminal is decidable. -/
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

variable [Finite A]

/-- **The up-set `L_x`** (Section 2.1): the texts that extend `x` on the right. -/
noncomputable def extensions (x : Text A N) : Finset (Text A N) :=
  open scoped Classical in Finset.univ.filter (x ≤ ·)

/-- `y ∈ L_x` exactly when `x ≤ y`. -/
theorem mem_extensions {x y : Text A N} : y ∈ x.extensions ↔ x ≤ y := by
  simp [extensions]

/-- A finished text extends only to itself: `L_x = {x}` (Section 2.1). -/
theorem extensions_of_finished {x : Text A N} (hx : x.finished = true) :
    x.extensions = {x} := by
  ext y
  rw [mem_extensions, Finset.mem_singleton]
  constructor
  · intro h
    rcases le_iff.1 h with rfl | ⟨hx', -⟩
    · rfl
    · simp [hx] at hx'
  · rintro rfl; exact le_rfl

/-- **The terminating states `T(x)`** (Definition 2.7): the texts that extend `x` and that
the model cannot extend further. These are the finished extensions of `x` and the unfinished
extensions of length `N`. They correspond to the possible outputs of the model on the prompt
`x`. The paper defines `T(x)` for unfinished `x`. For a terminal `x`, including a finished
one, this definition gives `{x}` (`Text.terminatingStates_of_isTerminal` in `Generation.lean`).
-/
noncomputable def terminatingStates (x : Text A N) : Finset (Text A N) :=
  open scoped Classical in Finset.univ.filter fun y => x ≤ y ∧ y.IsTerminal

/-- `y ∈ T(x)` exactly when `y` extends `x` and is terminal. -/
theorem mem_terminatingStates {x y : Text A N} :
    y ∈ x.terminatingStates ↔ x ≤ y ∧ y.IsTerminal := by
  simp [terminatingStates]

/-- **The non-terminal texts** `ob(L) \ T(⊥)` (Proposition 3.10): the unfinished texts
shorter than the cutoff. These are the prompts on which the model still samples a next
symbol. The name is justified by `root_terminatingStates_eq` and `not_isTerminal_iff`. -/
noncomputable def nonterminal : Finset (Text A N) :=
  Finset.univ.filter fun x => ¬ x.IsTerminal

/-- A text is non-terminal exactly when it is not terminal. -/
theorem mem_nonterminal {x : Text A N} :
    x ∈ (nonterminal : Finset (Text A N)) ↔ ¬ x.IsTerminal := by
  simp [nonterminal]

/-- **The layer `L_x^(1)`** (Section 2.1): the one-symbol extensions `xa`, `a ∈ A ∪ {†}`,
of `x`. They are the texts that cover `x`. -/
noncomputable def children (x : Text A N) : Finset (Text A N) :=
  open scoped Classical in Finset.univ.filter (x ⋖ ·)

/-- `y ∈ L_x^(1)` exactly when `x ⋖ y`. -/
theorem mem_children {x y : Text A N} : y ∈ x.children ↔ x ⋖ y := by
  simp [children]

/-- A terminal text has no children. -/
theorem children_eq_empty {x : Text A N} (hx : x.IsTerminal) : x.children = ∅ := by
  ext y
  simp only [mem_children, Finset.notMem_empty, iff_false]
  exact fun h => (isTerminal_iff_isMax.1 hx).not_lt h.lt

/-- Every text extends `⊥`, so `T(⊥)` is the set of all terminal texts. -/
theorem root_terminatingStates_eq (hN : 1 ≤ N) :
    (root hN : Text A N).terminatingStates = Finset.univ.filter IsTerminal := by
  ext y
  simp [mem_terminatingStates, root_le]

/-- The children of a non-terminal text `x` are the images of `A ∪ {†}` under `extend`. -/
theorem children_eq_image [Fintype A] [DecidableEq A] (x : Text A N)
    (hx : x.finished = false) (hlen : x.length < N) :
    x.children = Finset.univ.image fun c => x.extend c hx hlen := by
  ext y
  rw [mem_children, covBy_iff_exists_extend]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, -, -, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, hx, hlen, rfl⟩

/-- **Summing over the layer `L_x^(1)`** is summing over the next symbol `a ∈ A ∪ {†}`. The
sum over `Option A` needs `[Fintype A]`, which is stronger than the section's `[Finite A]`. -/
theorem sum_children [Fintype A] {M : Type*} [AddCommMonoid M] (x : Text A N)
    (hx : x.finished = false) (hlen : x.length < N) (f : Text A N → M) :
    ∑ y ∈ x.children, f y = ∑ c, f (x.extend c hx hlen) := by
  classical
  rw [children_eq_image x hx hlen, Finset.sum_image fun c _ c' _ h => extend_injective h]

end Text

end TextMagnitude
