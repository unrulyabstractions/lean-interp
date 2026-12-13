import LeanInterp.AppliedCategoryTheory.Pregroup

/-!
# Free pregroup words and grammatical reductions (Example 3.5)

Bradley, *What is applied category theory?*, Example 3.5. Fix a set `α` of basic grammar types,
such as `n` (noun) and `s` (sentence). A **simple type** is a basic type with an iterated dual:
`a⁽ᶻ⁾` for `z : ℤ`, where `a⁽⁰⁾ = a`, `a⁽¹⁾ = aʳ`, `a⁽⁻¹⁾ = aˡ`, `a⁽²⁾ = aʳʳ`, and so on. A
**word** (the paper's compound type) is a list of simple types.

The free pregroup orders words by two kinds of steps, applied anywhere inside a word:

* a **contraction** deletes `a⁽ᶻ⁾ a⁽ᶻ⁺¹⁾`. For `z = 0` this is the counit `eʳ : a aʳ → 1`, for
  `z = -1` the counit `eˡ : aˡ a → 1`;
* an **expansion** inserts `a⁽ᶻ⁺¹⁾ a⁽ᶻ⁾`. For `z = 0` this is the unit `ηʳ : 1 → aʳ a`, for
  `z = -1` the unit `ηˡ : 1 → a aˡ`.

`u ≤ v` means that a chain of such steps turns `u` into `v`.

The paper describes the arrows differently: "there is a morphism `a → b` if and only if `a` can
reduce to `b` by application of one or more of the counit maps". Counits alone cannot produce the
unit `1 → aʳ a`, which the paper uses itself in the closing remarks on Preller. We prove this gap
(`one_le_rightDual_mul`, `not_reduces_nil_rightDual_mul`). Lambek's switching lemma says that
counits suffice when the target is a single basic type, as in every sentence check of the paper.

We only treat a discrete set of basic types; the paper allows a finite poset. The toy grammar
is `α = {n, s}`: nouns have type `n`, adjectives `n nˡ`, and transitive verbs `nʳ s nˡ`.

Main declarations:

* `SimpleType`, `Word`, `Step`, `Word.instPreorder`: the free pregroup order on words.
* `Contraction`, `Reduces`: the paper's reductions by counits only.
* `bananas_are_fruit`: `n · nʳ s nˡ · n ≤ s`, the reduction of "bananas are fruit".
* `yellow_banana`: `n nˡ · n ≤ n`.
* `one_le_rightDual_mul`, `not_reduces_nil_rightDual_mul`: the unit `1 ≤ nʳ n` is an arrow,
  but no reduction by counits produces it.
-/

namespace FreePregroup

/-- **A simple type** `a⁽ᶻ⁾`: a basic type `a` with an iterated dual `z`. The index `0` is `a`
itself, positive indices are iterated right duals and negative indices iterated left duals. -/
@[ext]
structure SimpleType (α : Type*) where
  /-- The basic type `a`. -/
  base : α
  /-- The number of right duals (left duals if negative). -/
  adj : ℤ
  deriving DecidableEq

/-- **A word** of the free pregroup, the paper's compound type: a list of simple types. It is a
separate name for `List` so that the order below does not clash with the list order. -/
def Word (α : Type*) : Type _ := List (SimpleType α)

variable {α : Type*}

/-- View a list of simple types as a word. -/
def Word.of (l : List (SimpleType α)) : Word α := l

/-- **One step of the free pregroup order.** A contraction deletes `a⁽ᶻ⁾ a⁽ᶻ⁺¹⁾` and an
expansion inserts `a⁽ᶻ⁺¹⁾ a⁽ᶻ⁾`, anywhere in the word. -/
inductive Step : List (SimpleType α) → List (SimpleType α) → Prop
  /-- Contraction `u a⁽ᶻ⁾ a⁽ᶻ⁺¹⁾ v → u v`, a counit `e`. -/
  | contract (u v : List (SimpleType α)) (a : α) (z : ℤ) :
      Step (u ++ ⟨a, z⟩ :: ⟨a, z + 1⟩ :: v) (u ++ v)
  /-- Expansion `u v → u a⁽ᶻ⁺¹⁾ a⁽ᶻ⁾ v`, a unit `η`. -/
  | expand (u v : List (SimpleType α)) (a : α) (z : ℤ) :
      Step (u ++ v) (u ++ ⟨a, z + 1⟩ :: ⟨a, z⟩ :: v)

/-- **The free pregroup order on words.** `u ≤ v` when finitely many steps turn `u` into `v`. -/
instance Word.instPreorder : Preorder (Word α) where
  le := Relation.ReflTransGen Step
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- **Concatenation** is the monoid product of words; the empty word is the unit. -/
instance Word.instMonoid : Monoid (Word α) where
  mul u v := List.append u v
  one := ([] : List (SimpleType α))
  mul_assoc u v w := List.append_assoc u v w
  one_mul _ := rfl
  mul_one u := List.append_nil u

/-- The order of words is the reflexive transitive closure of `Step`. -/
theorem Word.le_def (u v : Word α) : u ≤ v ↔ Relation.ReflTransGen Step u v := Iff.rfl

/-- The product of words is list concatenation. -/
theorem Word.mul_def (u v : Word α) : u * v = List.append u v := rfl

/-- The unit word is the empty list. -/
theorem Word.one_def : (1 : Word α) = ([] : List (SimpleType α)) := rfl

/-- A single step is an inequality. -/
theorem Step.le {u v : List (SimpleType α)} (h : Step u v) : Word.of u ≤ Word.of v :=
  Relation.ReflTransGen.single h

/-- Steps survive putting a word in front. -/
theorem Step.append_left {u v : List (SimpleType α)} (h : Step u v) (w : List (SimpleType α)) :
    Step (w ++ u) (w ++ v) := by
  cases h with
  | contract u v a z =>
    simpa only [List.append_assoc] using Step.contract (w ++ u) v a z
  | expand u v a z =>
    simpa only [List.append_assoc] using Step.expand (w ++ u) v a z

/-- Steps survive putting a word behind. -/
theorem Step.append_right {u v : List (SimpleType α)} (h : Step u v) (w : List (SimpleType α)) :
    Step (u ++ w) (v ++ w) := by
  cases h with
  | contract u v a z =>
    simpa only [List.append_assoc, List.cons_append] using Step.contract u (v ++ w) a z
  | expand u v a z =>
    simpa only [List.append_assoc, List.cons_append] using Step.expand u (v ++ w) a z

/-- Multiplying on the left is monotone. -/
theorem Word.mul_le_mul_left {u v : Word α} (h : u ≤ v) (w : Word α) : w * u ≤ w * v :=
  Relation.ReflTransGen.lift (fun x : Word α => w * x)
    (fun _ _ hs => Step.append_left hs w) _ _ h

/-- Multiplying on the right is monotone. -/
theorem Word.mul_le_mul_right {u v : Word α} (h : u ≤ v) (w : Word α) : u * w ≤ v * w :=
  Relation.ReflTransGen.lift (fun x : Word α => x * w)
    (fun _ _ hs => Step.append_right hs w) _ _ h

/-- A contraction of two adjacent letters, inside any context. -/
theorem contract_le (u v : List (SimpleType α)) (a : α) (z : ℤ) :
    Word.of (u ++ ⟨a, z⟩ :: ⟨a, z + 1⟩ :: v) ≤ Word.of (u ++ v) :=
  (Step.contract u v a z).le

/-- An expansion of two adjacent letters, inside any context. -/
theorem expand_le (u v : List (SimpleType α)) (a : α) (z : ℤ) :
    Word.of (u ++ v) ≤ Word.of (u ++ ⟨a, z + 1⟩ :: ⟨a, z⟩ :: v) :=
  (Step.expand u v a z).le

/-! ### Reductions by counits only -/

/-- **A contraction step**: the paper's "application of a counit map" `eʳ` or `eˡ` (and their
iterates), inside a word. -/
inductive Contraction : List (SimpleType α) → List (SimpleType α) → Prop
  /-- Delete `a⁽ᶻ⁾ a⁽ᶻ⁺¹⁾` inside a word. -/
  | contract (u v : List (SimpleType α)) (a : α) (z : ℤ) :
      Contraction (u ++ ⟨a, z⟩ :: ⟨a, z + 1⟩ :: v) (u ++ v)

/-- **Reduction by counits** (Example 3.5, the paper's description of arrows): finitely many
contractions. -/
def Reduces (u v : List (SimpleType α)) : Prop := Relation.ReflTransGen Contraction u v

/-- A reduction by counits is an arrow of the free pregroup. -/
theorem Reduces.le {u v : List (SimpleType α)} (h : Reduces u v) : Word.of u ≤ Word.of v :=
  Relation.ReflTransGen.mono (r := Contraction) (fun _ _ hc => by
    cases hc
    exact Step.contract _ _ _ _) _ _ h

/-- Contractions shorten words, so a reduction never makes a word longer. -/
theorem Reduces.length_le {u v : List (SimpleType α)} (h : Reduces u v) :
    v.length ≤ u.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hc ih =>
    cases hc
    simp only [List.length_append, List.length_cons] at ih ⊢
    omega

/-! ### The toy grammar -/

/-- The basic types of the toy grammar: nouns `n` and sentences `s`. -/
inductive Basic
  /-- The noun type `n`. -/
  | n
  /-- The sentence type `s`. -/
  | s
  deriving DecidableEq

open Basic

/-- The noun type `n = n⁽⁰⁾`. -/
def noun : SimpleType Basic := ⟨n, 0⟩

/-- The right dual `nʳ = n⁽¹⁾`. -/
def nounR : SimpleType Basic := ⟨n, 1⟩

/-- The left dual `nˡ = n⁽⁻¹⁾`. -/
def nounL : SimpleType Basic := ⟨n, -1⟩

/-- The sentence type `s = s⁽⁰⁾`. -/
def sentence : SimpleType Basic := ⟨s, 0⟩

/-- The type of a transitive verb, `nʳ s nˡ`: it takes a noun on each side and gives a
sentence. -/
def transitiveVerb : List (SimpleType Basic) := [nounR, sentence, nounL]

/-- The type of an adjective, `n nˡ`: it takes a noun on the right and gives a noun. -/
def adjective : List (SimpleType Basic) := [noun, nounL]

/-- **"bananas are fruit" is a sentence** (Example 3.5). The concatenated type
`n · nʳ s nˡ · n` reduces to `s`, by `eʳ · 1 · 1` and then `1 · eˡ`. -/
theorem bananas_are_fruit_reduces :
    Reduces ([noun] ++ transitiveVerb ++ [noun]) [sentence] := by
  have step1 : Contraction ([noun] ++ transitiveVerb ++ [noun]) [sentence, nounL, noun] :=
    Contraction.contract [] [sentence, nounL, noun] n 0
  have step2 : Contraction [sentence, nounL, noun] [sentence] :=
    Contraction.contract [sentence] [] n (-1)
  exact (Relation.ReflTransGen.single step1).tail step2

/-- **"bananas are fruit" has type `s`** as an inequality of the free pregroup. -/
theorem bananas_are_fruit :
    Word.of ([noun] ++ transitiveVerb ++ [noun]) ≤ Word.of [sentence] :=
  bananas_are_fruit_reduces.le

/-- **"yellow banana" is a noun** (Example 3.5): `n nˡ · n` reduces to `n` by `1 · eˡ`. -/
theorem yellow_banana_reduces : Reduces (adjective ++ [noun]) [noun] :=
  Relation.ReflTransGen.single (Contraction.contract [noun] [] n (-1))

/-- "yellow banana" has type `n` as an inequality of the free pregroup. -/
theorem yellow_banana :
    Word.of (adjective ++ [noun]) ≤ Word.of [noun] :=
  yellow_banana_reduces.le

/-! ### Counits alone do not give every arrow -/

/-- **The unit `ηʳ : 1 → nʳ n` is an arrow** of the free pregroup: one expansion. -/
theorem one_le_rightDual_mul : (1 : Word Basic) ≤ Word.of [nounR, noun] :=
  expand_le [] [] n 0

/-- **No reduction by counits gives `1 → nʳ n`.** Contractions only shorten words, and the
empty word cannot grow. So the paper's description of arrows (Example 3.5) as reductions by
counit maps misses the units, which the paper uses itself in the closing remarks. -/
theorem not_reduces_nil_rightDual_mul : ¬ Reduces [] [nounR, noun] := fun h => by
  have := h.length_le
  simp at this

end FreePregroup
