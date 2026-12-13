import LeanInterp.AppliedCategoryTheory.FreePregroup

/-!
# The free pregroup is a pregroup (Example 3.5)

Bradley, *What is applied category theory?*, Example 3.5 introduces the free pregroup `Preg X`
on a set of basic types. The file `FreePregroup` builds its words and its order. Here we show
that the result is a pregroup in the sense of Section 3.2.

The order on words is only a preorder: different words can sit below each other, for example
`a aʳ a` and `a`. Identifying such words gives a partial order, Mathlib's antisymmetrization.
On it, concatenation is a monoid product, and the duals of a word reverse it and shift every
index: `(x₁ ⋯ xₖ)ˡ = xₖˡ ⋯ x₁ˡ` with `a⁽ᶻ⁾ˡ = a⁽ᶻ⁻¹⁾`, and the same for `ʳ` with `z + 1`.

Main declarations:

* `Word.leftDual`, `Word.rightDual`: the duals of a word.
* `Word.leftDual_mul_le`, `Word.le_mul_leftDual`, `Word.mul_rightDual_le`,
  `Word.le_rightDual_mul`: the four pregroup inequalities for words.
* `Free`: the free pregroup, words up to mutual inequality.
* `Free.instPregroup`: the free pregroup is a pregroup.
* `Free.bananas_are_fruit`: the reduction of Example 3.5 in the free pregroup.
-/

namespace FreePregroup

variable {α : Type*}

/-- Shift the dual index of a simple type by `k`. -/
def SimpleType.shift (k : ℤ) (x : SimpleType α) : SimpleType α := ⟨x.base, x.adj + k⟩

/-- **The left dual of a word**: reverse it and lower every index by one. -/
def Word.leftDual (w : Word α) : Word α :=
  ((w : List (SimpleType α)).map (SimpleType.shift (-1))).reverse

/-- **The right dual of a word**: reverse it and raise every index by one. -/
def Word.rightDual (w : Word α) : Word α :=
  ((w : List (SimpleType α)).map (SimpleType.shift 1)).reverse

/-- Mapping and reversing a concatenation of lists swaps the two parts. -/
theorem map_reverse_append (f : SimpleType α → SimpleType α) (u v : List (SimpleType α)) :
    ((u ++ v).map f).reverse = (v.map f).reverse ++ (u.map f).reverse := by
  simp

/-- Left duals reverse products of words. -/
theorem Word.leftDual_mul (u v : Word α) : (u * v).leftDual = v.leftDual * u.leftDual :=
  map_reverse_append _ u v

/-- Right duals reverse products of words. -/
theorem Word.rightDual_mul (u v : Word α) : (u * v).rightDual = v.rightDual * u.rightDual :=
  map_reverse_append _ u v

/-- The left dual of a one-letter word. -/
theorem Word.leftDual_single (a : α) (z : ℤ) :
    Word.leftDual (Word.of [⟨a, z⟩]) = Word.of [⟨a, z - 1⟩] := by
  change [SimpleType.mk a (z + -1)] = [SimpleType.mk a (z - 1)]
  rw [← sub_eq_add_neg]

/-- The right dual of a one-letter word. -/
theorem Word.rightDual_single (a : α) (z : ℤ) :
    Word.rightDual (Word.of [⟨a, z⟩]) = Word.of [⟨a, z + 1⟩] := rfl

/-- A word is the product of its first letter and the rest. -/
theorem Word.of_cons (x : SimpleType α) (t : List (SimpleType α)) :
    Word.of (x :: t) = Word.of [x] * Word.of t := rfl

/-- A two-letter word `a⁽ᶻ⁾ a⁽ᶻ⁺¹⁾` lies below `1`: a contraction. -/
theorem Word.contract_pair (a : α) (z : ℤ) :
    Word.of [⟨a, z⟩] * Word.of [⟨a, z + 1⟩] ≤ 1 :=
  contract_le [] [] a z

/-- A two-letter word `a⁽ᶻ⁺¹⁾ a⁽ᶻ⁾` lies above `1`: an expansion. -/
theorem Word.expand_pair (a : α) (z : ℤ) :
    1 ≤ Word.of [⟨a, z + 1⟩] * Word.of [⟨a, z⟩] :=
  expand_le [] [] a z

/-- Concatenation is monotone in both factors. -/
theorem Word.mul_le_mul' {a b c d : Word α} (h₁ : a ≤ b) (h₂ : c ≤ d) : a * c ≤ b * d :=
  (Word.mul_le_mul_right h₁ c).trans (Word.mul_le_mul_left h₂ b)

/-- Deleting a factor below `1` from the middle of a product lowers it. -/
theorem Word.mul_delete {x : Word α} (hx : x ≤ 1) (u v : Word α) : u * x * v ≤ u * v := by
  have h := Word.mul_le_mul_right (Word.mul_le_mul_left hx u) v
  rwa [mul_one] at h

/-- Inserting a factor above `1` into the middle of a product raises it. -/
theorem Word.mul_insert {x : Word α} (hx : 1 ≤ x) (u v : Word α) : u * v ≤ u * x * v := by
  have h := Word.mul_le_mul_right (Word.mul_le_mul_left hx u) v
  rwa [mul_one] at h

/-- Rewrite a simple type `⟨a, z⟩` as `⟨a, (z - 1) + 1⟩`, to match a contraction or an
expansion. -/
theorem Word.of_single_pred (a : α) (z : ℤ) : Word.of [⟨a, z⟩] = Word.of [⟨a, z - 1 + 1⟩] := by
  rw [sub_add_cancel]

/-- **The left counit for words**: `wˡ w ≤ 1`. -/
theorem Word.leftDual_mul_le (w : Word α) : w.leftDual * w ≤ 1 := by
  induction w using List.rec with
  | nil => exact le_rfl
  | cons x t ih =>
    obtain ⟨a, z⟩ := x
    rw [show (⟨a, z⟩ :: t : Word α) = Word.of [⟨a, z⟩] * Word.of t from rfl, Word.leftDual_mul,
      Word.leftDual_single]
    calc Word.leftDual (Word.of t) * Word.of [⟨a, z - 1⟩] * (Word.of [⟨a, z⟩] * Word.of t)
        = Word.leftDual (Word.of t) * (Word.of [⟨a, z - 1⟩] * Word.of [⟨a, z - 1 + 1⟩]) *
            Word.of t := by rw [← Word.of_single_pred]; simp only [mul_assoc]
      _ ≤ Word.leftDual (Word.of t) * Word.of t := Word.mul_delete (Word.contract_pair a _) _ _
      _ ≤ 1 := ih

/-- **The left unit for words**: `1 ≤ w wˡ`. -/
theorem Word.le_mul_leftDual (w : Word α) : 1 ≤ w * w.leftDual := by
  induction w using List.rec with
  | nil => exact le_rfl
  | cons x t ih =>
    obtain ⟨a, z⟩ := x
    rw [show (⟨a, z⟩ :: t : Word α) = Word.of [⟨a, z⟩] * Word.of t from rfl, Word.leftDual_mul,
      Word.leftDual_single]
    calc (1 : Word α) ≤ Word.of [⟨a, z - 1 + 1⟩] * Word.of [⟨a, z - 1⟩] := Word.expand_pair a _
      _ = Word.of [⟨a, z⟩] * Word.of [⟨a, z - 1⟩] := by rw [← Word.of_single_pred]
      _ ≤ Word.of [⟨a, z⟩] * (Word.of t * Word.leftDual (Word.of t)) * Word.of [⟨a, z - 1⟩] :=
          Word.mul_insert ih _ _
      _ = Word.of [⟨a, z⟩] * Word.of t * (Word.leftDual (Word.of t) * Word.of [⟨a, z - 1⟩]) := by
          simp only [mul_assoc]

/-- **The right counit for words**: `w wʳ ≤ 1`. -/
theorem Word.mul_rightDual_le (w : Word α) : w * w.rightDual ≤ 1 := by
  induction w using List.rec with
  | nil => exact le_rfl
  | cons x t ih =>
    obtain ⟨a, z⟩ := x
    rw [show (⟨a, z⟩ :: t : Word α) = Word.of [⟨a, z⟩] * Word.of t from rfl, Word.rightDual_mul,
      Word.rightDual_single]
    calc Word.of [⟨a, z⟩] * Word.of t * (Word.rightDual (Word.of t) * Word.of [⟨a, z + 1⟩])
        = Word.of [⟨a, z⟩] * (Word.of t * Word.rightDual (Word.of t)) * Word.of [⟨a, z + 1⟩] := by
          simp only [mul_assoc]
      _ ≤ Word.of [⟨a, z⟩] * Word.of [⟨a, z + 1⟩] := Word.mul_delete ih _ _
      _ ≤ 1 := Word.contract_pair a z

/-- **The right unit for words**: `1 ≤ wʳ w`. -/
theorem Word.le_rightDual_mul (w : Word α) : 1 ≤ w.rightDual * w := by
  induction w using List.rec with
  | nil => exact le_rfl
  | cons x t ih =>
    obtain ⟨a, z⟩ := x
    rw [show (⟨a, z⟩ :: t : Word α) = Word.of [⟨a, z⟩] * Word.of t from rfl, Word.rightDual_mul,
      Word.rightDual_single]
    calc (1 : Word α) ≤ Word.rightDual (Word.of t) * Word.of t := ih
      _ ≤ Word.rightDual (Word.of t) * (Word.of [⟨a, z + 1⟩] * Word.of [⟨a, z⟩]) * Word.of t :=
          Word.mul_insert (Word.expand_pair a z) _ _
      _ = Word.rightDual (Word.of t) * Word.of [⟨a, z + 1⟩] * (Word.of [⟨a, z⟩] * Word.of t) := by
          simp only [mul_assoc]

/-- A word with two marked adjacent letters, as a product. -/
theorem Word.of_append_pair (p q : List (SimpleType α)) (x y : SimpleType α) :
    Word.of (p ++ x :: y :: q) = Word.of p * (Word.of [x] * (Word.of [y] * Word.of q)) := rfl

/-- A word split in two, as a product. -/
theorem Word.of_append (p q : List (SimpleType α)) :
    Word.of (p ++ q) = Word.of p * Word.of q := rfl

/-- One step reverses under the left dual. -/
theorem Step.leftDual_le {u v : List (SimpleType α)} (h : Step u v) :
    Word.leftDual (Word.of v) ≤ Word.leftDual (Word.of u) := by
  cases h with
  | contract p q a z =>
    rw [Word.of_append_pair, Word.of_append]
    simp only [Word.leftDual_mul, Word.leftDual_single, add_sub_cancel_right]
    calc Word.leftDual (Word.of q) * Word.leftDual (Word.of p)
        ≤ Word.leftDual (Word.of q) * (Word.of [⟨a, z - 1 + 1⟩] * Word.of [⟨a, z - 1⟩]) *
            Word.leftDual (Word.of p) := Word.mul_insert (Word.expand_pair a _) _ _
      _ = Word.leftDual (Word.of q) * Word.of [⟨a, z⟩] * Word.of [⟨a, z - 1⟩] *
            Word.leftDual (Word.of p) := by rw [← Word.of_single_pred]; simp only [mul_assoc]
  | expand p q a z =>
    rw [Word.of_append_pair, Word.of_append]
    simp only [Word.leftDual_mul, Word.leftDual_single, add_sub_cancel_right]
    calc Word.leftDual (Word.of q) * Word.of [⟨a, z - 1⟩] * Word.of [⟨a, z⟩] *
          Word.leftDual (Word.of p)
        = Word.leftDual (Word.of q) * (Word.of [⟨a, z - 1⟩] * Word.of [⟨a, z - 1 + 1⟩]) *
            Word.leftDual (Word.of p) := by rw [← Word.of_single_pred]; simp only [mul_assoc]
      _ ≤ Word.leftDual (Word.of q) * Word.leftDual (Word.of p) :=
          Word.mul_delete (Word.contract_pair a _) _ _

/-- One step reverses under the right dual. -/
theorem Step.rightDual_le {u v : List (SimpleType α)} (h : Step u v) :
    Word.rightDual (Word.of v) ≤ Word.rightDual (Word.of u) := by
  cases h with
  | contract p q a z =>
    rw [Word.of_append_pair, Word.of_append]
    simp only [Word.rightDual_mul, Word.rightDual_single]
    calc Word.rightDual (Word.of q) * Word.rightDual (Word.of p)
        ≤ Word.rightDual (Word.of q) * (Word.of [⟨a, z + 1 + 1⟩] * Word.of [⟨a, z + 1⟩]) *
            Word.rightDual (Word.of p) := Word.mul_insert (Word.expand_pair a _) _ _
      _ = _ := by simp only [mul_assoc]
  | expand p q a z =>
    rw [Word.of_append_pair, Word.of_append]
    simp only [Word.rightDual_mul, Word.rightDual_single]
    calc Word.rightDual (Word.of q) * Word.of [⟨a, z + 1⟩] * Word.of [⟨a, z + 1 + 1⟩] *
          Word.rightDual (Word.of p)
        = Word.rightDual (Word.of q) * (Word.of [⟨a, z + 1⟩] * Word.of [⟨a, z + 1 + 1⟩]) *
            Word.rightDual (Word.of p) := by simp only [mul_assoc]
      _ ≤ Word.rightDual (Word.of q) * Word.rightDual (Word.of p) :=
          Word.mul_delete (Word.contract_pair a _) _ _

/-- The left dual of words reverses the order. -/
theorem Word.leftDual_antitone : Antitone (Word.leftDual : Word α → Word α) := fun _ _ h => by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (Step.leftDual_le hs).trans ih

/-- The right dual of words reverses the order. -/
theorem Word.rightDual_antitone : Antitone (Word.rightDual : Word α → Word α) := fun _ _ h => by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (Step.rightDual_le hs).trans ih

/-! ### The free pregroup -/

/-- **The free pregroup** `Preg α` (Example 3.5): words, with two words identified when each
lies below the other. -/
def Free (α : Type*) : Type _ := Antisymmetrization (Word α) (· ≤ ·)

namespace Free

/-- The class of a word in the free pregroup. -/
def mk : Word α → Free α := toAntisymmetrization (· ≤ ·)

/-- The free pregroup is partially ordered. -/
instance : PartialOrder (Free α) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (Word α) (· ≤ ·)))

/-- The order of the free pregroup is the order of words. -/
@[simp] theorem mk_le_mk {u v : Word α} : mk u ≤ mk v ↔ u ≤ v :=
  toAntisymmetrization_le_toAntisymmetrization_iff

/-- Two words have the same class exactly when each lies below the other. -/
theorem mk_eq_mk {u v : Word α} : mk u = mk v ↔ u ≤ v ∧ v ≤ u :=
  toAntisymmetrization_eq _ u v

/-- Every element of the free pregroup is the class of a word. -/
@[elab_as_elim]
theorem ind {p : Free α → Prop} (h : ∀ w, p (mk w)) (x : Free α) : p x :=
  Quotient.ind h x

/-- Concatenation, on classes. -/
instance : Mul (Free α) where
  mul := Quotient.map₂ (· * ·) fun _ _ h₁ _ _ h₂ =>
    ⟨Word.mul_le_mul' h₁.1 h₂.1, Word.mul_le_mul' h₁.2 h₂.2⟩

/-- The empty word, on classes. -/
instance : One (Free α) := ⟨mk 1⟩

/-- The product of classes is the class of the concatenation. -/
@[simp] theorem mk_mul (u v : Word α) : mk u * mk v = mk (u * v) := rfl

/-- The unit of the free pregroup is the class of the empty word. -/
theorem one_def : (1 : Free α) = mk 1 := rfl

/-- Concatenation makes the free pregroup a monoid. -/
instance : Monoid (Free α) where
  mul_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind
    simp only [mk_mul, mul_assoc]
  one_mul a := by
    induction a using ind
    simp only [one_def, mk_mul, one_mul]
  mul_one a := by
    induction a using ind
    simp only [one_def, mk_mul, mul_one]

/-- The left dual, on classes. -/
def leftDual : Free α → Free α :=
  Quotient.map Word.leftDual fun _ _ h => ⟨Word.leftDual_antitone h.2, Word.leftDual_antitone h.1⟩

/-- The right dual, on classes. -/
def rightDual : Free α → Free α :=
  Quotient.map Word.rightDual fun _ _ h =>
    ⟨Word.rightDual_antitone h.2, Word.rightDual_antitone h.1⟩

/-- The left dual of a class is the class of the left dual word. -/
@[simp] theorem leftDual_mk (w : Word α) : leftDual (mk w) = mk w.leftDual := rfl

/-- The right dual of a class is the class of the right dual word. -/
@[simp] theorem rightDual_mk (w : Word α) : rightDual (mk w) = mk w.rightDual := rfl

/-- **The free pregroup is a pregroup** (Example 3.5). -/
instance instPregroup : Pregroup (Free α) where
  mul_le_mul_left {p q} h a := by
    induction p using ind; induction q using ind; induction a using ind
    simp only [mk_mul, mk_le_mk] at h ⊢
    exact Word.mul_le_mul_left h _
  mul_le_mul_right {p q} h a := by
    induction p using ind; induction q using ind; induction a using ind
    simp only [mk_mul, mk_le_mk] at h ⊢
    exact Word.mul_le_mul_right h _
  leftDual := leftDual
  rightDual := rightDual
  leftDual_mul_le p := by
    induction p using ind
    simpa only [leftDual_mk, mk_mul, one_def, mk_le_mk] using Word.leftDual_mul_le _
  le_mul_leftDual p := by
    induction p using ind
    simpa only [leftDual_mk, mk_mul, one_def, mk_le_mk] using Word.le_mul_leftDual _
  mul_rightDual_le p := by
    induction p using ind
    simpa only [rightDual_mk, mk_mul, one_def, mk_le_mk] using Word.mul_rightDual_le _
  le_rightDual_mul p := by
    induction p using ind
    simpa only [rightDual_mk, mk_mul, one_def, mk_le_mk] using Word.le_rightDual_mul _

/-- **"bananas are fruit" in the free pregroup**: `n · nʳ s nˡ · n ≤ s`. -/
theorem bananas_are_fruit :
    mk (Word.of [noun]) * mk (Word.of transitiveVerb) * mk (Word.of [noun]) ≤
      mk (Word.of [sentence]) :=
  mk_le_mk.2 FreePregroup.bananas_are_fruit

end Free

end FreePregroup
