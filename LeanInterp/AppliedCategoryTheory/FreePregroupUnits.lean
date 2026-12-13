import LeanInterp.AppliedCategoryTheory.FreePregroupAlgebra
import LeanInterp.AppliedCategoryTheory.MonotoneMaps

/-!
# Evaluating free pregroup words, and the unit of the free pregroup

Bradley, *What is applied category theory?*, Examples 3.4 and 3.5. A choice of an element
`g a` of a pregroup `Q` for every basic type `a` evaluates every word: send `a⁽ᶻ⁾` to the
`z`-th iterated dual of `g a` and multiply. The evaluation is monotone and multiplicative
(`evalWord_mono`, `evalWord_mul`), so it descends to the free pregroup (`Free.lift`).
A monotone monoid map between pregroups automatically preserves both duals
(`Pregroup.map_leftDual`, `Pregroup.map_rightDual`).

We use this to show that **only the empty word is equivalent to the empty word**
(`Word.eq_nil_of_equiv_one`). Evaluate in the pregroup of Example 3.4, sending every basic type
to `f m = 2 ⌊m / 2⌋`. This map is neither injective nor surjective, and both properties pass to
its duals (`MonoUnbounded.not_surjective_leftDual` and the three companions). So every letter
evaluates to a map that is not surjective. A word equivalent to `1` evaluates to the identity,
whose first factor must then be surjective. Hence the word has no letters.

Consequently a product of classes in the free pregroup equals `1` only when both factors do
(`Free.eq_one_of_mul_eq_one`). The file `PrellerZero` uses this to build a strong monoidal
functor that sends every basic type to the zero space.

Main declarations:

* `Pregroup.map_leftDual`, `Pregroup.map_rightDual`: monotone monoid maps preserve duals.
* `iterDual`, `iterDual_succ`: iterated duals in a pregroup.
* `evalWord`, `evalWord_mul`, `evalWord_mono`, `Free.lift`: evaluation of words.
* `MonoUnbounded.floorEven`: the map `m ↦ 2 ⌊m / 2⌋`.
* `Word.eq_nil_of_equiv_one`, `Free.eq_one_of_mul_eq_one`: the unit is indecomposable.
-/

namespace Pregroup

variable {P Q : Type*} [Pregroup P] [Pregroup Q]

/-- **Monotone monoid maps preserve left duals.** The image of `pˡ` satisfies the two
inequalities that characterize `(h p)ˡ`. -/
theorem map_leftDual (h : P →* Q) (hm : Monotone h) (p : P) : h (pˡ) = (h p)ˡ := by
  refine eq_leftDual ?_ ?_
  · rw [← map_mul, ← h.map_one]
    exact hm (leftDual_mul_le p)
  · rw [← map_mul, ← h.map_one]
    exact hm (le_mul_leftDual p)

/-- **Monotone monoid maps preserve right duals.** -/
theorem map_rightDual (h : P →* Q) (hm : Monotone h) (p : P) : h (pʳ) = (h p)ʳ := by
  refine eq_rightDual ?_ ?_
  · rw [← map_mul, ← h.map_one]
    exact hm (mul_rightDual_le p)
  · rw [← map_mul, ← h.map_one]
    exact hm (le_rightDual_mul p)

end Pregroup

namespace FreePregroup

open Pregroup

variable {α Q : Type*} [Pregroup Q]

/-- **The `z`-th iterated dual** of `q`: `q⁽⁰⁾ = q`, `q⁽ⁿ⁾ = qʳ⋯ʳ` (`n` times) and
`q⁽⁻ⁿ⁾ = qˡ⋯ˡ`. -/
def iterDual (q : Q) : ℤ → Q
  | (n : ℕ) => rightDual^[n] q
  | Int.negSucc n => leftDual^[n + 1] q

/-- Raising the index by one takes the right dual: `q⁽ᶻ⁺¹⁾ = (q⁽ᶻ⁾)ʳ`. -/
theorem iterDual_succ (q : Q) (z : ℤ) : iterDual q (z + 1) = (iterDual q z)ʳ := by
  rcases z with n | n
  · change rightDual^[n + 1] q = (rightDual^[n] q)ʳ
    exact Function.iterate_succ_apply' _ _ _
  · rcases n with _ | n
    · change q = (leftDual^[1] q)ʳ
      simp
    · have hz : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [hz]
      change leftDual^[n + 1] q = (leftDual^[n + 1 + 1] q)ʳ
      rw [Function.iterate_succ_apply' leftDual (n + 1), rightDual_leftDual]

/-- **Evaluate a word** in a pregroup, given an element `g a` for every basic type `a`:
`a⁽ᶻ⁾ ↦ (g a)⁽ᶻ⁾`, and products of letters to products. -/
def evalWord (g : α → Q) (w : Word α) : Q :=
  ((w : List (SimpleType α)).map fun x => iterDual (g x.base) x.adj).prod

/-- Mapping a concatenation and multiplying gives the product of the two parts. -/
theorem map_prod_append (f : SimpleType α → Q) (u v : List (SimpleType α)) :
    ((u ++ v).map f).prod = (u.map f).prod * (v.map f).prod := by
  simp

/-- Evaluation turns concatenation into multiplication. -/
theorem evalWord_mul (g : α → Q) (u v : Word α) :
    evalWord g (u * v) = evalWord g u * evalWord g v :=
  map_prod_append _ u v

/-- Evaluation sends the empty word to `1`. -/
theorem evalWord_one (g : α → Q) : evalWord g 1 = 1 := rfl

/-- Evaluation of a one-letter word. -/
theorem evalWord_single (g : α → Q) (x : SimpleType α) :
    evalWord g (Word.of [x]) = iterDual (g x.base) x.adj := by
  simp [evalWord, Word.of]

/-- **Evaluation is monotone.** A contraction `a⁽ᶻ⁾ a⁽ᶻ⁺¹⁾ → 1` becomes the counit
`q qʳ ≤ 1` with `q = (g a)⁽ᶻ⁾`, and an expansion becomes the unit `1 ≤ qʳ q`. -/
theorem evalWord_mono (g : α → Q) : Monotone (evalWord g) := fun _ _ h => by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    refine ih.trans ?_
    cases hs with
    | contract p q a z =>
      change evalWord g (Word.of (p ++ _ :: _ :: q)) ≤ evalWord g (Word.of (p ++ q))
      rw [Word.of_append_pair, Word.of_append]
      simp only [evalWord_mul, evalWord_single, iterDual_succ]
      rw [← mul_assoc (iterDual (g a) z)]
      have h := mul_le_mul_delete (mul_rightDual_le (iterDual (g a) z)) (evalWord g (Word.of p))
        (evalWord g (Word.of q))
      simpa only [mul_assoc] using h
    | expand p q a z =>
      change evalWord g (Word.of (p ++ q)) ≤ evalWord g (Word.of (p ++ _ :: _ :: q))
      rw [Word.of_append_pair, Word.of_append]
      simp only [evalWord_mul, evalWord_single, iterDual_succ]
      rw [← mul_assoc ((iterDual (g a) z)ʳ)]
      have h := mul_le_mul_insert (le_rightDual_mul (iterDual (g a) z)) (evalWord g (Word.of p))
        (evalWord g (Word.of q))
      simpa only [mul_assoc] using h

/-- **The evaluation of the free pregroup** in a pregroup `Q`: a monotone monoid map from
`Preg α` to `Q` sending each basic type `a` to `g a`. By `Pregroup.map_leftDual` it also
preserves duals. -/
def Free.lift (g : α → Q) : Free α →* Q where
  toFun := Quotient.lift (evalWord g) fun _ _ h => le_antisymm (evalWord_mono g h.1)
    (evalWord_mono g h.2)
  map_one' := rfl
  map_mul' a b := by
    induction a using Free.ind; induction b using Free.ind
    exact evalWord_mul g _ _

/-- The evaluation of a class is the evaluation of any word in it. -/
@[simp] theorem Free.lift_mk (g : α → Q) (w : Word α) : Free.lift g (Free.mk w) = evalWord g w :=
  rfl

/-- The evaluation of the free pregroup is monotone. -/
theorem Free.lift_mono (g : α → Q) : Monotone (Free.lift g) := fun a b h => by
  induction a using Free.ind; induction b using Free.ind
  exact evalWord_mono g (Free.mk_le_mk.1 h)

/-- The evaluation sends a basic type to its chosen element. -/
theorem Free.lift_basic (g : α → Q) (a : α) : Free.lift g (Free.mk (Word.of [⟨a, 0⟩])) = g a := by
  simp [evalWord_single, iterDual]

end FreePregroup

namespace MonoUnbounded

open Pregroup

/-- **A non-surjective map has a non-injective left dual.** If `v` is not a value of `g`, then
`gˡ v = gˡ (g (gˡ v))` while `v ≠ g (gˡ v)`. -/
theorem not_injective_leftDual {g : MonoUnbounded} (hg : ¬ Function.Surjective g) :
    ¬ Function.Injective (gˡ : MonoUnbounded) := by
  intro hinj
  obtain ⟨v, hv⟩ := not_forall.1 hg
  set m := g.lowerAdjoint v
  have hle : v ≤ g m := g.gc_lowerAdjoint.le_u_l v
  have h1 : g.lowerAdjoint (g m) ≤ m := g.gc_lowerAdjoint.l_u_le m
  have h2 : m ≤ g.lowerAdjoint (g m) := g.gc_lowerAdjoint.monotone_l hle
  have heq : g.lowerAdjoint v = g.lowerAdjoint (g m) := le_antisymm h2 h1
  exact hv ⟨m, (hinj heq).symm⟩

/-- **A non-injective map has a non-surjective left dual.** If `g a = g b` with `a < b`, then
`b` is not a value of `gˡ`. -/
theorem not_surjective_leftDual {g : MonoUnbounded} (hg : ¬ Function.Injective g) :
    ¬ Function.Surjective (gˡ : MonoUnbounded) := by
  intro hsurj
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, g a = g b ∧ a < b := by
    simp only [Function.Injective, not_forall] at hg
    obtain ⟨a, b, hab, hne⟩ := hg
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, hab, h⟩
    · exact ⟨b, a, hab.symm, h⟩
  obtain ⟨n, hn⟩ := hsurj b
  change g.lowerAdjoint n = b at hn
  have h1 : n ≤ g b := (g.gc_lowerAdjoint n b).1 hn.le
  have h2 : g.lowerAdjoint n ≤ a := (g.gc_lowerAdjoint n a).2 (hab ▸ h1)
  omega

/-- **A non-surjective map has a non-injective right dual.** -/
theorem not_injective_rightDual {g : MonoUnbounded} (hg : ¬ Function.Surjective g) :
    ¬ Function.Injective (gʳ : MonoUnbounded) := by
  intro hinj
  obtain ⟨v, hv⟩ := not_forall.1 hg
  set m := g.upperAdjoint v
  have hle : g m ≤ v := g.gc_upperAdjoint.l_u_le v
  have h1 : m ≤ g.upperAdjoint (g m) := g.gc_upperAdjoint.le_u_l m
  have h2 : g.upperAdjoint (g m) ≤ m := g.gc_upperAdjoint.monotone_u hle
  have heq : g.upperAdjoint (g m) = g.upperAdjoint v := le_antisymm h2 h1
  exact hv ⟨m, hinj heq⟩

/-- **A non-injective map has a non-surjective right dual.** -/
theorem not_surjective_rightDual {g : MonoUnbounded} (hg : ¬ Function.Injective g) :
    ¬ Function.Surjective (gʳ : MonoUnbounded) := by
  intro hsurj
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, g a = g b ∧ a < b := by
    simp only [Function.Injective, not_forall] at hg
    obtain ⟨a, b, hab, hne⟩ := hg
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, hab, h⟩
    · exact ⟨b, a, hab.symm, h⟩
  obtain ⟨n, hn⟩ := hsurj a
  change g.upperAdjoint n = a at hn
  have h1 : g a ≤ n := (g.gc_upperAdjoint a n).2 hn.ge
  have h2 : b ≤ g.upperAdjoint n := (g.gc_upperAdjoint b n).1 (hab ▸ h1)
  omega

/-- A map that is neither injective nor surjective. -/
def Wild (g : MonoUnbounded) : Prop := ¬ Function.Injective g ∧ ¬ Function.Surjective g

/-- Both duals of a wild map are wild. -/
theorem Wild.duals {g : MonoUnbounded} (hg : Wild g) : Wild (gˡ) ∧ Wild (gʳ) :=
  ⟨⟨not_injective_leftDual hg.2, not_surjective_leftDual hg.1⟩,
    ⟨not_injective_rightDual hg.2, not_surjective_rightDual hg.1⟩⟩

/-- Every iterated dual of a wild map is wild. -/
theorem Wild.iterDual {g : MonoUnbounded} (hg : Wild g) (z : ℤ) :
    Wild (FreePregroup.iterDual g z) := by
  rcases z with n | n
  · change Wild (rightDual^[n] g)
    induction n with
    | zero => exact hg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.duals.2
  · change Wild (leftDual^[n + 1] g)
    induction n with
    | zero => exact hg.duals.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.duals.1

/-- **The map `m ↦ 2 ⌊m / 2⌋`**: monotone and unbounded, with every value taken twice and no
odd value taken. -/
def floorEven : MonoUnbounded where
  toFun m := 2 * (m / 2)
  monotone' a b h := by
    change 2 * (a / 2) ≤ 2 * (b / 2)
    omega
  unbounded_above n := ⟨max n 0 + 1, by omega⟩
  unbounded_below n := ⟨min n 0 - 1, by omega⟩

/-- `m ↦ 2 ⌊m / 2⌋` is neither injective (`0` and `1` collide) nor surjective (`1` is
missed). -/
theorem floorEven_wild : Wild floorEven := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : (0 : ℤ) = 1 := h (show 2 * ((0 : ℤ) / 2) = 2 * (1 / 2) by norm_num)
    omega
  · obtain ⟨m, hm⟩ := h 1
    change 2 * (m / 2) = 1 at hm
    omega

end MonoUnbounded

namespace FreePregroup

open MonoUnbounded

variable {α : Type*}

/-- A product of maps that equals the identity has a surjective first factor. -/
theorem surjective_of_mul_eq_one {f g : MonoUnbounded} (h : f * g = 1) :
    Function.Surjective f := fun n => ⟨g n, congrArg (fun k : MonoUnbounded => k n) h⟩

/-- **Only the empty word is equivalent to the empty word.** If `w ≤ 1` and `1 ≤ w`, then `w`
has no letters. Evaluate in Example 3.4 with every basic type sent to `m ↦ 2 ⌊m / 2⌋`. -/
theorem Word.eq_nil_of_equiv_one {w : Word α} (h₁ : w ≤ 1) (h₂ : 1 ≤ w) :
    (w : List (SimpleType α)) = [] := by
  have heval : evalWord (fun _ => floorEven) w = 1 :=
    le_antisymm (evalWord_mono _ h₁) (evalWord_mono _ h₂)
  cases hw : (w : List (SimpleType α)) with
  | nil => rfl
  | cons x t =>
    exfalso
    have hsplit : w = Word.of [x] * Word.of t := hw
    rw [hsplit, evalWord_mul, evalWord_single] at heval
    exact (floorEven_wild.iterDual x.adj).2 (surjective_of_mul_eq_one heval)

/-- **The unit of the free pregroup does not split**: `u v = 1` forces `u = 1`. -/
theorem Free.eq_one_of_mul_eq_one {u v : Free α} (h : u * v = 1) : u = 1 := by
  induction u using Free.ind with
  | h u =>
  induction v using Free.ind with
  | h v =>
  rw [Free.mk_mul, Free.one_def, Free.mk_eq_mk] at h
  have hnil := Word.eq_nil_of_equiv_one h.1 h.2
  have hu : (u : List (SimpleType α)) = [] := List.append_eq_nil_iff.1 hnil |>.1
  rw [Free.one_def]
  exact congrArg Free.mk hu

/-- `u v = 1` forces `v = 1` as well. -/
theorem Free.eq_one_of_mul_eq_one' {u v : Free α} (h : u * v = 1) : v = 1 := by
  rw [Free.eq_one_of_mul_eq_one h, one_mul] at h
  exact h

end FreePregroup
