import LeanInterp.EnrichedLanguage.Closed

/-!
# Enriched copresheaves and the enriched Yoneda lemma (Sections 3.1 and 3.2)

Let `C` be a category enriched over `[0, 1]`. A **copresheaf** on `C` is a function
`f : C → [0, 1]` that respects the homs: `C(x, y) ≤ [f x, f y]` (Definition 6). Equivalently
`C(x, y) · f(x) ≤ f(y)`. Read `f(x)` as how much the object `x` "holds", and read the condition
as: moving along an arrow of weight `C(x, y)` cannot lose more than that factor.

The copresheaves form the **semantic category** `Ĉ`, again enriched over `[0, 1]`. Its hom is an
infimum over all objects (Lemma 2): `Ĉ(f, g) = inf_c [f c, g c]`.

Every object `x` gives the **representable copresheaf** `h^x = C(x, -)` (Lemma 3 and
Definition 7). The **enriched Yoneda lemma** says `Ĉ(h^x, f) = f(x)` (Theorem 1). Hence
`Ĉ(h^x, h^y) = C(y, x)` (Corollary 1), so `x ↦ h^x` is fully faithful from the opposite
category (Corollary 2). It is injective on objects when `C` is skeletal.

Main declarations:

* `EnrichedFunctor`: Definition 5.
* `Copresheaf`, `Copresheaf.ofMulLe`: Definition 6.
* `funHom`, `semanticCategory`: Lemma 2 and Definition 8.
* `representable`: Lemma 3 and Definition 7, and its formula, Equation 12.
* `funHom_representable`: Theorem 1. `yoneda_hom`: Corollary 1. `yonedaFunctor`: Corollary 2.
* `representable_injective`: the embedding is injective on objects when `C` is skeletal.
-/

noncomputable section

open scoped unitInterval
open TextMagnitude (VCategory)

namespace EnrichedLanguage

variable {Obj : Type*}

/-! ### Enriched functors (Definition 5) -/

/-- **An enriched functor** (Definition 5). A function `F : C → D` with
`C(x, y) ≤ D(F x, F y)` for all objects. -/
structure EnrichedFunctor {V : Type*} [CommMonoid V] [Preorder V] [IsOrderedMonoid V]
    {Obj' : Type*} (C : VCategory V Obj) (D : VCategory V Obj') where
  /-- The map on objects. -/
  obj : Obj → Obj'
  /-- Equation 9: `C(x, y) ≤ D(F x, F y)`. -/
  map_le : ∀ x y, C.hom x y ≤ D.hom (obj x) (obj y)

/-! ### The hom between functions into `[0, 1]` (Lemma 2) -/

/-- **The hom object `Ĉ(f, g) = inf_c [f c, g c]`** (Lemma 2, Equation 11). It makes sense for
any two functions `Obj → [0, 1]`. On copresheaves it is the hom of the semantic category. It
is the largest `a` with `a · f(c) ≤ g(c)` for every `c`. -/
def funHom (f g : Obj → I) : I := ⨅ c, ihom (f c) (g c)

/-- `a ≤ Ĉ(f, g)` exactly when `a · f(c) ≤ g(c)` for every `c`. -/
theorem le_funHom_iff {f g : Obj → I} {a : I} : a ≤ funHom f g ↔ ∀ c, a * f c ≤ g c := by
  simp only [funHom, le_iInf_iff, mul_le_iff_le_ihom]

/-- Modus ponens for the hom: `Ĉ(f, g) · f(c) ≤ g(c)`. -/
theorem funHom_mul_le (f g : Obj → I) (c : Obj) : funHom f g * f c ≤ g c :=
  le_funHom_iff.1 le_rfl c

/-- `Ĉ(f, f) = 1`. -/
@[simp] theorem funHom_self (f : Obj → I) : funHom f f = 1 :=
  le_antisymm (unitInterval.le_one _) (le_funHom_iff.2 fun c => by rw [one_mul])

/-- Composition: `Ĉ(g, h) · Ĉ(f, g) ≤ Ĉ(f, h)`. -/
theorem funHom_comp_le (f g h : Obj → I) : funHom g h * funHom f g ≤ funHom f h :=
  le_funHom_iff.2 fun c => by
    rw [mul_assoc]
    exact (mul_le_mul_right (funHom_mul_le f g c) _).trans (funHom_mul_le g h c)

/-- `Ĉ(f, g) = 1` exactly when `f ≤ g` pointwise. -/
theorem funHom_eq_one_iff {f g : Obj → I} : funHom f g = 1 ↔ f ≤ g := by
  constructor
  · intro h c
    have := le_funHom_iff.1 h.ge c
    rwa [one_mul] at this
  · intro h
    exact le_antisymm (unitInterval.le_one _) (le_funHom_iff.2 fun c => by rw [one_mul]; exact h c)

/-- Two `[0, 1]`-categories on the same objects with the same homs are equal. The other fields
are proofs. -/
theorem VCategory_ext {C D : VCategory I Obj} (h : ∀ x y, C.hom x y = D.hom x y) : C = D := by
  cases C
  cases D
  congr
  exact funext fun x => funext (h x)

/-! ### Copresheaves (Definition 6) -/

/-- **A copresheaf** on a `[0, 1]`-category `C` (Definition 6): a function `f : C → [0, 1]`
with `C(x, y) ≤ [f x, f y]`. -/
structure Copresheaf (C : VCategory I Obj) where
  /-- The values `f(x)`. -/
  toFun : Obj → I
  /-- Definition 6: `C(x, y) ≤ [f x, f y]`. -/
  hom_le : ∀ x y, C.hom x y ≤ ihom (toFun x) (toFun y)

namespace Copresheaf

variable {C : VCategory I Obj}

instance : CoeFun (Copresheaf C) (fun _ => Obj → I) := ⟨toFun⟩

/-- Two copresheaves with the same values are equal. -/
@[ext] theorem ext {f g : Copresheaf C} (h : ∀ c, f c = g c) : f = g := by
  cases f; cases g; congr; exact funext h

/-- The form of Definition 6 used in the proofs: `C(x, y) · f(x) ≤ f(y)`. -/
theorem mul_le (f : Copresheaf C) (x y : Obj) : C.hom x y * f x ≤ f y :=
  mul_le_iff_le_ihom.2 (f.hom_le x y)

/-- Build a copresheaf from the product form `C(x, y) · f(x) ≤ f(y)`. -/
def ofMulLe (f : Obj → I) (h : ∀ x y, C.hom x y * f x ≤ f y) : Copresheaf C :=
  ⟨f, fun x y => mul_le_iff_le_ihom.1 (h x y)⟩

end Copresheaf

/-- **The semantic category `Ĉ`** (Lemma 2 and Definition 8). Its objects are copresheaves and
its hom is `Ĉ(f, g) = inf_c [f c, g c]`. Identities and composition are the two facts
`funHom_self` and `funHom_comp_le`. -/
def semanticCategory (C : VCategory I Obj) : VCategory I (Copresheaf C) where
  hom f g := funHom f g
  one_le_hom_self f := (funHom_self f).ge
  hom_mul_hom_le f g h := funHom_comp_le f g h

/-! ### Representable copresheaves (Lemma 3, Definition 7) -/

/-- **Lemma 3 and Definition 7.** The function `h^x = C(x, -)` is a copresheaf: the **copresheaf
represented by `x`**. This is the meaning of the text `x`. -/
def representable (C : VCategory I Obj) (x : Obj) : Copresheaf C :=
  Copresheaf.ofMulLe (C.hom x) fun c d => by
    exact C.hom_mul_hom_le x c d

/-- Equation 12: the value of `h^x` at `c` is `C(x, c)`. -/
@[simp] theorem representable_apply (C : VCategory I Obj) (x c : Obj) :
    representable C x c = C.hom x c := rfl

/-! ### The Yoneda lemma (Section 3.1) -/

/-- Self-homs equal `1`: `C(x, x) = 1`. -/
theorem VCategory_hom_self (C : VCategory I Obj) (x : Obj) : C.hom x x = 1 :=
  le_antisymm (unitInterval.le_one _) (C.one_le_hom_self x)

/-- **Theorem 1, the enriched Yoneda lemma.** `Ĉ(h^x, f) = f(x)` for every copresheaf `f`. -/
theorem funHom_representable (C : VCategory I Obj) (x : Obj) (f : Copresheaf C) :
    funHom (representable C x) f = f x := by
  refine le_antisymm ?_ ?_
  · refine (iInf_le (fun c => ihom (C.hom x c) (f c)) x).trans ?_
    simp [VCategory_hom_self]
  · exact le_funHom_iff.2 fun c => by rw [mul_comm]; exact f.mul_le x c

/-- **Corollary 1.** `Ĉ(h^x, h^y) = C(y, x)`: the hom between representables is the original
hom, reversed. -/
theorem yoneda_hom (C : VCategory I Obj) (x y : Obj) :
    funHom (representable C x) (representable C y) = C.hom y x :=
  funHom_representable C x (representable C y)

/-- **The opposite category** `C^op(x, y) = C(y, x)`, used in Corollary 2. -/
def opCategory (C : VCategory I Obj) : VCategory I Obj where
  hom x y := C.hom y x
  one_le_hom_self x := C.one_le_hom_self x
  hom_mul_hom_le x y z := by
    rw [mul_comm]
    exact C.hom_mul_hom_le z y x

/-- **Corollary 2.** The assignment `x ↦ h^x` is an enriched functor from the opposite of `C`
into `Ĉ`. -/
def yonedaFunctor (C : VCategory I Obj) :
    EnrichedFunctor (opCategory C) (semanticCategory C) where
  obj := representable C
  map_le x y := (yoneda_hom C x y).symm.le

/-- **Corollary 2, full faithfulness.** The Yoneda functor loses nothing: the hom of `Ĉ`
between representables equals the hom of `C^op`. -/
theorem yoneda_fullyFaithful (C : VCategory I Obj) (x y : Obj) :
    (semanticCategory C).hom (representable C x) (representable C y) = C.hom y x :=
  yoneda_hom C x y

/-- A `[0, 1]`-category is **skeletal** when objects with `C(x, y) = C(y, x) = 1` are equal. -/
def IsSkeletal (C : VCategory I Obj) : Prop :=
  ∀ x y, C.hom x y = 1 → C.hom y x = 1 → x = y

/-- **The Yoneda embedding is injective on objects when `C` is skeletal.** The paper calls it a
"faithful embedding" (Section 3.2). -/
theorem representable_injective {C : VCategory I Obj} (hC : IsSkeletal C) :
    Function.Injective (representable C) := fun x y h => by
  refine hC x y ?_ ?_
  · rw [← VCategory_hom_self C y, ← representable_apply C y y, ← h]
    rfl
  · rw [← VCategory_hom_self C x, ← representable_apply C x x, h]
    rfl

/-- Two copresheaves are equal exactly when each has a hom of `1` to the other. -/
theorem Copresheaf.eq_iff_hom_eq_one {C : VCategory I Obj} (f g : Copresheaf C) :
    f = g ↔ funHom f g = 1 ∧ funHom g f = 1 := by
  rw [funHom_eq_one_iff, funHom_eq_one_iff]
  exact ⟨fun h => h ▸ ⟨le_rfl, le_rfl⟩,
    fun h => Copresheaf.ext fun c => le_antisymm (h.1 c) (h.2 c)⟩

end EnrichedLanguage
