import Mathlib.Logic.Function.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Order.Defs.Unbundled
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Finite.Sum

/-!
# Pushouts of sets

The pushout of two functions `f : L → X` and `g : L → Y` is the disjoint union `X ⊕ Y` with
`f l` glued to `g l` for every `l`. The paper builds the state space and the action space of a
glued MDP this way (equations (15) to (19) of Bakirtzis, Savvas, Topcu, arXiv 2208.13687). We
write it as a quotient and prove the three facts we need about it.

* `SetPushout.desc`: the universal property. A pair of functions that agree on `L` gives one
  function on the pushout.
* `SetPushout.ind`: every point comes from `X` or from `Y`.
* `SetPushout.inl_eq_inr_iff`: when `g` is injective, `X` and `Y` meet only along the glued
  points, and `SetPushout.inl_injective` says `X` embeds. This is the set-level core of
  Proposition 20.
-/

universe u

namespace LeanInterp.CompositionalRL

namespace SetPushout

variable {L X Y : Type u} (f : L → X) (g : L → Y)

/-- The gluing relation: `f l` on the left is glued to `g l` on the right. -/
def Rel : X ⊕ Y → X ⊕ Y → Prop := fun a b => ∃ l, a = Sum.inl (f l) ∧ b = Sum.inr (g l)

/-- **The pushout of sets** `X ∪_L Y`: the disjoint union with `f l` glued to `g l`. -/
def Po : Type u := Quot (Rel f g)

/-- The map from the left set into the pushout. -/
def inl (x : X) : Po f g := Quot.mk _ (Sum.inl x)

/-- The map from the right set into the pushout. -/
def inr (y : Y) : Po f g := Quot.mk _ (Sum.inr y)

/-- The two maps agree on glued points. -/
theorem glue (l : L) : inl f g (f l) = inr f g (g l) := Quot.sound ⟨l, rfl, rfl⟩

variable {f g}

/-- A pushout of finite sets is finite. -/
instance [Finite X] [Finite Y] : Finite (Po f g) := Quot.finite _

/-- **The universal property.** Functions `u : X → Z` and `v : Y → Z` that agree on `L` give a
function on the pushout. -/
def desc {Z : Sort*} (u : X → Z) (v : Y → Z) (h : ∀ l, u (f l) = v (g l)) : Po f g → Z :=
  Quot.lift (Sum.elim u v) (by
    rintro _ _ ⟨l, rfl, rfl⟩
    exact h l)

/-- The induced map restricts to the first map on the left inclusion. -/
@[simp] theorem desc_inl {Z : Sort*} (u : X → Z) (v : Y → Z) (h : ∀ l, u (f l) = v (g l))
    (x : X) : desc u v h (inl f g x) = u x := rfl

/-- The induced map restricts to the second map on the right inclusion. -/
@[simp] theorem desc_inr {Z : Sort*} (u : X → Z) (v : Y → Z) (h : ∀ l, u (f l) = v (g l))
    (y : Y) : desc u v h (inr f g y) = v y := rfl

/-- **Induction.** Every point of the pushout comes from `X` or from `Y`. -/
theorem ind {P : Po f g → Prop} (hl : ∀ x, P (inl f g x)) (hr : ∀ y, P (inr f g y))
    (p : Po f g) : P p :=
  Quot.ind (fun a => match a with | Sum.inl x => hl x | Sum.inr y => hr y) p

/-- Two functions out of the pushout agree when they agree on both pieces. -/
theorem funext_po {Z : Sort*} {k₁ k₂ : Po f g → Z} (hl : ∀ x, k₁ (inl f g x) = k₂ (inl f g x))
    (hr : ∀ y, k₁ (inr f g y) = k₂ (inr f g y)) : k₁ = k₂ :=
  funext (ind hl hr)

/-- The normal form of a point of `X ⊕ Y` when `g` is injective: a right point that is glued is
sent to its left partner. -/
noncomputable def normL (f : L → X) (g : L → Y) : X ⊕ Y → X ⊕ Y := by
  classical
  exact Sum.elim Sum.inl fun y => if h : ∃ l, g l = y then Sum.inl (f h.choose) else Sum.inr y

/-- The left normal form respects the gluing relation. -/
theorem normL_respects (hg : Function.Injective g) {a b : X ⊕ Y} (h : Rel f g a b) :
    normL f g a = normL f g b := by
  obtain ⟨l, rfl, rfl⟩ := h
  have hex : ∃ l', g l' = g l := ⟨l, rfl⟩
  have : hex.choose = l := hg hex.choose_spec
  simp only [normL, Sum.elim_inl, Sum.elim_inr, hex, ↓reduceDIte, this]

/-- When `g` is injective, a left point equals a right point exactly when they are glued. -/
theorem inl_eq_inr_iff (hg : Function.Injective g) (x : X) (y : Y) :
    inl f g x = inr f g y ↔ ∃ l, x = f l ∧ y = g l := by
  classical
  constructor
  · intro h
    have key : (Sum.inl x : X ⊕ Y) =
        if h : ∃ l, g l = y then Sum.inl (f h.choose) else Sum.inr y :=
      congrArg (Quot.lift (normL f g) fun _ _ => normL_respects hg) h
    by_cases hex : ∃ l, g l = y
    · simp only [hex, ↓reduceDIte] at key
      exact ⟨hex.choose, Sum.inl.inj key, hex.choose_spec.symm⟩
    · simp only [hex, ↓reduceDIte] at key
      exact absurd key (by simp)
  · rintro ⟨l, rfl, rfl⟩
    exact glue f g l

/-- When `g` is injective, the left inclusion `X → X ∪_L Y` is injective. -/
theorem inl_injective (hg : Function.Injective g) : Function.Injective (inl f g) := by
  intro x x' h
  have key : (Sum.inl x : X ⊕ Y) = Sum.inl x' :=
    congrArg (Quot.lift (normL f g) fun _ _ => normL_respects hg) h
  exact Sum.inl.inj key

/-- The normal form of a point of `X ⊕ Y` when `f` is injective: a left point that is glued is
sent to its right partner. -/
noncomputable def normR (f : L → X) (g : L → Y) : X ⊕ Y → X ⊕ Y := by
  classical
  exact Sum.elim (fun x => if h : ∃ l, f l = x then Sum.inr (g h.choose) else Sum.inl x) Sum.inr

/-- The right normal form respects the gluing relation. -/
theorem normR_respects (hf : Function.Injective f) {a b : X ⊕ Y} (h : Rel f g a b) :
    normR f g a = normR f g b := by
  obtain ⟨l, rfl, rfl⟩ := h
  have hex : ∃ l', f l' = f l := ⟨l, rfl⟩
  have : hex.choose = l := hf hex.choose_spec
  simp only [normR, Sum.elim_inl, Sum.elim_inr, hex, ↓reduceDIte, this]

/-- When `f` is injective, the right inclusion `Y → X ∪_L Y` is injective. -/
theorem inr_injective (hf : Function.Injective f) : Function.Injective (inr f g) := by
  intro y y' h
  have key : (Sum.inr y : X ⊕ Y) = Sum.inr y' :=
    congrArg (Quot.lift (normR f g) fun _ _ => normR_respects hf) h
  exact Sum.inr.inj key

end SetPushout

end LeanInterp.CompositionalRL
