import Mathlib

/-!
# Learners (Fong, Spivak and Tuyéras, *Backprop as Functor*, Section II)

A **learner** from `A` to `B` is a supervised learning algorithm that learns functions `A → B`.
It consists of a space of parameters `P`, an *implementation* that turns a parameter into a
function `A → B`, an *update rule* that moves the parameter after seeing one training example
`(a, b)`, and a *request* that tells an earlier learner which input would have been better.
The request is what lets learners compose: the second learner of a pair asks the first learner
for a better intermediate value, and the first learner trains on that.

This file defines learners on plain types, together with the operations of the paper on
representatives:

* `Learner`: the four components (Definition II.1).
* `Learner.comp`: composition in series (Section II a). `Learner.id`: identity (Section II b).
* `Learner.tensor`: composition in parallel (Section II c).
* `Learner.ofEquiv`: the learner of a bijection. The braiding of Section II d is the case of the
  swap of a product.
* `Learner.Equiv`: two learners are equivalent when a bijection of parameter spaces matches
  all three components (the equivalence of Section II, before Proposition II.4).

The next files turn the equivalence classes into the symmetric monoidal category `Learn`
(Proposition II.4).
-/

universe u

namespace LeanInterp.GradientLearning

/-- **Learner** from `A` to `B` (Definition II.1 of Fong, Spivak and Tuyéras). -/
structure Learner (A B : Type u) where
  /-- The parameter space `P`. -/
  Param : Type u
  /-- The implementation `I : P × A → B`: each parameter gives a function `A → B`. -/
  implement : Param → A → B
  /-- The update `U : P × A × B → P`: the learning step on one training example `(a, b)`. -/
  update : Param → A → B → Param
  /-- The request `r : P × A × B → A`: the input that the learner wishes it had been given,
  sent to the learner upstream. -/
  request : Param → A → B → A

/-- A product of one-point sets is a one-point set. It is used in `LearnCategory.lean` to show
that the unit learner has one parameter, up to equivalence. -/
instance uniqueProd {α β : Type u} [Unique α] [Unique β] : Unique (α × β) where
  default := (default, default)
  uniq _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

namespace Learner

variable {A B C D : Type u}

/-- **Identity learner** on `A` (Section II b): no parameters, the identity function, and the
request returns the training output unchanged. -/
abbrev id (A : Type u) : Learner A A where
  Param := PUnit
  implement := fun _ a ↦ a
  update := fun _ _ _ ↦ PUnit.unit
  request := fun _ _ b ↦ b

/-- **Composite learner** (Section II a). The parameters are the pair of both parameter spaces.
The second learner asks the first for a better intermediate value `request`, and the first
learner updates on that value. -/
abbrev comp (L : Learner A B) (M : Learner B C) : Learner A C where
  Param := L.Param × M.Param
  implement := fun p a ↦ M.implement p.2 (L.implement p.1 a)
  update := fun p a c ↦
    (L.update p.1 a (M.request p.2 (L.implement p.1 a) c),
      M.update p.2 (L.implement p.1 a) c)
  request := fun p a c ↦ L.request p.1 a (M.request p.2 (L.implement p.1 a) c)

/-- **Parallel composite** of learners (Section II c): the two learners run side by side. -/
abbrev tensor (L : Learner A B) (M : Learner C D) : Learner (A × C) (B × D) where
  Param := L.Param × M.Param
  implement := fun p x ↦ (L.implement p.1 x.1, M.implement p.2 x.2)
  update := fun p x y ↦ (L.update p.1 x.1 y.1, M.update p.2 x.2 y.2)
  request := fun p x y ↦ (L.request p.1 x.1 y.1, M.request p.2 x.2 y.2)

/-- **Learner of a bijection** `e : A ≃ B`: no parameters, implementation `e`, and the request
pulls the training output back along `e`. The identity learner is the case `e = Equiv.refl`.
The braiding of Section II d is the case of `Equiv.prodComm`. -/
abbrev ofEquiv (e : A ≃ B) : Learner A B where
  Param := PUnit
  implement := fun _ a ↦ e a
  update := fun _ _ _ ↦ PUnit.unit
  request := fun _ _ b ↦ e.symm b

/-- **Equivalence of learners** (Section II, before Proposition II.4). A bijection `f` of
parameter spaces matches the implementations, sends the update to the update, and matches the
requests. Learners that differ only by a renaming of parameters are equivalent. -/
def Equiv (L M : Learner A B) : Prop :=
  ∃ f : L.Param ≃ M.Param,
    (∀ p a, M.implement (f p) a = L.implement p a) ∧
    (∀ p a b, M.update (f p) a b = f (L.update p a b)) ∧
    ∀ p a b, M.request (f p) a b = L.request p a b

/-- Every learner is equivalent to itself, by the identity bijection. -/
theorem Equiv.refl (L : Learner A B) : L.Equiv L :=
  ⟨_root_.Equiv.refl _, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Equivalence of learners is symmetric: invert the bijection of parameters. -/
theorem Equiv.symm {L M : Learner A B} (h : L.Equiv M) : M.Equiv L := by
  obtain ⟨f, hI, hU, hr⟩ := h
  refine ⟨f.symm, fun p a ↦ ?_, fun p a b ↦ ?_, fun p a b ↦ ?_⟩
  · simpa using (hI (f.symm p) a).symm
  · apply f.injective
    simpa using (hU (f.symm p) a b).symm
  · simpa using (hr (f.symm p) a b).symm

/-- Equivalence of learners is transitive: compose the bijections of parameters. -/
theorem Equiv.trans {L M N : Learner A B} (h₁ : L.Equiv M) (h₂ : M.Equiv N) : L.Equiv N := by
  obtain ⟨f, hI, hU, hr⟩ := h₁
  obtain ⟨g, hI', hU', hr'⟩ := h₂
  refine ⟨f.trans g, fun p a ↦ ?_, fun p a b ↦ ?_, fun p a b ↦ ?_⟩
  · simp [hI, hI']
  · simp [hU, hU']
  · simp [hr, hr']

/-- Equivalence of learners is an equivalence relation. -/
instance setoid (A B : Type u) : Setoid (Learner A B) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- A product of bijections acts on a pair componentwise. -/
private theorem prodCongr_pair {α β γ δ : Type u} (f : α ≃ β) (g : γ ≃ δ) (p : α) (q : γ) :
    (f.prodCongr g) (p, q) = (f p, g q) := rfl

/-- Series composition respects equivalence (so it is well defined on equivalence classes). -/
theorem comp_congr {L L' : Learner A B} {M M' : Learner B C} (hL : L.Equiv L')
    (hM : M.Equiv M') : (L.comp M).Equiv (L'.comp M') := by
  obtain ⟨f, hI, hU, hr⟩ := hL
  obtain ⟨g, hI', hU', hr'⟩ := hM
  refine ⟨f.prodCongr g, ?_, ?_, ?_⟩
  · rintro ⟨p, q⟩ a
    simp [comp, prodCongr_pair, hI, hI']
  · rintro ⟨p, q⟩ a c
    simp [comp, prodCongr_pair, hI, hU, hU', hr']
  · rintro ⟨p, q⟩ a c
    simp [comp, prodCongr_pair, hI, hr, hr']

/-- Parallel composition respects equivalence. -/
theorem tensor_congr {L L' : Learner A B} {M M' : Learner C D} (hL : L.Equiv L')
    (hM : M.Equiv M') : (L.tensor M).Equiv (L'.tensor M') := by
  obtain ⟨f, hI, hU, hr⟩ := hL
  obtain ⟨g, hI', hU', hr'⟩ := hM
  refine ⟨f.prodCongr g, ?_, ?_, ?_⟩
  · rintro ⟨p, q⟩ a
    simp [tensor, prodCongr_pair, hI, hI']
  · rintro ⟨p, q⟩ a c
    simp [tensor, prodCongr_pair, hU, hU']
  · rintro ⟨p, q⟩ a c
    simp [tensor, prodCongr_pair, hr, hr']

end Learner

end LeanInterp.GradientLearning
