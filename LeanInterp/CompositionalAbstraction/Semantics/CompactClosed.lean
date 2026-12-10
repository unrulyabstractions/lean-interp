import Mathlib

/-!
# Traces of parallel mechanism channels (Lorenz and Tull, Appendix D, Lemma 75)

A causal model can be read in two ways. Its **input-output channel** `M⃗ : V_in ⟶ V_out` sends a
value of the inputs to the value of the outputs that the mechanisms settle on. Its **parallel
mechanism channel** `F_M` runs every mechanism once, side by side, on a guess for all the
variables. Appendix D of the paper links the two. Bend the output of the mechanisms back into
their own input with a cup and a cap, and the loop computes `M⃗`. In matrices this is a partial
trace, and it picks out the fixed points of `F_M`.

**Plain intuition.** Feed a guess `w` for the non-input variables into the mechanisms. They return
a new value. Copy it: one copy is the answer, and the other copy is checked against the guess. The
cap is "perfect correlation", so only guesses that the mechanisms reproduce survive. What remains
is the unique consistent value, which is `M⃗` applied to the inputs.

## Notation

* A **cd-category** is a copy-discard category: every object `X` has a copy map `Δ[X] : X ⟶ X ⊗ X`
  and a discard map `ε[X] : X ⟶ 𝟙_ C` (Mathlib's `CopyDiscardCategory`).
* The **cup** `η_ X X : 𝟙_ C ⟶ X ⊗ X` and the **cap** `ε_ X X : X ⊗ X ⟶ 𝟙_ C` make `X` its own
  dual (Mathlib's `ExactPairing`). Do not confuse the cap `ε_ X X` with discarding `ε[X]`.
* A **normalised sharp state** of `X` is a deterministic state `x : 𝟙_ C ⟶ X` (it commutes with
  copying and discarding). In functions or relations it is a single value.
* We write composition in diagrammatic order, `f ≫ g`. So `y ≫ x†` is the paper's `x† ∘ y`.

## The setting

The paper takes a compact closed cd-category in which every object is its own dual (Equations
(64) and (65)). We encode exactly this as the class `SelfDualCompactCD`: an exact pairing of each
object with itself (a cup `η_ X X` and a cap `ε_ X X` with the snake equations), symmetry of cup
and cap, a copied cap equal to discarding (65)(a), and the Frobenius-style law (65)(b). The main
example is the category of positive matrices, where cup and cap are the identity matrix.

## Our addition to the hypotheses

The paper's proof ends: "Applying (68) again, this is equivalent to the LHS of (70) composing with
`i` to give `o`." Equation (68) is stated only for sharp states. The state `i ≫ feedbackLoop f`
is not known to be sharp, so the last step needs one more fact. We add it as an explicit
hypothesis, `SharpOrthogonal W`: all scalars `y ≫ x†` with `x ≠ y` normalised sharp states of
`W` coincide. In relations they are all the empty relation (`Semantics/RelLemma75.lean`), and in
positive matrices they are all zero, which we do not formalize. With this hypothesis the proof
closes as the paper describes.

## Main declarations

* `SelfDualCompactCD`: Equations (64) and (65).
* `flipEffect`: the effect `x†` of a state (Equation (66)).
* `comp_flipEffect_self`: `x† ∘ x = 1` for a normalised sharp state.
* `copy_flipEffect`: Equation (67).
* `state_ext_of_flipEffect`: states are separated by the effects `o†`.
* `state_comp_loop_comp_flipEffect`: the equality displayed in the proof of Lemma 75.
* `feedbackLoop`: the left side of Equation (70), for the mechanism of the non-inputs.
* `lemma75` (alias `loop_eq_of_fixedPoint_iff`): Lemma 75 for the mechanism of the non-inputs.
* `lemma75_parallel`: Lemma 75 as the paper states it, for the parallel mechanism channel `F_M`.
-/

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory ComonObj

universe v u

section CopyDiscard

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [CopyDiscardCategory C]

/-! ## Deterministic structure maps

Mathlib's general instance for composites of deterministic maps searches for a comonoid on the
middle object. On a tensor product it finds the comonoid of `Comon` rather than the copy-discard
one, and the search fails. The instances below fix the copy-discard comonoid on every object. -/

/-- The braiding of the unit object with itself is the identity. -/
theorem braiding_unit_unit : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

/-- A composite of deterministic morphisms is deterministic (Equation (2)). -/
instance deterministic_comp_copyDiscard {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [Deterministic f]
    [Deterministic g] : Deterministic (f ≫ g) := by
  refine @IsComonHom.mk C _ _ _ _ (CopyDiscardCategory.comonObj _)
    (CopyDiscardCategory.comonObj _) _ ?_ ?_
  · rw [Category.assoc, Deterministic.discard_natural, Deterministic.discard_natural]
  · rw [Category.assoc, Deterministic.copy_natural, ← Category.assoc,
      Deterministic.copy_natural, Category.assoc, tensorHom_comp_tensorHom]

/-- Two deterministic morphisms run side by side form a deterministic morphism. -/
instance deterministic_tensorHom_copyDiscard {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y')
    [Deterministic f] [Deterministic g] : Deterministic (f ⊗ₘ g) := by
  refine @IsComonHom.mk C _ _ _ _ (CopyDiscardCategory.comonObj _)
    (CopyDiscardCategory.comonObj _) _ ?_ ?_
  · rw [CopyDiscardCategory.discard_tensor, CopyDiscardCategory.discard_tensor,
      tensorHom_comp_tensorHom_assoc, Deterministic.discard_natural,
      Deterministic.discard_natural]
  · rw [CopyDiscardCategory.copy_tensor, CopyDiscardCategory.copy_tensor,
      tensorHom_comp_tensorHom_assoc, Deterministic.copy_natural, Deterministic.copy_natural,
      ← tensorHom_comp_tensorHom, Category.assoc, tensorμ_natural, Category.assoc]

/-- A deterministic morphism next to an idle wire is deterministic. -/
instance deterministic_whiskerRight_copyDiscard {X Y : C} (f : X ⟶ Y) [Deterministic f]
    (Z : C) : Deterministic (f ▷ Z) := by
  rw [← tensorHom_id]
  infer_instance

/-- Discarding is deterministic. -/
instance deterministic_discard {X : C} : Deterministic ε[X] := by
  constructor
  · rw [CopyDiscardCategory.discard_unit, Category.comp_id]
  · rw [CopyDiscardCategory.copy_unit, counit_comul_hom]

/-- Dropping a unit wire on the left is deterministic. -/
instance deterministic_leftUnitor {X : C} : Deterministic (λ_ X).hom := by
  refine @IsComonHom.mk C _ _ _ _ (CopyDiscardCategory.comonObj _)
    (CopyDiscardCategory.comonObj _) _ ?_ ?_
  · rw [CopyDiscardCategory.discard_tensor, CopyDiscardCategory.discard_unit]
    simp
  · rw [CopyDiscardCategory.copy_tensor, CopyDiscardCategory.copy_unit, tensorHom_def',
      Category.assoc, Category.assoc, ← tensor_left_unitality, leftUnitor_naturality]

/-! ## Normalised sharp states -/

/-- A **normalised sharp state** of `X` (Section 2 and Appendix D): a deterministic state whose
discarding gives the empty diagram. Mathlib's `Deterministic` already asks that discarding be
preserved, so the second clause follows from the first (`normalisedSharp_of_deterministic`). -/
def NormalisedSharp {X : C} (x : 𝟙_ C ⟶ X) : Prop :=
  Deterministic x ∧ x ≫ ε[X] = 𝟙 _

/-- Every deterministic state is a normalised sharp state. -/
theorem normalisedSharp_of_deterministic {X : C} (x : 𝟙_ C ⟶ X) [Deterministic x] :
    NormalisedSharp x :=
  ⟨inferInstance, by rw [Deterministic.discard_natural, CopyDiscardCategory.discard_unit]⟩

variable (C) in
/-- The category has **enough normalised sharp states** (Appendix D, before Lemma 75): two
morphisms that agree on every normalised sharp state are equal. -/
def EnoughNormalisedSharpStates : Prop :=
  ∀ {X Y : C} (f g : X ⟶ Y), (∀ x : 𝟙_ C ⟶ X, NormalisedSharp x → x ≫ f = x ≫ g) → f = g

/-- A deterministic state of a pair is the pair of its two marginals. We get the marginals by
discarding one side. -/
theorem state_eq_marginals {A W : C} (s : 𝟙_ C ⟶ A ⊗ W) [Deterministic s] :
    s = (λ_ (𝟙_ C)).inv ≫
      ((s ≫ (A ◁ ε[W]) ≫ (ρ_ A).hom) ⊗ₘ (s ≫ (ε[A] ▷ W) ≫ (λ_ W).hom)) := by
  rw [← tensorHom_comp_tensorHom, ← CopyDiscardCategory.copy_unit, ← Category.assoc,
    ← Deterministic.copy_natural, CopyDiscardCategory.copy_tensor, Category.assoc,
    Category.assoc, ← tensorHom_comp_tensorHom, ← id_tensorHom, ← tensorHom_id,
    ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    comul_counit_hom, counit_comul_hom]
  simp only [tensorμ, braiding_unit_unit]
  monoidal

/-- Discarding the first part of a pair of states `i ⊗ o` leaves `o`, when `i` is
deterministic. -/
theorem tensor_state_discard_left {A W : C} (i : 𝟙_ C ⟶ A) (o : 𝟙_ C ⟶ W) [Deterministic i] :
    (λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ (ε[A] ▷ W) ≫ (λ_ W).hom = o := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Deterministic.discard_natural,
    CopyDiscardCategory.discard_unit, Category.comp_id, id_tensorHom, leftUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- Discarding the second part of a pair of states `i ⊗ o` leaves `i`, when `o` is
deterministic. -/
theorem tensor_state_discard_right {A W : C} (i : 𝟙_ C ⟶ A) (o : 𝟙_ C ⟶ W)
    [Deterministic o] :
    (λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ (A ◁ ε[W]) ≫ (ρ_ A).hom = i := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Deterministic.discard_natural,
    CopyDiscardCategory.discard_unit, Category.comp_id, tensorHom_id, rightUnitor_naturality,
    ← unitors_equal, Iso.inv_hom_id_assoc]

omit [CopyDiscardCategory C] in
/-- An effect followed by a state is the state placed beside the effect. This is the interchange
law for a diagram with no wire between the two pieces. -/
theorem effect_comp_state {Y Z : C} (e : Y ⟶ 𝟙_ C) (s : 𝟙_ C ⟶ Z) :
    e ≫ s = (λ_ Y).inv ≫ (s ▷ Y) ≫ (Z ◁ e) ≫ (ρ_ Z).hom := by
  rw [← whisker_exchange_assoc]
  monoidal

end CopyDiscard

/-! ## Self-dual compact closed cd-categories -/

/-- A **compact closed cd-category with self-dual objects** (Appendix D, Equations (64) and
(65)). Every object `X` carries a cup `η_ X X : 𝟙_ C ⟶ X ⊗ X` and a cap `ε_ X X : X ⊗ X ⟶ 𝟙_ C`
that satisfy the snake equations. Cup and cap are symmetric, and they interact with copying as in
(65). In positive matrices, cup and cap are both the identity matrix. -/
class SelfDualCompactCD (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [CopyDiscardCategory C] where
  /-- Equation (64): each object is its own dual. The cup and cap obey the snake equations. -/
  [pairing : ∀ X : C, ExactPairing X X]
  /-- Equation (64): swapping the two legs of the cap changes nothing. -/
  cap_symm : ∀ X : C, (β_ X X).hom ≫ ε_ X X = ε_ X X
  /-- Equation (64): swapping the two legs of the cup changes nothing. -/
  cup_symm : ∀ X : C, η_ X X ≫ (β_ X X).hom = η_ X X
  /-- Equation (65)(a): capping the two copies of a wire is discarding the wire. -/
  copy_cap : ∀ X : C, Δ[X] ≫ ε_ X X = ε[X]
  /-- Equation (65)(b): capping a wire with one copy of a second wire is the same as capping the
  second wire with one copy of the first. -/
  frobenius : ∀ X : C, (X ◁ Δ[X]) ≫ (α_ X X X).inv ≫ (ε_ X X ▷ X) ≫ (λ_ X).hom
      = (Δ[X] ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ ε_ X X) ≫ (ρ_ X).hom

attribute [instance_reducible, instance] SelfDualCompactCD.pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [CopyDiscardCategory C]
  [SelfDualCompactCD C]

/-! ## Flipped states -/

/-- The **flipped effect** `x†` of a state `x` (Equation (66)): cap the input wire with `x`. -/
def flipEffect {X : C} (x : 𝟙_ C ⟶ X) : X ⟶ 𝟙_ C :=
  (ρ_ X).inv ≫ (X ◁ x) ≫ ε_ X X

/-- By symmetry of the cap (64), the state may enter the cap on either leg. -/
theorem flipEffect_eq {X : C} (x : 𝟙_ C ⟶ X) :
    flipEffect x = (λ_ X).inv ≫ (x ▷ X) ≫ ε_ X X := by
  rw [flipEffect, ← SelfDualCompactCD.cap_symm X,
    BraidedCategory.braiding_naturality_right_assoc, rightUnitor_inv_braiding_assoc,
    SelfDualCompactCD.cap_symm]

/-- The scalar `x† ∘ y` is the cap applied to the pair of states `y ⊗ x`. -/
theorem state_comp_flipEffect {X : C} (x y : 𝟙_ C ⟶ X) :
    y ≫ flipEffect x = (λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ x) ≫ ε_ X X := by
  rw [flipEffect, MonoidalCategory.tensorHom_def]
  monoidal

/-- The scalar `x† ∘ y` equals `y† ∘ x`, by symmetry of the cap (64). -/
theorem state_comp_flipEffect_comm {X : C} (x y : 𝟙_ C ⟶ X) :
    y ≫ flipEffect x = x ≫ flipEffect y := by
  rw [state_comp_flipEffect, state_comp_flipEffect, ← SelfDualCompactCD.cap_symm X,
    BraidedCategory.braiding_naturality_assoc, braiding_unit_unit, Category.id_comp,
    SelfDualCompactCD.cap_symm]

/-- Appendix D, after (66): by (65)(a), a normalised sharp state `x` satisfies `x† ∘ x = 1`. -/
theorem comp_flipEffect_self {X : C} (x : 𝟙_ C ⟶ X) (hx : NormalisedSharp x) :
    x ≫ flipEffect x = 𝟙 _ := by
  have := hx.1
  rw [state_comp_flipEffect, ← CopyDiscardCategory.copy_unit, ← Category.assoc,
    ← Deterministic.copy_natural, Category.assoc, SelfDualCompactCD.copy_cap, hx.2]

/-- The snake equation (64) recovers a state from its flipped effect: bend `x†` back with the
cup and you get `x`. -/
theorem snake_state {X : C} (x : 𝟙_ C ⟶ X) :
    η_ X X ≫ (X ◁ flipEffect x) ≫ (ρ_ X).hom = x := by
  have h : x = x ≫ (λ_ X).inv ≫ (η_ X X ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ ε_ X X) ≫
      (ρ_ X).hom := by
    simp
  conv_rhs => rw [h, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  rw [flipEffect]
  monoidal

/-- **Equation (67).** For a deterministic state `x`, copying a wire and applying `x†` to one copy
is the same as applying `x†` and then preparing `x`. The proof uses cap symmetry (64), the
Frobenius law (65)(b) and determinism of `x`. -/
theorem copy_flipEffect {X : C} (x : 𝟙_ C ⟶ X) [Deterministic x] :
    Δ[X] ≫ (flipEffect x ▷ X) ≫ (λ_ X).hom = flipEffect x ≫ x := by
  have hfrob : Δ[X] ≫ (flipEffect x ▷ X) ≫ (λ_ X).hom = (λ_ X).inv ≫ (x ▷ X) ≫
      ((X ◁ Δ[X]) ≫ (α_ X X X).inv ≫ (ε_ X X ▷ X) ≫ (λ_ X).hom) := by
    rw [flipEffect_eq, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
    monoidal
  rw [hfrob, SelfDualCompactCD.frobenius, ← comp_whiskerRight_assoc,
    Deterministic.copy_natural, CopyDiscardCategory.copy_unit, MonoidalCategory.tensorHom_def',
    flipEffect_eq, Category.assoc, Category.assoc, effect_comp_state]
  monoidal

/-! ## Separating states by effects -/

/-- Two states are equal when every flipped normalised sharp effect `o†` gives them the same
scalar. We apply enough states to the flipped effects `s†`, `t†`, using `o ≫ s† = s ≫ o†`, and
then recover `s` and `t` by the snake equation. This is the step "thanks to (68)" in the proof of
Lemma 75, for states that need not be sharp. -/
theorem state_ext_of_flipEffect (hC : EnoughNormalisedSharpStates C) {X : C}
    {s t : 𝟙_ C ⟶ X} (h : ∀ o, NormalisedSharp o → s ≫ flipEffect o = t ≫ flipEffect o) :
    s = t := by
  have hflip : flipEffect s = flipEffect t := hC _ _ fun o ho => by
    rw [state_comp_flipEffect_comm s o, h o ho, state_comp_flipEffect_comm o t]
  rw [← snake_state s, ← snake_state t, hflip]

/-- **Orthogonality of distinct normalised sharp states of `W`.** This hypothesis is our
addition, not the paper's. For normalised sharp states with `x ≠ y` and `x' ≠ y'`, the scalars
`y ≫ x†` and `y' ≫ x'†` coincide. In relations they are all the empty relation
(`RelCat.sharpOrthogonal`); in positive matrices they are all zero, which we do not formalize. It
closes the last step of the proof of Lemma 75, where (68) is applied to a state not known to be
sharp. -/
def SharpOrthogonal (W : C) : Prop :=
  ∀ x y x' y' : 𝟙_ C ⟶ W, NormalisedSharp x → NormalisedSharp y → NormalisedSharp x' →
    NormalisedSharp y' → x ≠ y → x' ≠ y' → y ≫ flipEffect x = y' ≫ flipEffect x'

/-! ## The loop of Equation (70) -/

/-- The left side of **Equation (70)** for a mechanism `f : A ⊗ W ⟶ W`, where `A = V_in` and
`W = V_in^⊥`. A cup creates two linked wires. The first feeds the `W` input of `f`. The output of
`f` is copied. One copy is the output, and the cap joins the other copy to the second cup leg. -/
def feedbackLoop {A W : C} (f : A ⊗ W ⟶ W) : A ⟶ W :=
  (ρ_ A).inv ≫ (A ◁ η_ W W) ≫ (α_ A W W).inv ≫ (f ▷ W) ≫ (Δ[W] ▷ W) ≫ (α_ W W W).hom ≫
    (W ◁ ε_ W W) ≫ (ρ_ W).hom

/-- The former name of `feedbackLoop`. -/
@[deprecated feedbackLoop (since := "2026-12-10")] alias loop := feedbackLoop

/-- Applying an effect `o†` to the output of the loop is the same as applying it to one copy
inside the loop. -/
theorem loop_comp_flipEffect_eq_copy {A W : C} (f : A ⊗ W ⟶ W) (o : 𝟙_ C ⟶ W) :
    feedbackLoop f ≫ flipEffect o = (ρ_ A).inv ≫ (A ◁ η_ W W) ≫ (α_ A W W).inv ≫ (f ▷ W) ≫
      ((Δ[W] ≫ (flipEffect o ▷ W) ≫ (λ_ W).hom) ▷ W) ≫ ε_ W W := by
  simp only [feedbackLoop, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc]
  monoidal

/-- Testing the loop with a deterministic `o†` cuts the loop open: the result is `f` fed with
`o` and tested with `o†`. The proof uses (67), cap symmetry and the snake equation. -/
theorem loop_comp_flipEffect {A W : C} (f : A ⊗ W ⟶ W) (o : 𝟙_ C ⟶ W) [Deterministic o] :
    feedbackLoop f ≫ flipEffect o = (ρ_ A).inv ≫ (A ◁ o) ≫ f ≫ flipEffect o := by
  have hcap : o ▷ W ≫ ε_ W W = (λ_ W).hom ≫ flipEffect o := by
    rw [flipEffect_eq, Iso.hom_inv_id_assoc]
  have hsnake : A ◁ o = A ◁ η_ W W ≫ A ◁ W ◁ flipEffect o ≫ A ◁ (ρ_ W).hom := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, snake_state]
  rw [loop_comp_flipEffect_eq_copy, copy_flipEffect, comp_whiskerRight_assoc, hcap,
    ← leftUnitor_naturality, ← comp_whiskerRight_assoc, ← whisker_exchange_assoc, hsnake]
  monoidal

/-- **The equality displayed in the proof of Lemma 75.** For a state `i` of `A` and a
deterministic state `o` of `W`, the loop on `i` tested with `o†` equals `f` on `i ⊗ o` tested
with `o†`. -/
theorem state_comp_loop_comp_flipEffect {A W : C} (f : A ⊗ W ⟶ W) (i : 𝟙_ C ⟶ A)
    (o : 𝟙_ C ⟶ W) [Deterministic o] :
    i ≫ feedbackLoop f ≫ flipEffect o = (λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ f ≫ flipEffect o := by
  rw [loop_comp_flipEffect, MonoidalCategory.tensorHom_def]
  monoidal

/-! ## Lemma 75 -/

/-- **Lemma 75, Equation (70), for the mechanism of the non-inputs.** Let `f : A ⊗ W ⟶ W` be the
deterministic mechanism of the non-input variables, and `m : A ⟶ W` the deterministic
input-output channel. Suppose the relation of Lemma 40: for normalised sharp `i` and `o`, the
mechanism fixes `o` on input `i` exactly when `m` sends `i` to `o`. Then the loop of `f` is `m`.

Beyond the paper we assume `SharpOrthogonal W`. It closes the last step of the paper's proof.
Mathlib's `Deterministic` includes preservation of discarding, so `f` and `m` are normalised. -/
theorem lemma75 (hC : EnoughNormalisedSharpStates C) {A W : C} (hW : SharpOrthogonal W)
    (f : A ⊗ W ⟶ W) (m : A ⟶ W) [Deterministic f] [Deterministic m]
    (h40 : ∀ (i : 𝟙_ C ⟶ A) (o : 𝟙_ C ⟶ W), NormalisedSharp i → NormalisedSharp o →
      ((λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ f = o ↔ i ≫ m = o)) :
    feedbackLoop f = m := by
  refine hC _ _ fun i hi => state_ext_of_flipEffect hC fun o ho => ?_
  -- Register `i` and `o` as deterministic, for the instance arguments below.
  have := hi.1
  have := ho.1
  -- `g` is the new value that the mechanism computes from `i` and the guess `o`.
  have hg : NormalisedSharp ((λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ f) :=
    normalisedSharp_of_deterministic _
  have hp : NormalisedSharp (i ≫ m) := normalisedSharp_of_deterministic _
  have hkey : (i ≫ feedbackLoop f) ≫ flipEffect o =
      ((λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ f) ≫ flipEffect o := by
    simp only [Category.assoc, state_comp_loop_comp_flipEffect]
  rw [hkey]
  by_cases hop : o = i ≫ m
  · rw [(h40 i o hi ho).2 hop.symm, ← hop]
  · -- Both sides test `o` against a different sharp state, so both are the same scalar.
    have hgo : o ≠ (λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ f :=
      fun h => hop ((h40 i o hi ho).1 h.symm).symm
    exact hW (x := o) (y := _) (x' := o) (y' := i ≫ m) ho hg ho hp hgo hop

/-- Lemma 75 under a descriptive name: the loop of a mechanism equals the input-output channel
whose graph is the set of fixed points of the mechanism. -/
alias loop_eq_of_fixedPoint_iff := lemma75

omit [SelfDualCompactCD C] in
/-- For a parallel mechanism channel `F : A ⊗ W ⟶ A ⊗ W` that is the identity on `A`, a pair
`i ⊗ o` is a fixed point exactly when the `W` output on `i ⊗ o` is `o`. This is the step "since
`F_M` is the identity on `V_in`" in the proof of Lemma 75. -/
theorem fixed_iff_output {A W : C} (F : A ⊗ W ⟶ A ⊗ W) [Deterministic F]
    (hF : F ≫ (A ◁ ε[W]) ≫ (ρ_ A).hom = (A ◁ ε[W]) ≫ (ρ_ A).hom)
    (i : 𝟙_ C ⟶ A) (o : 𝟙_ C ⟶ W) [Deterministic i] [Deterministic o] :
    (λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ F ≫ (ε[A] ▷ W) ≫ (λ_ W).hom = o ↔
      (λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ F = (λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) := by
  constructor
  · intro h
    have hin : ((λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ F) ≫ (A ◁ ε[W]) ≫ (ρ_ A).hom = i := by
      rw [Category.assoc, Category.assoc, hF, tensor_state_discard_right]
    have hout : ((λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ F) ≫ (ε[A] ▷ W) ≫ (λ_ W).hom = o := by
      simpa only [Category.assoc] using h
    conv_lhs => rw [state_eq_marginals ((λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ F), hin, hout]
  · intro h
    have h' := congrArg (· ≫ (ε[A] ▷ W) ≫ (λ_ W).hom) h
    simp only [Category.assoc] at h'
    rw [h', tensor_state_discard_left]

/-- The left side of Equation (70) for a parallel mechanism channel `F_M : A ⊗ W ⟶ A ⊗ W`:
discard the `A` output of `F_M`, then close the loop on `W`. -/
def parallelLoop {A W : C} (F : A ⊗ W ⟶ A ⊗ W) : A ⟶ W :=
  feedbackLoop (F ≫ (ε[A] ▷ W) ≫ (λ_ W).hom)

/-- **Lemma 75 as the paper states it.** Let `F : A ⊗ W ⟶ A ⊗ W` be a deterministic parallel
mechanism channel that is the identity on `A = V_in`. Suppose Lemma 40: for normalised sharp `i`
and `o`, `F` fixes `i ⊗ o` exactly when `m ∘ i = o`. Then the loop of `F` is `m`. As in
`lemma75`, we assume `SharpOrthogonal W` in addition to the paper's hypotheses. -/
theorem lemma75_parallel (hC : EnoughNormalisedSharpStates C) {A W : C}
    (hW : SharpOrthogonal W) (F : A ⊗ W ⟶ A ⊗ W) (m : A ⟶ W) [Deterministic F]
    [Deterministic m] (hF : F ≫ (A ◁ ε[W]) ≫ (ρ_ A).hom = (A ◁ ε[W]) ≫ (ρ_ A).hom)
    (h40 : ∀ (i : 𝟙_ C ⟶ A) (o : 𝟙_ C ⟶ W), NormalisedSharp i → NormalisedSharp o →
      ((λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ≫ F = (λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ o) ↔ i ≫ m = o)) :
    parallelLoop F = m := by
  refine lemma75 hC hW _ m fun i o hi ho => ?_
  -- Register `i` and `o` as deterministic, for `fixed_iff_output`.
  have := hi.1
  have := ho.1
  rw [← h40 i o hi ho, ← fixed_iff_output F hF i o]

end CompositionalAbstraction
