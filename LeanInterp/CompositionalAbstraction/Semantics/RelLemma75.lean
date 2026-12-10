import LeanInterp.CompositionalAbstraction.Semantics.Rel
import LeanInterp.CompositionalAbstraction.Semantics.CompactClosed

/-!
# Lemma 75 holds in the category of relations (Lorenz and Tull, Appendix D)

`Semantics/CompactClosed.lean` proves Lemma 75 in any compact closed cd-category whose objects are
their own duals, with enough normalised sharp states, and under one added hypothesis,
`SharpOrthogonal`. This file shows that the category `Rel` of sets and relations meets every one of
these hypotheses. It then runs Lemma 75 on a small mechanism over Booleans. Each input has one
fixed point among two candidate values.

**Plain intuition.** In `Rel`, a normalised sharp state is a single point. Two morphisms that agree
on every point are equal. Two different points are orthogonal: capping them together relates
nothing. So the scalars `y ≫ x†` with `x ≠ y` are all the empty relation, and they coincide.

## Main declarations

* `RelCat.instSelfDualCompactCD`: `Rel` satisfies Equations (64) and (65).
* `RelCat.eq_rel_point_of_normalisedSharp`: normalised sharp states of `Rel` are points.
* `RelCat.enoughNormalisedSharpStates`, `RelCat.sharpOrthogonal`: the hypotheses of `lemma75`.
* `RelCat.copyMech`, `RelCat.loop_copyMech`: Lemma 75 for the mechanism `w := a` on Booleans. The
  loop of this mechanism is the identity.
* `RelCat.copyPar`, `RelCat.parallelLoop_copyPar`: the same through the parallel mechanism
  channel `(a, w) ↦ (a, a)`, so every hypothesis of `lemma75_parallel` holds too.
-/

set_option backward.isDefEq.respectTransparency.types false

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory ComonObj SetRel

universe u

namespace RelCat

open CategoryTheory.RelCat

/-- **`Rel` is a compact closed cd-category with self-dual objects** (Equations (64) and (65)). -/
instance instSelfDualCompactCD : SelfDualCompactCD RelCat.{u} where
  pairing := instExactPairing
  cap_symm := rel_cap_symm
  cup_symm := rel_cup_symm
  copy_cap := rel_copy_cap
  frobenius := rel_frobenius

/-- Different values give different point states. -/
theorem rel_point_injective {X : RelCat.{u}} : Function.Injective (rel_point (X := X)) :=
  fun a b h ↦ by simpa using (rel_iff_of_eq h PUnit.unit a).1 rfl

/-- **Normalised sharp states of `Rel` are points.** -/
theorem eq_rel_point_of_normalisedSharp {X : RelCat.{u}} {s : 𝟙_ RelCat.{u} ⟶ X}
    (hs : NormalisedSharp s) : ∃ x, s = rel_point x := by
  obtain ⟨x, hx⟩ := (rel_sharp_iff s).1 hs
  refine ⟨x, hom_ext' fun a y ↦ ?_⟩
  rw [rel_point_rel]
  exact hx y

/-- **`Rel` has enough normalised sharp states**: the point states tell morphisms apart. -/
theorem enoughNormalisedSharpStates : EnoughNormalisedSharpStates RelCat.{u} :=
  fun f g h ↦ rel_ext_of_points f g fun x ↦ h _ (rel_point_sharp x)

/-- **The added hypothesis of Lemma 75 holds in `Rel`.** Capping two different points gives the
empty relation, so all these scalars coincide. -/
theorem sharpOrthogonal (W : RelCat.{u}) : SharpOrthogonal W := by
  intro x y x' y' hx hy hx' hy' hxy hxy'
  obtain ⟨a, rfl⟩ := eq_rel_point_of_normalisedSharp hx
  obtain ⟨b, rfl⟩ := eq_rel_point_of_normalisedSharp hy
  obtain ⟨a', rfl⟩ := eq_rel_point_of_normalisedSharp hx'
  obtain ⟨b', rfl⟩ := eq_rel_point_of_normalisedSharp hy'
  exact rel_point_orthogonal_eq (fun h ↦ hxy (congrArg rel_point h))
    (fun h ↦ hxy' (congrArg rel_point h))

/-! ## An example: the mechanism `w := a` -/

/-- The Booleans as an object of `Rel`. -/
abbrev B : RelCat.{0} := graphFunctor.obj Bool

/-- The mechanism `w := a` of a variable `w` with one parent `a`. It ignores the guess for `w`. -/
def copyMech : (B ⊗ B : RelCat) ⟶ B :=
  .ofRel {(p, w) | w = p.1}

/-- `copyMech` relates a pair to its first value. -/
@[simp] theorem copyMech_rel (p : (B ⊗ B : RelCat)) (w : B) : p ~[copyMech.rel] w ↔ w = p.1 :=
  .rfl

/-- The mechanism `w := a` is a function, so it is deterministic. We name the copy-discard
comonoid of `B ⊗ B` explicitly, since instance search would find the one of `Comon`. -/
instance copyMech_deterministic : Deterministic copyMech := by
  refine @IsComonHom.mk RelCat.{0} _ _ _ _ (CopyDiscardCategory.comonObj _)
    (CopyDiscardCategory.comonObj _) _ ?_ ?_
  · exact hom_ext' fun p a ↦ by simp
  · exact hom_ext' fun p q ↦ by simp

/-- Fed with points `a` and `b`, the mechanism returns the point `a`. -/
theorem points_copyMech (a b : Bool) :
    (λ_ (𝟙_ RelCat.{0})).inv ≫ (rel_point (X := B) a ⊗ₘ rel_point (X := B) b) ≫ copyMech =
      rel_point a :=
  hom_ext' fun u w ↦ by
    simp only [comp_rel, leftUnitor_inv_rel, tensorHom_rel, rel_point_rel, copyMech_rel, unit_eq,
      exists_tensor, exists_and_right, ↓existsAndEq, and_true, exists_eq_left, true_and,
      exists_const]
    exact Iff.rfl

/-- **Lemma 75 in a non-degenerate case.** For the mechanism `w := a`, the point `b` is fixed on
input `a` exactly when `b = a`. So every hypothesis of `lemma75` holds, with the identity as
input-output channel, and the loop of the mechanism is the identity. -/
theorem loop_copyMech : feedbackLoop copyMech = 𝟙 B := by
  refine lemma75 enoughNormalisedSharpStates (sharpOrthogonal B) copyMech (𝟙 B)
    fun i o hi ho ↦ ?_
  obtain ⟨a, rfl⟩ := eq_rel_point_of_normalisedSharp hi
  obtain ⟨b, rfl⟩ := eq_rel_point_of_normalisedSharp ho
  rw [points_copyMech, Category.comp_id]
  exact Iff.rfl

/-- The parallel mechanism channel `F_M : (a, w) ↦ (a, a)` of the same model: the input keeps its
value and `w` is set to `a`. -/
def copyPar : (B ⊗ B : RelCat) ⟶ (B ⊗ B : RelCat) :=
  .ofRel {(p, q) | q.1 = p.1 ∧ q.2 = p.1}

/-- `copyPar` relates `(a, w)` to `(a, a)` only. -/
@[simp] theorem copyPar_rel (p q : (B ⊗ B : RelCat)) :
    p ~[copyPar.rel] q ↔ q.1 = p.1 ∧ q.2 = p.1 :=
  .rfl

/-- The parallel mechanism channel is a function, so it is deterministic. -/
instance copyPar_deterministic : Deterministic copyPar := by
  refine @IsComonHom.mk RelCat.{0} _ _ _ _ (CopyDiscardCategory.comonObj _)
    (CopyDiscardCategory.comonObj _) _ ?_ ?_
  · exact hom_ext' fun p a ↦ by simp
  · exact hom_ext' fun p q ↦ by simp

/-- The parallel mechanism channel is the identity on the input `a`. -/
theorem copyPar_input :
    copyPar ≫ (B ◁ ε[B]) ≫ (ρ_ B).hom = (B ◁ ε[B]) ≫ (ρ_ B).hom :=
  hom_ext' fun p a ↦ by simp

/-- Two points side by side form the point of the pair. -/
theorem points_tensor (a b : Bool) :
    (λ_ (𝟙_ RelCat.{0})).inv ≫ (rel_point (X := B) a ⊗ₘ rel_point (X := B) b) =
      rel_point (X := (B ⊗ B : RelCat)) (a, b) :=
  hom_ext' fun u q ↦ by simp [rel_point]

/-- **Lemma 75 through the parallel mechanism channel.** The pair `(a, b)` is a fixed point of
`copyPar` exactly when `b = a`. So every hypothesis of `lemma75_parallel` holds, and the loop of
`copyPar` is the identity. -/
theorem parallelLoop_copyPar : parallelLoop copyPar = 𝟙 B := by
  refine lemma75_parallel enoughNormalisedSharpStates (sharpOrthogonal B) copyPar (𝟙 B)
    copyPar_input fun i o hi ho ↦ ?_
  obtain ⟨a, rfl⟩ := eq_rel_point_of_normalisedSharp hi
  obtain ⟨b, rfl⟩ := eq_rel_point_of_normalisedSharp ho
  have hfix : (λ_ (𝟙_ RelCat.{0})).inv ≫ (rel_point (X := B) a ⊗ₘ rel_point (X := B) b) ≫
      copyPar = rel_point (X := (B ⊗ B : RelCat)) (a, a) := by
    rw [← Category.assoc, points_tensor]
    exact hom_ext' fun u q ↦ by simp [rel_point]
  rw [hfix, points_tensor, Category.comp_id]
  constructor
  · intro h
    have hab : (a, a) = (a, b) := rel_point_injective h
    rw [(Prod.mk.inj hab).2]
  · intro h
    rw [rel_point_injective h]

end RelCat

end CompositionalAbstraction
