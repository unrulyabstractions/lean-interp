import LeanInterp.EnrichedLanguage.Copresheaf
import LeanInterp.AppliedCategoryTheory.PrellerCollapse
import LeanInterp.AppliedCategoryTheory.FreePregroupUnits

/-!
# Bridge: Bradley's applied category theory notes and the enriched category of language

Bradley, *What is applied category theory?* (arXiv:1809.05923), models meaning with the
DisCoCat functor from a free pregroup into vector spaces. Bradley, Terilla and Vlassopoulos,
*An enriched category theory of language* (arXiv:2106.07890, folder `EnrichedLanguage`), model
the meaning of a text `x` by the copresheaf `h^x = C(x, -)` on a category enriched over
`[0, 1]`. We connect the two where the mathematics meets.

* **Residuation is the closure property.** In a pregroup, `x y ≤ z ↔ x ≤ z yˡ`
  (`Pregroup.gc_mul_right`). In the commutative case this is exactly Definition 3 of the enriched
  paper, a closed commutative monoidal preorder with `[y, z] = z y⁻¹`
  (`closedOfCommGroup`). Its self-enrichment is then a category enriched over the group
  (`closedOfCommGroup_selfEnriched_hom`). The integers give a sanity check.
* **Copresheaf meanings do not collapse.** Preller's collapse says a strong monoidal functor
  from a thin category into `FVect` gives spaces of dimension at most one
  (`PrellerCollapse.finrank_le_one`). The enriched paper's route turns the free pregroup into a
  `[0, 1]`-category through its thin structure (`EnrichedLanguage.thinCategory`). This
  `[0, 1]`-category is skeletal, so the Yoneda embedding `x ↦ h^x` is injective
  (`freePregroup_representable_injective`): the noun type and the sentence type get different
  meanings (`noun_sentence_meanings_ne`), even though every DisCoCat functor sends the noun type
  to a space of dimension at most one (`noun_meanings_contrast`).

What the bridge does not say. The two papers use different semantic categories (vector spaces
against `[0, 1]`-valued copresheaves), and neither embeds into the other here. The thin
`[0, 1]`-category of a pregroup only records whether `x ≤ y`; it uses none of the probabilities
of a language model. We found no honest bridge to Bradley and Vigneaux (`TextMagnitude`) beyond
the shared `VCategory`, which `thinCategory` produces.
-/

noncomputable section

open scoped unitInterval
open CategoryTheory Module EnrichedLanguage FreePregroup

namespace Bridges.AppliedCategoryTheoryEnrichedLanguage

/-! ### Residuation and closed monoidal preorders -/

/-- **A partially ordered commutative group is a closed monoidal preorder** (Definition 3 of the
enriched paper), with internal hom `[y, z] = z y⁻¹`. The closure property is the pregroup
residuation `x y ≤ z ↔ x ≤ z yˡ` for the pregroup `Pregroup.ofCommGroup`, where `yˡ = y⁻¹`. -/
@[instance_reducible]
def closedOfCommGroup (G : Type*) [CommGroup G] [PartialOrder G] [IsOrderedMonoid G] :
    ClosedMonoidalPreorder G where
  ihom y z := z * y⁻¹
  closure x y z := by
    let _ := Pregroup.ofCommGroup G
    exact Pregroup.mul_le_iff_le_mul_leftDual

/-- The self-enrichment of a partially ordered commutative group has hom `C(x, y) = y x⁻¹`. -/
theorem closedOfCommGroup_selfEnriched_hom (G : Type*) [CommGroup G] [PartialOrder G]
    [IsOrderedMonoid G] (x y : G) :
    (@ClosedMonoidalPreorder.selfEnriched G _ _ _ (closedOfCommGroup G)).hom x y = y * x⁻¹ :=
  rfl

/-- Sanity check on the integers, written multiplicatively: the closure property
`x + y ≤ z ↔ x ≤ z - y` holds, for example with `x = 2`, `y = 3`, `z = 5`. -/
example : (Multiplicative.ofAdd (2 : ℤ)) * Multiplicative.ofAdd 3 ≤ Multiplicative.ofAdd 5 ↔
    Multiplicative.ofAdd (2 : ℤ) ≤
      (closedOfCommGroup (Multiplicative ℤ)).ihom (Multiplicative.ofAdd 3)
        (Multiplicative.ofAdd 5) :=
  (closedOfCommGroup (Multiplicative ℤ)).closure _ _ _

/-! ### Copresheaf meanings of the free pregroup -/

/-- The thin `[0, 1]`-category of a partial order is skeletal: `C(x, y) = C(y, x) = 1` means
`x ≤ y ≤ x`. -/
theorem thinCategory_isSkeletal (α : Type*) [PartialOrder α] : IsSkeletal (thinCategory α) := by
  intro x y hxy hyx
  classical
  have h₁ : x ≤ y := by
    by_contra h
    simp [thinCategory, h] at hxy
  have h₂ : y ≤ x := by
    by_contra h
    simp [thinCategory, h] at hyx
  exact le_antisymm h₁ h₂

/-- **The copresheaf meanings of the free pregroup are injective.** View the free pregroup as a
`[0, 1]`-category through its order. Then `x ↦ h^x` is injective. -/
theorem freePregroup_representable_injective (α : Type*) :
    Function.Injective (representable (thinCategory (Free α))) :=
  representable_injective (thinCategory_isSkeletal (Free α))

/-- The noun type and the sentence type are different elements of the free pregroup: the
evaluation sending `n` to doubling and `s` to the identity separates them. -/
theorem noun_ne_sentence :
    Free.mk (Word.of [noun]) ≠ Free.mk (Word.of [sentence]) := fun h => by
  let g : Basic → MonoUnbounded := fun b => match b with
    | Basic.n => MonoUnbounded.double
    | Basic.s => 1
  have h' := congrArg (Free.lift g) h
  simp only [Free.lift_mk, evalWord_single] at h'
  have h1 := congrArg (fun f : MonoUnbounded => f 1) h'
  simp [iterDual, noun, sentence, g] at h1

/-- **The noun and the sentence get different copresheaf meanings.** -/
theorem noun_sentence_meanings_ne :
    representable (thinCategory (Free Basic)) (Free.mk (Word.of [noun])) ≠
      representable (thinCategory (Free Basic)) (Free.mk (Word.of [sentence])) :=
  fun h => noun_ne_sentence (freePregroup_representable_injective Basic h)

/-- **The contrast.** Every strong monoidal functor from the free pregroup into
finite-dimensional vector spaces sends the noun type to a space of dimension at most one
(Preller), while the copresheaf meanings of the noun and the sentence differ. This is only the
conjunction of the two facts, set side by side; neither is derived from the other. -/
theorem noun_meanings_contrast {K : Type} [Field K] (F : Free Basic ⥤ FGModuleCat.{0} K)
    [F.Monoidal] :
    finrank K (F.obj (Free.mk (Word.of [noun]))) ≤ 1 ∧
      representable (thinCategory (Free Basic)) (Free.mk (Word.of [noun])) ≠
        representable (thinCategory (Free Basic)) (Free.mk (Word.of [sentence])) :=
  ⟨PrellerCollapse.finrank_le_one F _ (Free.mk (Word.of [noun]))ʳ,
    noun_sentence_meanings_ne⟩

end Bridges.AppliedCategoryTheoryEnrichedLanguage
