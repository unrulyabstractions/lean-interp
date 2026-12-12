import LeanInterp.Wanderings.Counterfactual
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Codiscrete proxy states make the pasting axiom automatic (Section 6, Equation 6.18)

The state gap `φ𝕎` and the defect `δ𝒲` of Section 6 are 2-cells into the proxy's state
category `𝒲_p`. For their sizes to mean anything, these 2-cells must exist between states at
positive distance. The paper therefore asks `𝒲_p` to be **codiscrete**: exactly one arrow joins
any two states, and the metric lives on the objects. This is the same choice that Section 6
makes for observation categories.

In a codiscrete category, exactly one natural transformation joins any two functors into it.
Both sides of the pasting axiom (Equation 6.18) are natural transformations between the same
two functors into `𝒲_p`. So the axiom always holds, and it adds no condition. This matches the
remark after Equation 6.19: the bound on the state residual never uses Equation 6.18.

Main declarations:

* `codiscrete_natTrans_eq`: exactly one natural transformation joins two functors into a
  codiscrete category.
* `StatefulInterpretation.isPastingOf_of_codiscrete`: with a codiscrete `𝒲_p`, Equation 6.18
  holds for every intervened interpretation and every defect.
* `StudyArm.isPastingOf_of_codiscrete`: the same for every study arm.
* `CounterfactualExample.arm_isPastingOf_and_residual`: a sanity check on a study arm whose
  defect residual is `1`, not `0`.
-/

noncomputable section

namespace Wanderings

open CategoryTheory Functor
open scoped ENNReal

/-- **Exactly one 2-cell joins two functors into a codiscrete category.** Mathlib's
`Codiscrete.natTrans` always exists. Every arrow of `Codiscrete S` is the unique arrow between
its endpoints, so a natural transformation has no choice in any of its components, and every
natural transformation `F ⇒ G` equals `Codiscrete.natTrans`. -/
theorem codiscrete_natTrans_eq {C : Type*} [Category C] {S : Type*}
    {F G : C ⥤ Codiscrete S} (α : F ⟶ G) : α = Codiscrete.natTrans := by
  ext
  rfl

namespace StatefulInterpretation

variable {Input : Type*} [Category Input] {Wt : Type*} [Category Wt] {S : Type*}
  {Yt : Type*} [Category Yt] {Yp : Type*} [Category Yp]

/-- **With codiscrete proxy states, the pasting axiom always holds** (Equation 6.18). Let the
proxy's state category be `Codiscrete S`. Then for every interpretation `𝕀`, every
interventional pairing `𝑱`, every intervened interpretation `𝕀^𝑱` and every defect `δ𝒲`, the
state gap of `𝕀^𝑱` is the pasting `(𝘑_p ∘ φ𝕎) · (δ𝒲 ∘ 𝕎_t)`. Both sides are natural
transformations between the same two functors into `Codiscrete S`, and only one such exists
(`codiscrete_natTrans_eq`). -/
theorem isPastingOf_of_codiscrete {St : StatefulMechanism Input Wt Yt}
    {Sp : StatefulMechanism Input (Codiscrete S) Yp} (I : StatefulInterpretation St Sp)
    {J : InterventionalPairing Wt (Codiscrete S)} (IJ : IntervenedInterpretation St Sp J)
    (δ : Defect I.stateTransport IJ.stateTransport J) : I.IsPastingOf IJ δ :=
  (codiscrete_natTrans_eq _).trans (codiscrete_natTrans_eq _).symm

end StatefulInterpretation

namespace StudyArm

variable {Input : Type*} [Category Input] {Wt : Type*} [Category Wt] {S : Type*}
  {Yt : Type*} [Category Yt] {Yp : Type*} [Category Yp]

/-- **Every study arm with codiscrete proxy states satisfies the pasting axiom** (Equations
6.18 and 6.22). The state gap of the arm's intervened interpretation is the pasting of the
original state gap and the arm's defect. -/
theorem isPastingOf_of_codiscrete {St : StatefulMechanism Input Wt Yt}
    {Sp : StatefulMechanism Input (Codiscrete S) Yp} {I : StatefulInterpretation St Sp}
    (A : StudyArm I) : I.IsPastingOf A.intervened A.defect :=
  I.isPastingOf_of_codiscrete A.intervened A.defect

end StudyArm

namespace CounterfactualExample

/-- **A sanity check: the theorem applies to an arm with a positive defect.** The arm of
`CounterfactualExample` has codiscrete states on the real line. It satisfies the pasting axiom
by `StudyArm.isPastingOf_of_codiscrete`, and its defect residual is `1`: the target edit does
nothing, while the proxy edit moves the aligned state from `0` to `1`. So the hypothesis of
the theorem holds in a case where the defect is not zero. -/
theorem arm_isPastingOf_and_residual :
    alignment.IsPastingOf arm.intervened arm.defect ∧
      arm.residual distance (𝟭 OneCase) = 1 := by
  refine ⟨arm.isPastingOf_of_codiscrete, ?_⟩
  simp [StudyArm.residual, defectResidual, LawvereMetric.gapSize, LawvereMetric.supDist,
    distance, LawvereMetric.ofEMetric, arm, alignment, target, shift, edist_dist,
    Codiscrete.functor, Real.dist_eq]

end CounterfactualExample

end Wanderings
