import LeanInterp.Wanderings.Counterfactual
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Codiscrete proxy states make the pasting axiom always hold (Section 6, Equation 6.18)

The pasting axiom (Equation 6.18) says that the state gap after an intervention equals the old
state gap pasted with the defect.

The state gap `φ𝕎` and the defect `δ𝒲` of Section 6 are 2-cells, that is, natural
transformations, into the proxy's state category `𝒲_p`. Each of their components is an arrow
between two proxy states. The paper measures a 2-cell by the distance between the two ends of
each component. So an arrow must exist between any two states, including states far apart.
The paper therefore asks `𝒲_p` to be **codiscrete**: exactly one arrow joins any two states.
The distance is a function on pairs of states, and arrows carry no data. Section 6
(Observational Faithfulness) makes the same choice for observation categories.

In a codiscrete category, exactly one natural transformation joins any two functors into it.
Both sides of Equation 6.18 are natural transformations between the same two functors into
`𝒲_p`. So the axiom always holds, and it adds no condition beyond codiscreteness. This matches
the remark after Equation 6.19: the triangle bound `stateResidual_intervened_le` never uses
Equation 6.18.

Main declarations:

* `codiscrete_natTrans_eq`: exactly one natural transformation joins two functors into a
  codiscrete category.
* `StatefulInterpretation.isPastingOf_of_codiscrete`: with a codiscrete `𝒲_p`, Equation 6.18
  holds for every intervened interpretation and every defect.
* `StudyArm.isPastingOf_of_codiscrete`: the same for every study arm.
* `CounterfactualExample.arm_isPastingOf_and_residual`: a sanity check on a study arm with a
  positive defect residual. The residual equals `1`.
-/

noncomputable section

namespace Wanderings

open CategoryTheory Functor

/-- **Exactly one natural transformation joins two functors into a codiscrete category.**
Mathlib builds one such transformation, `Codiscrete.natTrans`. Every arrow of `Codiscrete S` is
the unique arrow between its endpoints. Each component of a natural transformation is such an
arrow, so it has exactly one possible value. Hence every `α : F ⟶ G` equals
`Codiscrete.natTrans`. -/
theorem codiscrete_natTrans_eq {C : Type*} [Category C] {S : Type*}
    {F G : C ⥤ Codiscrete S} (α : F ⟶ G) : α = Codiscrete.natTrans := by
  -- `ext` leaves one component per object. Each is the unique arrow, so `rfl` closes it.
  ext
  rfl

namespace StatefulInterpretation

-- `Input` is the input category. `Wt` is the target's state category and `S` the type of proxy
-- states. `Yt` and `Yp` are the observation categories of the target and the proxy.
variable {Input : Type*} [Category Input] {Wt : Type*} [Category Wt] {S : Type*}
  {Yt : Type*} [Category Yt] {Yp : Type*} [Category Yp]

/-- **With codiscrete proxy states, the pasting axiom always holds** (Equation 6.18). Let the
proxy's state category be `Codiscrete S`. Fix any interpretation `𝕀`, interventional pairing
`𝑱`, intervened interpretation `𝕀^𝑱` and defect `δ𝒲`. Then the state gap of `𝕀^𝑱` is the
pasting `(𝘑_p ∘ φ𝕎) · (δ𝒲 ∘ 𝕎_t)`. Read `·` as composition from right to left: first
`δ𝒲 ∘ 𝕎_t`, then `𝘑_p ∘ φ𝕎`. Both sides are natural transformations
`𝘐𝒲^𝑱 ∘ 𝘑_t ∘ 𝕎_t ⇒ 𝘑_p ∘ 𝕎_p` into `Codiscrete S`. Only one such exists
(`codiscrete_natTrans_eq`). -/
theorem isPastingOf_of_codiscrete {St : StatefulMechanism Input Wt Yt}
    {Sp : StatefulMechanism Input (Codiscrete S) Yp} (I : StatefulInterpretation St Sp)
    {J : InterventionalPairing Wt (Codiscrete S)} (IJ : IntervenedInterpretation St Sp J)
    (δ : Defect I.stateTransport IJ.stateTransport J) : I.IsPastingOf IJ δ :=
  -- Both sides equal `Codiscrete.natTrans`.
  (codiscrete_natTrans_eq _).trans (codiscrete_natTrans_eq _).symm

end StatefulInterpretation

namespace StudyArm

-- The same variables as above: `S` is the type of proxy states.
variable {Input : Type*} [Category Input] {Wt : Type*} [Category Wt] {S : Type*}
  {Yt : Type*} [Category Yt] {Yp : Type*} [Category Yp]

/-- **Every study arm with codiscrete proxy states satisfies the pasting axiom** (Equations
6.18 and 6.22). The state gap of the arm's intervened interpretation is the pasting of the
original state gap and the arm's defect. This follows directly from
`StatefulInterpretation.isPastingOf_of_codiscrete`. -/
theorem isPastingOf_of_codiscrete {St : StatefulMechanism Input Wt Yt}
    {Sp : StatefulMechanism Input (Codiscrete S) Yp} {I : StatefulInterpretation St Sp}
    (A : StudyArm I) : I.IsPastingOf A.intervened A.defect :=
  I.isPastingOf_of_codiscrete A.intervened A.defect

end StudyArm

namespace CounterfactualExample

/-- **A sanity check: the theorem applies to an arm with a positive defect residual.** The arm
`CounterfactualExample.arm` lives on `Line`, the codiscrete category on `ℝ`. The evaluation is
the identity on the single case. The arm satisfies the pasting axiom by
`StudyArm.isPastingOf_of_codiscrete`. Its defect residual is `1`. The target state is `0`.
Editing the target and then aligning gives `0`. Aligning and then editing the proxy gives
`0 + 1 = 1`. The two routes differ by `1`. So the pasting axiom does not force the defect
residual to be zero. -/
theorem arm_isPastingOf_and_residual :
    alignment.IsPastingOf arm.intervened arm.defect ∧
      arm.residual distance (𝟭 OneCase) = 1 := by
  refine ⟨arm.isPastingOf_of_codiscrete, ?_⟩
  -- Unfold the residual to the distance between `0` and `1` on the real line.
  simp [StudyArm.residual, defectResidual, LawvereMetric.gapSize, LawvereMetric.supDist,
    distance, LawvereMetric.ofEMetric, arm, alignment, target, shift, edist_dist,
    Codiscrete.functor, Real.dist_eq]

end CounterfactualExample

end Wanderings
