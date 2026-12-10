import LeanInterp.Wanderings.Interpretation
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Locality (Section 6, "Locality"; Equations 6.3 to 6.5)

A local explanation looks at fewer cases than the target. The paper formalizes this by an
inclusion `ι : 𝒦 ↪ ℐ` of a smaller index category. Every functor out of `ℐ` is restricted
along `ι`, and then we interpret over `𝒦` as before.

Main declarations:

* `Explanation.restrict`: restriction of an explanation along `ι` (Equation 6.4, first
  part). For a single case, `ι` is `pointAt i : 1 → ℐ`.
* `Interpretation.restrict`: an interpretation over `ℐ` restricts to one over `𝒦`.
  `Interpretation.restrict_comp` shows that restricting twice is restricting once.
* `BasicInterpretation.observationGap_restrict`: Equation 6.5. The Basic Approximation
  survives restriction.
* `submechanism`, `Explanation.localize`, `Explanation.localize_prediction`: our reading
  of the submechanism `(𝕄)_ι` of Equation 6.4. We restrict the mechanism to the full
  subcategory of inputs the local explanation evaluates. Nothing observable changes.
-/

namespace Wanderings

open CategoryTheory Functor

universe vK vI vX vY vZ uK uI uX uY uZ vX' vY' vZ' uX' uY' uZ'

variable {K : Type uK} [Category.{vK} K] {Index : Type uI} [Category.{vI} Index]
  {Xt : Type uX} [Category.{vX} Xt] {Yt : Type uY} [Category.{vY} Yt]
  {Zt : Type uZ} [Category.{vZ} Zt]
  {Xp : Type uX'} [Category.{vX'} Xp] {Yp : Type uY'} [Category.{vY'} Yp]
  {Zp : Type uZ'} [Category.{vZ'} Zp]

/-- The inclusion `1 → ℐ` of a single case `i` (Section 6, "If we are only looking at one
prompt"). Its domain is the one-object category. -/
def pointAt (i : Index) : Discrete PUnit.{1} ⥤ Index := (Functor.const _).obj i

namespace Explanation

/-- **Restriction of an explanation** along `ι : 𝒦 → ℐ` (Equation 6.4). The evaluation and
observation become `𝕏 ∘ ι` and `𝕐 ∘ ι`. The data categories and the mechanism stay. -/
def restrict (E : Explanation Index Xt Yt Zt) (ι : K ⥤ Index) : Explanation K Xt Yt Zt where
  mechanism := E.mechanism
  evaluation := ι ⋙ E.evaluation
  observation := ι ⋙ E.observation
  analysis := E.analysis
  synthesis := E.synthesis

/-- Restricting along `ι` precomposes the evaluation with `ι` (Equation 6.3). -/
@[simp] lemma restrict_evaluation (E : Explanation Index Xt Yt Zt) (ι : K ⥤ Index) :
    (E.restrict ι).evaluation = ι ⋙ E.evaluation := rfl

/-- Restricting an ideal explanation gives an ideal explanation: restriction commutes with
`ofMechanism`. So the working assumptions of Section 6 survive restriction. -/
theorem ofMechanism_restrict (evaluation : Index ⥤ Xt) (mechanism : Xt ⥤ Yt)
    (ι : K ⥤ Index) :
    (ofMechanism evaluation mechanism).restrict ι = ofMechanism (ι ⋙ evaluation) mechanism :=
  rfl

end Explanation

/-- **Restriction of an interpretation** along `ι : 𝒦 → ℐ` (Section 6, "a reindexing followed
by an interpretation"). Transports stay the same. The two gaps out of the index category,
`φ𝕏` and `φ𝕐`, are restricted along `ι`. The other gaps do not involve `ℐ` and stay. -/
def Interpretation.restrict {Et : Explanation Index Xt Yt Zt}
    {Ep : Explanation Index Xp Yp Zp} (I : Interpretation Et Ep) (ι : K ⥤ Index) :
    Interpretation (Et.restrict ι) (Ep.restrict ι) where
  inputTransport := I.inputTransport
  observationTransport := I.observationTransport
  predictionTransport := I.predictionTransport
  evaluationGap := whiskerLeft ι I.evaluationGap
  observationGap := whiskerLeft ι I.observationGap
  mechanismGap := I.mechanismGap
  analysisGap := I.analysisGap
  synthesisGap := I.synthesisGap

/-- Restricting along `ι` and then along `κ` is restricting along `κ ⋙ ι` once. -/
theorem Interpretation.restrict_comp {K' : Type*} [Category K']
    {Et : Explanation Index Xt Yt Zt} {Ep : Explanation Index Xp Yp Zp}
    (I : Interpretation Et Ep) (ι : K ⥤ Index) (κ : K' ⥤ K) :
    (I.restrict ι).restrict κ = I.restrict (κ ⋙ ι) := rfl

/-- **Equation 6.5.** Under the working assumptions, coherence is "restricted to the
inclusion": restricting the Basic Approximation `φ𝕐 = φ𝕄 ∗ id_𝕏` along `ι` gives the Basic
Approximation for the restricted evaluation, `φ𝕐 ∗ id_ι = φ𝕄 ∗ id_𝕏 ∗ id_ι`. -/
theorem BasicInterpretation.observationGap_restrict {mechanismT : Xt ⥤ Yt}
    {mechanismP : Xt ⥤ Yp} (I : BasicInterpretation mechanismT mechanismP)
    (evaluation : Index ⥤ Xt) (ι : K ⥤ Index) :
    whiskerLeft ι (I.observationGap evaluation) = I.observationGap (ι ⋙ evaluation) := rfl

/-! ### The submechanism in action (Equation 6.4) -/

/-- The inputs that a restricted evaluation actually reaches: those of the form
`𝕏(ι(k))` for some case `k`. -/
def reachedInputs (evaluation : Index ⥤ Xt) (ι : K ⥤ Index) : ObjectProperty Xt :=
  fun x => ∃ k, (ι ⋙ evaluation).obj k = x

/-- **The submechanism in action** `(𝕄)_ι` (Equation 6.4). The paper does not define it
precisely. Our reading: restrict the mechanism to the full subcategory of inputs that the
local explanation evaluates. -/
def submechanism (evaluation : Index ⥤ Xt) (mechanism : Xt ⥤ Zt) (ι : K ⥤ Index) :
    (reachedInputs evaluation ι).FullSubcategory ⥤ Zt :=
  (reachedInputs evaluation ι).ι ⋙ mechanism

/-- **The local explanation** `𝔼_local = ((𝕄)_ι, 𝕏 ∘ ι, 𝕐 ∘ ι)` (Equation 6.4). Its input
category is only the reached inputs, and its mechanism is the submechanism in action. -/
def Explanation.localize (E : Explanation Index Xt Yt Zt) (ι : K ⥤ Index) :
    Explanation K (reachedInputs E.evaluation ι).FullSubcategory Yt Zt where
  mechanism := submechanism E.evaluation E.mechanism ι
  evaluation := (reachedInputs E.evaluation ι).lift (ι ⋙ E.evaluation) fun k => ⟨k, rfl⟩
  observation := ι ⋙ E.observation
  analysis := E.analysis
  synthesis := E.synthesis

/-- **"Nothing in our explanation itself would change"** (Section 5, scope; Section 6,
locality). Shrinking the input category to the inputs actually evaluated does not change
predictions or observations: they agree with the plain restriction. -/
theorem Explanation.localize_prediction (E : Explanation Index Xt Yt Zt) (ι : K ⥤ Index) :
    (E.localize ι).prediction = (E.restrict ι).prediction := rfl

end Wanderings
