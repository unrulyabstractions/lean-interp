import LeanInterp.Wanderings.Explanation
import Mathlib.CategoryTheory.SingleObj

/-!
# Interpretations (Section 5, "What's an interpretation?"; Equations 5.6 to 5.17)

To interpret is to relate a less understandable *target* explanation `𝔼_t` to a more
understandable *proxy* explanation `𝔼_p` (Figure 7). Both share the same index category
`ℐ`, so they look at the same cases.

An interpretation has two kinds of data.

* **Transports.** A functor for each data category, from the target's version to the
  proxy's: `𝘐𝕏 : 𝒳_t → 𝒳_p`, `𝘐𝕐 : 𝒴_t → 𝒴_p`, `𝘐ℤ : 𝒵_t → 𝒵_p`.
* **Gaps.** A natural transformation for each functor of the explanation. It compares
  "translate, then run in the proxy" with "run in the target, then translate". The paper
  calls these the comparison 2-cells `φ`.

Directions follow the paper exactly. In Mathlib's left-to-right notation:

| paper | Lean field | type |
|---|---|---|
| `φ𝕏 : 𝘐𝕏 ∘ 𝕏_t ⇒ 𝕏_p` | `evaluationGap` | `𝕏_t ⋙ 𝘐𝕏 ⟶ 𝕏_p` |
| `φ𝕐 : 𝘐𝕐 ∘ 𝕐_t ⇒ 𝕐_p` | `observationGap` | `𝕐_t ⋙ 𝘐𝕐 ⟶ 𝕐_p` |
| `φ𝕄 : 𝘐ℤ ∘ 𝕄_t ⇒ 𝕄_p ∘ 𝘐𝕏` | `mechanismGap` | `𝕄_t ⋙ 𝘐ℤ ⟶ 𝘐𝕏 ⋙ 𝕄_p` |
| `φΔ : 𝘐ℤ ∘ Δ_t ⇒ Δ_p ∘ 𝘐𝕐` | `analysisGap` | `Δ_t ⋙ 𝘐ℤ ⟶ 𝘐𝕐 ⋙ Δ_p` |
| `φΣ : 𝘐𝕐 ∘ Σ_t ⇒ Σ_p ∘ 𝘐ℤ` | `synthesisGap` | `Σ_t ⋙ 𝘐𝕐 ⟶ 𝘐ℤ ⋙ Σ_p` |

Main declarations:

* `sandwichWhisker`: the whiskering `(L ∘ _ ∘ R)[α]` of Equation 5.6.
* `Interpretation`: Figure 7 and Equation 5.7.
* `MechanismInterpretation`, `Interpretation.mechanismPart`: the bundle `𝕀𝕄` of Equation 5.9.
* `Interpretation.predictionGap`: the canonical gap `φℤ` built by pasting (Equation 5.13).
* `IdealInterpretation`, `IdealInterpretation.Coherent`: interpretations between ideal
  explanations (Equation 5.3) and the coherence condition 5.13.
* `BasicInterpretation`, `BasicInterpretation.toIdeal_coherent`,
  `IdealInterpretation.coherent_iff_basicApproximation`: the Basic Approximation 5.16.
* `Interpretation.PerfectTransport`, `Interpretation.ofPerfectTransport`: Equation 5.17.
-/

namespace Wanderings

open CategoryTheory Functor

universe vI vX vY vZ vW uI uX uY uZ uW vX' vY' vZ' uX' uY' uZ'

/-! ### Whiskering (Equation 5.6) -/

section Whiskering

variable {V : Type*} [Category V] {C : Type*} [Category C] {D : Type*} [Category D]
  {W : Type*} [Category W]

/-- **Whiskering on both sides** (Equation 5.6). Given `α : F ⇒ G` between functors
`C → D`, a functor `R : V → C` before and `L : D → W` after, we get
`(L ∘ _ ∘ R)[α] : L ∘ F ∘ R ⇒ L ∘ G ∘ R`. Its component at `v` is `L(α_{R v})`. -/
def sandwichWhisker (L : D ⥤ W) {F G : C ⥤ D} (α : F ⟶ G) (R : V ⥤ C) :
    R ⋙ F ⋙ L ⟶ R ⋙ G ⋙ L :=
  whiskerLeft R (whiskerRight α L)

/-- The component of `L ∘ α ∘ R` at `v` is `L(α(R v))` (Equation 5.6). -/
@[simp] lemma sandwichWhisker_app (L : D ⥤ W) {F G : C ⥤ D} (α : F ⟶ G) (R : V ⥤ C)
    (v : V) : (sandwichWhisker L α R).app v = L.map (α.app (R.obj v)) := rfl

/-- Whiskering by identities on both sides does nothing. -/
@[simp] lemma sandwichWhisker_id {F G : C ⥤ D} (α : F ⟶ G) :
    sandwichWhisker (𝟭 D) α (𝟭 C) = α := rfl

end Whiskering

/-! ### Interpretations (Figure 7, Equation 5.7) -/

variable {Index : Type uI} [Category.{vI} Index]
  {Xt : Type uX} [Category.{vX} Xt] {Yt : Type uY} [Category.{vY} Yt]
  {Zt : Type uZ} [Category.{vZ} Zt]
  {Xp : Type uX'} [Category.{vX'} Xp] {Yp : Type uY'} [Category.{vY'} Yp]
  {Zp : Type uZ'} [Category.{vZ'} Zp]

/-- **An interpretation** `𝕀 : 𝔼_target → 𝔼_proxy` (Section 5, Figure 7, Equation 5.7).
It moves inputs, observations and predictions from the target world to the proxy world
(the transports `𝘐`), and records how far "translate, then run" is from "run, then
translate" (the gaps `φ`). Both explanations share the index category `ℐ`. -/
structure Interpretation (Et : Explanation Index Xt Yt Zt) (Ep : Explanation Index Xp Yp Zp) where
  /-- `𝘐𝕏 : 𝒳_t → 𝒳_p`, the input transport. -/
  inputTransport : Xt ⥤ Xp
  /-- `𝘐𝕐 : 𝒴_t → 𝒴_p`, the observation transport. -/
  observationTransport : Yt ⥤ Yp
  /-- `𝘐ℤ : 𝒵_t → 𝒵_p`, the prediction transport. -/
  predictionTransport : Zt ⥤ Zp
  /-- `φ𝕏 : 𝘐𝕏 ∘ 𝕏_t ⇒ 𝕏_p`, the evaluation gap. -/
  evaluationGap : Et.evaluation ⋙ inputTransport ⟶ Ep.evaluation
  /-- `φ𝕐 : 𝘐𝕐 ∘ 𝕐_t ⇒ 𝕐_p`, the observation gap. -/
  observationGap : Et.observation ⋙ observationTransport ⟶ Ep.observation
  /-- `φ𝕄 : 𝘐ℤ ∘ 𝕄_t ⇒ 𝕄_p ∘ 𝘐𝕏`, the mechanism gap. -/
  mechanismGap : Et.mechanism ⋙ predictionTransport ⟶ inputTransport ⋙ Ep.mechanism
  /-- `φΔ : 𝘐ℤ ∘ Δ_t ⇒ Δ_p ∘ 𝘐𝕐`, the analysis gap (Equation 5.7). -/
  analysisGap : Et.analysis ⋙ predictionTransport ⟶ observationTransport ⋙ Ep.analysis
  /-- `φΣ : 𝘐𝕐 ∘ Σ_t ⇒ Σ_p ∘ 𝘐ℤ`, the synthesis gap (Equation 5.7). -/
  synthesisGap : Et.synthesis ⋙ observationTransport ⟶ predictionTransport ⋙ Ep.synthesis

namespace Interpretation

variable {Et : Explanation Index Xt Yt Zt} {Ep : Explanation Index Xp Yp Zp}
  (I : Interpretation Et Ep)

/-- **The prediction transport forced by Infinite Fidelity** (Equation 5.8). If Equation 5.2
holds, the prediction transport can be read off the observation transport:
`𝘐ℤ := Δ_p ∘ 𝘐𝕐 ∘ Σ_t`. Turn a target prediction into an observation, transport it, and
read it as a proxy prediction. -/
def inducedPredictionTransport (Et : Explanation Index Xt Yt Zt)
    (Ep : Explanation Index Xp Yp Zp) (observationTransport : Yt ⥤ Yp) : Zt ⥤ Zp :=
  Et.synthesis ⋙ observationTransport ⋙ Ep.analysis

/-- **The prediction gap** `φℤ : 𝘐ℤ ∘ ℤ_t ⇒ ℤ_p` (Equation 5.13, right-hand form).
The paper says it "can be derived canonically from other terms". We paste the mechanism gap
along the target evaluation and then the evaluation gap along the proxy mechanism:
`φℤ = (id_{𝕄_p} ∗ φ𝕏) · (φ𝕄 ∗ id_{𝕏_t})`. -/
def predictionGap : Et.prediction ⋙ I.predictionTransport ⟶ Ep.prediction :=
  whiskerLeft Et.evaluation I.mechanismGap ≫ whiskerRight I.evaluationGap Ep.mechanism

/-- The component of the pasted prediction gap `φℤ` at case `i` (Equation 5.13). -/
@[simp] lemma predictionGap_app (i : Index) :
    I.predictionGap.app i =
      I.mechanismGap.app (Et.evaluation.obj i) ≫ Ep.mechanism.map (I.evaluationGap.app i) :=
  rfl

end Interpretation

/-! ### The mechanism interpretation (Equation 5.9) -/

/-- **The mechanism interpretation** `𝕀𝕄 := (𝘐𝕏, 𝘐ℤ, φ𝕄)` (Equation 5.9). It is the part of an
interpretation that says how the target mechanism `𝕄_t : 𝒳_t → 𝒵_t` relates to the proxy
mechanism `𝕄_p : 𝒳_p → 𝒵_p`. The paper stresses that it is not fully determined even when
the other components are. In category-theoretic terms it is a square of functors that
commutes up to the 2-cell `mechanismGap`. -/
structure MechanismInterpretation (mechanismT : Xt ⥤ Zt) (mechanismP : Xp ⥤ Zp) where
  /-- `𝘐𝕏`, the input transport. -/
  inputTransport : Xt ⥤ Xp
  /-- `𝘐ℤ`, the prediction transport. -/
  predictionTransport : Zt ⥤ Zp
  /-- `φ𝕄 : 𝘐ℤ ∘ 𝕄_t ⇒ 𝕄_p ∘ 𝘐𝕏`. -/
  mechanismGap : mechanismT ⋙ predictionTransport ⟶ inputTransport ⋙ mechanismP

/-- The mechanism part `𝕀𝕄` of an interpretation (Equation 5.9). -/
def Interpretation.mechanismPart {Et : Explanation Index Xt Yt Zt}
    {Ep : Explanation Index Xp Yp Zp} (I : Interpretation Et Ep) :
    MechanismInterpretation Et.mechanism Ep.mechanism where
  inputTransport := I.inputTransport
  predictionTransport := I.predictionTransport
  mechanismGap := I.mechanismGap

/-- **"It is not fully determined even when all other components are"** (Equation 5.9).
Our precise reading: changing only the mechanism gap of an interpretation gives another
interpretation with the same transports and the same evaluation, observation, analysis and
synthesis gaps. Nothing in Definition 5.7 ties `φ𝕄` to the rest. This definition is the
construction; `MechanismGapExample.mechanismGap_not_determined` shows that it can really
change the gap. -/
def Interpretation.withMechanismGap {Et : Explanation Index Xt Yt Zt}
    {Ep : Explanation Index Xp Yp Zp} (I : Interpretation Et Ep)
    (newGap : Et.mechanism ⋙ I.predictionTransport ⟶ I.inputTransport ⋙ Ep.mechanism) :
    Interpretation Et Ep :=
  { I with mechanismGap := newGap }

namespace MechanismGapExample

/-- The monoid `(ℕ, ·)` as a one-object category. Its arrows are natural numbers, composed by
multiplication. -/
abbrev Scalars := SingleObj ℕ

/-- An explanation whose every category is `Scalars` and whose every functor is the
identity. -/
def selfExplanation : Explanation Scalars Scalars Scalars Scalars :=
  Explanation.ofMechanism (𝟭 _) (𝟭 _)

/-- Multiplication by `m`, as a natural transformation from the identity functor of
`Scalars` to itself. It is natural because multiplication commutes. -/
def scalarGap (m : ℕ) : 𝟭 Scalars ⟶ 𝟭 Scalars where
  app _ := m
  naturality _ _ f := by
    simp only [Functor.id_map, SingleObj.comp_as_mul]
    exact Nat.mul_comm _ _

/-- The interpretation of `selfExplanation` in itself with identity transports, identity
gaps, and mechanism gap `scalarGap 1`. -/
def identityInterpretation : Interpretation selfExplanation selfExplanation where
  inputTransport := 𝟭 _
  observationTransport := 𝟭 _
  predictionTransport := 𝟭 _
  evaluationGap := 𝟙 _
  observationGap := 𝟙 _
  mechanismGap := scalarGap 1
  analysisGap := 𝟙 _
  synthesisGap := 𝟙 _

/-- **`𝕀𝕄` is not determined by the other components** (Equation 5.9). Two interpretations
agree on all three transports and on the evaluation, observation, analysis and synthesis
gaps, but have different mechanism gaps (multiplication by `1` and by `2`). -/
theorem mechanismGap_not_determined :
    let I := identityInterpretation
    let J := I.withMechanismGap (scalarGap 2)
    J.inputTransport = I.inputTransport ∧ J.observationTransport = I.observationTransport ∧
      J.predictionTransport = I.predictionTransport ∧ J.evaluationGap = I.evaluationGap ∧
      J.observationGap = I.observationGap ∧ J.analysisGap = I.analysisGap ∧
      J.synthesisGap = I.synthesisGap ∧ J.mechanismGap ≠ I.mechanismGap := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => ?_⟩
  have := congrArg (fun α => NatTrans.app α (SingleObj.star ℕ)) h
  change (2 : ℕ) = 1 at this
  exact absurd this (by decide)

end MechanismGapExample

/-! ### Interpretations between ideal explanations (Equations 5.3 and 5.13)

From here on the explanations are ideal (Equation 5.3): `𝒵 ≡ 𝒴`, analysis and synthesis
are identities, and observations are predictions. We describe them by an evaluation and a
mechanism and use `Explanation.ofMechanism`. -/

section Ideal

variable {Ip : Type uI} [Category.{vI} Ip]

/-- **An interpretation between two ideal explanations** (Equations 5.3 and 5.8).
Under 5.3 the analysis and synthesis are identities, so Equation 5.8 makes the prediction
transport equal to the observation transport, and the gaps `φΔ`, `φΣ` are identities.
What is left is: the transports `𝘐𝕏`, `𝘐𝕐` and the gaps `φ𝕏`, `φ𝕐`, `φ𝕄`. -/
structure IdealInterpretation (evaluationT : Index ⥤ Xt) (mechanismT : Xt ⥤ Yt)
    (evaluationP : Index ⥤ Xp) (mechanismP : Xp ⥤ Yp) where
  /-- `𝘐𝕏 : 𝒳_t → 𝒳_p`. -/
  inputTransport : Xt ⥤ Xp
  /-- `𝘐𝕐 = 𝘐ℤ : 𝒴_t → 𝒴_p`. -/
  observationTransport : Yt ⥤ Yp
  /-- `φ𝕏 : 𝘐𝕏 ∘ 𝕏_t ⇒ 𝕏_p`. -/
  evaluationGap : evaluationT ⋙ inputTransport ⟶ evaluationP
  /-- `φ𝕐 : 𝘐𝕐 ∘ 𝕐_t ⇒ 𝕐_p`, where `𝕐 = 𝕄 ∘ 𝕏`. -/
  observationGap : (evaluationT ⋙ mechanismT) ⋙ observationTransport ⟶ evaluationP ⋙ mechanismP
  /-- `φ𝕄 : 𝘐𝕐 ∘ 𝕄_t ⇒ 𝕄_p ∘ 𝘐𝕏`. -/
  mechanismGap : mechanismT ⋙ observationTransport ⟶ inputTransport ⋙ mechanismP

namespace IdealInterpretation

variable {evaluationT : Index ⥤ Xt} {mechanismT : Xt ⥤ Yt}
  {evaluationP : Index ⥤ Xp} {mechanismP : Xp ⥤ Yp}
  (I : IdealInterpretation evaluationT mechanismT evaluationP mechanismP)

/-- An ideal interpretation is an interpretation in the sense of Equation 5.7 between the
two ideal explanations, with `𝘐ℤ = 𝘐𝕐` and identity analysis and synthesis gaps. -/
def toInterpretation :
    Interpretation (Explanation.ofMechanism evaluationT mechanismT)
      (Explanation.ofMechanism evaluationP mechanismP) where
  inputTransport := I.inputTransport
  observationTransport := I.observationTransport
  predictionTransport := I.observationTransport
  evaluationGap := I.evaluationGap
  observationGap := I.observationGap
  mechanismGap := I.mechanismGap
  analysisGap := 𝟙 _
  synthesisGap := 𝟙 _

/-- **Coherence** (Equation 5.13). The prediction gap can be computed in two ways, and
"both of them have to agree". Under 5.3 the first form `Δ_p ∘ φ𝕐` is just `φ𝕐`, and the
second is the pasting `(id_{𝕄_p} ∗ φ𝕏) · (φ𝕄 ∗ id_{𝕏_t})`. An interpretation is coherent
when these are equal. -/
def Coherent : Prop :=
  I.observationGap =
    whiskerLeft evaluationT I.mechanismGap ≫ whiskerRight I.evaluationGap mechanismP

/-- Coherence says exactly that the two forms of `φℤ` in Equation 5.13 agree for the
induced interpretation of Equation 5.7. -/
theorem coherent_iff_observationGap_eq_predictionGap :
    I.Coherent ↔ I.toInterpretation.observationGap = I.toInterpretation.predictionGap :=
  Iff.rfl

end IdealInterpretation

/-! ### The Basic Approximation (Equations 5.14 to 5.16) -/

/-- **An interpretation under the Basic Approximation** (Equations 5.14, 5.15, 5.16).
Target and proxy evaluate the same inputs through the same evaluation `𝕏` (Identical
Evaluation, 5.14), and the interpretation leaves the evaluation alone, `𝘐𝕏 = id`,
`φ𝕏 = id` (Ideal Evaluation, 5.15). Then an interpretation is just an observation
transport `𝘐𝕐` and a mechanism gap `φ𝕄 : 𝘐𝕐 ∘ 𝕄_t ⇒ 𝕄_p`.

Sections 6 and 7 of the paper work almost entirely with this form. -/
structure BasicInterpretation (mechanismT : Xt ⥤ Yt) (mechanismP : Xt ⥤ Yp) where
  /-- `𝘐𝕐 : 𝒴_t → 𝒴_p`. -/
  observationTransport : Yt ⥤ Yp
  /-- `φ𝕄 : 𝘐𝕐 ∘ 𝕄_t ⇒ 𝕄_p`. -/
  mechanismGap : mechanismT ⋙ observationTransport ⟶ mechanismP

namespace BasicInterpretation

variable {mechanismT : Xt ⥤ Yt} {mechanismP : Xt ⥤ Yp}
  (I : BasicInterpretation mechanismT mechanismP)

/-- **The Basic Approximation** (Equation 5.16). The observation gap is the mechanism gap
read at the evaluated inputs: `φ𝕐 = φ𝕄 ∗ id_𝕏 : 𝘐𝕐 ∘ 𝕐_t ⇒ 𝕐_p`. -/
def observationGap (evaluation : Index ⥤ Xt) :
    (evaluation ⋙ mechanismT) ⋙ I.observationTransport ⟶ evaluation ⋙ mechanismP :=
  whiskerLeft evaluation I.mechanismGap

/-- Under Basic Approximation (Equation 5.16), the observation gap at case `i` is the mechanism
gap at the evaluated input. -/
@[simp] lemma observationGap_app (evaluation : Index ⥤ Xt) (i : Index) :
    (I.observationGap evaluation).app i = I.mechanismGap.app (evaluation.obj i) := rfl

/-- A basic interpretation, seen as an ideal interpretation with `𝘐𝕏 = id`, `φ𝕏 = id` and
`φ𝕐 = φ𝕄 ∗ id_𝕏`. -/
def toIdeal (evaluation : Index ⥤ Xt) :
    IdealInterpretation evaluation mechanismT evaluation mechanismP where
  inputTransport := 𝟭 Xt
  observationTransport := I.observationTransport
  evaluationGap := 𝟙 evaluation
  observationGap := I.observationGap evaluation
  mechanismGap := I.mechanismGap

/-- **Equation 5.16 is coherent.** The Basic Approximation satisfies the coherence
condition 5.13. -/
theorem toIdeal_coherent (evaluation : Index ⥤ Xt) : (I.toIdeal evaluation).Coherent := by
  ext i
  simp [toIdeal, observationGap]

end BasicInterpretation

/-- **Equation 5.16 is forced.** Take an ideal interpretation that satisfies Identical
Evaluation (5.14) and Ideal Evaluation (5.15): its input transport is the identity and its
evaluation gap is the identity. Then it is coherent (5.13) exactly when its observation gap
is the Basic Approximation `φ𝕐 = φ𝕄 ∗ id_𝕏`. -/
theorem IdealInterpretation.coherent_iff_basicApproximation {evaluation : Index ⥤ Xt}
    {mechanismT : Xt ⥤ Yt} {mechanismP : Xt ⥤ Yp} (transport : Yt ⥤ Yp)
    (observationGap : (evaluation ⋙ mechanismT) ⋙ transport ⟶ evaluation ⋙ mechanismP)
    (mechanismGap : mechanismT ⋙ transport ⟶ 𝟭 Xt ⋙ mechanismP) :
    IdealInterpretation.Coherent
        { inputTransport := 𝟭 Xt
          observationTransport := transport
          evaluationGap := 𝟙 evaluation
          observationGap := observationGap
          mechanismGap := mechanismGap } ↔
      observationGap = whiskerLeft evaluation mechanismGap := by
  have pasting : whiskerLeft evaluation mechanismGap ≫ whiskerRight (𝟙 evaluation) mechanismP =
      whiskerLeft evaluation mechanismGap := by
    ext i
    simp
  unfold IdealInterpretation.Coherent
  dsimp only
  rw [pasting]

end Ideal

/-! ### Perfect observational transport (Equation 5.17) -/

namespace Interpretation

variable (Et : Explanation Index Xt Yt Zt) (Ep : Explanation Index Xp Yp Zp)

/-- **Perfect observational transport** (Equation 5.17). The transports make every square of
Figure 7 commute on the nose: `𝘐_b ∘ 𝔻_t(f) = 𝔻_p(f) ∘ 𝘐_a` for each generating arrow `f`.
For the index arrows `𝕏, 𝕐` the transport at `ℐ` is the identity. -/
structure PerfectTransport (inputTransport : Xt ⥤ Xp) (observationTransport : Yt ⥤ Yp)
    (predictionTransport : Zt ⥤ Zp) : Prop where
  /-- `𝘐𝕏 ∘ 𝕏_t = 𝕏_p`: transported evaluations are the proxy's evaluations. -/
  evaluation_eq : Et.evaluation ⋙ inputTransport = Ep.evaluation
  /-- `𝘐𝕐 ∘ 𝕐_t = 𝕐_p`: transported observations are the proxy's observations. -/
  observation_eq : Et.observation ⋙ observationTransport = Ep.observation
  /-- `𝘐ℤ ∘ 𝕄_t = 𝕄_p ∘ 𝘐𝕏`: the mechanism square commutes. -/
  mechanism_eq : Et.mechanism ⋙ predictionTransport = inputTransport ⋙ Ep.mechanism
  /-- `𝘐ℤ ∘ Δ_t = Δ_p ∘ 𝘐𝕐`: the analysis square commutes. -/
  analysis_eq : Et.analysis ⋙ predictionTransport = observationTransport ⋙ Ep.analysis
  /-- `𝘐𝕐 ∘ Σ_t = Σ_p ∘ 𝘐ℤ`: the synthesis square commutes. -/
  synthesis_eq : Et.synthesis ⋙ observationTransport = predictionTransport ⋙ Ep.synthesis

variable {Et Ep}

/-- Under perfect transport, the interpretation whose gaps are all identities. In the
paper's words, the interpretation is then "a strict natural transformation". -/
def ofPerfectTransport {inputTransport : Xt ⥤ Xp} {observationTransport : Yt ⥤ Yp}
    {predictionTransport : Zt ⥤ Zp}
    (h : PerfectTransport Et Ep inputTransport observationTransport predictionTransport) :
    Interpretation Et Ep where
  inputTransport := inputTransport
  observationTransport := observationTransport
  predictionTransport := predictionTransport
  evaluationGap := eqToHom h.evaluation_eq
  observationGap := eqToHom h.observation_eq
  mechanismGap := eqToHom h.mechanism_eq
  analysisGap := eqToHom h.analysis_eq
  synthesisGap := eqToHom h.synthesis_eq

/-- An interpretation is **strict** when every gap is an identity, that is, an `eqToHom` of
an equality of functors. -/
def IsStrict (I : Interpretation Et Ep) : Prop :=
  ∃ h : PerfectTransport Et Ep I.inputTransport I.observationTransport I.predictionTransport,
    I = ofPerfectTransport h

/-- **Equation 5.17, one direction.** A strict interpretation has perfect observational
transport. This holds by definition: `IsStrict` asks for the perfect transport as a witness.
The real content of Equation 5.17 is `Interpretation.PerfectTransport.toNatTrans` (in
`Diagram`): a strict interpretation is a natural transformation of shape diagrams. -/
theorem IsStrict.perfectTransport {I : Interpretation Et Ep} (h : I.IsStrict) :
    PerfectTransport Et Ep I.inputTransport I.observationTransport I.predictionTransport :=
  h.1

/-- Under perfect transport the canonical prediction gap of Equation 5.13 is also an
identity: predictions are transported exactly too. -/
theorem ofPerfectTransport_predictionGap {inputTransport : Xt ⥤ Xp}
    {observationTransport : Yt ⥤ Yp} {predictionTransport : Zt ⥤ Zp}
    (h : PerfectTransport Et Ep inputTransport observationTransport predictionTransport) :
    (ofPerfectTransport h).predictionGap =
      eqToHom (by
        change Et.evaluation ⋙ Et.mechanism ⋙ predictionTransport =
          Ep.evaluation ⋙ Ep.mechanism
        rw [h.mechanism_eq, ← Functor.assoc, h.evaluation_eq]) := by
  ext i
  rw [predictionGap_app, eqToHom_app]
  simp [ofPerfectTransport, eqToHom_map]

end Interpretation

end Wanderings
