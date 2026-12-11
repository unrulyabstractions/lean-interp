import LeanInterp.Bridges.CompositionalWanderings.Basic
import LeanInterp.CompositionalAbstraction.Abstraction.Basic

/-!
# From Lorenz and Tull's abstractions to Wanderings interpretations

L-T (arXiv:2602.16612, Section 4) relate a low-level model `L` to a high-level model `H` by a
type alignment. We write `⟦X⟧_L` for the set of values of type `X` in the model `L`. The map
`π` sends each high-level type `X` to a low-level type `π X`. The map
`τ_X : ⟦π X⟧_L → ⟦X⟧_H` reads low-level values as high-level values. A low-level answer `f_L`
and a high-level answer `f_H` are **consistent** (Equation (15)) when "answer low, then read
off" equals "read off, then answer high": `τ_Y ∘ f_L = f_H ∘ τ_X`.

Wanderings (Section 5) describes a system by an **explanation**: an index category of cases,
an evaluation that picks an input for each case, a mechanism that maps inputs to outputs, and
an observation of the outputs. The **target** is the system we study and the **proxy** is the
simpler system that should explain it. An **interpretation** (Figure 7) relates them by an
input transport `𝘐𝕏`, an observation transport `𝘐𝕐`, and **gaps** `φ`. A gap is a natural
transformation (written `⇒`) from "run, then translate" to "translate, then run". It records
how far that square is from commuting. The mechanism gap `φ𝕄 : 𝘐𝕐 ∘ 𝕄_t ⇒ 𝕄_p ∘ 𝘐𝕏` has
exactly the shape of Equation (15).

So the dictionary is: target = low level, proxy = high level, `𝘐𝕏 = τ` on inputs,
`𝘐𝕐 = τ` on outputs, mechanisms = answers to queries.

## The construction

We gather the pairs that must be consistent into one family, `Obligations`: a type of
**cases** `c`, each with high-level types `X c`, `Y c`, a low-level answer and a high-level
answer. A downward abstraction (Definition 15) gives one case per high-level query. An upward
abstraction (Definition 16) has a partial map `ω` from low-level to high-level queries. It
gives one case per pair `(q_L, q_H)` with `ω q_L = q_H`.

From the family we build two **ideal explanations** (Equation 5.3): explanations whose
observation is the mechanism's output itself. Both use one index category, the discrete
category of pairs `(c, l)` with `l` a low-level input of case `c`. A **discrete** category has
only identity arrows. A **codiscrete** category has exactly one arrow between any two objects.

* For each case `(c, l)`, the **target** runs the low-level answer on the input `l`.
* For each case `(c, l)`, the **proxy** runs the high-level answer on the input `τ(l)`.

The input and output categories are codiscrete, as in Wanderings' Section 6, so every gap
exists and is unique. The interpretation `Obligations.interpretation` transports by `τ`. It is
**strict** when every gap is an identity.

## Main results

* `Obligations.isStrict_iff`: the interpretation is strict (Equation 5.17) exactly when every
  obligation is consistent (Equation (15)).
* `isStrict_iff_downward`: a type alignment with a query map is a downward abstraction exactly
  when its interpretation is strict. `downward_isStrict` and
  `upward_isStrict`: both kinds of abstraction give strict interpretations.
* `Obligations.nonempty_discreteGap_iff`: with discrete categories instead, a mechanism gap
  exists exactly when the obligations are consistent. So with discrete categories a gap can
  only say yes or no.
-/

noncomputable section

namespace CompositionalWanderings

open CategoryTheory CompositionalAbstraction Wanderings

universe w w₁ w₂ w₃ w₄ u

/-! ### Consistency in `Type`, pointwise -/

section Pointwise

variable {TL : Type w₁} {TH : Type w₂} {objL : TL → Type u} {objH : TH → Type u}

/-- **Equation (15) in `Type`, pointwise.** In the category of types and functions, a low-level
answer `f_L` and a high-level answer `f_H` are consistent exactly when
`τ_Y (f_L l) = f_H (τ_X l)` for every low-level input `l`. -/
theorem consistent_iff_pointwise (A : TypeAlignment objL objH) {X Y : TH}
    (fL : objL (A.typeMap X) ⟶ objL (A.typeMap Y)) (fH : objH X ⟶ objH Y) :
    A.Consistent fL fH ↔ ∀ l, A.tau Y (fL l) = fH (A.tau X l) := by
  refine ⟨fun h l ↦ by simpa using congrArg (fun f ↦ f l) h, fun h ↦ ?_⟩
  ext l
  simpa using h l

end Pointwise

/-! ### Families of consistency obligations -/

variable {TL : Type w₁} {TH : Type w₂} {objL : TL → Type u} {objH : TH → Type u}

/-- **A family of consistency obligations** for a type alignment `A` (Equation (15)). Each
case `c` has a high-level input type `inputType c`, a high-level output type `outputType c`, a
low-level answer `low c : ⟦π (inputType c)⟧_L ⟶ ⟦π (outputType c)⟧_L` and a high-level answer
`high c : ⟦inputType c⟧_H ⟶ ⟦outputType c⟧_H`. The family asks that each pair be consistent. -/
structure Obligations (A : TypeAlignment objL objH) where
  /-- The cases: one for each pair of answers that must be consistent. -/
  Case : Type w
  /-- The high-level input type of each case. -/
  inputType : Case → TH
  /-- The high-level output type of each case. -/
  outputType : Case → TH
  /-- The low-level answer of each case. -/
  low : ∀ c, objL (A.typeMap (inputType c)) ⟶ objL (A.typeMap (outputType c))
  /-- The high-level answer of each case. -/
  high : ∀ c, objH (inputType c) ⟶ objH (outputType c)

namespace Obligations

variable {A : TypeAlignment objL objH} (O : Obligations.{w} A)

/-- Every obligation holds: each pair of answers is consistent (Equation (15)). -/
def Consistent : Prop :=
  ∀ c, A.Consistent (O.low c) (O.high c)

/-- The obligations hold exactly when `τ (low l) = high (τ l)` for every case and every
low-level input. -/
theorem consistent_iff_forall :
    O.Consistent ↔ ∀ c l, A.tau _ (O.low c l) = O.high c (A.tau _ l) :=
  forall_congr' fun c ↦ consistent_iff_pointwise A (O.low c) (O.high c)

/-- The low-level inputs of all cases: pairs `(c, l)` with `l ∈ ⟦π (inputType c)⟧_L`. These are
also the cases of the two explanations we build. -/
abbrev LowInput := Σ c : O.Case, objL (A.typeMap (O.inputType c))

/-- The low-level outputs of all cases: pairs `(c, y)` with `y ∈ ⟦π (outputType c)⟧_L`. -/
abbrev LowOutput := Σ c : O.Case, objL (A.typeMap (O.outputType c))

/-- The high-level inputs of all cases: pairs `(c, x)` with `x ∈ ⟦inputType c⟧_H`. -/
abbrev HighInput := Σ c : O.Case, objH (O.inputType c)

/-- The high-level outputs of all cases: pairs `(c, y)` with `y ∈ ⟦outputType c⟧_H`. -/
abbrev HighOutput := Σ c : O.Case, objH (O.outputType c)

/-- The **target mechanism** `𝕄_t`: answer each case at the low level, `(c, l) ↦ (c, low c l)`.
Inputs and outputs form codiscrete categories. -/
def lowMechanism : Codiscrete O.LowInput ⥤ Codiscrete O.LowOutput :=
  Codiscrete.functorOfFun fun x ↦ ⟨x.1, O.low x.1 x.2⟩

/-- The **proxy mechanism** `𝕄_p`: answer each case at the high level,
`(c, x) ↦ (c, high c x)`. -/
def highMechanism : Codiscrete O.HighInput ⥤ Codiscrete O.HighOutput :=
  Codiscrete.functorOfFun fun x ↦ ⟨x.1, O.high x.1 x.2⟩

/-- The **input transport** `𝘐𝕏`: read each low-level input as a high-level one by `τ`. -/
def inputTransport : Codiscrete O.LowInput ⥤ Codiscrete O.HighInput :=
  Codiscrete.functorOfFun fun x ↦ ⟨x.1, A.tau _ x.2⟩

/-- The **observation transport** `𝘐𝕐`: read each low-level output as a high-level one by
`τ`. -/
def observationTransport : Codiscrete O.LowOutput ⥤ Codiscrete O.HighOutput :=
  Codiscrete.functorOfFun fun x ↦ ⟨x.1, A.tau _ x.2⟩

/-- The **target evaluation** `𝕏_t`: the case `(c, l)` picks the input `l`. -/
def lowEvaluation : Discrete O.LowInput ⥤ Codiscrete O.LowInput :=
  Codiscrete.functor fun i ↦ i.as

/-- The **proxy evaluation** `𝕏_p`: the case `(c, l)` picks the input `τ(l)`. -/
def highEvaluation : Discrete O.LowInput ⥤ Codiscrete O.HighInput :=
  Codiscrete.functor fun i ↦ ⟨i.as.1, A.tau _ i.as.2⟩

/-- The **target explanation**: the low-level answers, as an ideal explanation (Eq. 5.3). -/
def targetExplanation :
    Explanation (Discrete O.LowInput) (Codiscrete O.LowInput) (Codiscrete O.LowOutput)
      (Codiscrete O.LowOutput) :=
  Explanation.ofMechanism O.lowEvaluation O.lowMechanism

/-- The **proxy explanation**: the high-level answers at the abstracted inputs, as an ideal
explanation (Eq. 5.3). -/
def proxyExplanation :
    Explanation (Discrete O.LowInput) (Codiscrete O.HighInput) (Codiscrete O.HighOutput)
      (Codiscrete O.HighOutput) :=
  Explanation.ofMechanism O.highEvaluation O.highMechanism

/-- The interpretation between the two ideal explanations (Equations 5.3 and 5.8). The
transports are `τ`, and each gap is the unique arrow of a codiscrete category. -/
def idealInterpretation :
    IdealInterpretation O.lowEvaluation O.lowMechanism O.highEvaluation O.highMechanism where
  inputTransport := O.inputTransport
  observationTransport := O.observationTransport
  evaluationGap := Codiscrete.natTrans
  observationGap := Codiscrete.natTrans
  mechanismGap := Codiscrete.natTrans

/-- **The interpretation of an L-T type alignment** (Figure 7, Equation 5.7). The target
explanation answers the obligations at the low level, the proxy at the high level, and the
transports are `τ`. -/
def interpretation : Wanderings.Interpretation O.targetExplanation O.proxyExplanation :=
  O.idealInterpretation.toInterpretation

/-- The mechanism part `𝕀𝕄 = (τ, τ, φ𝕄)` of the interpretation (Equation 5.9). -/
def mechanismInterpretation : MechanismInterpretation O.lowMechanism O.highMechanism :=
  O.interpretation.mechanismPart

/-- **The mechanism square commutes exactly when the obligations hold.** In Wanderings'
notation, `𝘐𝕐 ∘ 𝕄_t = 𝕄_p ∘ 𝘐𝕏`; in L-T's, `τ_Y ∘ f_L = f_H ∘ τ_X` for every case. -/
theorem mechanism_comm_iff :
    O.lowMechanism ⋙ O.observationTransport = O.inputTransport ⋙ O.highMechanism ↔
      O.Consistent := by
  rw [codiscrete_functor_eq_iff, consistent_iff_forall]
  constructor
  · intro h c l
    simpa [lowMechanism, highMechanism, inputTransport, observationTransport,
      Codiscrete.functorOfFun, Codiscrete.functor] using h ⟨⟨c, l⟩⟩
  · rintro h ⟨⟨c, l⟩⟩
    simpa [lowMechanism, highMechanism, inputTransport, observationTransport,
      Codiscrete.functorOfFun, Codiscrete.functor] using h c l

/-- **The observation square commutes exactly when the obligations hold.** The target observes
`f_L(l)` and the proxy observes `f_H(τ l)`, on every case `(c, l)`. -/
theorem observation_comm_iff :
    O.targetExplanation.observation ⋙ O.observationTransport = O.proxyExplanation.observation ↔
      O.Consistent := by
  rw [codiscrete_functor_eq_iff, consistent_iff_forall]
  constructor
  · intro h c l
    simpa [targetExplanation, proxyExplanation, Explanation.ofMechanism, lowEvaluation,
      highEvaluation, lowMechanism, highMechanism, observationTransport, Codiscrete.functorOfFun,
      Codiscrete.functor] using h ⟨⟨c, l⟩⟩
  · rintro h ⟨⟨c, l⟩⟩
    simpa [targetExplanation, proxyExplanation, Explanation.ofMechanism, lowEvaluation,
      highEvaluation, lowMechanism, highMechanism, observationTransport, Codiscrete.functorOfFun,
      Codiscrete.functor] using h c l

/-- **Perfect transport exactly when the obligations hold** (Equation 5.17). Perfect
transport asks five squares to commute, one for each arrow of the shape: evaluation,
observation, mechanism, analysis and synthesis. Here the evaluation, analysis and synthesis
squares always commute. The observation and mechanism squares commute exactly when every
obligation is consistent. In an ideal explanation the prediction is the observation, so `τ` on
outputs serves as both the observation and the prediction transport. -/
theorem perfectTransport_iff :
    Wanderings.Interpretation.PerfectTransport O.targetExplanation O.proxyExplanation
        O.inputTransport O.observationTransport O.observationTransport ↔ O.Consistent := by
  refine ⟨fun h ↦ O.mechanism_comm_iff.1 h.mechanism_eq, fun h ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact codiscrete_functor_ext fun _ ↦ rfl
  · exact O.observation_comm_iff.2 h
  · exact O.mechanism_comm_iff.2 h
  · exact codiscrete_functor_ext fun _ ↦ rfl
  · exact codiscrete_functor_ext fun _ ↦ rfl

/-- **Strict exactly when consistent.** The interpretation of a family of obligations is
strict (every gap an identity, Equation 5.17) exactly when every obligation is consistent
(Equation (15)). -/
theorem isStrict_iff : O.interpretation.IsStrict ↔ O.Consistent :=
  (Interpretation.isStrict_iff_perfectTransport _).trans O.perfectTransport_iff

/-! ### The discrete encoding: a gap exists only when the square commutes -/

/-- The target mechanism, between discrete categories (categories whose only arrows are
identities). -/
def discreteLowMechanism : Discrete O.LowInput ⥤ Discrete O.LowOutput :=
  Discrete.functor fun x ↦ ⟨⟨x.1, O.low x.1 x.2⟩⟩

/-- The proxy mechanism on discrete categories. -/
def discreteHighMechanism : Discrete O.HighInput ⥤ Discrete O.HighOutput :=
  Discrete.functor fun x ↦ ⟨⟨x.1, O.high x.1 x.2⟩⟩

/-- The input transport `τ` on discrete categories. -/
def discreteInputTransport : Discrete O.LowInput ⥤ Discrete O.HighInput :=
  Discrete.functor fun x ↦ ⟨⟨x.1, A.tau _ x.2⟩⟩

/-- The output transport `τ` on discrete categories. -/
def discreteOutputTransport : Discrete O.LowOutput ⥤ Discrete O.HighOutput :=
  Discrete.functor fun x ↦ ⟨⟨x.1, A.tau _ x.2⟩⟩

/-- **In the discrete encoding a gap is a proof of consistency.** A mechanism gap
`φ𝕄 : 𝘐𝕐 ∘ 𝕄_t ⇒ 𝕄_p ∘ 𝘐𝕏` between discrete categories exists exactly when every obligation
is consistent. So with discrete categories a gap can only say yes or no. -/
theorem nonempty_discreteGap_iff :
    Nonempty (O.discreteLowMechanism ⋙ O.discreteOutputTransport ⟶
      O.discreteInputTransport ⋙ O.discreteHighMechanism) ↔ O.Consistent := by
  rw [consistent_iff_forall]
  constructor
  · rintro ⟨gap⟩ c l
    have h := Discrete.eq_of_hom (gap.app ⟨⟨c, l⟩⟩)
    simpa [discreteLowMechanism, discreteHighMechanism, discreteInputTransport,
      discreteOutputTransport] using h
  · intro h
    refine ⟨Discrete.natTrans fun ⟨⟨c, l⟩⟩ ↦ eqToHom ?_⟩
    simp [discreteLowMechanism, discreteHighMechanism, discreteInputTransport,
      discreteOutputTransport, h c l]

end Obligations

/-! ### Downward and upward abstractions as families of obligations -/

variable {QL : QuerySignature.{w₁, w₂}} {QH : QuerySignature.{w₃, w₄}}
  {ML : QueryModel QL (Type u)} {MH : QueryModel QH (Type u)}

/-- **The obligations of a query map** (Definition 15). One case for each high-level query
`q : X → Y`: the low-level answer `⟦π q⟧_L` must be consistent with the high-level answer
`⟦q⟧_H`. -/
def queryObligations (A : TypeAlignment ML.obj MH.obj)
    (queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (A.typeMap X) (A.typeMap Y)) :
    Obligations A where
  Case := Σ X Y : QH.Ty, QH.Query X Y
  inputType c := c.1
  outputType c := c.2.1
  low c := ML.sem (queryMap c.2.2)
  high c := MH.sem c.2.2

/-- The obligations of a query map hold exactly when every high-level query is consistent with
its low-level image, which is the condition of Definition 15. -/
theorem queryObligations_consistent_iff (A : TypeAlignment ML.obj MH.obj)
    (queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (A.typeMap X) (A.typeMap Y)) :
    (queryObligations A queryMap).Consistent ↔
      ∀ {X Y : QH.Ty} (q : QH.Query X Y), A.Consistent (ML.sem (queryMap q)) (MH.sem q) :=
  ⟨fun h _ _ q ↦ h ⟨_, _, q⟩, fun h c ↦ h c.2.2⟩

/-- **L-T to Wanderings and back, for downward abstractions.** A type alignment with a query
map satisfies Definition 15 exactly when its interpretation is strict (Equation 5.17). -/
theorem isStrict_iff_downward (A : TypeAlignment ML.obj MH.obj)
    (queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (A.typeMap X) (A.typeMap Y)) :
    (queryObligations A queryMap).interpretation.IsStrict ↔
      ∀ {X Y : QH.Ty} (q : QH.Query X Y), A.Consistent (ML.sem (queryMap q)) (MH.sem q) :=
  (Obligations.isStrict_iff _).trans (queryObligations_consistent_iff A queryMap)

/-- Build a downward abstraction (Definition 15) from a type alignment and a query map whose
interpretation is strict. -/
def downwardOfIsStrict (A : TypeAlignment ML.obj MH.obj)
    (queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (A.typeMap X) (A.typeMap Y))
    (h : (queryObligations A queryMap).interpretation.IsStrict) :
    DownwardAbstraction ML MH where
  toTypeAlignment := A
  queryMap := queryMap
  consistent := (isStrict_iff_downward A queryMap).1 h

/-- The obligations of a downward abstraction: one for each high-level query. -/
def downwardObligations (D : DownwardAbstraction ML MH) :
    Obligations D.toTypeAlignment :=
  queryObligations D.toTypeAlignment D.queryMap

/-- **A downward abstraction gives a strict interpretation** (Definition 15 to Equation 5.17).
-/
theorem downward_isStrict (D : DownwardAbstraction ML MH) :
    (downwardObligations D).interpretation.IsStrict :=
  (isStrict_iff_downward D.toTypeAlignment D.queryMap).2 D.consistent

/-- The obligations of an upward abstraction (Definition 16): one case for each pair
`(q_L, q_H)` with `ω q_L = q_H`. -/
def upwardObligations (U : UpwardAbstraction ML MH) :
    Obligations U.toTypeAlignment where
  Case := Σ X Y : QH.Ty,
    {pair : QL.Query (U.typeMap X) (U.typeMap Y) × QH.Query X Y // U.omega pair.1 = some pair.2}
  inputType c := c.1
  outputType c := c.2.1
  low c := ML.sem c.2.2.val.1
  high c := MH.sem c.2.2.val.2

/-- Every high-level query occurs in some case of an upward abstraction's obligations, because
`ω` is surjective (Definition 16). So the upward obligations check every high-level query. -/
theorem upward_cases_cover (U : UpwardAbstraction ML MH) :
    Function.Surjective fun c : (upwardObligations U).Case ↦
      (⟨c.1, c.2.1, c.2.2.val.2⟩ : Σ X Y : QH.Ty, QH.Query X Y) := by
  rintro ⟨X, Y, q⟩
  obtain ⟨qL, h⟩ := U.omega_surjective q
  exact ⟨⟨X, Y, ⟨(qL, q), h⟩⟩, rfl⟩

/-- **An upward abstraction gives a strict interpretation** (Definition 16 to Equation 5.17).
-/
theorem upward_isStrict (U : UpwardAbstraction ML MH) :
    (upwardObligations U).interpretation.IsStrict :=
  (upwardObligations U).isStrict_iff.2 fun c ↦ U.consistent _ _ c.2.2.property

end CompositionalWanderings
