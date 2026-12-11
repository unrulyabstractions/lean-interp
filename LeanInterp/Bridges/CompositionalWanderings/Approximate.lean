import LeanInterp.Bridges.CompositionalWanderings.Consistency
import LeanInterp.CompositionalAbstraction.Examples.Toy

/-!
# Approximate abstraction: the size of the gap

L-T (arXiv:2602.16612, Section 4) ask Equation (15) to hold exactly. Wanderings (Section 6,
"Observational Faithfulness") measures how far an interpretation is from strict: put a Lawvere
metric `d` on the proxy's observations and take the size of the observation gap,
`‖φ𝕐‖ = sup_i d(𝘐𝕐 (𝕐_t i), 𝕐_p i)`.

Applied to the interpretation of a family of L-T obligations (`Obligations.interpretation`),
this size is the **consistency defect**: the largest distance, over all cases `c` and low-level
inputs `l`, between `τ(f_L l)` and `f_H(τ l)`. It is a quantitative version of Equation (15).

## Main results

* `Obligations.defect`: the defect, defined as Wanderings' size of the observation gap.
* `Obligations.defect_eq_iSup`: the defect spelled out as a supremum over cases and inputs.
* `Obligations.defect_eq_zero_iff`: when every metric separates points, defect zero means the
  obligations hold exactly, so the interpretation is strict (`isStrict_iff_defect_eq_zero`).
* `ToyExample`: L-T's toy abstraction (count, then "is the count 2?") gives a strict
  interpretation, and the reading "is the count nonzero?" does not.
* `BlindExample`: separation is needed. A Lawvere metric that cannot tell outputs apart gives
  defect zero to a pair of answers that is not consistent.
-/

noncomputable section

namespace CompositionalWanderings

open CategoryTheory CompositionalAbstraction Wanderings
open scoped ENNReal

universe w w₁ w₂ u

variable {TL : Type w₁} {TH : Type w₂} {objL : TL → Type u} {objH : TH → Type u}
  {A : TypeAlignment objL objH}

namespace Obligations

variable (O : Obligations.{w} A) (d : ∀ Y : TH, Wanderings.LawvereMetric (objH Y))

/-- The metric on the proxy's observations: two outputs of the same case are compared by the
metric of that case's high-level output type; outputs of different cases are infinitely far
apart. -/
def outputMetric : Wanderings.LawvereMetric (Codiscrete O.HighOutput) :=
  (LawvereMetric.sigma fun c ↦ d (O.target c)).comap Codiscrete.as

/-- **The consistency defect** (Section 6 applied to Equation (15)). It is Wanderings' size
`‖φ𝕐‖` of the observation gap of the interpretation: the largest distance between the
transported low-level answer and the high-level answer, over all cases. -/
def defect : ℝ≥0∞ :=
  (O.outputMetric d).size O.interpretation.observationGap

/-- At the case `(c, l)`, the distance that the size of the observation gap measures is the
distance between `τ(f_L l)` and `f_H(τ l)` for the metric of the output type of `c`. -/
theorem outputMetric_dist_case (c : O.Case) (l : objL (A.typeMap (O.source c))) :
    (O.outputMetric d).dist ((O.targetExplanation.observation ⋙ O.outputTransport).obj ⟨⟨c, l⟩⟩)
        (O.proxyExplanation.observation.obj ⟨⟨c, l⟩⟩) =
      (d (O.target c)).dist (A.tau _ (O.low c l)) (O.high c (A.tau _ l)) :=
  LawvereMetric.sigma_dist_mk (fun c ↦ d (O.target c)) c _ _

/-- Each pointwise failure of Equation (15) is at most the defect. -/
theorem dist_le_defect (c : O.Case) (l : objL (A.typeMap (O.source c))) :
    (d (O.target c)).dist (A.tau _ (O.low c l)) (O.high c (A.tau _ l)) ≤ O.defect d := by
  rw [← O.outputMetric_dist_case d c l]
  exact (O.outputMetric d).dist_le_supDist _ _ _

/-- The defect is at most `ε` exactly when every case and every low-level input misses
Equation (15) by at most `ε`. -/
theorem defect_le_iff {ε : ℝ≥0∞} :
    O.defect d ≤ ε ↔
      ∀ c l, (d (O.target c)).dist (A.tau _ (O.low c l)) (O.high c (A.tau _ l)) ≤ ε := by
  refine ⟨fun h c l ↦ (O.dist_le_defect d c l).trans h, fun h ↦ ?_⟩
  refine ((O.outputMetric d).supDist_le_iff).2 ?_
  rintro ⟨⟨c, l⟩⟩
  exact (O.outputMetric_dist_case d c l).trans_le (h c l)

/-- **The defect, spelled out**: the supremum over cases `c` and low-level inputs `l` of
`d(τ(f_L l), f_H(τ l))`. -/
theorem defect_eq_iSup :
    O.defect d =
      ⨆ c, ⨆ l, (d (O.target c)).dist (A.tau _ (O.low c l)) (O.high c (A.tau _ l)) :=
  le_antisymm ((O.defect_le_iff d).2 fun c l ↦ le_iSup₂_of_le c l le_rfl)
    (iSup₂_le fun c l ↦ O.dist_le_defect d c l)

/-- Consistent obligations have defect zero, for any choice of metrics. -/
theorem defect_eq_zero_of_consistent (h : O.Consistent) : O.defect d = 0 := by
  refine le_antisymm ((O.defect_le_iff d).2 fun c l ↦ ?_) zero_le
  rw [(O.consistent_iff_forall).1 h c l, (d _).dist_self]

/-- **Zero gap means exact abstraction.** When every metric separates points (distance zero
means equality), the defect is zero exactly when every obligation holds exactly. -/
theorem defect_eq_zero_iff (hsep : ∀ Y, LawvereMetric.Separates (d Y)) :
    O.defect d = 0 ↔ O.Consistent := by
  refine ⟨fun h ↦ (O.consistent_iff_forall).2 fun c l ↦ hsep _ _ _ ?_,
    O.defect_eq_zero_of_consistent d⟩
  exact le_antisymm (h ▸ O.dist_le_defect d c l) zero_le

/-- **Strict exactly when the gap has size zero**, for metrics that separate points. This joins
Equation 5.17 (strict), Section 6 (size zero) and Equation (15) (consistency). -/
theorem isStrict_iff_defect_eq_zero (hsep : ∀ Y, LawvereMetric.Separates (d Y)) :
    O.interpretation.IsStrict ↔ O.defect d = 0 :=
  O.isStrict_iff.trans (O.defect_eq_zero_iff d hsep).symm

end Obligations

/-! ### L-T's toy abstraction, through the bridge -/

namespace ToyExample

open CompositionalAbstraction.Examples.Toy

/-- **L-T's toy downward abstraction gives a strict interpretation.** Counting two bits and
reading "is the count 2?" abstracts conjunction (`countAbstractsAnd`), so its interpretation
is strict (Equation 5.17), and its defect is zero for every choice of metrics. -/
theorem count_isStrict : (downwardObligations countAbstractsAnd).interpretation.IsStrict :=
  downward_isStrict countAbstractsAnd

/-- Reading a count as "at least one bit is on". -/
def atLeastOne : TypeAlignment lowModel.obj highModel.obj where
  typeMap X := X
  tau
    | .input => 𝟙 (Bool × Bool)
    | .output => TypeCat.ofHom fun c : Fin 3 ↦ decide (c ≠ 0)
  tau_epi
    | .input => (types_epi_iff _).2 Function.surjective_id
    | .output => (types_epi_iff _).2 fun b ↦ by
        cases b
        · exact ⟨(0 : Fin 3), rfl⟩
        · exact ⟨(1 : Fin 3), rfl⟩
  tau_deterministic _ := types_deterministic _

/-- The query map of the toy example: the one query goes to the one query. -/
def ioMap {X Y : ioSignature.Ty} (q : ioSignature.Query X Y) :
    ioSignature.Query (atLeastOne.typeMap X) (atLeastOne.typeMap Y) := q

/-- **Not every reading is an abstraction.** Reading counts as "at least one bit is on" is not
consistent with conjunction, so the interpretation is not strict. On the input
`(true, false)` the low level gives count `1`, read as `true`, while conjunction gives `false`.
-/
theorem atLeastOne_not_isStrict :
    ¬ (queryObligations atLeastOne ioMap).interpretation.IsStrict := by
  rw [isStrict_iff_downward]
  intro h
  have := (consistent_iff_forall atLeastOne _ _).1
    (h (X := IOType.input) (Y := IOType.output) ()) (true, false)
  exact Bool.noConfusion (show true = false from this)

end ToyExample

/-! ### Separation is needed: a metric blind to the outputs -/

namespace BlindExample

/-- A query signature with one type and one query. -/
def signature : QuerySignature.{0, 0} := ⟨PUnit, fun _ _ ↦ PUnit⟩

/-- The low-level model: the values are Booleans and the query negates. -/
def lowModel : QueryModel signature (Type) := ⟨fun _ ↦ Bool, fun _ ↦ TypeCat.ofHom not⟩

/-- The high-level model: the values are Booleans and the query does nothing. -/
def highModel : QueryModel signature (Type) := ⟨fun _ ↦ Bool, fun _ ↦ 𝟙 Bool⟩

/-- The identity type alignment. Its abstraction map is the identity, which is epic and
deterministic, so this is a type alignment in the sense of Definition 14. -/
def alignment : TypeAlignment lowModel.obj highModel.obj where
  typeMap X := X
  tau _ := 𝟙 Bool
  tau_epi _ := (types_epi_iff _).2 Function.surjective_id
  tau_deterministic _ := types_deterministic _

/-- The identity map on queries. -/
def queryMap {X Y : signature.Ty} (q : signature.Query X Y) :
    signature.Query (alignment.typeMap X) (alignment.typeMap Y) := q

/-- A Lawvere metric on Booleans that puts every pair at distance zero. It is a legitimate
Lawvere metric (footnote 41 pulls distances back along maps in the same way), but it cannot
see the outputs. -/
def blindMetric : Wanderings.LawvereMetric Bool :=
  (LawvereMetric.discrete Unit).comap fun _ ↦ ()

/-- The blind metric does not separate points. -/
theorem blindMetric_not_separates : ¬ LawvereMetric.Separates blindMetric := by
  intro h
  have := h true false (by simp [blindMetric, LawvereMetric.comap, LawvereMetric.discrete])
  exact Bool.noConfusion this

/-- **Zero gap without exact abstraction.** Under the blind metric the gap between negation
and the identity has size zero, yet negation is not consistent with the identity, so the type
alignment and query map are not a downward abstraction (Definition 15). The hypothesis that
metrics separate points in `Obligations.defect_eq_zero_iff` cannot be dropped. -/
theorem defect_zero_not_downward :
    (queryObligations alignment queryMap).defect (fun _ ↦ blindMetric) = 0 ∧
      ¬ ∀ {X Y : signature.Ty} (q : signature.Query X Y),
        alignment.Consistent (lowModel.sem (queryMap q)) (highModel.sem q) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · refine le_antisymm ((Obligations.defect_le_iff _ _).2 fun _ _ ↦ ?_) zero_le
    simp [blindMetric, LawvereMetric.comap, LawvereMetric.discrete]
  · have := (consistent_iff_forall alignment _ _).1 (h (X := PUnit.unit) (Y := PUnit.unit)
      PUnit.unit) true
    exact Bool.false_ne_true this

end BlindExample

end CompositionalWanderings
