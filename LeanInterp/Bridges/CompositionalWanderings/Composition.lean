import LeanInterp.Bridges.CompositionalWanderings.Approximate
import LeanInterp.Wanderings.Composition

/-!
# Composition on both sides of the bridge

L-T's Proposition 17 composes abstractions: from `L ⇄ M` and `M ⇄ H` we get `L ⇄ H`, with
query map `π ∘ π'` and abstraction map `τ' ∘ τ`. Wanderings' Equation 7.15 composes
interpretations, and `MechanismInterpretation.comp` pastes two mechanism squares side by side.

We show that the bridge respects composition, exactly and quantitatively.

* **Exactly.** The mechanism interpretation of a composite alignment is the composite of the
  mechanism interpretations (`QueryAlignment.mechanismInterpretation_comp`), and the identity
  alignment gives the identity interpretation (`QueryAlignment.mechanismInterpretation_id`).
* **Quantitatively.** Defects add up along a chain, the first one stretched by the Lipschitz
  constant of the second abstraction map (`QueryAlignment.defect_comp_le`). With defects zero
  this is Proposition 17 again. The bound is attained in `ShiftExample`.

To state the quantitative version we need alignments that may fail Equation (15). A
`QueryAlignment` is a downward abstraction (Definition 15) without the consistency condition.
It is our addition: L-T do not name it.
-/

noncomputable section

namespace CompositionalWanderings

open CategoryTheory CompositionalAbstraction Wanderings
open scoped ENNReal

universe w₁ w₂ w₃ w₄ w₅ w₆ u

variable {QL : QuerySignature.{w₁, w₂}} {QM : QuerySignature.{w₃, w₄}}
  {QH : QuerySignature.{w₅, w₆}}
  {ML : QueryModel QL (Type u)} {MM : QueryModel QM (Type u)} {MH : QueryModel QH (Type u)}

/-- **A query alignment**: a type alignment (Definition 14) with a map sending each high-level
query `q` to a low-level query `π q`, as in Definition 15, but with no consistency asked. Its
defect measures how far it is from a downward abstraction. -/
structure QueryAlignment (ML : QueryModel QL (Type u)) (MH : QueryModel QH (Type u)) extends
    TypeAlignment ML.obj MH.obj where
  /-- The map on queries, from high level down to low level. -/
  queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (typeMap X) (typeMap Y)

namespace QueryAlignment

/-- The query alignment underlying a downward abstraction: forget consistency. -/
def ofDownward (D : DownwardAbstraction ML MH) : QueryAlignment ML MH :=
  ⟨D.toTypeAlignment, D.queryMap⟩

/-- The obligations of a query alignment: one per high-level query (Definition 15). -/
def obligations (A : QueryAlignment ML MH) : Obligations A.toTypeAlignment :=
  queryObligations A.toTypeAlignment A.queryMap

/-- **The defect of a query alignment**: Wanderings' size of the observation gap of its
interpretation, for metrics `d Y` on the high-level types. -/
def defect (A : QueryAlignment ML MH) (d : ∀ Y : QH.Ty, Wanderings.LawvereMetric (MH.obj Y)) :
    ℝ≥0∞ :=
  A.obligations.defect d

/-- A downward abstraction has defect zero, for any metrics. -/
theorem defect_ofDownward (D : DownwardAbstraction ML MH)
    (d : ∀ Y : QH.Ty, Wanderings.LawvereMetric (MH.obj Y)) : (ofDownward D).defect d = 0 :=
  Obligations.defect_eq_zero_of_consistent _ _ fun c ↦ D.consistent c.2.2

/-- **Zero defect gives a downward abstraction** (Definition 15), when the metrics separate
points. -/
def toDownward (A : QueryAlignment ML MH) {d : ∀ Y : QH.Ty, Wanderings.LawvereMetric (MH.obj Y)}
    (hsep : ∀ Y, LawvereMetric.Separates (d Y)) (h : A.defect d = 0) :
    DownwardAbstraction ML MH where
  toTypeAlignment := A.toTypeAlignment
  queryMap := A.queryMap
  consistent q := ((A.obligations.defect_eq_zero_iff d hsep).1 h) ⟨_, _, q⟩

/-- **Proposition 17 for query alignments.** Compose the maps on types and queries, and read off
with `τ` and then `τ'`. -/
def comp (A : QueryAlignment ML MM) (B : QueryAlignment MM MH) : QueryAlignment ML MH where
  toTypeAlignment := A.toTypeAlignment.comp B.toTypeAlignment
  queryMap q := A.queryMap (B.queryMap q)

/-- Composing query alignments agrees with composing downward abstractions (Prop. 17). -/
theorem ofDownward_comp (D : DownwardAbstraction ML MM) (E : DownwardAbstraction MM MH) :
    ofDownward (D.comp E) = (ofDownward D).comp (ofDownward E) := rfl

/-- The identity query alignment of a model: identity maps everywhere. -/
def id (M : QueryModel QH (Type u)) : QueryAlignment M M where
  typeMap X := X
  tau X := 𝟙 (M.obj X)
  tau_epi _ := (types_epi_iff _).2 Function.surjective_id
  tau_deterministic _ := types_deterministic _
  queryMap q := q

/-! ### The bridge respects composition exactly -/

/-- The obligations of `A` that composition with `B` uses: one per high-level query `q` of
`H`, comparing `⟦π (π' q)⟧_L` with `⟦π' q⟧_M`. -/
def alongObligations (A : QueryAlignment ML MM) (B : QueryAlignment MM MH) :
    Obligations A.toTypeAlignment where
  Case := Σ X Y : QH.Ty, QH.Query X Y
  inputType c := B.typeMap c.1
  outputType c := B.typeMap c.2.1
  low c := ML.sem (A.queryMap (B.queryMap c.2.2))
  high c := MM.sem (B.queryMap c.2.2)

/-- **The bridge respects composition** (Proposition 17 against Equation 7.15). The mechanism
interpretation of the composite `A ∘ B` is Wanderings' composite of the mechanism
interpretation of `A` (on the queries that `B` uses) with that of `B`. -/
theorem mechanismInterpretation_comp (A : QueryAlignment ML MM) (B : QueryAlignment MM MH) :
    (alongObligations A B).mechanismInterpretation.comp B.obligations.mechanismInterpretation =
      (A.comp B).obligations.mechanismInterpretation :=
  MechanismInterpretation.ext (codiscrete_functor_ext fun _ ↦ rfl)
    (codiscrete_functor_ext fun _ ↦ rfl) fun _ ↦ Subsingleton.elim _ _

/-- **The bridge sends identities to identities.** The identity alignment gives Wanderings'
identity mechanism interpretation. -/
theorem mechanismInterpretation_id (M : QueryModel QH (Type u)) :
    (id M).obligations.mechanismInterpretation = MechanismInterpretation.id _ :=
  MechanismInterpretation.ext (codiscrete_functor_ext fun _ ↦ rfl)
    (codiscrete_functor_ext fun _ ↦ rfl) fun _ ↦ Subsingleton.elim _ _

/-- The queries that composition uses are among all queries, so their defect is at most the
whole defect. -/
theorem defect_along_le (A : QueryAlignment ML MM) (B : QueryAlignment MM MH)
    (d : ∀ Y : QM.Ty, Wanderings.LawvereMetric (MM.obj Y)) :
    (alongObligations A B).defect d ≤ A.defect d :=
  ((alongObligations A B).defect_le_iff d).2 fun c l ↦
    A.obligations.dist_le_defect d ⟨_, _, B.queryMap c.2.2⟩ l

/-! ### The bridge respects composition quantitatively -/

/-- **Defects add up along a chain** (a quantitative Proposition 17). If each `τ'_Y` of the
second alignment stretches distances by at most `L`, the defect of the composite is at most
`L` times the defect of the first plus the defect of the second:
`defect(A ∘ B) ≤ L · defect(A) + defect(B)`. -/
theorem defect_comp_le (A : QueryAlignment ML MM) (B : QueryAlignment MM MH)
    (dM : ∀ Y : QM.Ty, Wanderings.LawvereMetric (MM.obj Y))
    (dH : ∀ Y : QH.Ty, Wanderings.LawvereMetric (MH.obj Y)) {L : ℝ≥0∞}
    (lipschitz : ∀ Y, LawvereMetric.IsLipschitz (dM (B.typeMap Y)) (dH Y) L (B.tau Y)) :
    (A.comp B).defect dH ≤ L * A.defect dM + B.defect dH := by
  refine ((A.comp B).obligations.defect_le_iff dH).2 ?_
  rintro ⟨X, Y, q⟩ l
  -- `m` is the abstracted input at the middle level; `fM` is the middle-level answer.
  set m := A.tau _ l
  set fM := MM.sem (B.queryMap q)
  have first :
      (dM (B.typeMap Y)).dist (A.tau _ (ML.sem (A.queryMap (B.queryMap q)) l)) (fM m) ≤
        A.defect dM :=
    A.obligations.dist_le_defect dM ⟨_, _, B.queryMap q⟩ l
  have second : (dH Y).dist (B.tau Y (fM m)) (MH.sem q (B.tau X m)) ≤ B.defect dH :=
    B.obligations.dist_le_defect dH ⟨X, Y, q⟩ m
  calc (dH Y).dist (B.tau Y (A.tau _ (ML.sem (A.queryMap (B.queryMap q)) l)))
          (MH.sem q (B.tau X m))
      ≤ (dH Y).dist (B.tau Y (A.tau _ (ML.sem (A.queryMap (B.queryMap q)) l))) (B.tau Y (fM m))
        + (dH Y).dist (B.tau Y (fM m)) (MH.sem q (B.tau X m)) := (dH Y).triangle _ _ _
    _ ≤ L * A.defect dM + B.defect dH :=
        add_le_add ((lipschitz Y _ _).trans (mul_le_mul_right first L)) second

end QueryAlignment

/-! ### The composition bound is attained: shifting real numbers -/

namespace ShiftExample

/-- A query signature with one type and one query. -/
abbrev signature : QuerySignature.{0, 0} := ⟨Unit, fun _ _ ↦ Unit⟩

/-- The model whose values are real numbers and whose one query adds `k`. -/
abbrev shiftModel (k : ℝ) : QueryModel signature (Type) :=
  ⟨fun _ ↦ ℝ, fun _ ↦ TypeCat.ofHom (· + k)⟩

/-- The identity alignment from the model that adds `j` to the model that adds `k`. It reads
real numbers as themselves, so it fails Equation (15) by `|j - k|` at every input. -/
def shiftAlignment (j k : ℝ) : QueryAlignment (shiftModel j) (shiftModel k) where
  typeMap X := X
  tau _ := 𝟙 ℝ
  tau_epi _ := (types_epi_iff _).2 Function.surjective_id
  tau_deterministic _ := types_deterministic _
  queryMap q := q

/-- The usual distance on real numbers, for every type of the signature. -/
abbrev realMetric : ∀ _ : Unit, Wanderings.LawvereMetric ℝ :=
  fun _ ↦ Wanderings.LawvereMetric.ofEMetric ℝ

/-- The defect of a shift alignment is `|j - k|`. -/
theorem shiftAlignment_defect (j k : ℝ) :
    (shiftAlignment j k).defect realMetric = ENNReal.ofReal |j - k| := by
  rw [QueryAlignment.defect, Obligations.defect_eq_iSup]
  have pointwise : ∀ x : ℝ, edist (x + j) (x + k) = ENNReal.ofReal |j - k| := fun x ↦ by
    rw [edist_dist, Real.dist_eq, add_sub_add_left_eq_sub]
  simp [shiftAlignment, QueryAlignment.obligations, queryObligations,
    Wanderings.LawvereMetric.ofEMetric, pointwise]

/-- The usual distance on real numbers separates points. -/
theorem realMetric_separates : ∀ Y, LawvereMetric.Separates (realMetric Y) :=
  fun _ ↦ LawvereMetric.ofEMetric_separates ℝ

/-- **Strict exactly when there is no shift.** With a metric that separates points, the
interpretation of the shift alignment is strict exactly when `j = k`. This checks
`Obligations.isStrict_iff_defect_eq_zero` on a case where its hypothesis holds and the defect
can be positive. -/
theorem shift_isStrict_iff (j k : ℝ) :
    (shiftAlignment j k).obligations.interpretation.IsStrict ↔ j = k := by
  rw [Obligations.isStrict_iff_defect_eq_zero _ realMetric realMetric_separates,
    ← QueryAlignment.defect, shiftAlignment_defect, ENNReal.ofReal_eq_zero, abs_nonpos_iff,
    sub_eq_zero]

/-- The composite of the shifts by `2 → 1` and `1 → 0` has defect `2`. -/
theorem comp_defect :
    ((shiftAlignment 2 1).comp (shiftAlignment 1 0)).defect realMetric = 2 := by
  rw [QueryAlignment.defect, Obligations.defect_eq_iSup]
  have pointwise : ∀ x : ℝ, edist (x + 2) x = 2 := fun x ↦ by
    rw [edist_dist, Real.dist_eq, add_sub_cancel_left]
    norm_num
  simp [shiftAlignment, QueryAlignment.comp, TypeAlignment.comp, QueryAlignment.obligations,
    queryObligations, Wanderings.LawvereMetric.ofEMetric, pointwise]

/-- The identity map on real numbers is `1`-Lipschitz, so `QueryAlignment.defect_comp_le`
applies with `L = 1`. -/
theorem lipschitz_one :
    ∀ Y, LawvereMetric.IsLipschitz (realMetric ((shiftAlignment 1 0).typeMap Y)) (realMetric Y) 1
      ((shiftAlignment 1 0).tau Y) := by
  intro Y a b
  simp [shiftAlignment]

/-- **The bound of `defect_comp_le` is attained.** Both defects are `1`, so neither alignment is
a downward abstraction, the Lipschitz hypothesis holds with `L = 1`, and the composite has
defect exactly `1 · 1 + 1 = 2`. -/
theorem defect_comp_attained :
    ((shiftAlignment 2 1).comp (shiftAlignment 1 0)).defect realMetric =
        1 * (shiftAlignment 2 1).defect realMetric + (shiftAlignment 1 0).defect realMetric ∧
      (shiftAlignment 2 1).defect realMetric = 1 ∧ (shiftAlignment 1 0).defect realMetric = 1 := by
  simp only [comp_defect, shiftAlignment_defect]
  norm_num

end ShiftExample

end CompositionalWanderings
