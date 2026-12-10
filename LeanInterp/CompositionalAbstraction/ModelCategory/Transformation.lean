import LeanInterp.CompositionalAbstraction.ModelCategory.Abstraction

/-!
# Transformations: abstractions as spans of maps (Appendix F.3, Equation (74))

After Definition 81 the paper treats upward and downward abstractions together. A
**transformation** `L → H` is a pair of maps out of a middle model `M`:

  `Q_L ⟵π Q_M ⟶ω Q_H`.

The right leg `ω` must be strict, surjective, and the identity on types. Read from left to right,
a middle query `q` stands for the low-level query `π q` and for the high-level query `ω q`, and the
two are consistent.

* An upward abstraction (Definition 16) is a transformation whose left leg is injective on
  generators: take the middle queries to be the low-level queries on which `ω` is defined. This
  is Proposition 78 (`UpwardAbstraction.toSpanLower`, `UpwardAbstraction.toSpanUpperDownward`).
* A downward abstraction (Definition 15) is a transformation whose right leg is a bijection on
  generators: take the middle model to be the high-level model and `ω` to be the identity.

We also check that composing downward abstractions (Proposition 17) is composing their maps in
`Model(C)`.

## Main declarations

* `Model.Transformation`: the transformations of (74).
* `UpwardAbstraction.toTransformation`, `UpwardAbstraction.toTransformation_lower_injective`.
* `DownwardAbstraction.toTransformation`.
* `Model.ofDownward_comp`: Proposition 17 as composition in `Model(C)`.
-/

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory

universe a b v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

namespace Model

variable {QL QM QH : QuerySignature.{a, b}} {ML : QueryModel QL C} {MM : QueryModel QM C}
  {MH : QueryModel QH C}

/-- **Equation (74), transformations.** A middle model whose types are the high-level types,
with two maps out of it: `π` down to the low-level queries and `ω` up to the high-level queries.
The map `ω` is the identity on types, strict, and surjective on generators. -/
structure Transformation (ML : QueryModel QL C) (MH : QueryModel QH C) where
  /-- The middle queries between two high-level types. -/
  MidQuery : QH.Ty → QH.Ty → Type b
  /-- The middle model, which answers the middle queries. -/
  mid : QueryModel ⟨QH.Ty, MidQuery⟩ C
  /-- The map `π : Q_M ⟶ Q_L`, which reads each middle query as a low-level query. -/
  lower : MapHom mid ML
  /-- The map `ω : Q_M ⟶ Q_H`, which reads each middle query as a high-level query. -/
  upper : MapHom mid MH
  /-- The map `ω` is the identity on types. -/
  upper_typeMap : ∀ X, upper.typeMap X = X
  /-- The map `ω` is strict: a middle query has the answer of its high-level image. -/
  upper_strict : upper.hom.IsStrict
  /-- The map `ω` is surjective: every high-level query is the image of a middle query. -/
  upper_surjective : GenSurjective upper.typeMap upper.queryMap

/-- A downward abstraction whose abstraction maps are identities gives a strict map. -/
theorem ofDownward_isStrict_of_tau_eq_id (D : DownwardAbstraction ML MH)
    (hD : ∀ X, ∃ h : ML.obj (D.typeMap X) = MH.obj X, D.tau X = eqToHom h) :
    (ofDownward D).IsStrict :=
  Hom.isStrict_of_app _ fun X ↦ by
    obtain ⟨h, hX⟩ := hD X
    exact ⟨h, (ofDownward_tau_app D X).trans hX⟩

/-- **Proposition 17 in `Model(C)`.** The map of a composite downward abstraction is the composite
of the maps: `π_{D ∘ E} = π_E ≫ π_D`. -/
theorem ofDownward_comp (D : DownwardAbstraction ML MM) (E : DownwardAbstraction MM MH) :
    ofDownward (D.comp E) = ofDownward E ≫ ofDownward D := by
  have hfun : (ofDownward (D.comp E)).functor = (ofDownward E ≫ ofDownward D).functor := by
    refine Paths.ext_functor (V := QH.Vertices) rfl fun X Y e ↦ ?_
    have hL : (ofDownward (D.comp E)).functor.map e.toPath = (D.queryMap (E.queryMap e)).toFree :=
      Paths.lift_toPath _ e
    have hR : (ofDownward E ≫ ofDownward D).functor.map e.toPath =
        (D.queryMap (E.queryMap e)).toFree := by
      change (ofDownward D).functor.map ((ofDownward E).functor.map e.toPath) = _
      erw [Paths.lift_toPath]
      rfl
    rw [hL, hR]
    exact ((eqToHom_comp_self _ _).trans (comp_eqToHom_self _ _)).symm
  refine Hom.ext' hfun fun X ↦ ?_
  erw [Hom.comp_tau_app', ofDownward_tau_app, ofDownward_tau_app, ofDownward_tau_app]
  exact (eqToHom_comp_self _ _).symm

end Model

namespace UpwardAbstraction

open Model

variable {QL QH : QuerySignature.{a, b}} {ML : QueryModel QL C} {MH : QueryModel QH C}

/-- **Equation (74), upward case.** An upward abstraction is a transformation. The middle queries
are the low-level queries on which `ω` is defined, answered by their high-level images. The left
leg is the inclusion (Proposition 78, `toSpanLower`) and the right leg is `ω`
(`toSpanUpperDownward`). -/
def toTransformation (U : UpwardAbstraction ML MH) : Transformation ML MH where
  MidQuery := U.middleQuery
  mid := spanMiddle MH U.middleQuery U.middleSem
  lower := downwardEquivMap U.toSpanLower
  upper := downwardEquivMap U.toSpanUpperDownward
  upper_typeMap _ := rfl
  upper_strict := ofDownward_isStrict_of_tau_eq_id _ fun X ↦ ⟨rfl, (eqToHom_refl _ _).symm⟩
  upper_surjective {X Y} qH := by
    obtain ⟨q, hq⟩ := U.toSpanUpper.1 qH
    exact ⟨X, Y, q, by simp only at hq ⊢; rw [← hq]; rfl⟩

/-- **Equation (74), upward case.** The left leg of the transformation of an upward abstraction is
injective on the queries between each pair of types. -/
theorem toTransformation_lower_injective (U : UpwardAbstraction ML MH) {X Y : QH.Ty} :
    Function.Injective (U.toTransformation.lower.queryMap (X := X) (Y := Y)) :=
  U.toSpanLower_queryMap_injective

/-- The left leg of the transformation of an upward abstraction acts on types as the type
alignment `π` does. -/
theorem toTransformation_lower_typeMap (U : UpwardAbstraction ML MH) :
    U.toTransformation.lower.typeMap = U.typeMap := rfl

end UpwardAbstraction

namespace DownwardAbstraction

open Model

variable {QL QH : QuerySignature.{a, b}} {ML : QueryModel QL C} {MH : QueryModel QH C}

/-- The identity of a model of queries, seen as a map acting by the identity on generators. -/
def idMap (MH : QueryModel QH C) : MapHom (Q₁ := ⟨QH.Ty, QH.Query⟩) MH MH where
  typeMap X := X
  queryMap q := q
  hom := 𝟙 (ofQuery MH)
  isMapVia := Paths.lift_unique _ (𝟭 QH.Free) rfl

/-- **Equation (74), downward case.** A downward abstraction is a transformation whose middle model
is the high-level model and whose right leg is the identity, a bijection on generators. -/
def toTransformation (D : DownwardAbstraction ML MH) : Transformation ML MH where
  MidQuery := QH.Query
  mid := MH
  lower := downwardEquivMap D
  upper := idMap MH
  upper_typeMap _ := rfl
  upper_strict := Hom.isStrict_id
  upper_surjective {X Y} q := ⟨X, Y, q, rfl⟩

end DownwardAbstraction

end CompositionalAbstraction
