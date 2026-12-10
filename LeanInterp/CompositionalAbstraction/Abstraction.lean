import LeanInterp.CompositionalAbstraction.Model

/-!
# Abstraction between models (Lorenz and Tull, Section 4)

A **low-level** model `L` and a **high-level** model `H` answer queries. An abstraction says how
the answers correspond.

1. A **type alignment** (Definition 14) sends each high-level type `X` to a low-level type `π X`
   and gives a map `τ_X : ⟦π X⟧_L ⟶ ⟦X⟧_H`. The map reads a low-level value as a high-level
   value. It must be deterministic (no randomness) and epic (every high-level value is reached).
2. A high-level query `q_H : X → Y` and a low-level query `q_L : π X → π Y` are **consistent**
   (Equation (15)) when answering at the low level and then reading off with `τ` gives the same
   as reading off with `τ` first and answering at the high level:
   `⟦q_L⟧_L ≫ τ_Y = τ_X ≫ ⟦q_H⟧_H`.

There are two ways to say which queries must be consistent.

* A **downward abstraction** (Definition 15) maps every high-level query `q` *down* to a
  low-level query `π q`, and asks for consistency of each pair `(π q, q)`.
* An **upward abstraction** (Definition 16) maps low-level queries *up* by a partial surjective
  map `ω`, and asks for consistency of each pair `(q, ω q)`.

**Plain intuition for "natural transformation".** A functor turns diagrams into diagrams of the
same shape. Given two functors `F G` into `C`, a natural transformation `α : F ⟶ G` is one
morphism `α_X : F X ⟶ G X` per object such that every square `F f ≫ α_Y = α_X ≫ G f` commutes.
Equation (15) is exactly such a square. So a downward abstraction is a natural transformation
`τ : ⟦π -⟧_L ⟶ ⟦-⟧_H` (`DownwardAbstraction.natTrans`, `consistent_iff_natTrans`).

## Main declarations

* `TypeAlignment`: Definition 14.
* `TypeAlignment.Consistent`: Equation (15).
* `DownwardAbstraction`: Definition 15; `DownwardAbstraction.natTrans` and
  `consistent_iff_natTrans` make the natural transformation explicit.
* `UpwardAbstraction`: Definition 16.
* `DownwardAbstraction.comp`, `UpwardAbstraction.comp`, `TypeAlignment.comp`: Proposition 17.
* `ParamQuerySignature`, `ParamQueryModel.sharpModel`, `ParamDownwardAbstraction.toUpward`:
  Proposition 18, from abstract queries to concrete ones.
  `ParamDownwardAbstraction.surjectiveOnSharp_types`: its surjectivity hypothesis is automatic in
  `Type`.
* `UpwardAbstraction.toSpanLower`, `UpwardAbstraction.toSpanUpperDownward`,
  `UpwardAbstraction.ofSpan`: Proposition 78, an upward abstraction is a pair of downward
  abstractions.

## A choice of encoding

The paper's `ω` is one partial map on all low-level queries. We give it as a family of partial
maps `ω : Query_L (π X) (π Y) → Option (Query_H X Y)`, one for each pair of high-level types.
When `π` is injective on types, as in all of the paper's examples, the two encodings agree.
Otherwise our family may send one low-level query to high-level queries of several types.
-/

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory

universe w₁ w₂ w₃ w₄ w₅ w₆ v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-! ## Type alignments (Definition 14) -/

/-- A **type alignment** (Definition 14) from low-level types `TL` (with objects `objL`) to
high-level types `TH` (with objects `objH`). Each high-level type `X` gets a low-level type
`typeMap X`, written `π(X)`, and a morphism `tau X : objL (π X) ⟶ objH X`, written `τ_X`, which
reads low-level values as high-level values. -/
structure TypeAlignment {TL : Type w₁} {TH : Type w₂} (objL : TL → C) (objH : TH → C) where
  /-- The low-level type `π(X)` that represents the high-level type `X`. -/
  typeMap : TH → TL
  /-- The abstraction map `τ_X : π(X) → X`. -/
  tau : ∀ X, objL (typeMap X) ⟶ objH X
  /-- `τ_X` is epic: the categorical form of "every high-level value is the image of some
  low-level value". -/
  tau_epi : ∀ X, Epi (tau X)
  /-- `τ_X` is deterministic: it involves no randomness. -/
  tau_deterministic : ∀ X, Deterministic (tau X)

namespace TypeAlignment

variable {TL : Type w₁} {TM : Type w₃} {TH : Type w₂} {objL : TL → C} {objM : TM → C}
  {objH : TH → C}

/-- **Equation (15), consistency.** A low-level morphism `fL : ⟦π X⟧ ⟶ ⟦π Y⟧` and a high-level
morphism `fH : ⟦X⟧ ⟶ ⟦Y⟧` are consistent when "answer low, then abstract" equals "abstract, then
answer high". -/
def Consistent (A : TypeAlignment objL objH) {X Y : TH}
    (fL : objL (A.typeMap X) ⟶ objL (A.typeMap Y))
    (fH : objH X ⟶ objH Y) : Prop :=
  fL ≫ A.tau Y = A.tau X ≫ fH

/-- **Proposition 17, for type alignments.** Two type alignments compose: the composite sends `X`
to `π(π'(X))` and reads off with `τ` and then `τ'`. -/
def comp (A : TypeAlignment objL objM) (B : TypeAlignment objM objH) : TypeAlignment objL objH where
  typeMap X := A.typeMap (B.typeMap X)
  tau X := A.tau (B.typeMap X) ≫ B.tau X
  tau_epi X := by
    have := A.tau_epi (B.typeMap X); have := B.tau_epi X; infer_instance
  tau_deterministic X := by
    have := A.tau_deterministic (B.typeMap X); have := B.tau_deterministic X; infer_instance

/-- Consistency composes: if `fL` and `fM` are consistent for `A`, and `fM` and `fH` are
consistent for `B`, then `fL` and `fH` are consistent for the composite alignment. This is the
whole content of Proposition 17. -/
theorem Consistent.comp {A : TypeAlignment objL objM} {B : TypeAlignment objM objH} {X Y : TH}
    {fL : objL (A.typeMap (B.typeMap X)) ⟶ objL (A.typeMap (B.typeMap Y))}
    {fM : objM (B.typeMap X) ⟶ objM (B.typeMap Y)} {fH : objH X ⟶ objH Y}
    (h₁ : A.Consistent fL fM) (h₂ : B.Consistent fM fH) : (A.comp B).Consistent fL fH := by
  unfold Consistent at *
  change fL ≫ (A.tau _ ≫ B.tau Y) = (A.tau _ ≫ B.tau X) ≫ fH
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

end TypeAlignment

/-! ## Downward abstractions (Definition 15) -/

variable {QL : QuerySignature.{w₁, w₂}} {QM : QuerySignature.{w₃, w₄}}
  {QH : QuerySignature.{w₅, w₆}}

/-- **Definition 15 (downward abstraction).** A type alignment together with a map `π` sending
each high-level query `q : X → Y` to a low-level query `π q : π X → π Y`, such that each pair
`(π q, q)` is consistent (Equation (15)). It is written `(L, Q_L) ⇄ (H, Q_H)` with `π` pointing
down and `τ` pointing up. -/
structure DownwardAbstraction (ML : QueryModel QL C) (MH : QueryModel QH C) extends
    TypeAlignment ML.obj MH.obj where
  /-- The map on queries, from high level down to low level. -/
  queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (typeMap X) (typeMap Y)
  /-- Every high-level query is consistent with its low-level image (Equation (15)). -/
  consistent : ∀ {X Y : QH.Ty} (q : QH.Query X Y),
    toTypeAlignment.Consistent (ML.sem (queryMap q)) (MH.sem q)

namespace DownwardAbstraction

variable {ML : QueryModel QL C} {MM : QueryModel QM C} {MH : QueryModel QH C}

/-- **Proposition 17 (downward abstractions compose).** From `L ⇄ M` and `M ⇄ H` we get `L ⇄ H`
with query map `π ∘ π'` and abstraction map `τ' ∘ τ`. -/
def comp (D : DownwardAbstraction ML MM) (E : DownwardAbstraction MM MH) :
    DownwardAbstraction ML MH where
  toTypeAlignment := D.toTypeAlignment.comp E.toTypeAlignment
  queryMap q := D.queryMap (E.queryMap q)
  consistent q := (D.consistent (E.queryMap q)).comp (E.consistent q)

/-! ### Downward abstractions are natural transformations -/

/-- The functor between free query categories induced by a map on types and queries: it sends a
chain of high-level queries to the chain of their low-level images. -/
def freeFunctor (typeMap : QH.Ty → QL.Ty)
    (queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (typeMap X) (typeMap Y)) :
    QH.Free ⥤ QL.Free :=
  Paths.lift
    { obj := typeMap
      map := fun {X Y} q ↦ QuerySignature.Query.toFree (X := typeMap X) (Y := typeMap Y)
        (queryMap q) }

/-- The low-level answers read through `π`: the high-level query `q` gets the morphism
`⟦π q⟧_L`. As a functor out of the free category of high-level queries this is `⟦π -⟧_L`. -/
def lowPrefunctor (ML : QueryModel QL C) (typeMap : QH.Ty → QL.Ty)
    (queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (typeMap X) (typeMap Y)) :
    QH.Vertices ⥤q C where
  obj X := ML.obj (typeMap X)
  map q := ML.sem (queryMap q)

omit [MonoidalCategory C] [CopyDiscardCategory C] in
/-- `⟦π -⟧_L` is the composite of the free functor `π` with the low-level semantics `⟦-⟧_L`. -/
theorem lift_lowPrefunctor (typeMap : QH.Ty → QL.Ty)
    (queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (typeMap X) (typeMap Y)) :
    freeFunctor typeMap queryMap ⋙ ML.functor = Paths.lift (lowPrefunctor ML typeMap queryMap) := by
  apply Paths.lift_unique
  fapply Prefunctor.ext
  · intro X; rfl
  · intro X Y q
    simp only [Prefunctor.comp_map, Functor.toPrefunctor_map, Functor.comp_map]
    erw [Paths.lift_toPath]
    rfl

/-- **Definition 15 as a natural transformation.** The maps `τ_X` form a natural transformation
from `⟦π -⟧_L` to `⟦-⟧_H`, as functors out of the free category of high-level queries. -/
def natTrans (D : DownwardAbstraction ML MH) :
    Paths.lift (lowPrefunctor ML D.typeMap D.queryMap) ⟶ MH.functor :=
  liftNatTrans _ MH.prefunctor D.tau fun q ↦ D.consistent q

/-- The components of the natural transformation are the abstraction maps `τ_X`. -/
@[simp] theorem natTrans_app (D : DownwardAbstraction ML MH) (X : QH.Ty) :
    D.natTrans.app X = D.tau X := rfl

/-- **Definition 15, both directions.** Given a type alignment and a map on queries, consistency
for every query (Equation (15)) holds exactly when the maps `τ_X` are the components of a natural
transformation `⟦π -⟧_L ⟶ ⟦-⟧_H`. -/
theorem consistent_iff_natTrans (A : TypeAlignment ML.obj MH.obj)
    (queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (A.typeMap X) (A.typeMap Y)) :
    (∀ {X Y : QH.Ty} (q : QH.Query X Y), A.Consistent (ML.sem (queryMap q)) (MH.sem q)) ↔
      ∃ α : Paths.lift (lowPrefunctor ML A.typeMap queryMap) ⟶ MH.functor,
        ∀ X : QH.Ty, α.app X = A.tau X := by
  constructor
  · intro h
    exact ⟨liftNatTrans _ MH.prefunctor A.tau fun q ↦ h q, fun _ ↦ rfl⟩
  · rintro ⟨α, hα⟩ X Y q
    have := α.naturality q.toFree
    erw [hα, hα, Paths.lift_toPath, QueryModel.functor_map_toPath] at this
    exact this

end DownwardAbstraction

/-! ## Upward abstractions (Definition 16) -/

/-- **Definition 16 (upward abstraction).** A type alignment together with a partial, surjective
map `ω` sending low-level queries `π X → π Y` *up* to high-level queries `X → Y`, such that each
pair `(q, ω q)` is consistent (Equation (18)).

This is how the literature usually presents causal abstraction: many concrete low-level
interventions realize the same high-level intervention. See the note on encoding in the module
docstring: `ω` is a family indexed by the high-level types. -/
structure UpwardAbstraction (ML : QueryModel QL C) (MH : QueryModel QH C) extends
    TypeAlignment ML.obj MH.obj where
  /-- The partial map on queries, from low level up to high level. `none` means undefined. -/
  omega : ∀ {X Y : QH.Ty}, QL.Query (typeMap X) (typeMap Y) → Option (QH.Query X Y)
  /-- `ω` is surjective: every high-level query is the image of some low-level query. -/
  omega_surjective : ∀ {X Y : QH.Ty} (qH : QH.Query X Y), ∃ qL, omega qL = some qH
  /-- Every low-level query on which `ω` is defined is consistent with its image (Eq. (18)). -/
  consistent : ∀ {X Y : QH.Ty} (qL : QL.Query (typeMap X) (typeMap Y)) (qH : QH.Query X Y),
    omega qL = some qH → toTypeAlignment.Consistent (ML.sem qL) (MH.sem qH)

namespace UpwardAbstraction

variable {ML : QueryModel QL C} {MM : QueryModel QM C} {MH : QueryModel QH C}

/-- **Proposition 17 (upward abstractions compose).** From `L ⇄ M` with `ω` and `M ⇄ H` with
`ω'` we get `L ⇄ H` with `ω' ∘ ω`, defined where both steps are defined. -/
def comp (U : UpwardAbstraction ML MM) (U' : UpwardAbstraction MM MH) :
    UpwardAbstraction ML MH where
  toTypeAlignment := U.toTypeAlignment.comp U'.toTypeAlignment
  omega qL := (U.omega qL).bind U'.omega
  omega_surjective qH := by
    obtain ⟨qM, hqM⟩ := U'.omega_surjective qH
    obtain ⟨qL, hqL⟩ := U.omega_surjective qM
    exact ⟨qL, by simp [hqL, hqM]⟩
  consistent qL qH h := by
    obtain ⟨qM, hqM, hqH⟩ := Option.bind_eq_some_iff.1 h
    exact (U.consistent qL qM hqM).comp (U'.consistent qM qH hqH)


/-! ### Upward abstractions as pairs of downward abstractions (Proposition 78) -/

/-- The middle model of Proposition 78. Its types are the high-level types and its objects are
the high-level objects; its queries are given by `QM` with answers `semM`. -/
def spanMiddle (MH : QueryModel QH C) (QM : QH.Ty → QH.Ty → Type w₄)
    (semM : ∀ {X Y : QH.Ty}, QM X Y → (MH.obj X ⟶ MH.obj Y)) :
    QueryModel (⟨QH.Ty, QM⟩ : QuerySignature) C :=
  ⟨MH.obj, semM⟩

/-- The middle queries built from an upward abstraction: the low-level queries on which `ω` is
defined. -/
def middleQuery (U : UpwardAbstraction ML MH) (X Y : QH.Ty) : Type w₂ :=
  {qL : QL.Query (U.typeMap X) (U.typeMap Y) // (U.omega qL).isSome}

/-- A middle query is answered by the high-level answer to its image under `ω`. -/
def middleSem (U : UpwardAbstraction ML MH) {X Y : QH.Ty} (q : U.middleQuery X Y) :
    MH.obj X ⟶ MH.obj Y :=
  MH.sem ((U.omega q.val).get q.property)

/-- **Proposition 78, first half.** An upward abstraction gives a downward abstraction from the
low-level model to the middle model, whose query map (the inclusion of the domain of `ω`) is
injective. -/
def toSpanLower (U : UpwardAbstraction ML MH) :
    DownwardAbstraction ML (spanMiddle MH U.middleQuery U.middleSem) where
  toTypeAlignment := U.toTypeAlignment
  queryMap q := q.val
  consistent q := U.consistent q.val _ (Option.some_get q.property).symm

/-- The query map of `toSpanLower` is injective. -/
theorem toSpanLower_queryMap_injective (U : UpwardAbstraction ML MH) {X Y : QH.Ty} :
    Function.Injective (U.toSpanLower.queryMap (X := X) (Y := Y)) :=
  fun _ _ h ↦ Subtype.ext h

/-- **Proposition 78, second half.** The map from the middle queries to the high-level queries,
`q ↦ ω q`, is surjective and strict: it preserves answers on the nose (`τ = id`). -/
theorem toSpanUpper (U : UpwardAbstraction ML MH) {X Y : QH.Ty} :
    Function.Surjective (fun q : U.middleQuery X Y ↦ (U.omega q.val).get q.property) ∧
      ∀ q : U.middleQuery X Y, MH.sem ((U.omega q.val).get q.property) = U.middleSem q := by
  refine ⟨fun qH ↦ ?_, fun _ ↦ rfl⟩
  obtain ⟨qL, hqL⟩ := U.omega_surjective qH
  exact ⟨⟨qL, by simp [hqL]⟩, by simp [hqL]⟩

/-- **Proposition 78, the second downward abstraction** `(ω̃, id)` from the high-level model to the
middle model. Its map on types is the identity, its abstraction maps are identities, and it sends a
middle query `q` down to the high-level query `ω̃(q) = ω(q)`. It is strict, and its query map is
surjective (`toSpanUpper`). -/
def toSpanUpperDownward (U : UpwardAbstraction ML MH) :
    DownwardAbstraction MH (spanMiddle MH U.middleQuery U.middleSem) where
  typeMap X := X
  tau X := 𝟙 (MH.obj X)
  tau_epi X := (inferInstance : Epi (𝟙 (MH.obj X)))
  tau_deterministic X := (inferInstance : Deterministic (𝟙 (MH.obj X)))
  queryMap q := (U.omega q.val).get q.property
  consistent _ := (Category.comp_id _).trans (Category.id_comp _).symm

open Classical in
/-- **Proposition 78, converse.** A downward abstraction `D` from `L` to a middle model with
injective query map, together with a strict surjective map `up` from the middle queries to the
high-level queries, gives an upward abstraction: `ω (π q) = up q`. -/
noncomputable def ofSpan {QM : QH.Ty → QH.Ty → Type w₄}
    {semM : ∀ {X Y : QH.Ty}, QM X Y → (MH.obj X ⟶ MH.obj Y)}
    (D : DownwardAbstraction ML (spanMiddle MH QM semM))
    (hinj : ∀ {X Y : QH.Ty}, Function.Injective (D.queryMap (X := X) (Y := Y)))
    (up : ∀ {X Y : QH.Ty}, QM X Y → QH.Query X Y)
    (hup : ∀ {X Y : QH.Ty}, Function.Surjective (up (X := X) (Y := Y)))
    (hstrict : ∀ {X Y : QH.Ty} (q : QM X Y), MH.sem (up q) = semM q) :
    UpwardAbstraction ML MH where
  toTypeAlignment := D.toTypeAlignment
  omega qL := if h : ∃ qM, D.queryMap qM = qL then some (up h.choose) else none
  omega_surjective qH := by
    obtain ⟨qM, rfl⟩ := hup qH
    refine ⟨D.queryMap qM, ?_⟩
    have h : ∃ qM', D.queryMap qM' = D.queryMap qM := ⟨qM, rfl⟩
    simp only [h, dite_true]
    rw [hinj h.choose_spec]
  consistent qL qH h := by
    split_ifs at h with hex
    cases Option.some_inj.1 h
    have := D.consistent hex.choose
    rw [hex.choose_spec] at this
    rw [hstrict]
    exact this

end UpwardAbstraction

/-! ## From abstract to concrete queries (Proposition 18) -/

/-- A **signature of queries with chosen inputs** (the setting of Proposition 18). Each query
`q : Query X Z Y` has ordinary inputs `X`, a chosen extra input `Z = Z_q`, and outputs `Y`. For an
abstract Do-query `Do(S)`, the ordinary inputs are the model's inputs and the chosen input is `S`,
the slot where the intervened values enter. -/
structure ParamQuerySignature where
  /-- The query types. -/
  Ty : Type w₁
  /-- The queries with inputs `X`, chosen input `Z`, and outputs `Y`. -/
  Query : Ty → Ty → Ty → Type w₂

/-- A model of a signature with chosen inputs: query `q : Query X Z Y` is answered by a morphism
from the product `⟦X⟧ ⊗ ⟦Z⟧` to `⟦Y⟧`. -/
structure ParamQueryModel (Q : ParamQuerySignature.{w₁, w₂}) (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] where
  /-- The object of each query type. -/
  obj : Q.Ty → C
  /-- The answer to each query, taking the ordinary and the chosen inputs side by side. -/
  sem : ∀ {X Z Y : Q.Ty}, Q.Query X Z Y → (obj X ⊗ obj Z ⟶ obj Y)

namespace ParamQueryModel

variable {Q : ParamQuerySignature.{w₁, w₂}} (M : ParamQueryModel Q C)

/-- The **concrete query signature** `Q^Sh` (Section 4, before Proposition 18). Its types are those
of `Q`. A concrete query `X → Y` is a query `q : Query X Z Y` together with a sharp state `s` of
its chosen input `Z`: the chosen input is filled with the fixed value `s`. For example `Do(S)`
with `s` gives the concrete intervention `Do(S = s)`. -/
def sharpSignature : QuerySignature where
  Ty := Q.Ty
  Query X Y := Σ Z, Q.Query X Z Y × SharpState (M.obj Z)

/-- The model of concrete queries: plug the sharp state `s` into the chosen input,
`⟦(q, s)⟧ = ⟦q⟧ ∘ (id ⊗ s)`. -/
def sharpModel : QueryModel M.sharpSignature C where
  obj := M.obj
  sem p := (ρ_ _).inv ≫ (_ ◁ p.snd.snd.state) ≫ M.sem p.snd.fst

/-- The answer to a concrete query `(q, s)`. -/
theorem sharpModel_sem {X Y Z : Q.Ty} (q : Q.Query X Z Y) (s : SharpState (M.obj Z)) :
    M.sharpModel.sem (X := X) (Y := Y) ⟨Z, q, s⟩ = (ρ_ _).inv ≫ (_ ◁ s.state) ≫ M.sem q := rfl

end ParamQueryModel

/-- A **downward abstraction for queries with chosen inputs**: Definition 15 for a signature with
chosen inputs. A query `q : X ⊗ Z → Y` goes to a low-level query `π q : π X ⊗ π Z → π Y`, and the
abstraction map on the input list `X, Z` is the product `τ_X ⊗ τ_Z` (Equation (14)). -/
structure ParamDownwardAbstraction {QL QH : ParamQuerySignature.{w₁, w₂}}
    (ML : ParamQueryModel QL C) (MH : ParamQueryModel QH C) extends
    TypeAlignment ML.obj MH.obj where
  /-- The map on queries, from high level down to low level. -/
  queryMap : ∀ {X Z Y : QH.Ty}, QH.Query X Z Y → QL.Query (typeMap X) (typeMap Z) (typeMap Y)
  /-- Consistency (15), with `τ` on the inputs `X, Z` taken as `τ_X ⊗ τ_Z`. -/
  consistent : ∀ {X Z Y : QH.Ty} (q : QH.Query X Z Y),
    ML.sem (queryMap q) ≫ tau Y = (tau X ⊗ₘ tau Z) ≫ MH.sem q

namespace ParamDownwardAbstraction

variable {QL QH : ParamQuerySignature.{w₁, w₂}} {ML : ParamQueryModel QL C}
  {MH : ParamQueryModel QH C} (D : ParamDownwardAbstraction ML MH)

/-- The type alignment `τ` is **surjective on sharp states** (Section 4, after Equation (14)):
every sharp state of a high-level type is `τ ∘ s` for a sharp state `s` of the low-level type. In
`FStoch` and in `Type` this holds whenever `τ` is surjective. -/
def SurjectiveOnSharp : Prop :=
  ∀ Z (sH : SharpState (MH.obj Z)), ∃ sL : SharpState (ML.obj (D.typeMap Z)),
    sL.state ≫ D.tau Z = sH.state

/-- The map on queries is **injective**: distinct high-level queries with the same ordinary inputs
and outputs go to distinct low-level queries. Proposition 18 needs this so that its formula for
`ω` defines a function (see STATUS.md). -/
def QueryInjective : Prop :=
  ∀ {X Y Z Z' : QH.Ty} (q : QH.Query X Z Y) (q' : QH.Query X Z' Y),
    (⟨D.typeMap Z, D.queryMap q⟩ : Σ W, QL.Query (D.typeMap X) W (D.typeMap Y)) =
      ⟨D.typeMap Z', D.queryMap q'⟩ → (⟨Z, q⟩ : Σ W, QH.Query X W Y) = ⟨Z', q'⟩

/-- The key computation behind Proposition 18 (Equation (19)): plugging a sharp state `s` into
the low-level query and abstracting gives the same as abstracting and plugging `τ ∘ s` into the
high-level query. -/
theorem consistent_sharp {X Z Y : QH.Ty} (q : QH.Query X Z Y)
    (s : SharpState (ML.obj (D.typeMap Z))) :
    ((ρ_ _).inv ≫ (_ ◁ s.state) ≫ ML.sem (D.queryMap q)) ≫ D.tau Y =
      D.tau X ≫ (ρ_ _).inv ≫ (_ ◁ (s.state ≫ D.tau Z)) ≫ MH.sem q := by
  rw [Category.assoc, Category.assoc, D.consistent q, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- Read a low-level sharp state as a high-level one: `s ↦ τ ∘ s`. -/
def liftSharp {Z : QH.Ty} (s : SharpState (ML.obj (D.typeMap Z))) : SharpState (MH.obj Z) :=
  ⟨s.state ≫ D.tau Z, by have := s.deterministic; have := D.tau_deterministic Z; infer_instance⟩

open Classical in
/-- The map `ω` of Proposition 18: a concrete low-level query of the form `(π q, s)` goes to the
concrete high-level query `(q, τ ∘ s)`. Other concrete low-level queries are not in the domain. -/
noncomputable def sharpOmega {X Y : QH.Ty}
    (p : Σ W, QL.Query (D.typeMap X) W (D.typeMap Y) × SharpState (ML.obj W)) :
    Option (Σ Z, QH.Query X Z Y × SharpState (MH.obj Z)) :=
  if h : ∃ (Z : QH.Ty) (q : QH.Query X Z Y) (s : SharpState (ML.obj (D.typeMap Z))),
      p = ⟨D.typeMap Z, D.queryMap q, s⟩ then
    some ⟨h.choose, h.choose_spec.choose, D.liftSharp h.choose_spec.choose_spec.choose⟩
  else none

/-- What `ω` does: whenever it is defined, its input is some `(π q, s)` and its output is
`(q, τ ∘ s)`. -/
theorem sharpOmega_eq_some {X Y : QH.Ty}
    {p : Σ W, QL.Query (D.typeMap X) W (D.typeMap Y) × SharpState (ML.obj W)}
    {r : Σ Z, QH.Query X Z Y × SharpState (MH.obj Z)} (h : D.sharpOmega p = some r) :
    ∃ (Z : QH.Ty) (q : QH.Query X Z Y) (s : SharpState (ML.obj (D.typeMap Z))),
      p = ⟨D.typeMap Z, D.queryMap q, s⟩ ∧ r = ⟨Z, q, D.liftSharp s⟩ := by
  unfold sharpOmega at h
  split_ifs at h with hex
  exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec, (Option.some_inj.1 h).symm⟩

/-- `ω` is defined on every concrete low-level query of the form `(π q, s)`. -/
theorem sharpOmega_isSome {X Y Z : QH.Ty} (q : QH.Query X Z Y)
    (s : SharpState (ML.obj (D.typeMap Z))) :
    ∃ r, D.sharpOmega (X := X) (Y := Y) ⟨D.typeMap Z, D.queryMap q, s⟩ = some r := by
  unfold sharpOmega
  split_ifs with h
  · exact ⟨_, rfl⟩
  · exact absurd ⟨Z, q, s, rfl⟩ h

/-- Two sharp states with the same underlying state are equal (determinism is a property). -/
theorem _root_.CompositionalAbstraction.SharpState.ext {X : C} {s t : SharpState X}
    (h : s.state = t.state) : s = t := by
  cases s; cases t; cases h; rfl

/-- **Proposition 18.** A downward abstraction between abstract queries with chosen inputs gives
an upward abstraction between the concrete queries: the low-level query `(π q, s)` goes up to
`(q, τ ∘ s)`. We assume, as the paper does, that `τ` is surjective on sharp states, and we also
assume that the query map is injective (`QueryInjective`); without it the paper's formula for `ω`
is not a function. -/
noncomputable def toUpward (hsurj : D.SurjectiveOnSharp) (hinj : D.QueryInjective) :
    UpwardAbstraction ML.sharpModel MH.sharpModel where
  toTypeAlignment := D.toTypeAlignment
  omega p := D.sharpOmega p
  omega_surjective := by
    rintro X Y ⟨Z, q, sH⟩
    obtain ⟨sL, hsL⟩ := hsurj Z sH
    refine ⟨⟨D.typeMap Z, D.queryMap q, sL⟩, ?_⟩
    obtain ⟨r, hr⟩ := D.sharpOmega_isSome q sL
    obtain ⟨Z₀, q₀, s₀, hp, rfl⟩ := D.sharpOmega_eq_some hr
    rw [hr]
    have h1 := congrArg (fun p : Σ W, QL.Query (D.typeMap X) W (D.typeMap Y) ×
      SharpState (ML.obj W) ↦ (⟨p.fst, p.snd.fst⟩ : Σ W, QL.Query (D.typeMap X) W (D.typeMap Y))) hp
    obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 (hinj q q₀ h1)
    cases eq_of_heq hq
    obtain ⟨-, hrest⟩ := Sigma.mk.inj_iff.1 hp
    have hs : sL = s₀ := (Prod.mk.inj (eq_of_heq hrest)).2
    subst hs
    congr
    exact SharpState.ext hsL
  consistent := by
    rintro X Y p r h
    obtain ⟨Z, q, s, rfl, rfl⟩ := D.sharpOmega_eq_some h
    exact D.consistent_sharp q s

/-- **Proposition 18, the formula for `ω`.** When the query map is injective, `ω` sends the
concrete low-level query `(π q, s)` to exactly `(q, τ ∘ s)`. -/
theorem sharpOmega_queryMap (hinj : D.QueryInjective) {X Y Z : QH.Ty} (q : QH.Query X Z Y)
    (s : SharpState (ML.obj (D.typeMap Z))) :
    D.sharpOmega (X := X) (Y := Y) ⟨D.typeMap Z, D.queryMap q, s⟩ = some ⟨Z, q, D.liftSharp s⟩ := by
  obtain ⟨r, hr⟩ := D.sharpOmega_isSome q s
  obtain ⟨Z₀, q₀, s₀, hp, rfl⟩ := D.sharpOmega_eq_some hr
  rw [hr]
  have h1 := congrArg (fun p : Σ W, QL.Query (D.typeMap X) W (D.typeMap Y) ×
    SharpState (ML.obj W) ↦ (⟨p.fst, p.snd.fst⟩ : Σ W, QL.Query (D.typeMap X) W (D.typeMap Y))) hp
  obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 (hinj q q₀ h1)
  cases eq_of_heq hq
  obtain ⟨-, hrest⟩ := Sigma.mk.inj_iff.1 hp
  have hs : s = s₀ := (Prod.mk.inj (eq_of_heq hrest)).2
  subst hs
  rfl

/-- The upward abstraction of Proposition 18 acts on queries by the formula
`ω(π q, s) = (q, τ ∘ s)`. -/
theorem toUpward_omega (hsurj : D.SurjectiveOnSharp) (hinj : D.QueryInjective) {X Y Z : QH.Ty}
    (q : QH.Query X Z Y) (s : SharpState (ML.obj (D.typeMap Z))) :
    (D.toUpward hsurj hinj).omega (X := X) (Y := Y) ⟨D.typeMap Z, D.queryMap q, s⟩ =
      some ⟨Z, q, D.liftSharp s⟩ :=
  D.sharpOmega_queryMap hinj q s

end ParamDownwardAbstraction

/-! ## In the category of functions -/

/-- In `Type`, the surjectivity hypothesis of Proposition 18 always holds: a sharp state is an
element, and each `τ` is epic, that is, surjective. -/
theorem ParamDownwardAbstraction.surjectiveOnSharp_types {QL QH : ParamQuerySignature.{w₁, w₂}}
    {ML : ParamQueryModel QL (Type u)} {MH : ParamQueryModel QH (Type u)}
    (D : ParamDownwardAbstraction ML MH) : D.SurjectiveOnSharp := by
  intro Z sH
  obtain ⟨w, hw⟩ := (types_epi_iff _).1 (D.tau_epi Z) (sH.state PUnit.unit)
  refine ⟨⟨TypeCat.ofHom fun _ ↦ w, inferInstance⟩, ?_⟩
  ext ⟨⟩
  exact hw

end CompositionalAbstraction
