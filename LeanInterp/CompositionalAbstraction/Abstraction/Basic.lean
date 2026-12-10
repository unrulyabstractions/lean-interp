import LeanInterp.CompositionalAbstraction.Model

/-!
# Abstraction between models: definitions (Lorenz and Tull, arXiv:2602.16612, Section 4)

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

end UpwardAbstraction

end CompositionalAbstraction
