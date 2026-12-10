import LeanInterp.CompositionalAbstraction.Component

/-!
# Abstraction without copying (Lorenz and Tull, Section 7)

Definition 14 asks each abstraction map `τ_X` to be an **epic deterministic channel**.
Determinism (Equation (2)) compares copying before and after a process, so it needs copy maps.
`QC` has copy maps only on classical systems, so determinism is undefined for a map out of a
quantum system. In Section 7 the paper uses such maps: in Example 63 `τ : H_X → X` is "in
practice implemented as a measurement", and in Example 77 `τ : H → S` is a channel.

So for Section 7 we use Definitions 14, 15 and 46 with the determinism condition dropped. Every
other condition is unchanged: `τ_X` is an epimorphism, and consistency (Equation (15)) holds for
each pair of related queries. In a terminal category every morphism is a channel, so "channel"
adds nothing.

**Plain intuition.** The abstraction map `τ` reads a low-level state as a high-level state. With
classical variables this reading is a function. With quantum systems it may be a measurement,
whose outcome is random.

## Main declarations

* `ChannelAlignment`: Definition 14 without determinism.
* `ChannelDownwardAbstraction`: Definition 15 without determinism, with composition
  (Proposition 17) and the inclusion of the paper's downward abstractions
  (`DownwardAbstraction.toChannel`).
* `ChannelComponentAbstraction`: Definition 46 without determinism, with Proposition 47
  (`ChannelComponentAbstraction.toDownward`), strict abstractions (Section 6.1) and the
  inclusion of the paper's component-level abstractions (`ComponentAbstraction.toChannel`).
-/

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory

universe w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ v u

section Channel

variable {C : Type u} [Category.{v} C]

/-- **Definition 14 without determinism.** A map `π` on types and, for each high-level type `X`,
an epimorphism `τ_X : ⟦π X⟧_L ⟶ ⟦X⟧_H` that reads low-level states as high-level states. -/
structure ChannelAlignment {TL : Type w₁} {TH : Type w₂} (objL : TL → C) (objH : TH → C) where
  /-- The low-level type `π(X)` that represents the high-level type `X`. -/
  typeMap : TH → TL
  /-- The abstraction map `τ_X : π(X) → X`. -/
  tau : ∀ X, objL (typeMap X) ⟶ objH X
  /-- `τ_X` is epic: the categorical form of "every high-level state is reached". -/
  tau_epi : ∀ X, Epi (tau X)

namespace ChannelAlignment

variable {TL : Type w₁} {TM : Type w₃} {TH : Type w₂} {objL : TL → C} {objM : TM → C}
  {objH : TH → C}

/-- **Equation (15), consistency.** Answering at the low level and then abstracting equals
abstracting and then answering at the high level. -/
def Consistent (A : ChannelAlignment objL objH) {X Y : TH}
    (fL : objL (A.typeMap X) ⟶ objL (A.typeMap Y)) (fH : objH X ⟶ objH Y) : Prop :=
  fL ≫ A.tau Y = A.tau X ≫ fH

/-- Two channel alignments compose: the composite reads off with `τ` and then `τ'`. -/
def comp (A : ChannelAlignment objL objM) (B : ChannelAlignment objM objH) :
    ChannelAlignment objL objH where
  typeMap X := A.typeMap (B.typeMap X)
  tau X := A.tau (B.typeMap X) ≫ B.tau X
  tau_epi X := by
    have := A.tau_epi (B.typeMap X)
    have := B.tau_epi X
    infer_instance

/-- Consistency composes along composite alignments. -/
theorem Consistent.comp {A : ChannelAlignment objL objM} {B : ChannelAlignment objM objH}
    {X Y : TH} {fL : objL (A.typeMap (B.typeMap X)) ⟶ objL (A.typeMap (B.typeMap Y))}
    {fM : objM (B.typeMap X) ⟶ objM (B.typeMap Y)} {fH : objH X ⟶ objH Y}
    (h₁ : A.Consistent fL fM) (h₂ : B.Consistent fM fH) : (A.comp B).Consistent fL fH := by
  unfold Consistent at *
  change fL ≫ (A.tau _ ≫ B.tau Y) = (A.tau _ ≫ B.tau X) ≫ fH
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

end ChannelAlignment

variable {QL : QuerySignature.{w₁, w₂}} {QM : QuerySignature.{w₃, w₄}}
  {QH : QuerySignature.{w₅, w₆}}

/-- **Definition 15 without determinism.** A channel alignment with a map `π` sending each
high-level query `q : X → Y` to a low-level query `π q : π X → π Y`, such that each pair
`(π q, q)` is consistent. -/
structure ChannelDownwardAbstraction (ML : QueryModel QL C) (MH : QueryModel QH C) extends
    ChannelAlignment ML.obj MH.obj where
  /-- The map on queries, from high level down to low level. -/
  queryMap : ∀ {X Y : QH.Ty}, QH.Query X Y → QL.Query (typeMap X) (typeMap Y)
  /-- Every high-level query is consistent with its low-level image (Equation (15)). -/
  consistent : ∀ {X Y : QH.Ty} (q : QH.Query X Y),
    toChannelAlignment.Consistent (ML.sem (queryMap q)) (MH.sem q)

/-- **Proposition 17 without determinism.** Downward abstractions compose. -/
def ChannelDownwardAbstraction.comp {ML : QueryModel QL C} {MM : QueryModel QM C}
    {MH : QueryModel QH C} (D : ChannelDownwardAbstraction ML MM)
    (E : ChannelDownwardAbstraction MM MH) : ChannelDownwardAbstraction ML MH where
  toChannelAlignment := D.toChannelAlignment.comp E.toChannelAlignment
  queryMap q := D.queryMap (E.queryMap q)
  consistent q := (D.consistent (E.queryMap q)).comp (E.consistent q)

end Channel

section Inclusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]
  {QL : QuerySignature.{w₁, w₂}} {QH : QuerySignature.{w₅, w₆}}

/-- A type alignment of Definition 14 is a channel alignment: forget that `τ` is deterministic. -/
def TypeAlignment.toChannel {TL : Type w₁} {TH : Type w₂} {objL : TL → C} {objH : TH → C}
    (A : TypeAlignment objL objH) : ChannelAlignment objL objH where
  typeMap := A.typeMap
  tau := A.tau
  tau_epi := A.tau_epi

/-- A downward abstraction of Definition 15 is a channel downward abstraction. -/
def DownwardAbstraction.toChannel {ML : QueryModel QL C} {MH : QueryModel QH C}
    (D : DownwardAbstraction ML MH) : ChannelDownwardAbstraction ML MH where
  toChannelAlignment := D.toTypeAlignment.toChannel
  queryMap := D.queryMap
  consistent := D.consistent

end Inclusion

section Component

variable {C : Type u} [Category.{v} C]

/-- **Definition 46 without determinism (component-level abstraction).** A functor `π^S` sending
each high-level diagram to a low-level diagram, a natural transformation
`τ : [π^S(-)]_L ⟶ [-]_H` with epic components, and a map on queries making the upper square of
Equation (47) commute. -/
structure ChannelComponentAbstraction (ML : AbstractQueryModel.{w₁, w₂, w₃, w₄} C)
    (MH : AbstractQueryModel.{w₅, w₆, w₇, w₈} C) where
  /-- The map `π` on query types. -/
  typeMap : MH.Q.Ty → ML.Q.Ty
  /-- The map `π` on queries, from high level down to low level. -/
  queryMap : ∀ {X Y : MH.Q.Ty}, MH.Q.Query X Y → ML.Q.Query (typeMap X) (typeMap Y)
  /-- The functor `π^S` on structure. -/
  structFunctor : MH.Struct ⥤ ML.Struct
  /-- The natural transformation `τ : [π^S(-)]_L ⟶ [-]_H`. -/
  tau : structFunctor ⋙ ML.interp ⟶ MH.interp
  /-- Each component of `τ` is epic. -/
  tau_epi : ∀ A, Epi (tau.app A)
  /-- The upper square of (47) on objects: `|π(X)|_L = π^S(|X|_H)`. -/
  square_obj : ∀ X, ML.abs.obj (typeMap X) = structFunctor.obj (MH.abs.obj X)
  /-- The upper square of (47) on queries, up to transport. -/
  square_map : ∀ {X Y : MH.Q.Ty} (q : MH.Q.Query X Y), ML.abs.map (queryMap q) =
    eqToHom (square_obj X) ≫ structFunctor.map (MH.abs.map q) ≫ eqToHom (square_obj Y).symm

namespace ChannelComponentAbstraction

variable {ML : AbstractQueryModel.{w₁, w₂, w₃, w₄} C} {MH : AbstractQueryModel.{w₅, w₆, w₇, w₈} C}
  (A : ChannelComponentAbstraction ML MH)

/-- The abstraction map that Proposition 47 induces on a query type `X`: `τ_{|X|_H}`, after
transport along `|π(X)|_L = π^S(|X|_H)`. -/
def queryTau (X : MH.Q.Ty) :
    ML.interp.obj (ML.abs.obj (A.typeMap X)) ⟶ MH.interp.obj (MH.abs.obj X) :=
  ML.interp.map (eqToHom (A.square_obj X)) ≫ A.tau.app (MH.abs.obj X)

/-- **Proposition 47 without determinism.** A component-level abstraction induces a downward
abstraction between the models of queries. -/
def toDownward : ChannelDownwardAbstraction ML.toQueryModel MH.toQueryModel where
  typeMap := A.typeMap
  tau := A.queryTau
  tau_epi X := by
    have := A.tau_epi (MH.abs.obj X)
    rw [queryTau, eqToHom_map]
    have hiso : Epi (eqToIso (congrArg ML.interp.obj (A.square_obj X))).hom := inferInstance
    rw [eqToIso.hom] at hiso
    exact epi_comp' hiso this
  queryMap q := A.queryMap q
  consistent {X Y} q := by
    change ML.interp.map (ML.abs.map (A.queryMap q)) ≫ A.queryTau Y =
      A.queryTau X ≫ MH.interp.map (MH.abs.map q)
    have hnat := A.tau.naturality (MH.abs.map q)
    simp only [Functor.comp_map] at hnat
    rw [A.square_map]
    simp only [queryTau, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, hnat]

/-- **Section 6.1, strict abstraction.** `τ` is the identity: each high-level box means exactly
what its low-level diagram means. -/
def IsStrict : Prop :=
  ∃ h : A.structFunctor ⋙ ML.interp = MH.interp, A.tau = eqToHom h

/-- A strict component-level abstraction from a functor `π^S` with `[π^S(-)]_L = [-]_H` and the
upper square of (47). -/
def strict (typeMap : MH.Q.Ty → ML.Q.Ty)
    (queryMap : ∀ {X Y : MH.Q.Ty}, MH.Q.Query X Y → ML.Q.Query (typeMap X) (typeMap Y))
    (structFunctor : MH.Struct ⥤ ML.Struct) (h : structFunctor ⋙ ML.interp = MH.interp)
    (square_obj : ∀ X, ML.abs.obj (typeMap X) = structFunctor.obj (MH.abs.obj X))
    (square_map : ∀ {X Y : MH.Q.Ty} (q : MH.Q.Query X Y), ML.abs.map (queryMap q) =
      eqToHom (square_obj X) ≫ structFunctor.map (MH.abs.map q) ≫
        eqToHom (square_obj Y).symm) :
    ChannelComponentAbstraction ML MH where
  typeMap := typeMap
  queryMap := queryMap
  structFunctor := structFunctor
  tau := eqToHom h
  tau_epi A := by
    rw [eqToHom_app]
    exact IsIso.epi_of_iso _
  square_obj := square_obj
  square_map := square_map

/-- The abstraction built by `strict` is strict. -/
theorem strict_isStrict (typeMap : MH.Q.Ty → ML.Q.Ty)
    (queryMap : ∀ {X Y : MH.Q.Ty}, MH.Q.Query X Y → ML.Q.Query (typeMap X) (typeMap Y))
    (structFunctor : MH.Struct ⥤ ML.Struct) (h : structFunctor ⋙ ML.interp = MH.interp)
    (square_obj : ∀ X, ML.abs.obj (typeMap X) = structFunctor.obj (MH.abs.obj X))
    (square_map : ∀ {X Y : MH.Q.Ty} (q : MH.Q.Query X Y), ML.abs.map (queryMap q) =
      eqToHom (square_obj X) ≫ structFunctor.map (MH.abs.map q) ≫
        eqToHom (square_obj Y).symm) :
    (strict typeMap queryMap structFunctor h square_obj square_map).IsStrict :=
  ⟨h, rfl⟩

end ChannelComponentAbstraction

end Component

section ComponentInclusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- A component-level abstraction of Definition 46 is a channel component-level abstraction:
forget that `τ` is deterministic. -/
def ComponentAbstraction.toChannel {ML : AbstractQueryModel.{w₁, w₂, w₃, w₄} C}
    {MH : AbstractQueryModel.{w₅, w₆, w₇, w₈} C} (A : ComponentAbstraction ML MH) :
    ChannelComponentAbstraction ML MH where
  typeMap := A.typeMap
  queryMap := A.queryMap
  structFunctor := A.structFunctor
  tau := A.tau
  tau_epi := A.tau_epi
  square_obj := A.square_obj
  square_map := A.square_map

end ComponentInclusion

end CompositionalAbstraction
