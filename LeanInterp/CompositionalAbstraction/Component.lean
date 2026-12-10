import LeanInterp.CompositionalAbstraction.Abstraction

/-!
# Component-level abstraction (Lorenz and Tull, Section 6 and 6.1)

The abstractions of Section 4 relate models only through their answers to queries. A
**component-level abstraction** (Definition 46) relates the models' internal structure. It sends
each high-level component (a box of the high-level structure category `S_H`) to a low-level
diagram, by a functor `π^S : S_H ⥤ S_L`, and reads low-level values as high-level ones by a
natural transformation `τ : π^S ⋙ [-]_L ⟶ [-]_H`. It also sends queries to queries, so that the
square of Equation (47) commutes: the diagram of the low-level query `π(Q)` is the image under
`π^S` of the diagram of `Q`.

A natural transformation is a family of maps, one per object, that commutes with every morphism.
Here it says: implementing a high-level box by its low-level diagram and then abstracting the
output equals abstracting the inputs and then running the high-level box.

Proposition 47 says that a component-level abstraction gives a downward abstraction on queries,
with `τ'_X = τ_{|X|}`. A **strict** component-level abstraction (Section 6.1) has `τ = id`: each
high-level box is implemented exactly by a low-level diagram.

## Encoding

The abstract query models of `Model.lean` send each query type to an object of the structure
category and each query to a morphism (`AbstractQueryModel.abs`). We give the map on queries at
the level of generators, as `typeMap` and `queryMap`. The upper square of Equation (47) is then an
equation of objects (`square_obj`) and an equation of morphisms up to the transport along it
(`square_map`). Transport along an equation of objects is `eqToHom`.

## Main declarations

* `ComponentAbstraction`: Definition 46.
* `ComponentAbstraction.toDownward`: Proposition 47.
* `ComponentAbstraction.IsStrict`, `ComponentAbstraction.strict`, `toDownward_tau_of_strict`:
  Section 6.1.
-/

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory

universe w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- Transport along an equation of objects is deterministic. -/
instance deterministic_eqToHom {X Y : C} (h : X = Y) : Deterministic (eqToHom h) := by
  subst h
  rw [eqToHom_refl]
  infer_instance

/-- **Definition 46 (component-level abstraction)** from a low-level abstract query model `ML` to
a high-level one `MH`. -/
structure ComponentAbstraction (ML : AbstractQueryModel.{w₁, w₂, w₃, w₄} C)
    (MH : AbstractQueryModel.{w₅, w₆, w₇, w₈} C) where
  /-- The map `π` on query types. -/
  typeMap : MH.Q.Ty → ML.Q.Ty
  /-- The map `π` on queries, from high level down to low level. -/
  queryMap : ∀ {X Y : MH.Q.Ty}, MH.Q.Query X Y → ML.Q.Query (typeMap X) (typeMap Y)
  /-- The functor `π^S` on structure: each high-level diagram goes to a low-level diagram. -/
  structFunctor : MH.Struct ⥤ ML.Struct
  /-- The natural transformation `τ : [π^S(-)]_L ⟶ [-]_H`. -/
  tau : structFunctor ⋙ ML.interp ⟶ MH.interp
  /-- Each component of `τ` is epic. -/
  tau_epi : ∀ A, Epi (tau.app A)
  /-- Each component of `τ` is deterministic. -/
  tau_deterministic : ∀ A, Deterministic (tau.app A)
  /-- The upper square of (47) on objects: `|π(X)|_L = π^S(|X|_H)`. -/
  square_obj : ∀ X, ML.abs.obj (typeMap X) = structFunctor.obj (MH.abs.obj X)
  /-- The upper square of (47) on queries: `|π(Q)|_L = π^S(|Q|_H)`, up to transport. -/
  square_map : ∀ {X Y : MH.Q.Ty} (q : MH.Q.Query X Y), ML.abs.map (queryMap q) =
    eqToHom (square_obj X) ≫ structFunctor.map (MH.abs.map q) ≫ eqToHom (square_obj Y).symm

namespace ComponentAbstraction

variable {ML : AbstractQueryModel.{w₁, w₂, w₃, w₄} C} {MH : AbstractQueryModel.{w₅, w₆, w₇, w₈} C}
  (A : ComponentAbstraction ML MH)

/-- The abstraction map that Proposition 47 induces on a query type `X`: transport `|π(X)|_L` to
`π^S(|X|_H)`, then apply `τ_{|X|_H}`. This is `τ' = τ ∘ 1_{|-|_H}`. -/
def queryTau (X : MH.Q.Ty) :
    ML.interp.obj (ML.abs.obj (A.typeMap X)) ⟶ MH.interp.obj (MH.abs.obj X) :=
  ML.interp.map (eqToHom (A.square_obj X)) ≫ A.tau.app (MH.abs.obj X)

/-- The induced abstraction maps are epic. -/
theorem queryTau_epi (X : MH.Q.Ty) : Epi (A.queryTau X) := by
  have := A.tau_epi (MH.abs.obj X)
  rw [queryTau, eqToHom_map]
  exact epi_comp _ _

/-- The induced abstraction maps are deterministic. -/
theorem queryTau_deterministic (X : MH.Q.Ty) : Deterministic (A.queryTau X) := by
  have : IsComonHom (A.tau.app (MH.abs.obj X)) := A.tau_deterministic (MH.abs.obj X)
  rw [queryTau, eqToHom_map]
  infer_instance

/-- **Proposition 47.** A component-level abstraction induces a downward abstraction between the
models of queries, with `τ'_X = τ_{|X|_H}` (up to transport) and the same map on queries. -/
def toDownward : DownwardAbstraction ML.toQueryModel MH.toQueryModel where
  typeMap := A.typeMap
  tau := A.queryTau
  tau_epi := A.queryTau_epi
  tau_deterministic := A.queryTau_deterministic
  queryMap q := A.queryMap q
  consistent {X Y} q := by
    change ML.interp.map (ML.abs.map (A.queryMap q)) ≫ A.queryTau Y =
      A.queryTau X ≫ MH.interp.map (MH.abs.map q)
    have hnat := A.tau.naturality (MH.abs.map q)
    simp only [Functor.comp_map] at hnat
    rw [A.square_map]
    simp only [queryTau, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, hnat]

/-- **Section 6.1 (strict component-level abstraction).** `τ` is the identity: the high-level
semantics is exactly the low-level semantics of the implementing diagrams. -/
def IsStrict : Prop :=
  ∃ h : A.structFunctor ⋙ ML.interp = MH.interp, A.tau = eqToHom h

/-- A strict component-level abstraction from its data: a functor `π^S` with
`[π^S(-)]_L = [-]_H` and the upper square of (47). Then `τ` is the identity (`eqToHom`). -/
def strict (typeMap : MH.Q.Ty → ML.Q.Ty)
    (queryMap : ∀ {X Y : MH.Q.Ty}, MH.Q.Query X Y → ML.Q.Query (typeMap X) (typeMap Y))
    (structFunctor : MH.Struct ⥤ ML.Struct) (h : structFunctor ⋙ ML.interp = MH.interp)
    (square_obj : ∀ X, ML.abs.obj (typeMap X) = structFunctor.obj (MH.abs.obj X))
    (square_map : ∀ {X Y : MH.Q.Ty} (q : MH.Q.Query X Y), ML.abs.map (queryMap q) =
      eqToHom (square_obj X) ≫ structFunctor.map (MH.abs.map q) ≫
        eqToHom (square_obj Y).symm) :
    ComponentAbstraction ML MH where
  typeMap := typeMap
  queryMap := queryMap
  structFunctor := structFunctor
  tau := eqToHom h
  tau_epi A := by
    rw [eqToHom_app]
    infer_instance
  tau_deterministic A := by
    rw [eqToHom_app]
    infer_instance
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

/-- For a strict component-level abstraction, the downward abstraction of Proposition 47 has
identity abstraction maps, up to transport along `⟦π(X)⟧_L = ⟦X⟧_H`. -/
theorem toDownward_tau_of_strict (hA : A.IsStrict) (X : MH.Q.Ty) :
    ∃ h : ML.toQueryModel.obj (A.typeMap X) = MH.toQueryModel.obj X,
      A.toDownward.tau X = eqToHom h := by
  obtain ⟨h, htau⟩ := hA
  refine ⟨?_, ?_⟩
  · exact (congrArg ML.interp.obj (A.square_obj X)).trans (Functor.congr_obj h (MH.abs.obj X))
  · change A.queryTau X = _
    rw [queryTau, htau, eqToHom_app, eqToHom_map, eqToHom_trans]
    rfl

end ComponentAbstraction

end CompositionalAbstraction
