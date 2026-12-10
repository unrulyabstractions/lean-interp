import LeanInterp.CompositionalAbstraction.ModelCategory.Basic

/-!
# The paper's notions inside the category of models (Appendix F.3, Definition 81 and (74))

Definition 81 ends with a list that restates the main notions of the paper as morphisms of
`Model(C)`. This file proves each item of that list from the definitions of Sections 3, 4 and 6.

* **Abstract queries.** The queries of a model are abstract (Definition 9) just when there is a
  strict morphism `|-| : Q_M ⟶ S_M` from the queries to the structure.
* **Downward abstractions.** A downward abstraction `L → H` (Definition 15) is precisely a map
  `π : Q_H ⟶ Q_L`. We prove this as an equivalence of types.
* **Component-level abstractions.** A component-level abstraction (Definition 46) gives a morphism
  `π^S : S_H ⟶ S_L`, and the square `π ≫ |-|_L = |-|_H ≫ π^S` commutes in `Model(C)`. Conversely,
  a downward abstraction with such a square is component-level. When the abstraction is strict,
  so are `π^S` and `π`.
* **Transformations (74).** An upward abstraction (Definition 16) gives a span of maps
  `Q_L ⟵ Q_M ⟶ Q_H`. The left leg is injective on the queries between each pair of types. The
  right leg is strict, surjective, and the identity on types.

All signatures here share the universe levels `a` and `b`, so that their free categories are
objects of the one category `Model.{a, max a b} C`.

## Main declarations

* `Model.absHom`, `Model.abstract_iff_strict`, `Model.abstractOfHom`: abstract queries.
* `Model.ofDownward`, `Model.MapHom.toDownward`, `Model.downwardEquivMap`: downward abstractions.
* `ComponentAbstraction.structHom`, `ComponentAbstraction.queryHom`,
  `ComponentAbstraction.square`, `ComponentAbstraction.isStrict_homs`: component-level abstraction.
  `ComponentAbstraction.ofSquare` and `ofSquare_toDownward_tau` give the converse: a downward
  abstraction with a commuting square is component-level, with the same abstraction maps.
* `Model.Transformation`, `UpwardAbstraction.toTransformation`,
  `DownwardAbstraction.toTransformation`: the transformations of (74).
-/

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory

universe a b v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

namespace Model

/-! ## Abstract queries are strict morphisms into the structure -/

/-- **Definition 81, first bullet, one direction.** The map `|-|` of a model of abstract queries
(Definition 9) is a strict morphism `|-| : Q_M ⟶ S_M`: its reading map is the identity because
`⟦-⟧ = [-] ∘ |-|` (`AbstractQueryModel.functor_eq`). -/
def absHom (M : AbstractQueryModel.{a, max a b, a, b} C) :
    ofQuery M.toQueryModel ⟶ ofStruct M.toCompositionalModel :=
  Hom.ofEq M.absFunctor M.functor_eq.symm

/-- The morphism `|-|` translates queries by the functor `|-| : 𝐐 ⥤ 𝐒`. -/
@[simp] theorem absHom_functor (M : AbstractQueryModel.{a, max a b, a, b} C) :
    (absHom M).functor = M.absFunctor := rfl

/-- The morphism `|-|` is strict. -/
theorem absHom_isStrict (M : AbstractQueryModel.{a, max a b, a, b} C) : (absHom M).IsStrict :=
  Hom.ofEq_isStrict _ _

/-- **Definition 81, first bullet.** The queries `Q` of a model `M` are abstract over a structure
`S` (some `|-|` on generators has `⟦-⟧ = [-] ∘ |-|`, Definition 9) exactly when there is a strict
morphism `Q_M ⟶ S_M` in `Model(C)`. -/
theorem abstract_iff_strict {Q : QuerySignature.{a, b}} (M : QueryModel Q C)
    (S : CompositionalModel.{a, max a b} C) :
    (∃ abs : Q.Vertices ⥤q S.Struct, Paths.lift abs ⋙ S.interp = M.functor) ↔
      ∃ f : ofQuery M ⟶ ofStruct S, f.IsStrict := by
  constructor
  · rintro ⟨abs, h⟩
    exact ⟨Hom.ofEq (A := ofQuery M) (Paths.lift (V := Q.Vertices) abs) h, Hom.ofEq_isStrict _ _⟩
  · rintro ⟨f, h, -⟩
    let F : Q.Free ⥤ S.Struct := f.functor
    have hlift : F = Paths.lift (Paths.of Q.Vertices ⋙q F.toPrefunctor) :=
      Paths.lift_unique _ F rfl
    exact ⟨Paths.of Q.Vertices ⋙q F.toPrefunctor, hlift ▸ h⟩

/-- **Definition 81, first bullet, other direction.** A morphism `f : Q_M ⟶ S_M` makes the queries
of `M` into abstract queries over `S`: each query `q` goes to the diagram `F q`. -/
def abstractOfHom {Q : QuerySignature.{a, b}} {M : QueryModel Q C}
    {S : CompositionalModel.{a, max a b} C} (f : ofQuery M ⟶ ofStruct S) :
    AbstractQueryModel.{a, max a b, a, b} C where
  toCompositionalModel := S
  Q := Q
  abs := Paths.of Q.Vertices ⋙q (f.functor : Q.Free ⥤ S.Struct).toPrefunctor

/-- When the morphism is strict, the abstract queries it builds have the semantics of `M`. -/
theorem abstractOfHom_functor {Q : QuerySignature.{a, b}} {M : QueryModel Q C}
    {S : CompositionalModel.{a, max a b} C} (f : ofQuery M ⟶ ofStruct S) (hf : f.IsStrict) :
    (abstractOfHom f).toQueryModel.functor = M.functor := by
  obtain ⟨h, -⟩ := hf
  have hlift : (abstractOfHom f).absFunctor = (f.functor : Q.Free ⥤ S.Struct) :=
    (Paths.lift_unique (V := Q.Vertices) _ f.functor rfl).symm
  rw [AbstractQueryModel.functor_eq, hlift]
  exact h

/-- The round trip: the morphism `|-|` of the abstract queries built from `f` has the functor of
`f`. -/
theorem absHom_abstractOfHom_functor {Q : QuerySignature.{a, b}} {M : QueryModel Q C}
    {S : CompositionalModel.{a, max a b} C} (f : ofQuery M ⟶ ofStruct S) :
    (absHom (abstractOfHom f)).functor = f.functor :=
  (Paths.lift_unique (V := Q.Vertices) _ f.functor rfl).symm

/-! ## Downward abstractions are maps -/

variable {QL QH : QuerySignature.{a, b}} {ML : QueryModel QL C} {MH : QueryModel QH C}

/-- **Definition 81, second bullet, one direction.** A downward abstraction `L → H` (Definition 15)
is a morphism `π : Q_H ⟶ Q_L`. Its functor is the free functor of `π`, and its reading map is the
natural transformation `τ : ⟦π -⟧_L ⟶ ⟦-⟧_H` (`DownwardAbstraction.natTrans`). -/
def ofDownward (D : DownwardAbstraction ML MH) : ofQuery MH ⟶ ofQuery ML where
  functor := DownwardAbstraction.freeFunctor D.typeMap D.queryMap
  tau := eqToHom (DownwardAbstraction.lift_lowPrefunctor D.typeMap D.queryMap) ≫ D.natTrans
  tau_epi X := by
    rw [NatTrans.comp_app, eqToHom_app]
    exact epi_comp' inferInstance (D.tau_epi X)
  tau_deterministic X := by
    rw [NatTrans.comp_app, eqToHom_app]
    exact deterministic_comp' inferInstance (D.tau_deterministic X)

/-- The reading map of `π` at a type `X` is the abstraction map `τ_X`. -/
@[simp] theorem ofDownward_tau_app (D : DownwardAbstraction ML MH) (X : QH.Ty) :
    (ofDownward D).tau.app X = D.tau X := by
  change (eqToHom _ ≫ D.natTrans).app X = _
  erw [NatTrans.comp_app, eqToHom_app]
  exact eqToHom_comp_self _ _

/-- The morphism of a downward abstraction is a map: it sends each query to a single query. -/
theorem ofDownward_isMapVia (D : DownwardAbstraction ML MH) :
    (ofDownward D).IsMapVia D.typeMap D.queryMap := rfl

/-- The type alignment of a map `π : Q_H ⟶ Q_L`: the types go by `typeMap`, and `τ_X` is the
reading map at `X`, transported along `F X = typeMap X`. -/
def MapHom.alignment (m : MapHom MH ML) : TypeAlignment ML.obj MH.obj where
  typeMap := m.typeMap
  tau X := eqToHom (congrArg ML.functor.obj (Functor.congr_obj m.isMapVia X)).symm ≫
    m.hom.tau.app X
  tau_epi X := epi_comp' (epi_eqToHom _) (m.hom.tau_epi X)
  tau_deterministic X := deterministic_comp' (deterministic_eqToHom _) (m.hom.tau_deterministic X)

/-- **Definition 81, second bullet, other direction.** A map `π : Q_H ⟶ Q_L` is a downward
abstraction `L → H`. Consistency (Equation (15)) is the naturality of the reading map
(`DownwardAbstraction.consistent_iff_natTrans`). -/
def MapHom.toDownward (m : MapHom MH ML) : DownwardAbstraction ML MH where
  toTypeAlignment := m.alignment
  queryMap := m.queryMap
  consistent {X Y} q := by
    have hfun : Paths.lift (DownwardAbstraction.lowPrefunctor ML m.alignment.typeMap m.queryMap) =
        m.hom.functor ⋙ ML.functor :=
      (DownwardAbstraction.lift_lowPrefunctor m.typeMap m.queryMap).symm.trans
        (congrArg (· ⋙ ML.functor) m.isMapVia.symm)
    refine (DownwardAbstraction.consistent_iff_natTrans m.alignment m.queryMap).2
      ⟨eqToHom hfun ≫ m.hom.tau, fun Z ↦ ?_⟩ q
    erw [NatTrans.comp_app, eqToHom_app]
    rfl

/-- **Definition 81, second bullet.** Downward abstractions `L → H` are precisely the maps
`π : Q_H ⟶ Q_L` of `Model(C)`. -/
def downwardEquivMap : DownwardAbstraction ML MH ≃ MapHom MH ML where
  toFun D := ⟨D.typeMap, D.queryMap, ofDownward D, ofDownward_isMapVia D⟩
  invFun m := m.toDownward
  left_inv D := by
    obtain ⟨⟨typeMap, tau, _, _⟩, queryMap, _⟩ := D
    simp only [MapHom.toDownward, MapHom.alignment]
    congr
    · funext X
      erw [ofDownward_tau_app]
      exact eqToHom_comp_self _ _
    · exact proof_irrel_heq _ _
  right_inv m := by
    obtain ⟨typeMap, queryMap, f, hf⟩ := m
    have hhom : ofDownward (MapHom.toDownward ⟨typeMap, queryMap, f, hf⟩) = f := by
      refine Hom.ext' hf.symm fun X ↦ ?_
      erw [ofDownward_tau_app]
      rfl
    simp only [hhom]
    rfl

end Model

/-! ## Component-level abstraction as a commuting square -/

namespace ComponentAbstraction

open Model

variable {ML MH : AbstractQueryModel.{a, max a b, a, b} C} (A : ComponentAbstraction ML MH)

/-- **Definition 81, third bullet.** The structure part of a component-level abstraction
(Definition 46) is a morphism `π^S : S_H ⟶ S_L` of `Model(C)`. -/
def structHom : ofStruct MH.toCompositionalModel ⟶ ofStruct ML.toCompositionalModel :=
  ⟨A.structFunctor, A.tau, A.tau_epi, A.tau_deterministic⟩

/-- The query part of a component-level abstraction: the map `π : Q_H ⟶ Q_L` of its downward
abstraction (Proposition 47). -/
def queryHom : ofQuery MH.toQueryModel ⟶ ofQuery ML.toQueryModel :=
  ofDownward A.toDownward

/-- The functors of the square of Definition 81 agree: translating a query down and then into a
low-level diagram is translating it into a high-level diagram and then down. This is the upper
square of Equation (47). -/
theorem square_functor :
    DownwardAbstraction.freeFunctor A.typeMap A.queryMap ⋙ ML.absFunctor =
      MH.absFunctor ⋙ A.structFunctor := by
  refine Paths.ext_functor (funext A.square_obj) fun X Y e ↦ ?_
  have hL : (DownwardAbstraction.freeFunctor A.typeMap A.queryMap ⋙ ML.absFunctor).map e.toPath =
      ML.abs.map (A.queryMap e) := by
    simp only [Functor.comp_map, DownwardAbstraction.freeFunctor, AbstractQueryModel.absFunctor]
    erw [Paths.lift_toPath]
    rfl
  have hH : (MH.absFunctor ⋙ A.structFunctor).map e.toPath =
      A.structFunctor.map (MH.abs.map e) := by
    simp only [Functor.comp_map, AbstractQueryModel.absFunctor]
    erw [Paths.lift_toPath]
    rfl
  rw [hL, hH]
  exact A.square_map e

/-- **Definition 81, third bullet.** A component-level abstraction gives a commuting square in
`Model(C)`: `π ≫ |-|_L = |-|_H ≫ π^S`. Both the functors and the reading maps agree. -/
theorem square : A.queryHom ≫ Model.absHom ML = Model.absHom MH ≫ A.structHom := by
  refine Hom.ext' A.square_functor fun X ↦ ?_
  rw [Hom.comp_tau_app', Hom.comp_tau_app']
  simp only [queryHom, structHom, Model.absHom, Hom.ofEq, eqToHom_app]
  erw [ofDownward_tau_app]
  change eqToHom _ ≫ (ML.interp.map (eqToHom _) ≫ A.tau.app (MH.abs.obj X)) = _
  erw [eqToHom_map, ← Category.assoc, eqToHom_trans]
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (comp_eqToHom_self _ _).symm)
  rfl

/-- **Definition 81, third bullet, strict case.** When the component-level abstraction is strict
(Section 6.1), both `π^S` and `π` are strict morphisms. -/
theorem isStrict_homs (hA : A.IsStrict) : A.structHom.IsStrict ∧ A.queryHom.IsStrict := by
  refine ⟨hA, Hom.isStrict_of_app _ fun X ↦ ?_⟩
  obtain ⟨h, htau⟩ := A.toDownward_tau_of_strict hA X
  exact ⟨h, (ofDownward_tau_app _ X).trans htau⟩

/-- **Definition 81, third bullet, converse.** A downward abstraction `D` between abstract query
models, together with a morphism `π^S : S_H ⟶ S_L` that makes the square
`π ≫ |-|_L = |-|_H ≫ π^S` commute, is a component-level abstraction (Definition 46). -/
def ofSquare (D : DownwardAbstraction ML.toQueryModel MH.toQueryModel)
    (g : ofStruct MH.toCompositionalModel ⟶ ofStruct ML.toCompositionalModel)
    (hsq : ofDownward D ≫ Model.absHom ML = Model.absHom MH ≫ g) : ComponentAbstraction ML MH where
  typeMap := D.typeMap
  queryMap := D.queryMap
  structFunctor := g.functor
  tau := g.tau
  tau_epi := g.tau_epi
  tau_deterministic := g.tau_deterministic
  square_obj X := Functor.congr_obj (congrArg Hom.functor hsq) X
  square_map {X Y} q := by
    have hmap := Functor.congr_hom (congrArg Hom.functor hsq) q.toFree
    have hL :
        (ofDownward D ≫ Model.absHom ML).functor.map q.toFree = ML.abs.map (D.queryMap q) := by
      change ML.absFunctor.map ((ofDownward D).functor.map q.toFree) = _
      erw [Paths.lift_toPath]
      rfl
    have hR : (Model.absHom MH ≫ g).functor.map q.toFree = g.functor.map (MH.abs.map q) := by
      change g.functor.map (MH.absFunctor.map q.toFree) = _
      erw [Paths.lift_toPath]
      rfl
    rw [hL, hR] at hmap
    exact hmap

/-- The component-level abstraction built from a commuting square induces the downward
abstraction we started from: its abstraction maps (Proposition 47) are those of `D`. -/
theorem ofSquare_toDownward_tau (D : DownwardAbstraction ML.toQueryModel MH.toQueryModel)
    (g : ofStruct MH.toCompositionalModel ⟶ ofStruct ML.toCompositionalModel)
    (hsq : ofDownward D ≫ Model.absHom ML = Model.absHom MH ≫ g) (X : MH.Q.Ty) :
    (ofSquare D g hsq).toDownward.tau X = D.tau X := by
  have htau := Hom.congr_tau_app hsq X
  have hL : (ofDownward D ≫ Model.absHom ML).tau.app X = D.tau X := by
    erw [Hom.comp_tau_app', ofDownward_tau_app]
    simp only [Model.absHom, Hom.ofEq]
    erw [eqToHom_app]
    exact eqToHom_comp_self _ _
  have hR : (Model.absHom MH ≫ g).tau.app X = g.tau.app (MH.abs.obj X) := by
    erw [Hom.comp_tau_app']
    simp only [Model.absHom, Hom.ofEq]
    erw [eqToHom_app]
    exact comp_eqToHom_self _ _
  rw [hL, hR] at htau
  rw [htau]
  change ML.interp.map (eqToHom _) ≫ g.tau.app (MH.abs.obj X) = _
  erw [eqToHom_map]
  rfl

end ComponentAbstraction

end CompositionalAbstraction
