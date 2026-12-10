import LeanInterp.CompositionalAbstraction.Semantics

/-!
# Compositional models and queries (Lorenz and Tull, Section 3)

A **signature** (Definition 5) is a collection of abstract boxes with typed input and output
wires. A **model** of a signature (Definition 6) gives each wire type an object of a semantics
category `C` and each box a morphism of `C` of the right type.

The paper uses two signatures for one model.

* The **structure** `S` (Definition 7) lists the basic components, for example the causal
  mechanisms. Its free category `𝐒` holds every diagram built from them. The model is a functor
  `[-] : 𝐒 ⥤ C`.
* The **queries** `Q` (Definition 8) list the questions we ask of the model, for example "what is
  the output distribution under `Do(S)`?". The model answers them through a second functor
  `⟦-⟧ : 𝐐 ⥤ C`.

Queries are **abstract** (Definition 9) when each query is itself a diagram of components, so that
`⟦-⟧` factors as `[-] ∘ |-|`.

## How we encode this

* `QuerySignature`: a type `Ty` of query types and, for each pair of types `X Y`, a type
  `Query X Y` of queries from `X` to `Y`. The paper's types are lists of basic objects. We keep the
  types abstract, because no general result of Section 4 looks inside them. Where a result needs a
  type to be a product, we say so explicitly (see `ParamQuerySignature` in
  `Abstraction/Sharp.lean`).
* The free category on a signature is Mathlib's path category `Paths`: its morphisms are finite
  sequences of queries. It captures sequential composition. It does not capture placing queries
  side by side; the paper's free *monoidal* categories are not formalized (Mathlib has no free
  monoidal category on generating morphisms).
* `QueryModel`: Definition 8. A model sends types to objects and queries to morphisms. By the
  universal property of `Paths` this is the same as a functor out of the free category
  (`QueryModel.functor`, `QueryModel.functor_map_toPath`).
* `CompositionalModel`: the structure side of Definition 7, a category of diagrams with a functor
  into `C`. We allow any category of diagrams, not only a free one.
* `AbstractQueryModel`: Definition 9. Each query is sent to a diagram, and its meaning is the
  meaning of that diagram (`AbstractQueryModel.functor_eq`).
-/

namespace CompositionalAbstraction

open CategoryTheory

universe w₁ w₂ w₃ w₄ v u

/-! ## Signatures (Definitions 5 and 8) -/

/-- A **signature of queries** (Definitions 5 and 8). There is a type `Ty` of query types, and for
each pair of types `X Y` a type `Query X Y` of abstract queries with inputs `X` and outputs `Y`.

The paper calls the same data a signature (Definition 5) when it describes the components of a
model and a signature of queries (Definition 8) when it describes the questions asked of a model.
The mathematics is the same, so one structure serves both. -/
structure QuerySignature where
  /-- The query types. In the paper these are lists of basic objects, drawn as bundles of
  wires. -/
  Ty : Type w₁
  /-- The queries from type `X` to type `Y`, drawn as boxes with input wires `X` and output wires
  `Y`. -/
  Query : Ty → Ty → Type w₂

namespace QuerySignature

/-- The query types of `Q`, seen as the vertices of a graph whose edges are the queries. -/
def Vertices (Q : QuerySignature.{w₁, w₂}) : Type w₁ := Q.Ty

/-- The queries of `Q` are the edges of a graph on the query types. -/
instance (Q : QuerySignature.{w₁, w₂}) : Quiver.{w₂} Q.Vertices := ⟨Q.Query⟩

/-- The **free category** on a signature: objects are query types and morphisms are finite chains
of composable queries. This is Mathlib's path category. It models sequential composition of
diagrams; parallel composition is not part of it. -/
abbrev Free (Q : QuerySignature.{w₁, w₂}) := Paths Q.Vertices

/-- A single query as a morphism of the free category. -/
abbrev Query.toFree {Q : QuerySignature.{w₁, w₂}} {X Y : Q.Ty} (q : Q.Query X Y) :
    @Quiver.Hom Q.Free _ X Y :=
  @Prefunctor.map Q.Vertices _ Q.Free _ (Paths.of Q.Vertices) X Y q

end QuerySignature

/-! ## Natural transformations between functors out of a free category -/

section FreeNaturality

variable {V : Type w₁} [Quiver.{w₂} V] {D : Type u} [Category.{v} D]

/-- A family of morphisms `α_v : F v ⟶ G v` that commutes with every single edge commutes with
every path: the square for a chain of edges is the squares for the edges pasted together. -/
theorem lift_naturality (F G : V ⥤q D) (α : ∀ v, F.obj v ⟶ G.obj v)
    (h : ∀ {v w : V} (e : v ⟶ w), F.map e ≫ α w = α v ≫ G.map e) {a b : V}
    (p : Quiver.Path a b) :
    (Paths.lift F).map (X := a) (Y := b) p ≫ α b =
      α a ≫ (Paths.lift G).map (X := a) (Y := b) p := by
  induction p with
  | nil =>
    rw [Paths.lift_nil, Paths.lift_nil]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | cons p e ih =>
    rw [Paths.lift_cons, Paths.lift_cons]
    erw [Category.assoc, h e, ← Category.assoc, ih, Category.assoc]
    rfl

/-- A natural transformation between functors out of a free category is determined by its
components, and it suffices to check naturality on single edges. -/
def liftNatTrans (F G : V ⥤q D) (α : ∀ v, F.obj v ⟶ G.obj v)
    (h : ∀ {v w : V} (e : v ⟶ w), F.map e ≫ α w = α v ≫ G.map e) :
    Paths.lift F ⟶ Paths.lift G where
  app v := α v
  naturality _ _ p := lift_naturality F G α h p

end FreeNaturality

/-! ## Models (Definitions 6 and 8) -/

/-- A **model of queries** (Definitions 6 and 8) in a category `C`: each query type `X` gets an
object `obj X` of `C`, and each query `q : X → Y` gets a morphism `sem q : obj X ⟶ obj Y`, the
answer to the query. The paper writes `⟦q⟧`. -/
structure QueryModel (Q : QuerySignature.{w₁, w₂}) (C : Type u) [Category.{v} C] where
  /-- The object `⟦X⟧` of each query type. -/
  obj : Q.Ty → C
  /-- The morphism `⟦q⟧` of each query. -/
  sem : ∀ {X Y : Q.Ty}, Q.Query X Y → (obj X ⟶ obj Y)

namespace QueryModel

variable {Q : QuerySignature.{w₁, w₂}} {C : Type u} [Category.{v} C] (M : QueryModel Q C)

/-- The model as a map of graphs from queries to morphisms of `C`. -/
def prefunctor : Q.Vertices ⥤q C where
  obj := M.obj
  map := M.sem

/-- **Definition 6.** The model as a functor `⟦-⟧ : 𝐐 ⥤ C` out of the free category: a chain of
queries is sent to the composite of their answers. -/
def functor : Q.Free ⥤ C := Paths.lift M.prefunctor

/-- The functor sends a single query to its answer. -/
@[simp] theorem functor_map_toPath {X Y : Q.Ty} (q : Q.Query X Y) :
    M.functor.map q.toFree = M.sem q :=
  @Paths.lift_toPath Q.Vertices _ C _ M.prefunctor X Y q

/-- The functor sends each query type to its object. -/
@[simp] theorem functor_obj (X : Q.Ty) : M.functor.obj X = M.obj X := rfl

/-- Definition 6, "equivalently": a functor out of the free category is determined by what it
does on single queries. Any functor that agrees with the model on queries is `M.functor`. -/
theorem functor_unique (F : Q.Free ⥤ C)
    (hF : Paths.of Q.Vertices ⋙q F.toPrefunctor = M.prefunctor) :
    F = M.functor :=
  Paths.lift_unique _ F hF

end QueryModel

/-- The signature with the same types as `Q` and only the queries that satisfy `P`. The paper
uses this when an abstraction concerns a chosen collection of queries, as in Corollary 38. -/
def QuerySignature.restrict (Q : QuerySignature.{w₁, w₂})
    (P : ∀ {X Y : Q.Ty}, Q.Query X Y → Prop) : QuerySignature.{w₁, w₂} where
  Ty := Q.Ty
  Query X Y := {q : Q.Query X Y // P q}

/-- A model answers the queries of a restricted signature as before. -/
def QueryModel.restrict {Q : QuerySignature.{w₁, w₂}} {C : Type u} [Category.{v} C]
    (M : QueryModel Q C) (P : ∀ {X Y : Q.Ty}, Q.Query X Y → Prop) :
    QueryModel (Q.restrict P) C where
  obj := M.obj
  sem q := M.sem q.val


/-! ## Compositional models and abstract queries (Definitions 7 and 9) -/

/-- The **structure side of a compositional model** (Definition 7): a category `Struct` of
diagrams built from the model's components, with a functor `[-] : Struct ⥤ C` that evaluates
each diagram in the semantics category.

In the paper `Struct` is the free category generated by a signature `S` of variables and
components. We allow any category here. -/
structure CompositionalModel (C : Type u) [Category.{v} C] where
  /-- The category `𝐒` of diagrams. -/
  Struct : Type w₁
  /-- Diagrams compose. -/
  [cat : Category.{w₂} Struct]
  /-- The semantics functor `[-]_M : 𝐒 ⥤ C`. -/
  interp : Struct ⥤ C

attribute [instance] CompositionalModel.cat

/-- A **compositional model of abstract queries** (Definitions 8 and 9). Each query `q : X → Y` is
sent to a diagram `|q|` in the structure category (`abs`), and the answer to the query is the
meaning of that diagram: `⟦q⟧ = [|q|]`. -/
structure AbstractQueryModel (C : Type u) [Category.{v} C]
    extends CompositionalModel.{w₁, w₂} C where
  /-- The queries. -/
  Q : QuerySignature.{w₃, w₄}
  /-- The map `|-|` sending each query type to a type of the structure, and each query to a
  diagram. -/
  abs : Q.Vertices ⥤q Struct

namespace AbstractQueryModel

variable {C : Type u} [Category.{v} C] (M : AbstractQueryModel.{w₁, w₂, w₃, w₄} C)

/-- The model of queries of an abstract query model: `⟦X⟧ = [|X|]` and `⟦q⟧ = [|q|]`. -/
def toQueryModel : QueryModel M.Q C where
  obj X := M.interp.obj (M.abs.obj X)
  sem q := M.interp.map (M.abs.map q)

/-- The functor `|-| : 𝐐 ⥤ 𝐒` on the free category of queries. -/
def absFunctor : M.Q.Free ⥤ M.Struct := Paths.lift M.abs

/-- **Definition 9.** For abstract queries the triangle commutes: `⟦-⟧ = [-] ∘ |-|` as functors
out of the free category of queries. -/
theorem functor_eq : M.toQueryModel.functor = M.absFunctor ⋙ M.interp := by
  symm
  apply QueryModel.functor_unique
  fapply Prefunctor.ext
  · intro X; rfl
  · intro X Y q
    simp [absFunctor, toQueryModel, QueryModel.prefunctor]
    rfl

end AbstractQueryModel

end CompositionalAbstraction
