import LeanInterp.CompositionalAbstraction.Abstraction.Basic

/-!
# From abstract to concrete queries (Lorenz and Tull, arXiv:2602.16612, Proposition 18)

An abstract query such as `Do(S)` has a chosen input `S`, where the intervened values enter.
Filling the chosen input with a sharp state `s` gives a concrete query such as `Do(S = s)`.
Proposition 18 turns a downward abstraction between abstract queries into an upward abstraction
between concrete queries. The low-level query `(π q, s)` goes up to `(q, τ ∘ s)`.

## Main declarations

* `ParamQuerySignature`, `ParamQueryModel`: queries with a chosen input, and their models.
* `ParamQueryModel.sharpSignature`, `ParamQueryModel.sharpModel`: the concrete queries.
* `ParamDownwardAbstraction`: Definition 15 for queries with a chosen input.
* `ParamDownwardAbstraction.toUpward`, `ParamDownwardAbstraction.toUpward_omega`: Proposition 18.
* `ParamDownwardAbstraction.surjectiveOnSharp_types`: its surjectivity hypothesis is automatic in
  `Type`.
-/

namespace CompositionalAbstraction

open CategoryTheory MonoidalCategory

universe w₁ w₂ w₃ w₄ w₅ w₆ v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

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
