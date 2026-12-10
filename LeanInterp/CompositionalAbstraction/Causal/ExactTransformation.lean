import LeanInterp.CompositionalAbstraction.Causal.OpenModel

/-!
# Exact transformations (Lorenz and Tull, Section 5.1)

The oldest notion of causal abstraction compares two models intervention by intervention. Each
model comes with a set of interventions `I`, and each intervention `σ ∈ I` turns the model into a
new one whose input-output behaviour is a morphism `M⃗_σ : V_in ⟶ V_out`. An **exact
transformation** (Definition 21) reads low-level inputs and outputs as high-level ones with
`τ_in` and `τ_out`, and maps low-level interventions to high-level ones with a partial surjective
map `ω`, such that `τ_out ∘ L⃗_σ = H⃗_{ω σ} ∘ τ_in` (Equation (20)).

Proposition 22 says that this is exactly an upward abstraction for the signature `I^io` that has
two types `in`, `out` and one query `σ : in → out` per intervention.

A **strong causal abstraction** (Definition 23) is an exact transformation whose high-level
interventions are all concrete Do-interventions, whose high-level non-inputs are all outputs, and
which sends the trivial low-level intervention to the trivial high-level one.

## Main declarations

* `InterventionSet`: a model with a set of interventions, answered in any category `C`.
* `InterventionSet.ioModel`: the model of the signature `I^io` (Section 3.2.2).
* `ExactTransformation`: Definition 21; `ExactTransformation.comp`: composition.
* `ExactTransformation.toUpward`, `ExactTransformation.ofUpward`, `typeMap_eq_id`,
  `ofUpward_toUpward`, `toUpward_ofUpward`: Proposition 22.
* `OpenModel.interventionSet`, `OpenModel.doInterventions`: interventions on a deterministic open
  model, and its concrete Do-interventions.
* `StrongCausalAbstraction`: Definition 23.
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory CausalAbstraction

universe w v u

/-- The two query types of the signature `I^io` (Section 3.2.2). -/
inductive IOType
  /-- The type `in`, answered by the inputs `V_in`. -/
  | input
  /-- The type `out`, answered by the outputs `V_out`. -/
  | output

/-- The signature `I^io` (Section 3.2.2): two types `in` and `out`, and one query `σ : in → out`
for each intervention `σ` in the index type `I`. -/
def ioSignature (I : Type w) : QuerySignature where
  Ty := IOType
  Query X Y := match X, Y with
    | .input, .output => I
    | _, _ => PEmpty

variable {C : Type u} [Category.{v} C]

/-- A model together with a **set of interventions** `I`, answered in `C`: each intervention `σ`
gives the input-output morphism `M⃗_σ : V_in ⟶ V_out` of the intervened model (Section 3.2.2). -/
structure InterventionSet (C : Type u) [Category.{v} C] where
  /-- The interventions `σ ∈ I`. -/
  Index : Type w
  /-- The object `V_in` of input values. -/
  inObj : C
  /-- The object `V_out` of output values. -/
  outObj : C
  /-- The input-output behaviour `M⃗_σ` of the model under each intervention `σ`. -/
  sem : Index → (inObj ⟶ outObj)

namespace InterventionSet

/-- The model of the signature `I^io` (Section 3.2.2): `⟦in⟧ = V_in`, `⟦out⟧ = V_out` and
`⟦σ⟧ = M⃗_σ`. -/
def ioModel (M : InterventionSet.{w} C) : QueryModel (ioSignature M.Index) C where
  obj
    | .input => M.inObj
    | .output => M.outObj
  sem {X Y} q := match X, Y, q with
    | .input, .output, σ => M.sem σ

end InterventionSet

variable [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- **Definition 21 (exact transformation).** Deterministic epic maps `τ_in : V_L^in ⟶ V_H^in` and
`τ_out : V_L^out ⟶ V_H^out`, and a partial surjective map `ω` from low-level to high-level
interventions, such that `τ_out ∘ L⃗_σ = H⃗_{ω σ} ∘ τ_in` whenever `ω σ` is defined
(Equation (20)). -/
structure ExactTransformation (L H : InterventionSet.{w} C) where
  /-- The map on inputs. -/
  tauIn : L.inObj ⟶ H.inObj
  /-- The map on outputs. -/
  tauOut : L.outObj ⟶ H.outObj
  /-- `τ_in` is epic. -/
  tauIn_epi : Epi tauIn
  /-- `τ_out` is epic. -/
  tauOut_epi : Epi tauOut
  /-- `τ_in` is deterministic. -/
  tauIn_deterministic : Deterministic tauIn
  /-- `τ_out` is deterministic. -/
  tauOut_deterministic : Deterministic tauOut
  /-- The partial map on interventions. -/
  omega : L.Index → Option H.Index
  /-- `ω` is surjective. -/
  omega_surjective : ∀ σH, ∃ σL, omega σL = some σH
  /-- Equation (20): intervening low and abstracting equals abstracting and intervening high. -/
  commutes : ∀ σL σH, omega σL = some σH → L.sem σL ≫ tauOut = tauIn ≫ H.sem σH

namespace ExactTransformation

variable {L H : InterventionSet.{w} C}

/-- The abstraction maps of an exact transformation, indexed by the two query types. -/
def tauMap (E : ExactTransformation L H) : ∀ X : IOType, L.ioModel.obj X ⟶ H.ioModel.obj X
  | .input => E.tauIn
  | .output => E.tauOut

/-- **Proposition 22, forward direction.** An exact transformation is an upward abstraction
between the models of `I_L^io` and `I_H^io`, with `π` the identity on the types `in`, `out`. -/
def toUpward (E : ExactTransformation L H) : UpwardAbstraction L.ioModel H.ioModel where
  typeMap X := X
  tau := E.tauMap
  tau_epi
    | .input => E.tauIn_epi
    | .output => E.tauOut_epi
  tau_deterministic
    | .input => E.tauIn_deterministic
    | .output => E.tauOut_deterministic
  omega {X Y} q := match X, Y, q with
    | .input, .output, σ => E.omega σ
  omega_surjective {X Y} q := match X, Y, q with
    | .input, .output, σ => E.omega_surjective σ
  consistent {X Y} qL qH h := match X, Y, qL, qH, h with
    | .input, .output, σL, σH, h => E.commutes σL σH h

/-- **Proposition 22, the map on types is forced.** In an upward abstraction between models of
`I^io`, the map on types must send `in` to `in` and `out` to `out`, as soon as there is at least
one high-level intervention: the only queries are of type `in → out`, and `ω` must reach them. -/
theorem typeMap_eq_id (U : UpwardAbstraction L.ioModel H.ioModel) [Nonempty H.Index] :
    U.typeMap = id := by
  obtain ⟨σH⟩ := ‹Nonempty H.Index›
  obtain ⟨σL, -⟩ := U.omega_surjective (X := .input) (Y := .output) σH
  funext X
  cases hin : U.typeMap .input <;> cases hout : U.typeMap .output <;>
    rw [hin, hout] at σL <;> first | exact σL.elim | (cases X <;> simp [hin, hout] <;> rfl)

/-- **Proposition 22, backward direction.** An upward abstraction between the models of `I^io`
whose map on types is the identity is an exact transformation. -/
def ofUpward (U : UpwardAbstraction L.ioModel H.ioModel) (h : U.typeMap = id) :
    ExactTransformation L H := by
  obtain ⟨⟨typeMap, tau, tau_epi, tau_det⟩, omega, surj, cons⟩ := U
  dsimp only at h
  subst h
  exact
    { tauIn := tau .input
      tauOut := tau .output
      tauIn_epi := tau_epi .input
      tauOut_epi := tau_epi .output
      tauIn_deterministic := tau_det .input
      tauOut_deterministic := tau_det .output
      omega := omega (X := .input) (Y := .output)
      omega_surjective := surj (X := .input) (Y := .output)
      commutes := cons (X := .input) (Y := .output) }

/-- **Proposition 22, round trip.** Turning an exact transformation into an upward abstraction and
back gives the same exact transformation. -/
theorem ofUpward_toUpward (E : ExactTransformation L H) : ofUpward E.toUpward rfl = E := rfl

/-- **Proposition 22, the other round trip.** Turning an upward abstraction whose map on types is
the identity into an exact transformation and back gives the same upward abstraction. With
`ofUpward_toUpward`, exact transformations and such upward abstractions are the same thing. -/
theorem toUpward_ofUpward (U : UpwardAbstraction L.ioModel H.ioModel) (h : U.typeMap = id) :
    (ofUpward U h).toUpward = U := by
  obtain ⟨⟨typeMap, tau, tau_epi, tau_det⟩, omega, surj, cons⟩ := U
  dsimp only at h
  subst h
  unfold toUpward
  congr 1
  · congr 1
    funext X
    cases X <;> rfl
  · funext X Y q
    cases X <;> cases Y <;> first | exact q.elim | rfl
  all_goals exact proof_irrel_heq _ _

/-- **Composition of exact transformations** (the composite of Equation (43), and the case of
Proposition 17 for the signatures `I^io`). Compose the `τ` maps, and compose the partial maps `ω`:
a low-level intervention goes up to the middle level and then, if defined, up again. -/
def comp {M : InterventionSet.{w} C} (E : ExactTransformation L M)
    (F : ExactTransformation M H) : ExactTransformation L H where
  tauIn := E.tauIn ≫ F.tauIn
  tauOut := E.tauOut ≫ F.tauOut
  tauIn_epi := by
    have := E.tauIn_epi
    have := F.tauIn_epi
    exact epi_comp _ _
  tauOut_epi := by
    have := E.tauOut_epi
    have := F.tauOut_epi
    exact epi_comp _ _
  tauIn_deterministic := by
    have := E.tauIn_deterministic
    have := F.tauIn_deterministic
    infer_instance
  tauOut_deterministic := by
    have := E.tauOut_deterministic
    have := F.tauOut_deterministic
    infer_instance
  omega σ := (E.omega σ).bind F.omega
  omega_surjective σH := by
    obtain ⟨σM, hM⟩ := F.omega_surjective σH
    obtain ⟨σL, hL⟩ := E.omega_surjective σM
    exact ⟨σL, by rw [hL, Option.bind_some, hM]⟩
  commutes σL σH h := by
    obtain ⟨σM, hL, hM⟩ := Option.bind_eq_some_iff.1 h
    rw [← Category.assoc, E.commutes σL σM hL, Category.assoc, F.commutes σM σH hM,
      Category.assoc]

end ExactTransformation

/-! ## Interventions on deterministic open models -/

section OpenModels

variable {V : Type u} {Val : V → Type u} [∀ X, Nonempty (Val X)]

namespace OpenModel

variable (M : OpenModel Val)

/-- The input-output behaviour of an open model under an arbitrary intervention `σ`, given as an
interventional of Geiger et al. (a map on mechanisms): set the inputs, solve the intervened
model, and read the outputs. The paper's interventions replace some mechanisms by new ones
(Equation (9)); these are Geiger's soft interventions, a special case of interventionals. -/
noncomputable def channelUnder (σ : Interventional Val) (i : Setting Val M.inputs) :
    Setting Val M.outputs :=
  fun X ↦ (M.model.intervene (σ * hard (fix M.inputs i))).solve X

/-- A deterministic open model with a family of interventions `act : I → Interventional`, as an
intervention set in `Type` (Section 3.2.2). -/
noncomputable def interventionSet {I : Type u} (act : I → Interventional Val) :
    InterventionSet.{u} (Type u) where
  Index := I
  inObj := Setting Val M.inputs
  outObj := Setting Val M.outputs
  sem σ := TypeCat.ofHom (M.channelUnder (act σ))

/-- A **concrete Do-intervention** `Do(S = s)` (Section 3.2.3): a set `S` of non-input variables
and a setting `s` of `S`. -/
structure ConcreteDo where
  /-- The intervened variables. -/
  vars : Set V
  /-- Only non-input variables are intervened on. -/
  vars_nonInput : vars ⊆ M.inputsᶜ
  /-- The values they are set to. -/
  values : Setting Val vars

/-- The trivial Do-intervention `Do(∅)`, which changes nothing. -/
def ConcreteDo.trivial : M.ConcreteDo := ⟨∅, Set.empty_subset _, fun X ↦ X.property.elim⟩

/-- The set `Do(V)` of all concrete Do-interventions on `M` (Section 3.2.3), each acting as the
hard intervention that fixes `S` to `s`. -/
noncomputable def doInterventions : InterventionSet.{u} (Type u) :=
  M.interventionSet fun d : M.ConcreteDo ↦ hard (fix d.vars d.values)

end OpenModel

/-- **Definition 23 (strong causal abstraction).** An exact transformation from a low-level open
model with interventions `act : I → Interventional` to the concrete Do-interventions of a
high-level open model, such that

1. every high-level non-input variable is an output;
2. the high-level interventions are all concrete Do-interventions (built into the type);
3. the low-level interventions contain the trivial one, and `ω` sends it to the trivial
   high-level intervention. -/
structure StrongCausalAbstraction {VL : Type u} {ValL : VL → Type u} [∀ X, Nonempty (ValL X)]
    (L : OpenModel ValL) {I : Type u} (act : I → Interventional ValL) (H : OpenModel Val) extends
    ExactTransformation (L.interventionSet act) H.doInterventions where
  /-- Every high-level non-input is an output. -/
  nonInputs_sub_outputs : H.inputsᶜ ⊆ H.outputs
  /-- A low-level intervention that changes nothing. -/
  trivial : I
  /-- It is trivial. -/
  act_trivial : act trivial = 1
  /-- `ω` sends it to the trivial high-level intervention. -/
  omega_trivial : omega trivial = some (OpenModel.ConcreteDo.trivial H)

end OpenModels

end CompositionalAbstraction.Causal
