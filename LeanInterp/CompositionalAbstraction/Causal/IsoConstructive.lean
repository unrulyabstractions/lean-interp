import LeanInterp.CompositionalAbstraction.Causal.Constructive
import LeanInterp.CompositionalAbstraction.Causal.DistributedIntervention

/-!
# Constructive abstraction as an exact transformation, and iso-constructive abstraction
(Lorenz and Tull, Corollary 26, Definition 44 and Proposition 45)

Corollary 26 says that a constructive abstraction relates concrete Do-interventions: the
low-level intervention `Do(π(S) = p)` goes up to the high-level intervention `Do(S = τ(p))`.
`Constructive.lean` proves this as an upward abstraction between models of concrete Do-queries.
The corollary also says that it "defines an exact transformation of Do-interventions" and "in fact
a strong causal abstraction". Here we prove these two statements in the form of Definitions 21
and 23 (`cellDoTransformation`, `toStrong`).

The two levels describe their inputs by different sets. The high-level inputs `V_H^in` are read
from the low-level variables `π(V_H^in)`, and the low-level model calls its inputs `V_L^in`. The
two sets are equal, but not by definition, so the abstraction map on inputs first restricts a
setting of `V_L^in` to `π(V_H^in)` (`Setting.restrict`) and then applies `τ`. Outputs are handled
the same way, since `π(V_H^out) ⊆ V_L^out`.

Section 5.5.2 composes such an abstraction with model induction. A low-level model `L` is first
re-described through a bijection `ρ` as `M = ρ(L)` (Definition 42). A constructive abstraction
from `M` to `H` then gives, by composition, an abstraction from `L` to `H`. This is an
**iso-constructive abstraction** (Definition 44). The low-level interventions are the
distributed Do-interventions `ρ⁻¹(Do(π(S) = p))` of `DistributedIntervention.lean`, and
Proposition 45 says that the composite is a strong causal abstraction (`IsoConstructive.toStrong`).

## Main declarations

* `VariableAlignment.CellDo`: the low-level Do-interventions `Do(π(S) = p)`.
* `VariableAlignment.cellDoTransformation`: Corollary 26 as an exact transformation.
* `VariableAlignment.toStrong`: Corollary 26, "in fact a strong causal abstraction".
* `distributedTransformation`: distributed interventions on `L` against the original ones on
  `ρ(L)`, as an exact transformation.
* `IsoConstructive`: Definition 44 (iso-constructive case).
* `IsoConstructive.toExact`, `IsoConstructive.toStrong`: the composite (43) and Proposition 45.
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory CausalAbstraction OpenModel

universe u

/-! ## Running under a concrete Do-intervention -/

/-- Under the hard intervention `Do(S = s)` on non-inputs, the input-output behaviour of a model
is its open channel at `S` (Equation (10)) with `s` plugged in. The two fix the inputs and `S` in
opposite orders, which does not matter, because `S` contains no input. -/
theorem OpenModel.channelUnder_hard_fix {V : Type u} {Val : V → Type u} [∀ X, Nonempty (Val X)]
    (M : OpenModel Val) {S : Set V} (hS : S ⊆ M.inputsᶜ) (s : Setting Val S)
    (i : Setting Val M.inputs) :
    M.channelUnder (hard (fix S s)) i = M.doChannel M.inputs S M.outputs (i, s) := by
  have hdisj : Disjoint S M.inputs := Set.disjoint_left.2 fun _ hX hXin ↦ hS hX hXin
  funext X
  simp only [channelUnder, doChannel, hard_mul]
  rw [fix_mul_comm hdisj]
  rfl

/-! ## Corollary 26 as an exact transformation -/

namespace VariableAlignment

variable {VL VH : Type u} {ValL : VL → Type u} {ValH : VH → Type u}
  {L : OpenModel ValL} {H : OpenModel ValH} (A : VariableAlignment L H)

/-- A **Do-intervention on cells** `Do(π(S) = p)` (Corollary 26): a set `S` of high-level
non-inputs, and values `p` for the low-level variables of their cells. These are the low-level
interventions that Corollary 26 maps up. -/
structure CellDo where
  /-- The high-level variables whose cells are intervened on. -/
  vars : Set VH
  /-- Only high-level non-inputs are intervened on. -/
  vars_nonInput : vars ⊆ H.inputsᶜ
  /-- The values given to the low-level variables of the cells `π(S)`. -/
  values : Setting ValL (A.cellSet vars)

/-- A Do-intervention on cells acts on the low-level model as the hard intervention that fixes the
cells `π(S)` to `p`. -/
noncomputable def cellDoAct (σ : A.CellDo) : Interventional ValL :=
  hard (fix (A.cellSet σ.vars) σ.values)

/-- The high-level intervention `Do(S = τ(p))` that `Do(π(S) = p)` goes up to (Corollary 26). -/
def CellDo.up {A : VariableAlignment L H} (σ : A.CellDo) : H.ConcreteDo :=
  ⟨σ.vars, σ.vars_nonInput, A.tauSet σ.vars σ.values⟩

/-- The abstraction map on inputs: restrict a low-level input setting to `π(V_H^in)`, which is
the set of low-level inputs, and read it with `τ`. -/
noncomputable def tauInputs : Setting ValL L.inputs → Setting ValH H.inputs :=
  fun i ↦ A.tauSet H.inputs (i.restrict A.cellSet_inputs.le)

/-- The abstraction map on outputs: restrict a low-level output setting to `π(V_H^out)` and read
it with `τ`. -/
noncomputable def tauOutputs : Setting ValL L.outputs → Setting ValH H.outputs :=
  fun o ↦ A.tauSet H.outputs (o.restrict A.cellSet_outputs_subset)

/-- The trivial Do-intervention on cells, `Do(π(∅))`, which fixes nothing. -/
def trivialCellDo : A.CellDo where
  vars := ∅
  vars_nonInput := Set.empty_subset _
  values y := absurd y.property fun ⟨_, hX, _⟩ ↦ hX

/-- The trivial Do-intervention on cells acts as the identity. -/
theorem cellDoAct_trivial : A.cellDoAct A.trivialCellDo = 1 := by
  rw [cellDoAct, fix_eq_one_of_empty, hard_one]
  exact Set.eq_empty_of_forall_notMem fun _ ⟨_, hX, _⟩ ↦ hX

/-- The trivial Do-intervention on cells goes up to the trivial high-level Do-intervention. -/
theorem trivialCellDo_up : A.trivialCellDo.up = ConcreteDo.trivial H := by
  unfold CellDo.up trivialCellDo ConcreteDo.trivial
  congr 1
  funext X
  exact X.property.elim

variable [∀ X, Nonempty (ValL X)]

/-- The abstraction map on inputs is surjective. -/
theorem tauInputs_surjective : Function.Surjective A.tauInputs :=
  (A.tauSet_surjective _).comp (Setting.restrict_surjective _)

/-- The abstraction map on outputs is surjective. -/
theorem tauOutputs_surjective : Function.Surjective A.tauOutputs :=
  (A.tauSet_surjective _).comp (Setting.restrict_surjective _)

variable [∀ X, Nonempty (ValH X)]

/-- **Equation (20) for Corollary 26.** For a constructive abstraction, running the low-level
model under `Do(π(S) = p)` and abstracting the outputs gives the same as abstracting the inputs and
running the high-level model under `Do(S = τ(p))`. -/
theorem IsConstructive.channelUnder_cellDo {A : VariableAlignment L H} (h : A.IsConstructive)
    (σ : A.CellDo) (i : Setting ValL L.inputs) :
    A.tauOutputs (L.channelUnder (A.cellDoAct σ) i) =
      H.channelUnder (hard (fix σ.vars (A.tauSet σ.vars σ.values))) (A.tauInputs i) := by
  have hcells : A.cellSet σ.vars ⊆ L.inputsᶜ := A.cellSet_nonInputs σ.vars_nonInput
  rw [cellDoAct, L.channelUnder_hard_fix hcells, H.channelUnder_hard_fix σ.vars_nonInput]
  have hfix : fix (A.cellSet H.inputs) (i.restrict A.cellSet_inputs.le) = fix L.inputs i :=
    fix_restrict_of_eq A.cellSet_inputs i
  have hlow : L.doChannel (A.cellSet H.inputs) (A.cellSet σ.vars) (A.cellSet H.outputs)
      (i.restrict A.cellSet_inputs.le, σ.values) =
      L.doChannel L.inputs (A.cellSet σ.vars) (A.cellSet H.outputs) (i, σ.values) := by
    unfold doChannel
    rw [hfix]
  have key := h.commutes σ.vars σ.vars_nonInput (i.restrict A.cellSet_inputs.le) σ.values
  rw [hlow] at key
  exact key

/-- **Corollary 26, as an exact transformation** (Definition 21). A constructive abstraction maps
each low-level Do-intervention on cells `Do(π(S) = p)` up to `Do(S = τ(p))`, with `τ` on inputs
and outputs as above. Every high-level Do-intervention is reached, because `τ` is surjective. -/
noncomputable def cellDoTransformation {A : VariableAlignment L H} (h : A.IsConstructive) :
    ExactTransformation (L.interventionSet A.cellDoAct) H.doInterventions where
  tauIn := TypeCat.ofHom A.tauInputs
  tauOut := TypeCat.ofHom A.tauOutputs
  tauIn_epi := (types_epi_iff _).2 A.tauInputs_surjective
  tauOut_epi := (types_epi_iff _).2 A.tauOutputs_surjective
  tauIn_deterministic := inferInstance
  tauOut_deterministic := inferInstance
  omega σ := some σ.up
  omega_surjective d := by
    obtain ⟨p, hp⟩ := A.tauSet_surjective d.vars d.values
    exact ⟨⟨d.vars, d.vars_nonInput, p⟩, by rw [CellDo.up, hp]; rfl⟩
  commutes σ d hσ := by
    cases Option.some_injective _ hσ
    ext i
    exact h.channelUnder_cellDo σ i

/-- **Corollary 26, "in fact it defines a strong causal abstraction"** (Definition 23). High-level
non-inputs are outputs (part of Definition 24), all high-level concrete Do-interventions are
targets, and the trivial intervention `Do(π(∅))` goes up to the trivial one. -/
noncomputable def toStrong {A : VariableAlignment L H} (h : A.IsConstructive) :
    StrongCausalAbstraction L A.cellDoAct H where
  toExactTransformation := cellDoTransformation h
  nonInputs_sub_outputs := h.nonInputs_sub_outputs
  trivial := A.trivialCellDo
  act_trivial := A.cellDoAct_trivial
  omega_trivial := congrArg some A.trivialCellDo_up

end VariableAlignment

/-! ## Distributed interventions as an exact transformation -/

section Distributed

variable {VL VM : Type u} {ValL : VL → Type u} {ValM : VM → Type u}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValM X)]
  (L : OpenModel ValL) {ρ : TotalSetting ValL ≃ TotalSetting ValM} {Win : Set VM}
  {s : SplitIso L.inputs Win ρ}

/-- Read the outputs of `L` with `ρ_in⊥`. We assume that every non-input of `L` is an output, as
throughout Section 5.5, so a setting of the outputs restricts to the non-inputs. -/
def rhoOutputs (hout : L.inputsᶜ ⊆ L.outputs) (o : Setting ValL L.outputs) :
    Setting ValM Winᶜ :=
  s.rhoOut (o.restrict hout)

/-- **The distributed interventions against the original ones.** Let `act` be a family of hard
interventions on `ρ(L)` that leave its inputs alone. Then `(ρ_in, ρ_in⊥)`, with `ω` the identity
on indices, is an exact transformation from `L` under the distributed interventions `ρ⁻¹(act σ)`
to `ρ(L)` under the interventions `act σ`. This is Proposition 43 for the interventions of
Section 5.5.2. -/
noncomputable def distributedTransformation (hL : L.Respects ρ s)
    (hout : L.inputsᶜ ⊆ L.outputs) {I : Type u} (act : I → PartialSetting ValM)
    (hact : ∀ σ, ∀ Y ∈ Win, act σ Y = none) :
    ExactTransformation (L.interventionSet fun σ ↦ distributedDo L ρ (act σ))
      ((L.induce hL).interventionSet fun σ ↦ hard (act σ)) where
  tauIn := TypeCat.ofHom s.rhoIn
  tauOut := TypeCat.ofHom (rhoOutputs L hout)
  tauIn_epi := (types_epi_iff _).2 s.rhoIn.surjective
  tauOut_epi := (types_epi_iff _).2 (s.rhoOut.surjective.comp (Setting.restrict_surjective _))
  tauIn_deterministic := inferInstance
  tauOut_deterministic := inferInstance
  omega σ := some σ
  omega_surjective σ := ⟨σ, rfl⟩
  commutes σ σ' hσ := by
    cases Option.some_injective _ hσ
    ext i
    change rhoOutputs L hout (L.channelUnder _ i) = (L.induce hL).channelUnder _ (s.rhoIn i)
    have hsolve := distributed_solve L ρ hL (hact σ) i
    have hcomm : act σ * fix Win (s.rhoIn i) = fix Win (s.rhoIn i) * act σ := by
      funext Y
      simp only [PartialSetting.mul_apply]
      by_cases hY : Y ∈ Win
      · rw [hact σ Y hY, fix_of_mem _ hY]
        rfl
      · rw [fix_of_not_mem _ hY]
        cases act σ Y <;> rfl
    have hlow : (L.channelUnder (distributedDo L ρ (act σ)) i).restrict hout =
        TotalSetting.toSetting L.inputsᶜ
          (ρ.symm ((L.induce hL).run (fix Win (s.rhoIn i) * act σ))) := by
      funext X
      simp only [Setting.restrict, channelUnder, hsolve]
      rfl
    have hhigh : (L.induce hL).channelUnder (hard (act σ)) (s.rhoIn i) =
        TotalSetting.toSetting Winᶜ ((L.induce hL).run (fix Win (s.rhoIn i) * act σ)) := by
      funext Y
      simp only [channelUnder, hard_mul]
      erw [hcomm]
      rfl
    rw [rhoOutputs, hlow, s.split_out_symm, Equiv.apply_symm_apply, hhigh]

end Distributed

/-! ## Definition 44 and Proposition 45 -/

variable {VL VM VH : Type u} {ValL : VL → Type u} {ValM : VM → Type u} {ValH : VH → Type u}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValM X)] [∀ X, Nonempty (ValH X)]

/-- **Definition 44 (iso-constructive abstraction).** The setup (43) of Section 5.5.2, in the
constructive case. A bijection `ρ` of total settings splits along the inputs (Equation (41)) and
respects `L` (Definition 42), so it induces the intermediate model `M = ρ(L)`. A constructive
abstraction (Definition 24) relates `M` to `H`. As in Section 5.5, every non-input of `L` is an
output.

The paper also asks that `ρ⁻¹` respect the intervened models `M_σ`, so that the low-level
interventions `ρ⁻¹(σ)` are defined by model induction. We define them instead by their parallel
channel, Equation (45) (`distributedDo`), which needs no such assumption. -/
structure IsoConstructive (L : OpenModel ValL) (H : OpenModel ValH)
    (ρ : TotalSetting ValL ≃ TotalSetting ValM) {Win : Set VM} (s : SplitIso L.inputs Win ρ) where
  /-- `ρ` respects `L`, so the intermediate model `M = ρ(L)` is defined. -/
  respects : L.Respects ρ s
  /-- Every non-input of `L` is an output. -/
  nonInputs_sub_outputs : L.inputsᶜ ⊆ L.outputs
  /-- The disjoint variable alignment from `M = ρ(L)` to `H`. -/
  alignment : VariableAlignment (L.induce respects) H
  /-- It is a constructive abstraction. -/
  constructive : alignment.IsConstructive

namespace IsoConstructive

variable {L : OpenModel ValL} {H : OpenModel ValH} {ρ : TotalSetting ValL ≃ TotalSetting ValM}
  {Win : Set VM} {s : SplitIso L.inputs Win ρ} (D : IsoConstructive L H ρ s)

/-- The **distributed Do-interventions** `Ddo(π(S) = p, ρ) = ρ⁻¹(Do(π(S) = p))` on `L`
(Section 5.5.2), indexed by the Do-interventions on cells of the intermediate model. -/
noncomputable def distributedAct (σ : D.alignment.CellDo) : Interventional ValL :=
  distributedDo L ρ (fix (D.alignment.cellSet σ.vars) σ.values)

omit [∀ X, Nonempty (ValL X)] in
/-- The cells of high-level non-inputs avoid the inputs of `M = ρ(L)`, so the Do-interventions on
cells leave the inputs alone. -/
theorem cellDo_fix_inputs (σ : D.alignment.CellDo) :
    ∀ Y ∈ Win, fix (D.alignment.cellSet σ.vars) σ.values Y = none := fun _ hY ↦
  fix_of_not_mem _ fun hcell ↦ D.alignment.cellSet_nonInputs σ.vars_nonInput hcell hY

/-- **The composite (43) of an iso-constructive abstraction.** First read `L` under the distributed
Do-interventions as `ρ(L)` under Do-interventions on cells (`distributedTransformation`, with
`(ρ_in, ρ_in⊥)`), then abstract with Corollary 26 (`cellDoTransformation`). The result is the
exact transformation `(τ ∘ ρ, ω ∘ ρ)`: the distributed intervention `Ddo(π(S) = p, ρ)` goes up
to `Do(S = τ(p))`. -/
noncomputable def toExact :
    ExactTransformation (L.interventionSet D.distributedAct) H.doInterventions :=
  (distributedTransformation L D.respects D.nonInputs_sub_outputs
    (fun σ : D.alignment.CellDo ↦ fix (D.alignment.cellSet σ.vars) σ.values)
    D.cellDo_fix_inputs).comp (VariableAlignment.cellDoTransformation D.constructive)

/-- The composite sends `Ddo(π(S) = p, ρ)` to `Do(S = τ(p))`. -/
theorem toExact_omega (σ : D.alignment.CellDo) : D.toExact.omega σ = some σ.up := rfl

omit [∀ X, Nonempty (ValL X)] in
/-- The trivial distributed Do-intervention changes nothing. -/
theorem distributedAct_trivial : D.distributedAct D.alignment.trivialCellDo = 1 := by
  rw [distributedAct, fix_eq_one_of_empty, distributedDo_one]
  exact Set.eq_empty_of_forall_notMem fun _ ⟨_, hX, _⟩ ↦ hX

/-- **Proposition 45.** The overall upward abstraction `(τ ∘ ρ, ω ∘ ρ)` of an iso-constructive
abstraction is a strong causal abstraction (Definition 23): high-level non-inputs are outputs,
every high-level concrete Do-intervention is a target, and the trivial distributed intervention
goes up to the trivial one. -/
noncomputable def toStrong : StrongCausalAbstraction L D.distributedAct H where
  toExactTransformation := D.toExact
  nonInputs_sub_outputs := D.constructive.nonInputs_sub_outputs
  trivial := D.alignment.trivialCellDo
  act_trivial := D.distributedAct_trivial
  omega_trivial := by
    rw [toExact_omega, VariableAlignment.trivialCellDo_up]

end IsoConstructive

end CompositionalAbstraction.Causal
