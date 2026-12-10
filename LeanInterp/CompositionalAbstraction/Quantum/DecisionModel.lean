import LeanInterp.CompositionalAbstraction.Quantum.Classical
import LeanInterp.CompositionalAbstraction.Quantum.Abstraction

/-!
# Quantum decision models (Lorenz and Tull, Example 77, Appendix E)

In an experiment, people answer two questions `A` and `B`, in the order "A then B" or "B then A".
The answers have outcome sets `X_A` and `X_B`. A **decision model** explains the answer
statistics by an internal state: a system `S` in an initial state `ρ`, and channels
`A : S → X_A ⊗ S` and `B : S → X_B ⊗ S` that answer a question and update the state. Its two
queries are the answer distributions `P[A, B]` and `P[B, A]` (footnote 54).

Quantum decision models, where `S` is a quantum system, have been offered as explanations of
order effects in psychology. Example 77 asks when such a model reduces to a classical one. It
gives three levels.

1. A downward abstraction with `π = id` and `τ_{X_A} = τ_{X_B} = id` says that the two models
   give the same answer distributions (`consistent_iff`).
2. A component-level abstraction with `π^S = id` gives a channel `τ : H → S` with `τ ∘ ρ = ω`,
   `(id ⊗ τ) ∘ A_L = A_H ∘ τ` and the same for `B`. These equations imply level 1
   (`probAB_eq_of_component`, Proposition 47 in this case).
3. A preparation `τ⁻¹` with `τ ∘ τ⁻¹ = id` reduces each quantum channel to "measure, act
   classically, prepare again" (`reduce`), which gives level 2 (`reduce_component`). With the
   measurement and preparation of a basis, the reduced channels are diagonal in that basis
   (`dephase_comp_reduce`, `reduce_comp_dephase`, `dephase_apply`).

## Main declarations

* `DecisionModel`, `DecisionModel.probAB`, `DecisionModel.probBA`, `DecisionModel.queryModel`.
* `DecisionModel.consistent_iff`: level 1.
* `DecisionModel.probAB_eq_of_component`, `probBA_eq_of_component`: level 2 implies level 1.
* `DecisionModel.reduce`, `reduce_component`, `quantumRealisation`: level 3, and every
  classical decision model reduces a quantum one (the sanity check).
-/

namespace CompositionalAbstraction.Quantum

open CategoryTheory MonoidalCategory

namespace QC

variable {XA XB : QC}

/-- A **decision model** (Example 77) with answer systems `XA` and `XB`: a system `S` with an
initial state `ρ`, and a channel for each question that outputs an answer and an updated
state. -/
structure DecisionModel (XA XB : QC) where
  /-- The internal system. -/
  S : QC
  /-- The initial state `ρ` (written `ω` for a classical model). -/
  init : unit ⟶ S
  /-- Answering question `A`: an answer in `XA` and an updated state. -/
  askA : S ⟶ XA ⊗ S
  /-- Answering question `B`: an answer in `XB` and an updated state. -/
  askB : S ⟶ XB ⊗ S

namespace DecisionModel

/-- Forget the internal state after the last answer: discard `S` and drop the unit. -/
def forget (X : QC) (S : QC) : X ⊗ S ⟶ X := (X ◁ discard S) ≫ (ρ_ X).hom

/-- **The query `P[A, B]`** (footnote 54): start in `ρ`, answer `A`, then `B`, and forget the
final state. The result is the joint distribution of the two answers. -/
def probAB (M : DecisionModel XA XB) : unit ⟶ XA ⊗ XB :=
  M.init ≫ M.askA ≫ (XA ◁ M.askB) ≫ (XA ◁ forget XB M.S)

/-- **The query `P[B, A]`**: the same with the questions in the other order. -/
def probBA (M : DecisionModel XA XB) : unit ⟶ XB ⊗ XA :=
  M.init ≫ M.askB ≫ (XB ◁ M.askA) ≫ (XB ◁ forget XA M.S)

/-- The query types of a decision model: no input, and the two answer pairs. -/
inductive QueryType
  /-- The empty input. -/
  | none
  /-- The answers to `A` then `B`. -/
  | answersAB
  /-- The answers to `B` then `A`. -/
  | answersBA

/-- The two queries of a decision model (footnote 54). -/
inductive Query : QueryType → QueryType → Type
  /-- `P[A, B]`. -/
  | ab : Query .none .answersAB
  /-- `P[B, A]`. -/
  | ba : Query .none .answersBA

/-- The query signature of footnote 54. -/
def signature : QuerySignature where
  Ty := QueryType
  Query := Query

/-- The objects of the query types. -/
def queryObj (XA XB : QC) : QueryType → QC
  | .none => unit
  | .answersAB => XA ⊗ XB
  | .answersBA => XB ⊗ XA

/-- A decision model answers its two queries. -/
def queryModel (M : DecisionModel XA XB) : QueryModel signature QC where
  obj := queryObj XA XB
  sem
    | .ab => M.probAB
    | .ba => M.probBA

/-! ## Level 1: equal answer distributions -/

/-- The identity alignment between two decision models with the same answer systems:
`π = id` and every `τ` is the identity (Example 77). -/
def idAlignment (L H : DecisionModel XA XB) :
    ChannelAlignment L.queryModel.obj H.queryModel.obj where
  typeMap := id
  tau X := 𝟙 (queryObj XA XB X)
  tau_epi X := (inferInstance : Epi (𝟙 (queryObj XA XB X)))

/-- **Example 77, level 1.** A downward abstraction with `π = id` and `τ = id` holds exactly when
the two models give the same answer distributions in both orders. -/
theorem consistent_iff (L H : DecisionModel XA XB) :
    (∀ {X Y : signature.Ty} (q : signature.Query X Y),
      (idAlignment L H).Consistent (L.queryModel.sem q) (H.queryModel.sem q)) ↔
      L.probAB = H.probAB ∧ L.probBA = H.probBA := by
  constructor
  · intro h
    have hab : L.probAB ≫ 𝟙 _ = 𝟙 _ ≫ H.probAB := h Query.ab
    have hba : L.probBA ≫ 𝟙 _ = 𝟙 _ ≫ H.probBA := h Query.ba
    rw [Category.comp_id, Category.id_comp] at hab hba
    exact ⟨hab, hba⟩
  · rintro ⟨hab, hba⟩ X Y q
    cases q
    · change L.probAB ≫ 𝟙 _ = 𝟙 _ ≫ H.probAB
      rw [Category.comp_id, Category.id_comp, hab]
    · change L.probBA ≫ 𝟙 _ = 𝟙 _ ≫ H.probBA
      rw [Category.comp_id, Category.id_comp, hba]

/-- The downward abstraction of level 1, when the answer distributions agree. -/
def toDownward (L H : DecisionModel XA XB) (hab : L.probAB = H.probAB)
    (hba : L.probBA = H.probBA) : ChannelDownwardAbstraction L.queryModel H.queryModel where
  toChannelAlignment := idAlignment L H
  queryMap q := q
  consistent q := (consistent_iff L H).2 ⟨hab, hba⟩ q

/-! ## Level 2: component-level abstraction -/

/-- The equations of a component-level abstraction with `π^S = id` (Example 77): a channel
`τ : S_L → S_H` with `τ ∘ ρ_L = ω_H`, `(id ⊗ τ) ∘ A_L = A_H ∘ τ` and the same for `B`. -/
structure IsComponent (L H : DecisionModel XA XB) (τ : L.S ⟶ H.S) : Prop where
  /-- The initial states match: `τ ∘ ρ = ω`. -/
  init : L.init ≫ τ = H.init
  /-- Question `A` commutes with `τ`. -/
  askA : L.askA ≫ (XA ◁ τ) = τ ≫ H.askA
  /-- Question `B` commutes with `τ`. -/
  askB : L.askB ≫ (XB ◁ τ) = τ ≫ H.askB

/-- Forgetting the state after `τ` is forgetting it before, since `τ` is a channel. -/
theorem forget_comp (X : QC) {S S' : QC} (τ : S ⟶ S') :
    (X ◁ τ) ≫ forget X S' = forget X S := by
  rw [forget, forget, ← Category.assoc, ← whiskerLeft_comp, comp_discard]

/-- **Example 77, level 2 implies level 1, for `P[A, B]`** (Proposition 47 in this case). -/
theorem probAB_eq_of_component {L H : DecisionModel XA XB} {τ : L.S ⟶ H.S}
    (h : IsComponent L H τ) : L.probAB = H.probAB := by
  have hB : XA ◁ L.askB ≫ XA ◁ forget XB L.S = XA ◁ τ ≫ XA ◁ H.askB ≫ XA ◁ forget XB H.S := by
    rw [← forget_comp XB τ, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp,
      ← Category.assoc, h.askB, Category.assoc]
  rw [probAB, probAB, hB, ← Category.assoc L.askA, h.askA, Category.assoc, ← Category.assoc,
    h.init]

/-- **Example 77, level 2 implies level 1, for `P[B, A]`.** -/
theorem probBA_eq_of_component {L H : DecisionModel XA XB} {τ : L.S ⟶ H.S}
    (h : IsComponent L H τ) : L.probBA = H.probBA := by
  have hA : XB ◁ L.askA ≫ XB ◁ forget XA L.S = XB ◁ τ ≫ XB ◁ H.askA ≫ XB ◁ forget XA H.S := by
    rw [← forget_comp XA τ, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp,
      ← Category.assoc, h.askA, Category.assoc]
  rw [probBA, probBA, hA, ← Category.assoc L.askB, h.askB, Category.assoc, ← Category.assoc,
    h.init]

/-! ## Level 3: reduction through a preparation -/

/-- The **reduced channel** `(id ⊗ τ⁻¹) ∘ A_H ∘ τ`: measure with `τ`, act with the classical
channel, and prepare again with `τ⁻¹`. -/
def reduce {X SL SH : QC} (τ : SL ⟶ SH) (τinv : SH ⟶ SL) (a : SH ⟶ X ⊗ SH) : SL ⟶ X ⊗ SL :=
  τ ≫ a ≫ (X ◁ τinv)

/-- **Example 77, level 3 gives level 2.** If `τ ∘ τ⁻¹ = id`, the reduced channel commutes with
`τ`. -/
theorem reduce_component {X SL SH : QC} (τ : SL ⟶ SH) (τinv : SH ⟶ SL) (hτ : τinv ≫ τ = 𝟙 SH)
    (a : SH ⟶ X ⊗ SH) : reduce τ τinv a ≫ (X ◁ τ) = τ ≫ a := by
  rw [reduce, Category.assoc, Category.assoc, ← whiskerLeft_comp, hτ, whiskerLeft_id,
    Category.comp_id]

/-- The **quantum realisation** of a classical decision model with internal values `n`: prepare
the basis state of the initial value, and run each question as "measure in the basis, answer
classically, prepare the new basis state". -/
def quantumRealisation {n : Type} [Fintype n] [DecidableEq n]
    (H : DecisionModel XA XB) (hS : H.S = ofClassical n) : DecisionModel XA XB where
  S := ofQuantum n
  init := H.init ≫ eqToHom hS ≫ prepareBasis
  askA := reduce (measureBasis ≫ eqToHom hS.symm) (eqToHom hS ≫ prepareBasis) H.askA
  askB := reduce (measureBasis ≫ eqToHom hS.symm) (eqToHom hS ≫ prepareBasis) H.askB

/-- **Sanity check for Example 77.** Every classical decision model is reduced from its quantum
realisation, with `τ` the basis measurement. So the hypotheses of level 2 hold, with a genuinely
quantum low-level model, for every classical model. -/
theorem quantumRealisation_isComponent {n : Type} [Fintype n] [DecidableEq n]
    (H : DecisionModel XA XB) (hS : H.S = ofClassical n) :
    IsComponent (quantumRealisation H hS) H (measureBasis ≫ eqToHom hS.symm) := by
  have hτ : (eqToHom hS ≫ prepareBasis) ≫ measureBasis ≫ eqToHom hS.symm = 𝟙 H.S := by
    rw [Category.assoc, ← Category.assoc prepareBasis, prepareBasis_comp_measureBasis,
      Category.id_comp, eqToHom_trans, eqToHom_refl]
  refine ⟨?_, reduce_component _ _ hτ _, reduce_component _ _ hτ _⟩
  change (H.init ≫ eqToHom hS ≫ prepareBasis) ≫ measureBasis ≫ eqToHom hS.symm = H.init
  rw [Category.assoc, hτ, Category.comp_id]

/-- The quantum realisation gives the same answer distributions as the classical model. -/
theorem quantumRealisation_probAB {n : Type} [Fintype n] [DecidableEq n]
    (H : DecisionModel XA XB) (hS : H.S = ofClassical n) :
    (quantumRealisation H hS).probAB = H.probAB :=
  probAB_eq_of_component (quantumRealisation_isComponent H hS)

/-! ## Diagonal channels -/

/-- The **completely dephasing channel**: measure in the basis and prepare the outcome again. It
keeps the diagonal of a density matrix and erases the rest (`dephase_apply`). -/
def dephase (n : Type) [Fintype n] [DecidableEq n] : ofQuantum n ⟶ ofQuantum n :=
  measureBasis ≫ prepareBasis

/-- **Dephasing keeps exactly the diagonal**: its output is the diagonal part of its input. -/
theorem dephase_apply {n : Type} [Fintype n] [DecidableEq n] (a : Matrix n n ℂ) (k l : n) :
    (block (dephase n).mat () ()).apply a k l = if k = l then a k k else 0 := by
  simp only [Superop.apply, block, dephase, comp_mat, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_unique]
  simp only [prepareBasis, measureBasis, prepare, measure, ofBlocks, measureBlock, stateBlock,
    Matrix.single_apply, ite_and, mul_ite, mul_one, mul_zero]
  by_cases hkl : k = l
  · subst hkl
    simp [Finset.sum_ite_eq']
  · simp [hkl]

/-- **Diagonal on the input side** (Example 77). A channel reduced through the basis
measurement does not see the off-diagonal part of its input: dephasing first changes nothing. -/
theorem dephase_comp_reduce {n : Type} [Fintype n] [DecidableEq n] {X SH : QC}
    (e : SH ≅ ofClassical n) (a : SH ⟶ X ⊗ SH) :
    dephase n ≫ reduce (measureBasis ≫ e.inv) (e.hom ≫ prepareBasis) a =
      reduce (measureBasis ≫ e.inv) (e.hom ≫ prepareBasis) a := by
  simp only [dephase, reduce, Category.assoc]
  rw [← Category.assoc prepareBasis measureBasis, prepareBasis_comp_measureBasis,
    Category.id_comp]

/-- **Diagonal on the output side** (Example 77). The state output of a reduced channel is
diagonal: dephasing it afterwards changes nothing. -/
theorem reduce_comp_dephase {n : Type} [Fintype n] [DecidableEq n] {X SH : QC}
    (e : SH ≅ ofClassical n) (a : SH ⟶ X ⊗ SH) :
    reduce (measureBasis ≫ e.inv) (e.hom ≫ prepareBasis) a ≫ (X ◁ dephase n) =
      reduce (measureBasis ≫ e.inv) (e.hom ≫ prepareBasis) a := by
  simp only [dephase, reduce, Category.assoc, ← whiskerLeft_comp]
  rw [← Category.assoc prepareBasis measureBasis, prepareBasis_comp_measureBasis,
    Category.id_comp]

end DecisionModel

end QC

end CompositionalAbstraction.Quantum
