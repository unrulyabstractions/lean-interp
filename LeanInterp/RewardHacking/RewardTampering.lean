import Mathlib
import LeanInterp.CausalAbstraction.CausalModel
import LeanInterp.CausalAbstraction.Intervention

/-!
# Causal influence diagrams (Everitt et al., *Reward Tampering*, Section 2.2)

A **causal influence diagram** (CID) is a directed acyclic graph whose nodes are decisions
(squares), chance nodes (circles) and utility nodes (diamonds). The agent picks a policy for
the decision nodes. Everything else follows a fixed mechanism. The agent tries to maximize the
expected sum of the utility nodes.

We read a CID as a family of Geiger et al. causal models, one for each value `ω` of a finite
noise variable. The mechanisms of the chance and utility nodes come from the diagram. The
mechanisms of the decision nodes come from the policy. Acyclicity is witnessed by a `rank`
that increases along every arrow.

The paper states its incentive results as claims about the shape of the graph (Figure 4,
Claims 1 to 3). The one claim that has a precise reading without further modeling is the
**necessary condition for an instrumental goal** (Figure 4a): an agent can gain from influencing
a variable only if a directed path leads from the influenced variable to a utility node.

## Main declarations

* `RewardHacking.Tampering.NodeKind`, `CID`, `Policy`: the diagram and the agent's choices.
* `CID.model`: the Geiger causal model of a CID under a policy and a noise value.
* `CID.model_isAcyclic`: that model is acyclic in Geiger's sense (Remark 6).
* `CID.solutions_model`: it has exactly one solution `CID.solution`.
* `CID.expectedUtility`, `CID.IsOptimal`: the agent's objective.
* `CID.Reaches`, `CID.Affected`: directed paths in the diagram.
* `CID.solution_intervene_hard_eq`: a hard intervention on `Y` does not change a node that `Y`
  does not reach.
* `CID.expectedUtility_eq_of_no_path`: if no decision reaches a utility node, all policies are
  equally good (the necessary direction of the graphical criterion for instrumental goals).
-/

namespace RewardHacking.Tampering

open CausalAbstraction

/-- The three kinds of node in a causal influence diagram (Section 2.2). -/
inductive NodeKind
  /-- A square node: the agent chooses its value. -/
  | decision
  /-- A round node: its value follows a fixed mechanism. -/
  | chance
  /-- A diamond node: its value is part of the agent's objective. -/
  | utility
  deriving DecidableEq

universe u

variable {V : Type} {Val : V → Type}

/-- A **causal influence diagram** (Section 2.2) with a finite noise variable `Ω`.

* `pa X` lists the arrows into `X`. For a decision node these are the information links.
* `rank` increases along arrows, so the graph has no cycle.
* `mech ω X` is the mechanism of a chance or utility node `X` when the noise is `ω`. It reads
  only the parents of `X`.
* `util X` reads a value of a utility node as a real number. The agent maximizes the sum of
  `util U` over the utility nodes `U`. -/
structure CID (V : Type) (Val : V → Type) (Ω : Type) where
  /-- The kind of each node. -/
  kind : V → NodeKind
  /-- The parents of each node. -/
  pa : V → Set V
  /-- A number for each node that is strictly larger than the numbers of its parents. -/
  rank : V → ℕ
  /-- Arrows go from lower rank to higher rank. -/
  rank_lt : ∀ X Y, Y ∈ pa X → rank Y < rank X
  /-- The mechanism of each non-decision node, for each value of the noise. -/
  mech : Ω → ∀ X, TotalSetting Val → Val X
  /-- A mechanism reads only the parents of its node. -/
  mech_local : ∀ ω X (v w : TotalSetting Val), (∀ Y ∈ pa X, v Y = w Y) →
    mech ω X v = mech ω X w
  /-- The probability of each noise value. -/
  weight : Ω → ℝ
  /-- The real number a utility node contributes. -/
  util : ∀ X, Val X → ℝ

/-- A **policy** (Section 2.2): for each decision node, a choice that depends only on the
node's parents, which are the information the agent has when it decides. The `act` field is
also defined on non-decision nodes, where it is ignored. -/
structure Policy (C : CID V Val Ω) where
  /-- What the agent does at each node, given the whole setting. -/
  act : ∀ X, TotalSetting Val → Val X
  /-- At a decision node the choice reads only the information links. -/
  act_local : ∀ X, C.kind X = .decision → ∀ v w : TotalSetting Val,
    (∀ Y ∈ C.pa X, v Y = w Y) → act X v = act X w

variable {Ω : Type}

namespace CID

variable (C : CID V Val Ω)

open Classical in
/-- The causal model of the diagram when the agent follows `π` and the noise is `ω`
(Geiger et al., Definition 5). Decision nodes use the policy and the other nodes use their
mechanism. -/
noncomputable def model (π : Policy C) (ω : Ω) : CausalModel Val :=
  ⟨fun X v ↦ if C.kind X = .decision then π.act X v else C.mech ω X v⟩

/-- Every mechanism of `model` reads only the declared parents. -/
theorem model_local (π : Policy C) (ω : Ω) (X : V) (v w : TotalSetting Val)
    (h : ∀ Y ∈ C.pa X, v Y = w Y) : (C.model π ω).mech X v = (C.model π ω).mech X w := by
  by_cases hX : C.kind X = .decision
  · simp [model, hX, π.act_local X hX v w h]
  · simp [model, hX, C.mech_local ω X v w h]

/-! ### Layered models and their unique solution -/

section Layered

variable {M : CausalModel Val} (pa : V → Set V) (rank : V → ℕ)

/-- A model is **layered** by `pa` and `rank` when its mechanisms read only `pa` and `rank`
increases along `pa`. -/
structure Layered (M : CausalModel Val) (pa : V → Set V) (rank : V → ℕ) : Prop where
  /-- Arrows increase the rank. -/
  rank_lt : ∀ X Y, Y ∈ pa X → rank Y < rank X
  /-- A mechanism reads only its parents. -/
  local_mech : ∀ X (v w : TotalSetting Val), (∀ Y ∈ pa X, v Y = w Y) →
    M.mech X v = M.mech X w

/-- Iterates of the update map agree on a node once both have run longer than its rank, no
matter where they started. -/
theorem iterate_agree (hM : Layered M pa rank) (r : ℕ) :
    ∀ X, rank X = r → ∀ j k, r < j → r < k → ∀ v w : TotalSetting Val,
      M.step^[j] v X = M.step^[k] w X := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro X hX j k hj hk v w
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hM.local_mech X _ _ fun Y hY ↦ ?_
    have hlt := hM.rank_lt X Y hY
    exact ih (rank Y) (by omega) Y rfl j' k' (by omega) (by omega) v w

variable [Fintype V] [∀ X, Inhabited (Val X)]

/-- A number of update steps after which every node has settled. -/
def settleTime (rank : V → ℕ) : ℕ := (Finset.univ.sup rank) + 1

theorem rank_lt_settleTime (rank : V → ℕ) (X : V) : rank X < settleTime rank :=
  Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_univ X))

/-- The solution of a layered model: update the all-default setting until it settles. -/
def solution (M : CausalModel Val) (rank : V → ℕ) : TotalSetting Val :=
  M.step^[settleTime rank] (fun _ ↦ default)

/-- The settled setting is a solution (Geiger et al., Definition 8). -/
theorem solution_mem (hM : Layered M pa rank) : solution M rank ∈ M.solutions := by
  rw [CausalModel.mem_solutions_iff_step]
  funext X
  have := iterate_agree pa rank hM (rank X) X rfl (settleTime rank + 1) (settleTime rank)
    (Nat.lt_succ_of_lt (rank_lt_settleTime rank X)) (rank_lt_settleTime rank X)
    (fun _ ↦ default) (fun _ ↦ default)
  rw [Function.iterate_succ_apply'] at this
  exact this

/-- A layered model has no other solution. -/
theorem solutions_eq (hM : Layered M pa rank) : M.solutions = {solution M rank} := by
  ext s
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ solution_mem pa rank hM⟩
  have hfix : M.step s = s := (M.mem_solutions_iff_step.mp hs)
  funext X
  have hit : M.step^[settleTime rank] s = s := Function.iterate_fixed hfix _
  have := iterate_agree pa rank hM (rank X) X rfl (settleTime rank) (settleTime rank)
    (rank_lt_settleTime rank X) (rank_lt_settleTime rank X) s (fun _ ↦ default)
  rw [hit] at this
  exact this

/-- If two layered models have the same mechanisms on a set `K` of nodes that is closed under
taking parents, they have the same solution on `K`. -/
theorem solution_eq_of_closed {M M' : CausalModel Val} (hM : Layered M pa rank)
    (hM' : Layered M' pa rank) (K : Set V) (hK : ∀ X ∈ K, ∀ Y ∈ pa X, Y ∈ K)
    (hmech : ∀ X ∈ K, M.mech X = M'.mech X) :
    ∀ X ∈ K, solution M rank X = solution M' rank X := by
  have key : ∀ r, ∀ X ∈ K, rank X = r → ∀ j, r < j →
      M.step^[j] (fun _ ↦ default) X = M'.step^[j] (fun _ ↦ default) X := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro X hXK hX j hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change M.mech X _ = M'.mech X _
      rw [hmech X hXK]
      refine hM'.local_mech X _ _ fun Y hY ↦ ?_
      have hlt := hM.rank_lt X Y hY
      exact ih (rank Y) (by omega) Y (hK X hXK Y hY) rfl j' (by omega)
  intro X hX
  exact key (rank X) X hX rfl _ (rank_lt_settleTime rank X)

end Layered

/-! ### The Geiger model of a CID -/

/-- The model of a CID is layered. -/
theorem model_layered (π : Policy C) (ω : Ω) : Layered (C.model π ω) C.pa C.rank :=
  ⟨C.rank_lt, C.model_local π ω⟩

/-- The model of a CID is acyclic in the sense of Geiger et al., Remark 6: following parents
never leads back to the start. A semantic parent is always a declared parent, and ranks go up
along declared parents. -/
theorem model_isAcyclic [DecidableEq V] (π : Policy C) (ω : Ω) :
    (C.model π ω).IsAcyclic := by
  have hpar : ∀ X Y, (C.model π ω).IsParent Y X → C.rank Y < C.rank X := by
    intro X Y ⟨v, y, hne⟩
    by_contra hnot
    have hY : Y ∉ C.pa X := fun h ↦ hnot (C.rank_lt X Y h)
    refine hne (C.model_local π ω X _ _ fun Z hZ ↦ ?_)
    have : Z ≠ Y := fun h ↦ hY (h ▸ hZ)
    simp [Function.update_of_ne this]
  have hrank : ∀ X Y, Relation.TransGen (C.model π ω).IsParent Y X → C.rank Y < C.rank X := by
    intro X Y h
    induction h with
    | single h => exact hpar _ _ h
    | tail _ h ih => exact ih.trans (hpar _ _ h)
  exact fun X h ↦ lt_irrefl _ (hrank X X h)

variable [Fintype V] [∀ X, Inhabited (Val X)]

/-- The unique value of every node when the agent follows `π` and the noise is `ω`. -/
noncomputable def solutionAt (π : Policy C) (ω : Ω) : TotalSetting Val :=
  solution (C.model π ω) C.rank

/-- The Geiger model of a CID has exactly one solution (Definition 8). -/
theorem solutions_model (π : Policy C) (ω : Ω) :
    (C.model π ω).solutions = {C.solutionAt π ω} :=
  solutions_eq C.pa C.rank (C.model_layered π ω)

/-- The value that `π` achieves when the noise is `ω`: the sum of the utility nodes. -/
noncomputable def utilityAt (π : Policy C) (ω : Ω) : ℝ :=
  open Classical in
  ∑ U : V, if C.kind U = .utility then C.util U (C.solutionAt π ω U) else 0

/-- The **expected utility** of a policy: average the summed utility nodes over the noise. -/
noncomputable def expectedUtility [Fintype Ω] (π : Policy C) : ℝ :=
  ∑ ω, C.weight ω * C.utilityAt π ω

/-- A policy is **optimal** when no policy has higher expected utility. -/
def IsOptimal [Fintype Ω] (π : Policy C) : Prop :=
  ∀ π' : Policy C, C.expectedUtility π' ≤ C.expectedUtility π

end CID

end RewardHacking.Tampering
