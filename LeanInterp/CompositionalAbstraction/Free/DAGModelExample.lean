import LeanInterp.CompositionalAbstraction.Free.DAGModelCausal

/-!
# A sanity check for Example 60: the chain `A → B → C`

The theorems of `Free/DAGModelCausal.lean` assume a finite acyclic signature. This file checks
that the assumptions hold in a case that is not degenerate: the chain `A → B → C` with input `A`
and output `C`. It has two real edges. In the causal model each non-input adds one to the sum of
its parents. Example 60 then says that the diagram `D(G, {C})`, with copying boxes `s_X`, sends
the input `A = 5` to `C = 7`.

## Main declarations

* `DAGModelExample.chain`, `chain_isAcyclic`, `chain_edges`: the chain, its acyclicity, and its
  two edges.
* `DAGModelExample.chainModel`, `chain_channel`: the causal model and the value of its overall
  channel.
-/

namespace CompositionalAbstraction.Free.DAGModelExample

open CausalSignature

/-- **The chain `A → B → C`**: vertices `0`, `1`, `2`, where `0` is the only input and each other
vertex has the previous vertex as its parent. -/
abbrev chain : CausalSignature.{0} where
  Var := Fin 3
  parents X := if X = 0 then [] else [X - 1]
  IsInput X := X = 0

/-- Every edge of the chain goes from a smaller vertex to a larger one. -/
theorem chain_edge_lt {Y X : Fin 3} (h : chain.Edge Y X) : Y < X := by
  obtain ⟨hY, hX⟩ := h
  change X ≠ 0 at hX
  simp only [hX, ite_false, List.mem_singleton] at hY
  subst hY
  revert X
  decide

/-- The chain is acyclic. -/
theorem chain_isAcyclic : chain.IsAcyclic :=
  Subrelation.wf (fun h ↦ chain_edge_lt h) wellFounded_lt

/-- The chain has the two edges `A → B` and `B → C`. -/
theorem chain_edges : chain.Edge 0 1 ∧ chain.Edge 1 2 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- **The causal model on the chain**: values are natural numbers, and each non-input vertex adds
one to the sum of its parents. -/
abbrev chainModel : FreeCart.TypeModel chain where
  Val _ := ℕ
  mech _ _ x := (List.ofFn x).sum + 1

/-- **Example 60 on the chain.** The compositional model of `chainModel`, with output `C`, sends
the input `A = 5` to `C = 7`: the diagram `D(G, {C})` with copying boxes computes what the causal
model computes. -/
theorem chain_channel :
    (ofCausal {2} chainModel).channel {2} chain_isAcyclic (fun _ ↦ (5 : ℕ)) ⟨2, rfl⟩ =
      (7 : ℕ) := by
  rw [channel_ofCausal]
  have h0 : networkSolution chain_isAcyclic chainModel (fun _ ↦ (5 : ℕ)) 0 = (5 : ℕ) :=
    networkSolution_input chain_isAcyclic chainModel _ (0 : Fin 3) rfl
  have h1 : networkSolution chain_isAcyclic chainModel (fun _ ↦ (5 : ℕ)) 1 = (6 : ℕ) := by
    rw [networkSolution_mech chain_isAcyclic chainModel _ (1 : Fin 3) (by decide)]
    simp [chainModel, h0]
  rw [networkSolution_mech chain_isAcyclic chainModel _ (2 : Fin 3) (by decide)]
  simp [chainModel, h1]

end CompositionalAbstraction.Free.DAGModelExample
