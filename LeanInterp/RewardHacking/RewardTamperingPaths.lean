import LeanInterp.RewardHacking.RewardTampering

/-!
# Directed paths and instrumental goals (Everitt et al., Section 2.2, Figure 4)

Everitt et al. say an agent has an **instrumental goal** to influence an event when it can
cause the event and the event in turn raises the agent's reward. Figure 4a shows the graphical
reading: influencing `X` can be instrumental because a path leads from the decision `A1` to the
reward `R1` through `X`. Influencing `Y` cannot be, because no path leads from `Y` to a reward.

We prove the **necessary direction** of that criterion for the structural semantics of
`RewardTampering.lean`. If no directed path leaves a node `Y` towards a utility node, then
setting `Y` by hand does not change any utility node. Likewise, if no decision node has a
path to any utility node, then every policy has the same expected utility.

The converse is false. A path from `Y` to a utility node does not by itself make influencing
`Y` worthwhile, because the mechanisms along the path may cancel or ignore `Y`. The paper's
criterion is one-directional in the same way ("may be an instrumental goal").

## Main declarations

* `CID.Reaches`, `CID.Affected`: directed paths, and the nodes a hard setting can reach.
* `CID.solution_intervene_hard_eq`: a hard setting does not change a node it cannot reach.
* `CID.solution_policy_eq`, `CID.utilityAt_eq_of_no_path`,
  `CID.expectedUtility_eq_of_no_path`: policies cannot matter without a path.
* `CID.no_instrumental_goal_of_no_path`: the Figure 4 criterion, stated for hard settings.
-/

namespace RewardHacking.Tampering

open CausalAbstraction

variable {V : Type} {Val : V → Type} {Ω : Type}

namespace CID

variable (C : CID V Val Ω)

/-- There is a **directed path** of length at least one from `Y` to `X` in the diagram. -/
def Reaches (Y X : V) : Prop := Relation.TransGen (fun a b ↦ a ∈ C.pa b) Y X

/-- A node is **affected** by a partial setting when it is one of the set nodes or is reachable
from one. -/
def Affected (i : PartialSetting Val) (X : V) : Prop :=
  ∃ Y, i Y ≠ none ∧ (Y = X ∨ C.Reaches Y X)

/-- A hard intervention keeps a model layered, because constant mechanisms read nothing. -/
theorem layered_intervene_hard {M : CausalModel Val} (hM : Layered M C.pa C.rank)
    (i : PartialSetting Val) : Layered (M.intervene (hard i)) C.pa C.rank := by
  refine ⟨hM.rank_lt, fun X v w h ↦ ?_⟩
  cases hi : i X with
  | none => simpa [hard_apply_of_none hi] using hM.local_mech X v w h
  | some x => simp [hard_apply_of_some hi]

variable [Fintype V] [∀ X, Inhabited (Val X)]

/-- **Setting a variable by hand cannot change what it does not reach.** If no node set by `i`
is the node `X` or has a directed path to `X`, then `X` has the same value with and without the
intervention (Figure 4, the necessary direction of the graphical criterion). -/
theorem solution_intervene_hard_eq (π : Policy C) (ω : Ω) (i : PartialSetting Val) (X : V)
    (hX : ¬ C.Affected i X) :
    solution ((C.model π ω).intervene (hard i)) C.rank X = solution (C.model π ω) C.rank X := by
  refine (solution_eq_of_closed C.pa C.rank (layered_intervene_hard C (C.model_layered π ω) i)
    (C.model_layered π ω) {Z | ¬ C.Affected i Z} ?_ ?_ X hX)
  · rintro Z hZ Y hY ⟨W, hW, hWY⟩
    refine hZ ⟨W, hW, Or.inr ?_⟩
    rcases hWY with rfl | hreach
    · exact Relation.TransGen.single hY
    · exact hreach.tail hY
  · intro Z hZ
    have hnone : i Z = none := by
      by_contra h
      exact hZ ⟨Z, h, Or.inl rfl⟩
    simp [hard_apply_of_none hnone]

/-- A node is **steered** by the agent when it is a decision node or a decision node has a
directed path to it. -/
def Steered (X : V) : Prop := ∃ D, C.kind D = .decision ∧ (D = X ∨ C.Reaches D X)

/-- **The policy cannot change a node it does not steer.** Two policies give a node the same
value when no decision node is that node or has a directed path to it. -/
theorem solution_policy_eq (π π' : Policy C) (ω : Ω) (X : V) (hX : ¬ C.Steered X) :
    C.solutionAt π ω X = C.solutionAt π' ω X := by
  refine solution_eq_of_closed C.pa C.rank (C.model_layered π ω) (C.model_layered π' ω)
    {Z | ¬ C.Steered Z} ?_ ?_ X hX
  · rintro Z hZ Y hY ⟨D, hD, hDY⟩
    refine hZ ⟨D, hD, Or.inr ?_⟩
    rcases hDY with rfl | hreach
    · exact Relation.TransGen.single hY
    · exact hreach.tail hY
  · intro Z hZ
    have hnd : C.kind Z ≠ .decision := fun h ↦ hZ ⟨Z, h, Or.inl rfl⟩
    funext v
    simp [model, hnd]

/-- If no utility node is steered, the summed utility is the same for every policy. -/
theorem utilityAt_eq_of_no_path (hno : ∀ U, C.kind U = .utility → ¬ C.Steered U)
    (π π' : Policy C) (ω : Ω) : C.utilityAt π ω = C.utilityAt π' ω := by
  unfold utilityAt
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases hU : C.kind U = .utility
  · simp [hU, C.solution_policy_eq π π' ω U (hno U hU)]
  · simp [hU]

/-- **No path from any decision to a utility node means no policy is better than another.**
This is the necessary direction of the graphical criterion for instrumental goals (Figure 4):
the agent can gain only through a directed path from its decisions to a utility node. -/
theorem expectedUtility_eq_of_no_path [Fintype Ω]
    (hno : ∀ U, C.kind U = .utility → ¬ C.Steered U) (π π' : Policy C) :
    C.expectedUtility π = C.expectedUtility π' := by
  unfold expectedUtility
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [C.utilityAt_eq_of_no_path hno π π' ω]

/-- **No instrumental goal to influence a node with no path to a utility node.** If a node
`Y` is neither a utility node nor has a directed path to one, then setting `Y` to any value
leaves every utility node unchanged. Influencing `Y` is therefore not a means to reward
(Figure 4a, the variable `Y`; Claim 3 uses the same argument for the implemented reward
function). -/
theorem no_instrumental_goal_of_no_path (π : Policy C) (ω : Ω) (Y : V) (y : Val Y)
    [DecidableEq V] (hY : ∀ U, C.kind U = .utility → U ≠ Y ∧ ¬ C.Reaches Y U) (U : V)
    (hU : C.kind U = .utility) :
    solution ((C.model π ω).intervene (hard (PartialSetting.single Y y))) C.rank U
      = C.solutionAt π ω U := by
  refine C.solution_intervene_hard_eq π ω _ U ?_
  rintro ⟨W, hW, hWU⟩
  have hWY : W = Y := by
    by_contra hne
    exact hW (PartialSetting.single_ne y hne)
  subst hWY
  rcases hWU with rfl | hreach
  · exact (hY W hU).1 rfl
  · exact (hY U hU).2 hreach

end CID

end RewardHacking.Tampering
