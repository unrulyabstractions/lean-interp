import LeanInterp.CompositionalAbstraction.Free.Cartesian
import Mathlib.Logic.Relation

/-!
# The causal graph of a signature (Section 6.2, Definition 49)

A causal signature lists the parents `Pa(V)` of each variable. Its **causal graph** has an edge
`Y → X` when `Y` is a parent of the non-input `X`. Inputs have no box, so no edge enters them.

Definition 49 and Lemma 66 talk about directed paths that avoid a set of variables. For example,
`α(X)` collects the low-level variables with a path into `π(X)` that does not pass through
`π(Pa(X))`. This file defines such paths and proves the small facts about them that the rest of
`Free/` uses.

## Main declarations

* `CausalSignature.Edge`, `CausalSignature.IsAcyclic`: the causal graph.
* `CausalSignature.PathAvoiding`: a directed path whose vertices all lie outside a set `A`.
* `CausalSignature.PathAvoiding.split`: the last visit of a path to a set `P`.
* `CausalSignature.ReachesAvoiding`, `reachesAvoiding_iff`: reaching a set `B` while avoiding `A`.
-/

namespace CompositionalAbstraction.Free

open Relation

universe u

namespace CausalSignature

variable (S : CausalSignature.{u})

/-- The parents `Pa(X)` of a variable, as a set. -/
def parentSet (X : S.Var) : Set S.Var := {Y | Y ∈ S.parents X}

/-- An **edge** `Y → X` of the causal graph: `X` is a non-input and `Y` is one of its parents.
Inputs have no box, so no edge enters them. -/
def Edge (Y X : S.Var) : Prop := Y ∈ S.parents X ∧ ¬ S.IsInput X

/-- The causal graph is **acyclic**: following edges backwards always stops. For finitely many
variables this says the graph has no directed cycle. -/
def IsAcyclic : Prop := WellFounded S.Edge

/-- A **directed path from `V` to `W` that avoids `A`**: every vertex of the path, both ends
included, lies outside `A`. A path of length zero counts. -/
def PathAvoiding (A : Set S.Var) (V W : S.Var) : Prop :=
  ReflTransGen (fun P Q ↦ P ∉ A ∧ S.Edge P Q) V W ∧ W ∉ A

/-- `V` **reaches `B` while avoiding `A`**: there is a path from `V` to some variable of `B` with
every vertex outside `A`. -/
def ReachesAvoiding (A B : Set S.Var) (V : S.Var) : Prop :=
  ∃ W ∈ B, S.PathAvoiding A V W

variable {S}

/-- The start of a path that avoids `A` lies outside `A`. -/
theorem PathAvoiding.start_not_mem {A : Set S.Var} {V W : S.Var} (h : S.PathAvoiding A V W) :
    V ∉ A := by
  obtain ⟨hp, hW⟩ := h
  cases hp.cases_head with
  | inl h => exact h ▸ hW
  | inr h => obtain ⟨_, ⟨hV, _⟩, _⟩ := h; exact hV

/-- A variable that reaches `B` while avoiding `A` lies outside `A`. -/
theorem ReachesAvoiding.not_mem {A B : Set S.Var} {V : S.Var} (h : S.ReachesAvoiding A B V) :
    V ∉ A := by
  obtain ⟨_, _, hp⟩ := h
  exact hp.start_not_mem

/-- Prepending an edge from outside `A` to a path that avoids `A`. -/
theorem ReachesAvoiding.head {A B : Set S.Var} {V W : S.Var} (hV : V ∉ A) (e : S.Edge V W)
    (h : S.ReachesAvoiding A B W) : S.ReachesAvoiding A B V := by
  obtain ⟨Z, hZ, hp, hZA⟩ := h
  exact ⟨Z, hZ, ReflTransGen.head ⟨hV, e⟩ hp, hZA⟩

/-- One step of reaching: `V` reaches `B` while avoiding `A` exactly when `V` lies outside `A`
and either lies in `B` or has an edge into a variable that reaches `B` while avoiding `A`. -/
theorem reachesAvoiding_iff {A B : Set S.Var} {V : S.Var} :
    S.ReachesAvoiding A B V ↔ V ∉ A ∧ (V ∈ B ∨ ∃ W, S.Edge V W ∧ S.ReachesAvoiding A B W) := by
  constructor
  · intro h
    refine ⟨h.not_mem, ?_⟩
    obtain ⟨W, hW, hp, hWA⟩ := h
    rcases hp.cases_head with rfl | ⟨c, ⟨-, e⟩, hc⟩
    · exact Or.inl hW
    · exact Or.inr ⟨c, e, W, hW, hc, hWA⟩
  · rintro ⟨hVA, hV | ⟨W, e, h⟩⟩
    · exact ⟨V, hV, ReflTransGen.refl, hVA⟩
    · exact h.head hVA e

/-- A path that avoids `A` avoids every smaller set. -/
theorem PathAvoiding.mono {A A' : Set S.Var} {V W : S.Var} (h : S.PathAvoiding A V W)
    (hA : A' ⊆ A) : S.PathAvoiding A' V W :=
  ⟨h.1.lift id fun _ _ h' ↦ ⟨fun hP ↦ h'.1 (hA hP), h'.2⟩, fun hW ↦ h.2 (hA hW)⟩

/-- A path that avoids `A` is a path in the causal graph. -/
theorem PathAvoiding.reflTransGen {A : Set S.Var} {V W : S.Var} (h : S.PathAvoiding A V W) :
    ReflTransGen S.Edge V W :=
  h.1.lift id fun _ _ h' ↦ h'.2

/-- **The last visit to `P`.** Take a path from `V` to `W ∉ P` that avoids `A`. Either it also
avoids `P`, or it has a last vertex `w ∈ P`. In the second case the path runs from `V` to `w`
avoiding `A`, takes an edge `w → z`, and runs from `z` to `W` avoiding `P`. -/
theorem PathAvoiding.split {A P : Set S.Var} {V W : S.Var} (h : S.PathAvoiding A V W)
    (hW : W ∉ P) : S.PathAvoiding P V W ∨
      ∃ w ∈ P, S.PathAvoiding A V w ∧ ∃ z, S.Edge w z ∧ S.PathAvoiding P z W := by
  obtain ⟨hp, hWA⟩ := h
  induction hp using ReflTransGen.head_induction_on with
  | refl => exact Or.inl ⟨ReflTransGen.refl, hW⟩
  | @head a a' step _ ih =>
    rcases ih with hP | ⟨w, hwP, ⟨hpw, hwA⟩, z, e, hz⟩
    · by_cases ha : a ∈ P
      · exact Or.inr ⟨a, ha, ⟨ReflTransGen.refl, step.1⟩, a', step.2, hP⟩
      · exact Or.inl ⟨ReflTransGen.head ⟨ha, step.2⟩ hP.1, hP.2⟩
    · exact Or.inr ⟨w, hwP, ⟨ReflTransGen.head step hpw, hwA⟩, z, e, hz⟩

end CausalSignature

end CompositionalAbstraction.Free
