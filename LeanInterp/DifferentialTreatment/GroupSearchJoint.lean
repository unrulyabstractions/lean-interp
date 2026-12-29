import LeanInterp.DifferentialTreatment.GroupSearchMaxCut
import LeanInterp.DifferentialTreatment.JointDiscoveryGroups

/-!
# The joint value of Eq. 1 encodes Max-Cut (CDT paper, Section 3, our addition)

`JointDiscovery.lean` states the paper's search as written: choose a grouping of the prompts, one of
its groups, and a characterization, and maximize the divergence between the group and the rest. We
pool the prompts of the rest, so a larger group counts for more. `GroupSearchMaxCut` studies the
search over all sets of prompts. Here we join the two. For the model built from a graph with an
edge, the **joint value** over all groupings, with `D = TV`, is

  `2m / (n * (2m - maxCut G))`.

This holds for every set `H` of characterizations that contains one that tells all replies apart
(`jointValue_eq_maxCut`). So it holds when `H` is that single characterization, and when `H` is
every characterization with at least one axis (`jointValue_univ_eq_maxCut`).

The pooling matters. Averaging the other groups equally, as in Eq. 3, is another objective. Its
value can be larger: for the triangle it reaches `5/9` against `1/2` (`equalAverage_larger` in
`GroupSearchScope.lean`). So this file says nothing about how hard the search is under Eq. 3.

## Main declarations

* `jointObjective_split`: the joint objective of a group is the objective of its one-versus-rest
  split.
* `jointValue_eq_maxCut`, `jointValue_univ_eq_maxCut`.
* `jointValue_triangle`: for a triangle the joint value is `1/2`.
-/

namespace LeanInterp.DifferentialTreatment.GroupSearch

open Finset

/-- **The joint objective of a group is its one-versus-rest objective.** Pool the prompts of the
other groups, with weights `μ`. For a group `U` of a grouping `G`, the joint objective with `D = TV`
is `splitLawTV` at `U`. It does not depend on how `G` splits the rest. -/
theorem jointObjective_split {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {K : ℕ}
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (llm : X → Y → ℝ) {G : Grouping X} {U : Finset X}
    (hU : U ∈ G.parts) (Λ : Characterization Y K) :
    jointObjective lawTV (groupMass μ) (groupLaw μ llm) (G, U) Λ = splitLawTV μ llm Λ U := by
  rw [jointObjective, restLaw_groupLaw llm hμ G hU, groupLaw_eq_subsetReplyLaw,
    groupLaw_eq_subsetReplyLaw, splitLawTV]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The joint value encodes Max-Cut.** Take a graph with an edge, its model `dartModel G`, prompts
of equal weight, all groupings, and a set `H` that contains a characterization `Λ₀` which tells all
replies apart. Pool the prompts of the other groups. With `D = TV`, the joint value of Eq. 1 is
`2m / (n * (2m - maxCut G))`. -/
theorem jointValue_eq_maxCut [Nonempty G.Dart] {K : ℕ} {H : Set (Characterization V K)}
    {Λ₀ : Characterization V K} (rich : Λ₀ ∈ H) (inj : Function.Injective Λ₀.score) :
    jointValue lawTV (groupMass fun _ => 1) (groupLaw (fun _ => 1) (dartModel G)) Set.univ H =
      cutValue G (maxCut G) := by
  have hμ : ∀ _ : G.Dart, (0 : ℝ) < 1 := fun _ => one_pos
  obtain ⟨⟨S, split, value⟩, below⟩ := groupSearch_eq_maxCut G
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · -- The best split, as a grouping with two groups, attains the value.
    have member : S ∈ (splitGrouping S split.1 split.2).parts := by
      rw [splitGrouping_parts]
      exact mem_insert_of_mem (mem_singleton_self S)
    refine ⟨(splitGrouping S split.1 split.2, S), ⟨Set.mem_univ _, member⟩, Λ₀, rich, ?_⟩
    rw [jointObjective_split hμ _ member, splitLawTV_eq inj, value]
  · -- No group and no characterization does better.
    rintro _ ⟨⟨P, U⟩, ⟨-, hU⟩, Λ, -, rfl⟩
    rw [jointObjective_split hμ _ hU]
    exact (discoveryObjective_tv_le _ _ Λ).trans
      (below ⟨U, ⟨P.nonempty_of_mem_parts hU, P.compl_nonempty hU⟩, rfl⟩)

/-- **All characterizations.** Search over all groupings and every characterization with `K ≥ 1`
axes, and pool the prompts of the other groups. With `D = TV`, the joint value of Eq. 1 is
`2m / (n * (2m - maxCut G))`. -/
theorem jointValue_univ_eq_maxCut [Nonempty G.Dart] {K : ℕ} (hK : 0 < K) :
    jointValue lawTV (groupMass fun _ => 1) (groupLaw (fun _ => 1) (dartModel G)) Set.univ
      (Set.univ : Set (Characterization V K)) = cutValue G (maxCut G) :=
  jointValue_eq_maxCut G (Set.mem_univ _) (injectiveAxes_injective hK)

/-- **Sanity check: a triangle.** With one yes/no axis per reply as the only characterization, and
with the prompts of the other groups pooled, the joint value of the model built from a triangle is
`1/2`. -/
theorem jointValue_triangle :
    jointValue lawTV (groupMass fun _ => 1)
      (groupLaw (fun _ => 1) (dartModel (⊤ : SimpleGraph (Fin 3)))) Set.univ {nameAxes 3} =
      1 / 2 := by
  obtain ⟨edge, -, best⟩ := triangle_nondegenerate
  exact (jointValue_eq_maxCut _ (Set.mem_singleton _) (nameAxes_injective 3)).trans
    ((fixedAxes_eq_maxCut _ (nameAxes_injective 3)).unique best)

end LeanInterp.DifferentialTreatment.GroupSearch
