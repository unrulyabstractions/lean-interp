import LeanInterp.CausalAbstraction.Examples.HierarchicalEquality
import LeanInterp.CausalAbstraction.FullConstructiveAbstraction
import LeanInterp.CausalAbstraction.Remarks

/-!
# The hypotheses of the remarks hold in the worked example (Geiger et al., Section 2.6)

The theorems of `Remarks.lean` carry hypotheses: aligned interventions, unique solutions, inputs
fixed by every intervention, a finite support. This file checks that these hypotheses hold in the
hierarchical equality example of Section 2.6, so the theorems are not vacuous.

* `aligned_input`: the input `(⬠, ⬠, △, □)` has an aligned low-level preimage, and both
  intervened models have unique solutions. These are the hypotheses of `remark47` and of
  `expectedScore_eq_one_iff`.
* `remark47_example`: `remark47` then reads the output neuron of the network as `false`.
* `remark42_example`: a second network that differs only in its input defaults gets the same
  score under every intervention that fixes the four inputs.
* `support_pure_finite`: a point mass has a finite support, the hypothesis of `dMax_le_iff`.
-/

namespace CausalAbstraction.Examples.HierarchicalEquality

open Shape HVar LVar

/-- The algorithm has finitely many variables. -/
instance : Finite HVar := by
  refine Finite.of_surjective (fun i : Fin 7 ↦ [x1, x2, x3, x4, y1, y2, z][i]) fun X ↦ ?_
  cases X
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]

/-- The base input of Figure 3. -/
def baseInput : PartialSetting HVal := inputs pentagon pentagon triangle square

/-- For each high-level variable, a low-level setting that its cell map reads as the value that
the base input gives it, or as an arbitrary value. -/
noncomputable def witness (XH : HVar) : TotalSetting LVal :=
  Classical.choose (alignment.map_surjective XH ((baseInput XH).getD (Classical.arbitrary _)))

/-- **The hypotheses hold.** The base input has an aligned low-level preimage under `ω^π`, and the
network and the algorithm each have exactly one solution under it. -/
theorem aligned_input :
    alignment.interventionMap (alignment.preimage witness baseInput) = some baseInput ∧
      (∃! v, v ∈ (network.intervene (hard (alignment.preimage witness baseInput))).solutions) ∧
      ∃! v, v ∈ (algorithm.intervene (hard baseInput)).solutions := by
  refine ⟨?_, (network_isRecursive.hard _).existsUnique_solution,
    (algorithm_isRecursive.hard _).existsUnique_solution⟩
  refine alignment.interventionMap_preimage (fun _ ↦ Set.toFinite _) witness (Set.toFinite _) ?_
  intro XH x hx
  rw [witness, Classical.choose_spec (alignment.map_surjective XH _), hx, Option.getD_some]

/-- **Remark 47 in the example.** On the aligned preimage of `(⬠, ⬠, △, □)`, the cell map of `Z`
reads the network's output neuron as the algorithm's output, `false`. -/
theorem remark47_example :
    alignment.map z (network.intervene (hard (alignment.preimage witness baseInput))).solve =
      some false := by
  obtain ⟨hmap, huL, huH⟩ := aligned_input
  rw [remark47 algorithm_abstracts_network hmap huL huH, baseInput, figure3_high.1]

/-- The four input neurons of the network. -/
def netInputs : Set LVar := {n1, n2, n3, n4}

/-- The network with every input neuron defaulting to `1` instead of `0`. -/
def shiftedNetwork : CausalModel LVal :=
  ⟨fun
    | n1 | n2 | n3 | n4 => fun _ ↦ (1 : Fin 3)
    | d1 => network.mech d1 | d2 => network.mech d2 | junk => network.mech junk
    | out => network.mech out⟩

/-- The low-level intervention that fixes the four inputs to `0, 1, 2, 0`. -/
def allInputs : PartialSetting LVal := fun
  | n1 => some (0 : Fin 3) | n2 => some (1 : Fin 3) | n3 => some (2 : Fin 3)
  | n4 => some (0 : Fin 3) | _ => none

/-- **Remark 42 in the example.** The two networks differ, yet they agree off the inputs, and the
intervention drawn fixes every input. So they get the same score for every similarity, map `τ`
and high-level model. -/
theorem remark42_example (sim : Option (TotalSetting HVal) → TotalSetting HVal → ℝ)
    (target : Unit → Interventional HVal) :
    network ≠ shiftedNetwork ∧
      approximationScore expectation (PMF.pure ()) sim alignment.tau network algorithm
          (fun _ ↦ hard allInputs) target =
        approximationScore expectation (PMF.pure ()) sim alignment.tau shiftedNetwork algorithm
          (fun _ ↦ hard allInputs) target := by
  refine ⟨fun h ↦ ?_, approximationScore_congr_of_fixes_inputs _ _ _ _ netInputs
    (fun X hX ↦ ?_) _ (fun _ _ X hX ↦ ?_) _⟩
  · have hmech : network.mech n1 (fun _ ↦ Classical.arbitrary _) =
        shiftedNetwork.mech n1 (fun _ ↦ Classical.arbitrary _) := by rw [h]
    change (0 : Fin 3) = 1 at hmech
    exact absurd hmech (by decide)
  · cases X <;> first | rfl | simp [netInputs] at hX
  · rcases hX with rfl | rfl | rfl | rfl <;> simp [allInputs]

/-- A point mass has a finite support. -/
theorem support_pure_finite {ι : Type*} (i : ι) : (PMF.pure i).support.Finite := by
  rw [PMF.support_pure]
  exact Set.finite_singleton i

end CausalAbstraction.Examples.HierarchicalEquality
