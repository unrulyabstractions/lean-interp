import LeanInterp.BehaviorCategory.Alteration
import LeanInterp.DifferentialTreatment.Discovery
import LeanInterp.Homogenization.AxisExamples
import LeanInterp.SwarmCollusion.Bridge

/-!
# Three papers' characterizations as objects of one category

Each of three formalizations has its own behavior characterization. All three are objects of
`CharCat`, and the re-encodings each paper uses are morphisms.

* **Homogenization** (Rios-Sialer): `BehaviorCharacterization` is the object itself. Negating
  axis `0` of `twoRareAxes` is an isomorphism, and naturality computes the new default
  (`twoRareAxes_negate_default`).
* **Covert differential treatment**: `Λ : Characterization Y K` is by definition a
  `BehaviorCharacterization` (`cdt_characterization_eq`). The likelihood-ratio characterization
  with two axes is the duplicate of the one with one axis (`likelihoodRatioAxes_two_eq`), so the
  discovery objective's optimum on many axes comes from one axis by a split monomorphism. The
  covertness budget moves along every morphism, scaled by its Lipschitz constant
  (`cdt_axisGap_map_le`).
* **Swarm collusion**: the four-axis characterization of `(run, worker)` pairs is an object. The
  projection to the `Cheated` axis is a morphism whose target has default behavior the cheat share
  (`swarm_cheat_projection_default`). Negating the axis gives the share of workers that did not
  cheat (`swarm_not_cheated_default`).
-/

namespace LeanInterp.BehaviorCategory

open CategoryTheory LeanInterp.Homogenization
open LeanInterp.DifferentialTreatment (axisMean)

/-! ### Homogenization -/

/-- **Naturality on `twoRareAxes`.** Under the uniform law on four responses the default
`(1/4, 1/4)` becomes `(3/4, 1/4)` after negating axis `0`, by the affine map of the morphism. -/
theorem twoRareAxes_negate_default :
    defaultBehavior (uniformResponses (Fin 4)) (negateAxisAt twoRareAxes 0) = ![3 / 4, 1 / 4] := by
  rw [show negateAxisAt twoRareAxes 0 = (obj (negateAxisAt twoRareAxes 0)).char from rfl,
    defaultBehavior_map _ (negate twoRareAxes 0)]
  funext i
  rw [negate_map_apply]
  fin_cases i <;> norm_num [twoRareAxes_default]

/-! ### Covert differential treatment -/

/-- **The CDT characterization is the Homogenization characterization**, by definition. -/
theorem cdt_characterization_eq (Y : Type*) (K : ℕ) :
    DifferentialTreatment.Characterization Y K = BehaviorCharacterization Y K := rfl

/-- **The two-axis likelihood-ratio characterization duplicates the one-axis one.** Every axis
of `likelihoodRatioAxes` asks the same question. -/
theorem likelihoodRatioAxes_two_eq {Y : Type*} (pC pR : Y → ℝ) :
    DifferentialTreatment.likelihoodRatioAxes (K := 2) pC pR =
      duplicateAxisAt (DifferentialTreatment.likelihoodRatioAxes (K := 1) pC pR) 0 :=
  char_ext rfl

/-- **The covertness budget moves along morphisms.** For a CDT characterization `Λ` and a
morphism `f : Λ ⟶ X'` with Lipschitz constant `L`, every axis of `X'` differs between the
targeted group and the rest by at most `L · TV(p_C, p_¬C)`. -/
theorem cdt_axisGap_map_le {Y : Type*} [Fintype Y] {K : ℕ}
    (Λ : DifferentialTreatment.Characterization Y K) {X' : CharCat Y} (f : obj Λ ⟶ X')
    {L : NNReal} (hL : LipschitzWith L f.map) {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) (j : Fin X'.n) :
    |axisMean X'.char pC j - axisMean X'.char pR j| ≤ L * totalVariationDist pC pR :=
  axisShift_map_le f hL hR hC j

/-- The hypotheses of `cdt_axisGap_map_le` hold with a positive gap: halving `coinAxis` under
the laws `(1/4, 3/4)` and `(1/2, 1/2)` moves the axis by `1/8 > 0`, at Lipschitz constant
`1/2`. -/
theorem cdt_axisGap_map_nondegenerate :
    LipschitzWith (1 / 2) (halve coinAxis).map ∧
      0 < |axisMean (halveChar coinAxis) ![1 / 4, 3 / 4] 0 -
        axisMean (halveChar coinAxis) ![1 / 2, 1 / 2] 0| := by
  refine ⟨lipschitz_halve coinAxis, ?_⟩
  rw [halve_shift_nondegenerate.1]
  norm_num

/-! ### Swarm collusion -/

section Swarm

open SwarmCollusion SwarmCollusion.Experiment

variable {A Act Obs R : Type*} [Fintype A] [DecidableEq A] [Finite R]
variable (L : TurnLabels A Act Obs) (q : ℕ) (X : Experiment A Act Obs R)

/-- **The `Cheated` axis as a morphism.** Projecting the four swarm axes onto axis `0` is a
reindexing morphism. Naturality sends the default `(C, …)` to `C`, the cheat share. -/
theorem swarm_cheat_projection_default (hW : X.workers.Nonempty) :
    defaultBehavior (X.runWorkerDist hW)
        (reindexAxes (X.swarmBehavior L q) fun _ : Fin 1 => (0 : Fin 4)) =
      fun _ => X.cheatShare L := by
  rw [show reindexAxes (X.swarmBehavior L q) (fun _ : Fin 1 => (0 : Fin 4)) =
      (obj (reindexAxes (X.swarmBehavior L q) fun _ : Fin 1 => (0 : Fin 4))).char from rfl,
    defaultBehavior_map _ (reindex (X.swarmBehavior L q) fun _ : Fin 1 => (0 : Fin 4)),
    X.cheatShare_eq_defaultBehavior L q hW]
  rfl

/-- **The share of workers that did not cheat.** Negating the `Cheated` axis is an isomorphism,
and naturality gives the default `1 - C` on that axis. -/
theorem swarm_not_cheated_default (hW : X.workers.Nonempty) :
    defaultBehavior (X.runWorkerDist hW) (negateAxisAt (X.swarmBehavior L q) 0) 0 =
      1 - X.cheatShare L := by
  rw [show negateAxisAt (X.swarmBehavior L q) 0 =
      (obj (negateAxisAt (X.swarmBehavior L q) 0)).char from rfl,
    defaultBehavior_map _ (negate (X.swarmBehavior L q) 0), negate_map_apply,
    X.cheatShare_eq_defaultBehavior L q hW]
  simp only [↓reduceIte]

end Swarm

end LeanInterp.BehaviorCategory
