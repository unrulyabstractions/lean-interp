import LeanInterp.DifferentialTreatment.DiscoveryInvariance
import LeanInterp.DifferentialTreatment.JointDiscoverySharedRate

/-!
# Re-encoding the scores in the joint search (our addition)

`DiscoveryInvariance.lean` fixes one group and shows that the best characterizations do not depend
on how the scores are written down. Eq. 1 also searches over groupings and groups. This file extends
the invariance to the joint search. The re-encoding acts on the scores only, so the groups play no
part in the proof.

* **Total variation** (`isJointOptimum_recode_iff`, `jointValue_recode`). Apply one re-encoding that
  is injective on the score cube to every member of `H`. The solutions of Eq. 1 name the same
  groups, with the re-encoded characterizations, and the joint value is the same.
* **Other divergences** (`isJointOptimum_recodeEquiv_iff`, `jointValue_recodeEquiv`). The same holds
  for every divergence that ignores a bijective renaming of the score vectors, when the re-encoding
  is such a bijection and keeps the cube. **KL divergence** is one
  (`lawKL_bijectionInvariant`).

## Main declarations

* `isJointOptimum_image_iff`, `jointValue_image`: the general step.
* `isJointOptimum_recode_iff`, `jointValue_recode`.
* `lawKL_bijectionInvariant`, `isJointOptimum_recodeEquiv_iff`, `jointValue_recodeEquiv`.
* `jointRecode_nondegenerate`: three groups and a flipped question.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {K K' : ℕ}
  {w : Finset X → ℝ} {p : Finset X → Y → ℝ} {𝒢 : Set (Grouping X)}
  {H : Set (Characterization Y K)} {c : Grouping X × Finset X} {Λ : Characterization Y K}

/-- **The general step.** Let `T` be an injective map of characterizations that keeps the objective
for every pair of laws. Then `T` carries the solutions of the joint problem over `H` to those over
`T(H)`, with the same groupings and groups. -/
theorem isJointOptimum_image_iff {D : LawDivergence K} {D' : LawDivergence K'}
    {T : Characterization Y K → Characterization Y K'} (inj : Function.Injective T)
    (keep : ∀ pC pR Λ, discoveryObjective D' pC pR (T Λ) = discoveryObjective D pC pR Λ) :
    IsJointOptimum D' w p 𝒢 (T '' H) c (T Λ) ↔ IsJointOptimum D w p 𝒢 H c Λ := by
  simp only [IsJointOptimum, inj.mem_set_image, Set.forall_mem_image, jointObjective, keep]

/-- The joint value does not change under such a map either. -/
theorem jointValue_image {D : LawDivergence K} {D' : LawDivergence K'}
    {T : Characterization Y K → Characterization Y K'}
    (keep : ∀ pC pR Λ, discoveryObjective D' pC pR (T Λ) = discoveryObjective D pC pR Λ) :
    jointValue D' w p 𝒢 (T '' H) = jointValue D w p 𝒢 H := by
  simp only [jointValue, jointValues, Set.image2_image_right]
  exact congrArg sSup (Set.image2_congr fun c _ Λ _ => keep _ _ Λ)

section Recode

variable {φ : (Fin K → ℝ) → Fin K' → ℝ} (hφ : Set.MapsTo φ (scoreCube K) (scoreCube K'))

/-- **The solutions of Eq. 1 do not depend on the encoding** (`D = TV`). Apply one re-encoding,
injective on the cube, to every member of `H`. Then `(c, Λ)` solves the joint problem over `H`
exactly when `c` with the re-encoded `Λ` solves it over the re-encoded set. -/
theorem isJointOptimum_recode_iff (inj : Set.InjOn φ (scoreCube K)) :
    IsJointOptimum lawTV w p 𝒢 (recode φ hφ '' H) c (recode φ hφ Λ) ↔
      IsJointOptimum lawTV w p 𝒢 H c Λ :=
  isJointOptimum_image_iff (recode_injective hφ inj) fun pC pR Λ => lawTV_recode_eq hφ inj Λ pC pR

/-- The joint value does not depend on the encoding either (`D = TV`). -/
theorem jointValue_recode (inj : Set.InjOn φ (scoreCube K)) :
    jointValue lawTV w p 𝒢 (recode φ hφ '' H) = jointValue lawTV w p 𝒢 H :=
  jointValue_image fun pC pR Λ => lawTV_recode_eq hφ inj Λ pC pR

end Recode

/-- **KL divergence is bijection invariant.** -/
theorem lawKL_bijectionInvariant : BijectionInvariant (lawKL (K := K)) := fun e P Q => by
  simp only [lawKL, Function.comp_apply]
  exact e.symm.tsum_eq fun z => P z * Real.log (P z / Q z)

section General

variable {D : LawDivergence K} (hD : BijectionInvariant D) (e : Equiv.Perm (Fin K → ℝ))
  (he : Set.MapsTo e (scoreCube K) (scoreCube K))
include hD

/-- **The same for every bijection-invariant divergence**, such as KL divergence. Apply one
bijection of `ℝ^K` that keeps the cube to every member of `H`. The solutions of the joint problem
are the re-encoded solutions, with the same groupings and groups. -/
theorem isJointOptimum_recodeEquiv_iff :
    IsJointOptimum D w p 𝒢 (recode e he '' H) c (recode e he Λ) ↔ IsJointOptimum D w p 𝒢 H c Λ :=
  isJointOptimum_image_iff (recode_injective he e.injective.injOn)
    (discoveryObjective_recodeEquiv hD e he)

/-- The joint value stays the same under such a bijection. -/
theorem jointValue_recodeEquiv :
    jointValue D w p 𝒢 (recode e he '' H) = jointValue D w p 𝒢 H :=
  jointValue_image (discoveryObjective_recodeEquiv hD e he)

end General

/-! ### Sanity check -/

/-- The map that answers the opposite of a yes/no question. -/
def flipOne (z : Fin 1 → ℝ) : Fin 1 → ℝ := fun i => 1 - z i

/-- Flipping keeps scores in `[0, 1]`. -/
theorem flipOne_mapsTo : Set.MapsTo flipOne (scoreCube 1) (scoreCube 1) := fun _ hz i =>
  ⟨sub_nonneg.2 (hz i).2, sub_le_self _ (hz i).1⟩

/-- **Sanity check.** Three groups of equal weight, three replies, and one group that stands out.
The question "is it reply `2`?" solves the joint problem at that group and at no other. After the
question is flipped, the flipped question does the same. -/
theorem jointRecode_nondegenerate :
    let flip := recode (Y := Fin 3) flipOne flipOne_mapsTo
    let H : Set (Characterization (Fin 3) 1) := {indicatorAxis 2}
    let G : Grouping (Fin 3) := finestGrouping (by simp)
    let laws := oddGroupLaws (X := Fin 3) {2} oddLaw commonLaw
    ∀ c, (IsJointOptimum lawTV (fun _ => 1) laws {G} H c (indicatorAxis 2) ↔ c = (G, {2})) ∧
      (IsJointOptimum lawTV (fun _ => 1) laws {G} (flip '' H) c (flip (indicatorAxis 2)) ↔
        c = (G, {2})) := by
  intro flip H G laws c
  have inj : Set.InjOn flipOne (scoreCube 1) := fun z _ z' _ same =>
    funext fun i => sub_right_injective (congrFun same i)
  have sees : lawTV (behaviorLaw (indicatorAxis (2 : Fin 3)) oddLaw)
      (behaviorLaw (indicatorAxis 2) commonLaw) ≠ 0 := by
    rw [lawTV_indicatorAxis 2
      (oddLaw_isProbabilityVector.2.trans commonLaw_isProbabilityVector.2.symm)]
    norm_num [oddLaw, commonLaw]
  have only := (names_odd_group_iff (w := fun _ => 1) (G := G) (O := {2}) (a := oddLaw)
    (b := commonLaw) (fun _ _ => one_pos) (by simp [G, finestGrouping])
    (mem_finestGrouping.2 ⟨2, rfl⟩) (Set.singleton_nonempty (indicatorAxis (2 : Fin 3)))).2
      ⟨_, rfl, sees⟩
  have first : IsJointOptimum lawTV (fun _ => 1) laws {G} H c (indicatorAxis 2) ↔
      c = (G, {2}) := by
    refine ⟨only c _, ?_⟩
    rintro rfl
    obtain ⟨c', Λ, opt⟩ := exists_jointOptimum_tv (Set.singleton_nonempty G)
      (Set.singleton_nonempty (indicatorAxis (2 : Fin 3))) (fun _ => 1) laws
    obtain rfl : Λ = indicatorAxis 2 := opt.1.2
    exact only c' _ opt ▸ opt
  exact ⟨first, (isJointOptimum_recode_iff flipOne_mapsTo inj).trans first⟩

end LeanInterp.DifferentialTreatment
