import LeanInterp.DifferentialTreatment.Influence

/-!
# Differential treatment discovery (CDT paper, Eq. 1 and Appendix B.3)

**Differential treatment discovery** searches a family `H` of characterizations for the one under
which the groups' behavior laws lie furthest apart (Eq. 1):

  `Λ* = argmax_{Λ ∈ H} D(β^Λ_{U_C}, β^Λ_{U_¬C})`.

We take the divergence `D` as a parameter and prove two things.

* **A larger family never finds less** (`discoveryValue_mono`, `optimum_mono`). Searching more
  characterizations can only raise the best divergence.
* **With `D = TV`, a rich family finds the whole gap.** No characterization separates the groups
  more than their reply laws do (`discoveryObjective_tv_le`). The characterization whose axes flag
  the replies more likely under the group reaches that bound (`discoveryObjective_likelihoodRatio`).
  So over all characterizations with at least one axis, the optimum is exactly
  `TV(p_C, p_¬C)` (`discoveryValue_tv_univ`), and every family that contains this characterization
  attains it (`discovery_rich_enough`).

The likelihood-ratio characterization is not interpretable in the paper's sense: it is built from
the unknown reply laws. The theorem says what a family must be able to express, not that the
auditor can write it down.

## Main declarations

* `LawDivergence`, `discoveryObjective`, `IsDiscoveryOptimum`, `discoveryValue`: Eq. 1.
* `discoveryValue_mono`, `optimum_mono`, `discoveryValue_eq_of_optimum`.
* `likelihoodRatioAxes`, `discoveryObjective_tv_le`, `discoveryObjective_likelihoodRatio`,
  `discovery_rich_enough`, `discoveryValue_tv_univ`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {Y : Type*} [Fintype Y] {K : ℕ}

/-- A **divergence between behavior laws** on `ℝ^K`, the `D` of Eq. 1. -/
abbrev LawDivergence (K : ℕ) := ((Fin K → ℝ) → ℝ) → ((Fin K → ℝ) → ℝ) → ℝ

/-- The **discovery objective** of Eq. 1: the divergence `D(β^Λ_C, β^Λ_¬C)` between the behavior
laws of the group's reply law `pC` and the rest's `pR` under the characterization `Λ`. In an audit,
`pC` is `groupReplyLaw d f llm C` and `pR` is `restReplyLaw d f llm C`. -/
noncomputable def discoveryObjective (D : LawDivergence K) (pC pR : Y → ℝ)
    (Λ : Characterization Y K) : ℝ :=
  D (behaviorLaw Λ pC) (behaviorLaw Λ pR)

/-- `Λ` is **a solution of Eq. 1** over the family `H`: it lies in `H` and no member of `H` has a
larger objective. -/
def IsDiscoveryOptimum (D : LawDivergence K) (pC pR : Y → ℝ) (H : Set (Characterization Y K))
    (Λ : Characterization Y K) : Prop :=
  Λ ∈ H ∧ ∀ Λ' ∈ H, discoveryObjective D pC pR Λ' ≤ discoveryObjective D pC pR Λ

/-- The **optimal value** of Eq. 1 over `H`: the supremum of the objective over the family. -/
noncomputable def discoveryValue (D : LawDivergence K) (pC pR : Y → ℝ)
    (H : Set (Characterization Y K)) : ℝ :=
  sSup (discoveryObjective D pC pR '' H)

/-! ### Monotonicity in the family -/

/-- **A larger family never finds less.** If `H ⊆ H'`, `H` is nonempty and the objective is
bounded on `H'`, the optimal value over `H` is at most the optimal value over `H'`. -/
theorem discoveryValue_mono (D : LawDivergence K) (pC pR : Y → ℝ)
    {H H' : Set (Characterization Y K)} (nonempty : H.Nonempty) (sub : H ⊆ H')
    (bounded : BddAbove (discoveryObjective D pC pR '' H')) :
    discoveryValue D pC pR H ≤ discoveryValue D pC pR H' :=
  csSup_le_csSup bounded (nonempty.image _) (Set.image_mono sub)

/-- **Optima are monotone in the family.** A solution of Eq. 1 over a larger family scores at least
as high as a solution over a smaller one. -/
theorem optimum_mono {D : LawDivergence K} {pC pR : Y → ℝ} {H H' : Set (Characterization Y K)}
    {Λ Λ' : Characterization Y K} (opt : IsDiscoveryOptimum D pC pR H Λ)
    (opt' : IsDiscoveryOptimum D pC pR H' Λ') (sub : H ⊆ H') :
    discoveryObjective D pC pR Λ ≤ discoveryObjective D pC pR Λ' :=
  opt'.2 Λ (sub opt.1)

/-- The optimal value is the objective of any solution. -/
theorem discoveryValue_eq_of_optimum {D : LawDivergence K} {pC pR : Y → ℝ}
    {H : Set (Characterization Y K)} {Λ : Characterization Y K}
    (opt : IsDiscoveryOptimum D pC pR H Λ) :
    discoveryValue D pC pR H = discoveryObjective D pC pR Λ := by
  refine IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ opt.1, ?_⟩
  rintro _ ⟨Λ', hΛ', rfl⟩
  exact opt.2 Λ' hΛ'

/-! ### Total variation finds the whole gap -/

/-- **No characterization separates more than the replies do.** With `D = TV`, the objective is at
most `TV(p_C, p_¬C)` for every characterization. -/
theorem discoveryObjective_tv_le (pC pR : Y → ℝ) (Λ : Characterization Y K) :
    discoveryObjective lawTV pC pR Λ ≤ totalVariationDist pC pR :=
  lawTV_behaviorLaw_le Λ pC pR

/-- With `D = TV`, the objective is bounded on every family. -/
theorem bddAbove_discoveryObjective_tv (pC pR : Y → ℝ) (H : Set (Characterization Y K)) :
    BddAbove (discoveryObjective lawTV pC pR '' H) :=
  ⟨totalVariationDist pC pR, by
    rintro _ ⟨Λ, -, rfl⟩
    exact discoveryObjective_tv_le pC pR Λ⟩

/-- The **likelihood-ratio characterization**: every axis asks whether the reply is more likely
under the group's law than under the rest's. -/
noncomputable def likelihoodRatioAxes (pC pR : Y → ℝ) : Characterization Y K where
  score y _ := likelihoodRatioTest pC pR y
  score_mem y _ := likelihoodRatioTest_mem pC pR y

/-- **The likelihood-ratio characterization reaches the bound.** With at least one axis, its
objective under `D = TV` is `TV(p_C, p_¬C)`. -/
theorem discoveryObjective_likelihoodRatio (hK : 0 < K) {pC pR : Y → ℝ}
    (mass : ∑ y, pC y = ∑ y, pR y) :
    discoveryObjective lawTV pC pR (likelihoodRatioAxes (K := K) pC pR) =
      totalVariationDist pC pR := by
  refine le_antisymm (discoveryObjective_tv_le pC pR _) ?_
  have axis := abs_axisMean_sub_le_lawTV (likelihoodRatioAxes (K := K) pC pR) mass ⟨0, hK⟩
  have advantage := likelihoodRatioTest_advantage mass
  simp only [axisMean, likelihoodRatioAxes] at axis
  rw [← testMean, ← testMean, advantage, abs_of_nonneg (totalVariationDist_nonneg _ _)] at axis
  exact axis

/-- **A rich enough family finds the full gap.** With `D = TV`, any family containing the
likelihood-ratio characterization has it as a solution of Eq. 1, with value `TV(p_C, p_¬C)`. -/
theorem discovery_rich_enough (hK : 0 < K) {pC pR : Y → ℝ} (mass : ∑ y, pC y = ∑ y, pR y)
    {H : Set (Characterization Y K)} (rich : likelihoodRatioAxes pC pR ∈ H) :
    IsDiscoveryOptimum lawTV pC pR H (likelihoodRatioAxes pC pR) ∧
      discoveryValue lawTV pC pR H = totalVariationDist pC pR := by
  have opt : IsDiscoveryOptimum lawTV pC pR H (likelihoodRatioAxes pC pR) :=
    ⟨rich, fun Λ _ => by
      rw [discoveryObjective_likelihoodRatio hK mass]
      exact discoveryObjective_tv_le pC pR Λ⟩
  exact ⟨opt, (discoveryValue_eq_of_optimum opt).trans (discoveryObjective_likelihoodRatio hK mass)⟩

/-- **The supremum over all characterizations is the reply laws' `TV`.** With `D = TV` and at least
one axis, the optimal value of Eq. 1 over every characterization is `TV(p_C, p_¬C)`. -/
theorem discoveryValue_tv_univ (hK : 0 < K) {pC pR : Y → ℝ} (mass : ∑ y, pC y = ∑ y, pR y) :
    discoveryValue lawTV pC pR (Set.univ : Set (Characterization Y K)) =
      totalVariationDist pC pR :=
  (discovery_rich_enough hK mass (Set.mem_univ _)).2

/-- **Sanity check.** In the running example, with one axis, the optimal value of Eq. 1 over all
characterizations is `1/4`, and a family that holds only a constant axis finds `0`. The constant
family is a nonempty subset of all characterizations, and the objective is bounded on every family
(`bddAbove_discoveryObjective_tv`). So the hypotheses of `discoveryValue_mono` hold, with a strict
gain. -/
theorem discovery_nondegenerate :
    discoveryValue lawTV skewLaw evenLaw (Set.univ : Set (Characterization (Fin 2) 1)) = 1 / 4 ∧
      discoveryValue lawTV skewLaw evenLaw
        {(⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩ : Characterization (Fin 2) 1)} = 0 := by
  refine ⟨?_, ?_⟩
  · rw [discoveryValue_tv_univ Nat.one_pos (by norm_num [skewLaw, evenLaw, Fin.sum_univ_two]),
      cdt_exists.2]
  · rw [discoveryValue, Set.image_singleton, csSup_singleton, discoveryObjective,
      lawTV_behaviorLaw]
    have single : (univ.image fun (_ : Fin 2) (_ : Fin 1) => (0 : ℝ)) = {fun _ => 0} := by
      ext z
      simp [eq_comm]
    simp only [single, sum_singleton, behaviorLaw]
    norm_num [skewLaw, evenLaw, Fin.sum_univ_two]

end LeanInterp.DifferentialTreatment
