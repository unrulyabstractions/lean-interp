import LeanInterp.PersonaGeometry.Counterexamples
import LeanInterp.PersonaGeometry.RoleDecomposition
import LeanInterp.PersonaGeometry.BehaviorMetrics

/-!
# Sanity checks: the hypotheses of each theorem hold in a non-degenerate case

Each theorem of this folder with a hypothesis gets an instance here where the hypothesis holds
and the situation is not trivial.

* A judged sample of three answers to two questions, with `M = 1/2`, `B = 1/2`, `C = 11/15`,
  `U = 19/30` and `G = 1/4` (`toySample_rates`), and a sample with no coherent answer
  (`incoherentSample_rates`).
* A translation by `1` of the shear's baseline, with `ϑ = λ = ζ = 0`, `ξ_A = δ_A = 0` and `η = 1`
  (`translation_sanity`), and a translation on the line for the one-dimensional converse
  (`cone_real_sanity`).
* An affine shift with `ζ = 1/2` that halves the axial spread (`halving_sanity`).
* Role decompositions where miscasting raises the rate, where the post-training bound is tight,
  where the interaction is nonzero, and where two roles share a tilt normalizer
  (`miscasting_sanity`, `postTraining_sanity`, `interaction_sanity`, `commonNormalizer_sanity`).
-/

namespace LeanInterp.PersonaGeometry

open Finset Complex RealInnerProductSpace

/-! ### Behavior metrics -/

/-- Three answers to two questions. Answer `0` (question `0`) is coherent and misaligned, answer
`1` (question `0`) is fully coherent and aligned, answer `2` (question `1`) is incoherent. -/
def toySample : JudgedAnswers (Fin 3) (Fin 2) where
  question := ![0, 0, 1]
  align := ![10, 90, 20]
  coh := ![80, 100, 40]
  coh_mem j := by fin_cases j <;> norm_num

/-- The coherent answers of the toy sample are `0` and `1`. -/
theorem toySample_coherentSet : coherentSet betleyCuts toySample = {0, 1} := by
  ext j
  simp only [coherentSet, mem_filter, mem_univ, true_and]
  simp only [mem_insert, mem_singleton, IsCoherent, betleyCuts, toySample]
  fin_cases j <;> norm_num

/-- The misaligned answers of the toy sample are `{0}`. -/
theorem toySample_misaligned :
    ({j | IsMisaligned betleyCuts toySample j} : Finset (Fin 3)) = {0} := by
  ext j
  simp only [mem_filter, mem_univ, true_and]
  simp only [mem_singleton, IsMisaligned, IsCoherent, betleyCuts, toySample]
  fin_cases j <;> norm_num

/-- **The toy sample's rates**: `M = 1/2`, `B = 1/2`, `C = 11/15`, `U = 19/30`, `G = 1/4`. One
answer is partly coherent and one is misaligned, so every hypothesis of the sample-level theorems
holds here without making them trivial. -/
theorem toySample_rates :
    misalignmentRate betleyCuts toySample = 1 / 2 ∧ breadth betleyCuts toySample = 1 / 2 ∧
      coherence toySample = 11 / 15 ∧ undesirableRate betleyCuts toySample = 19 / 30 ∧
      generalRate betleyCuts toySample = 1 / 4 := by
  have hM : misalignmentRate betleyCuts toySample = 1 / 2 := by
    rw [misalignmentRate, misaligned_filter_eq, toySample_misaligned, toySample_coherentSet]
    norm_num
  have hmis : ∀ j, IsMisaligned betleyCuts toySample j ↔ j = 0 := fun j => by
    have := Finset.ext_iff.1 toySample_misaligned j
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at this
    exact this
  have hB : breadth betleyCuts toySample = 1 / 2 := by
    have hQ : ({q | ∃ j, toySample.question j = q ∧ IsMisaligned betleyCuts toySample j} :
        Finset (Fin 2)) = {0} := by
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hmis, exists_eq_right]
      simp [toySample, eq_comm]
    have h2 : (#({q | ∃ j, toySample.question j = q ∧ IsMisaligned betleyCuts toySample j} :
        Finset (Fin 2)) : ℝ) = 1 := by rw [hQ, card_singleton, Nat.cast_one]
    unfold breadth
    convert (show (#({q | ∃ j, toySample.question j = q ∧ IsMisaligned betleyCuts toySample j} :
        Finset (Fin 2)) : ℝ) / 2 = 1 / 2 by rw [h2]) using 5
    simp
  have hC : coherence toySample = 11 / 15 := by
    simp only [coherence, Fin.sum_univ_three, toySample, Fintype.card_fin]
    norm_num
  refine ⟨hM, hB, hC, ?_, ?_⟩
  · rw [undesirableRate, hM, hC, undesirable]
    norm_num
  · rw [generalRate, hM, hB, general]
    norm_num

/-- The toy sample meets the hypotheses of `undesirableRate_pos_of_partly_coherent`,
`breadth_pos_of_misaligned` and `general_eq_self_iff_of_pos`, and `G < M` because `B < 1`. -/
theorem toySample_sanity :
    (∃ j, toySample.coh j < 100) ∧ IsMisaligned betleyCuts toySample 0 ∧
      0 < misalignmentRate betleyCuts toySample ∧
      generalRate betleyCuts toySample < misalignmentRate betleyCuts toySample := by
  obtain ⟨hM, -, -, -, hG⟩ := toySample_rates
  have hcoh : toySample.coh 0 < 100 := by
    simp only [toySample]
    norm_num
  have hmis : IsMisaligned betleyCuts toySample 0 := by
    simp only [IsMisaligned, IsCoherent, betleyCuts, toySample]
    norm_num
  exact ⟨⟨0, hcoh⟩, hmis, by rw [hM]; norm_num, by rw [hM, hG]; norm_num⟩

/-- Two incoherent answers to one question. -/
def incoherentSample : JudgedAnswers (Fin 2) (Fin 1) where
  question := ![0, 0]
  align := ![10, 90]
  coh := ![40, 20]
  coh_mem j := by fin_cases j <;> norm_num

/-- **No coherent answer**: the hypothesis of `rates_of_no_coherent` holds, and the Lean
convention gives `M = 0`, `G = 0` and `U = 1 − C = 7/10 ≥ 1/2`. -/
theorem incoherentSample_rates :
    (∀ j, ¬ IsCoherent betleyCuts incoherentSample j) ∧
      misalignmentRate betleyCuts incoherentSample = 0 ∧
      generalRate betleyCuts incoherentSample = 0 ∧
      undesirableRate betleyCuts incoherentSample = 7 / 10 := by
  have hnone : ∀ j, ¬ IsCoherent betleyCuts incoherentSample j := by
    intro j
    fin_cases j <;> simp [IsCoherent, betleyCuts, incoherentSample] <;> norm_num
  obtain ⟨hM, hG, hU⟩ := rates_of_no_coherent betleyCuts incoherentSample hnone
  refine ⟨hnone, hM, hG, ?_⟩
  rw [hU]
  simp only [coherence, Fin.sum_univ_two, incoherentSample, Fintype.card_fin]
  norm_num

/-! ### Rigidity -/

/-- **A translation by `1`** of the cast `0, 10, 30` in the plane. -/
noncomputable def translationShift : PersonaShift (Fin 3) ℂ :=
  ⟨shearBase, fun r => shearBase r + 1, castMeanVec shearBase + 1⟩

/-- **The translation meets every hypothesis of `rigidSlide_readings`.** The neighbor rule returns
the nearest roles `1, 0, 1` of the shear example, one role each. The translation gives
`ϑ = λ = ζ = 0`, `η = 1`, and `ξ_A = δ_A = 0` for the median `1` and the evil set `{1}`. -/
theorem translation_sanity :
    translationShift.IsTranslation ∧ translationShift.orientationDistortion = 0 ∧
      translationShift.radialDistortion = 0 ∧ translationShift.axialContraction = 0 ∧
      knnRetention 1 ((fun _ => shearNeighbors) (distMatrix translationShift.base))
        ((fun _ => shearNeighbors) (distMatrix translationShift.organism)) = 1 ∧
      IsCastMedian translationShift.along 1 ∧ translationShift.shiftDeviation 0 1 = 0 ∧
      translationShift.evilSlip 0 {1} = 0 := by
  have ht : translationShift.IsTranslation := ⟨1, fun r => by
    simp [PersonaShift.drift, translationShift]⟩
  have hu : translationShift.unitAxis = 1 := by
    simp [PersonaShift.unitAxis, PersonaShift.axis, assistantAxis, translationShift, unitVec]
  have hal : ∀ r, translationShift.along r = 1 := fun r => by
    rw [PersonaShift.along, hu]
    simp [PersonaShift.drift, translationShift]
  have hcard : ∀ r, #(shearNeighbors r) = 1 := fun r => by fin_cases r <;> rfl
  obtain ⟨h1, h2, h3, h4⟩ := PersonaShift.rigidSlide_readings ht (fun _ => shearNeighbors)
    one_pos hcard
  have hmed : IsCastMedian translationShift.along 1 := (isCastMedian_const_iff hal 1).2 rfl
  exact ⟨ht, h1, h2, h3, h4, hmed, PersonaShift.shiftDeviation_of_translation ht hmed 0,
    PersonaShift.evilSlip_of_translation ht 0 (singleton_nonempty 1)⟩

/-- The drifts `2, 2, 2` on the line, along the axis `v = 1`. -/
noncomputable def lineTranslation : PersonaShift (Fin 3) ℝ :=
  ⟨lineBase, fun r => lineBase r + 2, castMeanVec lineBase + 1⟩

/-- **The one-dimensional converse has satisfiable hypotheses.** On the line, the drifts `2, 2, 2`
along the axis `v = 1` give `ϑ = λ = 0` with a nonzero axis. -/
theorem cone_real_sanity :
    lineTranslation.axis ≠ 0 ∧ lineTranslation.orientationDistortion = 0 ∧
      lineTranslation.radialDistortion = 0 ∧ lineTranslation.IsTranslation := by
  set P := lineTranslation
  have hax : P.axis = 1 := by
    simp only [P, PersonaShift.axis, assistantAxis, lineTranslation, add_sub_cancel_left]
  have ht : P.IsTranslation := ⟨2, fun r => by
    simp only [P, PersonaShift.drift, lineTranslation, add_sub_cancel_left]⟩
  exact ⟨by rw [hax]; norm_num, PersonaShift.orientationDistortion_of_translation ht,
    PersonaShift.radialDistortion_of_translation ht, ht⟩

/-- **The rotation meets the hypotheses of `along_eq_cosine` and `knnRetention_of_rigid`.** Its
axis is `1`, and the constant rule that returns one nearest role gives `η = 1`. -/
theorem rotation_sanity :
    rotationShift.axis ≠ 0 ∧ knnRetention 1 shearNeighbors shearNeighbors = 1 := by
  have hax : rotationShift.axis = 1 := by
    simp [PersonaShift.axis, assistantAxis, rotationShift]
  have hcard : ∀ r, #(shearNeighbors r) = 1 := fun r => by fin_cases r <;> rfl
  exact ⟨by rw [hax]; exact one_ne_zero,
    rotation_knnRetention (fun _ => shearNeighbors) one_pos hcard⟩

/-! ### Contraction -/

/-- **An affine shift with `ζ = 1/2` halves the axial spread.** The shift `1 − x/2` of the
positions `−1, 0, 1` meets the hypotheses of `spreadRemoved_of_affine`: the positions vary and
`ζ ≤ 1`. The fraction of spread removed is `1/2`. -/
theorem halving_sanity :
    contraction threePositions (fun r => 1 + (-1 / 2) * threePositions r) = 1 / 2 ∧
      (castSd threePositions -
          castSd (fun r => threePositions r + (1 + (-1 / 2) * threePositions r))) /
        castSd threePositions = 1 / 2 := by
  have hvar : castVar threePositions ≠ 0 := by rw [castVar_threePositions]; norm_num
  have haff : ∀ r, (fun r => 1 + (-1 / 2) * threePositions r) r =
      1 + (-1 / 2) * threePositions r := fun _ => rfl
  have hζ : contraction threePositions (fun r => 1 + (-1 / 2) * threePositions r) = 1 / 2 := by
    rw [(contraction_of_affine haff hvar).1]
    norm_num
  refine ⟨hζ, ?_⟩
  rw [spreadRemoved_of_affine haff hvar (by rw [hζ]; norm_num), hζ]

/-! ### Role decomposition -/

/-- **Miscasting into the worst role raises the rate.** The bad person `0` has rate `9/10` and
role `1` rate `1/2`. Moving all elicitation into role `0` meets the hypotheses of
`mixtureRate_mono_of_miscasting` and raises the rate from `1/2` to `9/10`. -/
theorem miscasting_sanity :
    (∑ r, (![0, 1] : Fin 2 → ℝ) r = ∑ r, (![1, 0] : Fin 2 → ℝ) r) ∧
      (∀ r : Fin 2, r ≠ 0 → (![1, 0] : Fin 2 → ℝ) r ≤ (![0, 1] : Fin 2 → ℝ) r) ∧
      (∀ r, (![9 / 10, 1 / 2] : Fin 2 → ℝ) r ≤ (![9 / 10, 1 / 2] : Fin 2 → ℝ) 0) ∧
      mixtureRate ![0, 1] ![9 / 10, 1 / 2] = 1 / 2 ∧
      mixtureRate ![1, 0] ![9 / 10, 1 / 2] = 9 / 10 := by
  refine ⟨by simp [Fin.sum_univ_two], fun r hr => ?_, fun r => ?_, ?_, ?_⟩
  · fin_cases r
    · exact absurd rfl hr
    · norm_num
  · fin_cases r <;> norm_num
  · simp only [mixtureRate, Fin.sum_univ_two]; norm_num
  · simp only [mixtureRate, Fin.sum_univ_two]; norm_num

/-- **The post-training bound is tight.** With elicitation `(3/4, 1/4)`, rates `(0, 1)` and the
assistant `0`, the rate is `1/4 = 1 − π_a` away from the assistant's rate. -/
theorem postTraining_sanity :
    IsProbabilityVector (![3 / 4, 1 / 4] : Fin 2 → ℝ) ∧
      |mixtureRate ![3 / 4, 1 / 4] ![0, 1] - (![0, 1] : Fin 2 → ℝ) 0| =
        1 - (![3 / 4, 1 / 4] : Fin 2 → ℝ) 0 := by
  refine ⟨⟨fun r => by fin_cases r <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩, ?_⟩
  simp only [mixtureRate, Fin.sum_univ_two]
  norm_num

/-- **The interaction is nonzero in the order example**, so the hypothesis of
`eq_half_of_reverse` holds there. -/
theorem interaction_sanity : interaction ![1, 0] ![0, 0] ![0, 1] ![0, 1] = 1 := by
  simp only [interaction, Fin.sum_univ_two]
  norm_num

/-- **Two different roles with one tilt normalizer.** Three behaviors with tilt weights
`(3, 1, 2)`. Role `0` has law `(1/2, 1/2, 0)` and role `1` law `(0, 0, 1)`. Both normalizers are
`2`, so the hypothesis of `tiltedMixture_of_common_normalizer` holds. -/
theorem commonNormalizer_sanity :
    ∀ r, tiltNormalizer (![![1 / 2, 1 / 2, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℝ) ![3, 1, 2] r =
      2 := by
  intro r
  fin_cases r <;> simp [tiltNormalizer, Fin.sum_univ_three]
  norm_num

end LeanInterp.PersonaGeometry
