import LeanInterp.Bridges.HomogenizationEmergent

/-!
# Examples: modular and emergent homogenization (Rios-Sialer, Section 8)

Two small models show both sides of `HomogenizationModular.lean` and
`HomogenizationEmergent.lean`. In each, one characterization has two axes. Axis `0` is targeted
and axis `1` is protected (`selectAxes`). The reward reads axis `0` only.

* **Independent axes** (`pairBits`). Four responses `(a, b)` with bits `a` and `b`, under the
  uniform base. The two bits are independent (`pairBits_independent`). The protected mean square
  deviance stays `1/4` at every strength, while the targeted one starts at `1/4` and tends to
  `0` (`pairBits_modular`). This is the sanity instance of `modular_homogenization`.
* **Coupled axes** (`coupledAxes`). Three responses scoring `(0, 0)`, `(0, 1)` and `(1, 1)`, under
  the uniform base. The protected mean square deviance is `2/9` at the base, equals
  `(1 + e^β)/(2 + e^β)²` at strength `β`, and tends to `0` (`coupled_emergent_collapse`). The
  reward never reads axis `1`, yet axis `1` collapses. The two axes are dependent
  (`coupled_not_independent`). This is the sanity instance of `emergent_homogenization`.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization

/-! ### Independent axes: modular homogenization -/

section Independent

/-- The score of a bit: `0` for `0` and `1` for `1`. -/
noncomputable def bitScore (j : Fin 2) : ℝ := ![0, 1] j

/-- A bit scores in `[0, 1]`. -/
theorem bitScore_mem (j : Fin 2) : bitScore j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j <;> norm_num [bitScore]

/-- **Two independent bits.** A response is a pair `(a, b)` of bits. Axis `0` scores `a` and axis
`1` scores `b`. -/
noncomputable def pairBits : BehaviorCharacterization (Fin 2 × Fin 2) 2 where
  score y := ![bitScore y.1, bitScore y.2]
  score_mem y i := by
    fin_cases i
    · exact bitScore_mem y.1
    · exact bitScore_mem y.2

/-- The targeted axis of `pairBits`: the first bit. -/
noncomputable def targetedBit : BehaviorCharacterization (Fin 2 × Fin 2) 1 :=
  selectAxes pairBits ![0]

/-- The protected axis of `pairBits`: the second bit. -/
noncomputable def protectedBit : BehaviorCharacterization (Fin 2 × Fin 2) 1 :=
  selectAxes pairBits ![1]

/-- The targeted score of `(a, b)` is the score of `a`. -/
theorem targetedBit_score (a b : Fin 2) : targetedBit.score (a, b) = fun _ => bitScore a := by
  funext i
  fin_cases i
  rfl

/-- The protected score of `(a, b)` is the score of `b`. -/
theorem protectedBit_score (a b : Fin 2) : protectedBit.score (a, b) = fun _ => bitScore b := by
  funext i
  fin_cases i
  rfl

/-- Each of the four pairs has probability `1/4` under the uniform base. -/
theorem uniformPairs_toReal (y : Fin 2 × Fin 2) :
    (uniformResponses (Fin 2 × Fin 2) y).toReal = 1 / 4 := by
  rw [uniformResponses, IsProbabilityVector.toPMF_toReal, uniformVector]
  norm_num

/-- The uniform base on pairs has full support. -/
theorem uniformPairs_ne_zero (y : Fin 2 × Fin 2) : uniformResponses (Fin 2 × Fin 2) y ≠ 0 := by
  intro h
  have hy := uniformPairs_toReal y
  rw [h, ENNReal.toReal_zero] at hy
  norm_num at hy

/-- **The two bits are independent under the uniform base.** -/
theorem pairBits_independent :
    BehaviorIndependent (uniformResponses (Fin 2 × Fin 2)) protectedBit.score
      targetedBit.score := by
  intro φ ψ
  simp only [uniformPairs_toReal, Fintype.sum_prod_type, Fin.sum_univ_two, targetedBit_score,
    protectedBit_score]
  ring

/-- The protected bit has mean square deviance `1/4` under the uniform base. -/
theorem protectedBit_base_meanSq :
    meanSqDeviance (uniformResponses (Fin 2 × Fin 2)) protectedBit = 1 / 4 := by
  rw [meanSqDeviance_eq_sub_sq]
  simp only [expectation_eq_sum, defaultBehavior, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_one, uniformPairs_toReal, protectedBit_score, bitScore]
  norm_num

/-- The targeted bit has mean square deviance `1/4` under the uniform base. -/
theorem targetedBit_base_meanSq :
    meanSqDeviance (uniformResponses (Fin 2 × Fin 2)) targetedBit = 1 / 4 := by
  rw [meanSqDeviance_eq_sub_sq]
  simp only [expectation_eq_sum, defaultBehavior, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_one, uniformPairs_toReal, targetedBit_score, bitScore]
  norm_num

/-- **Sanity check for `modular_homogenization`.** Every hypothesis holds for the two independent
bits with the reward "first bit". The protected mean square deviance is `1/4` at every strength.
The targeted one is `1/4` at the base and tends to `0`: the reward maximizers are the two pairs
with first bit `1`, and they share the targeted score `1`. -/
theorem pairBits_modular :
    (∀ β : ℝ, meanSqDeviance (tiltPMF (uniformResponses (Fin 2 × Fin 2))
        (fun y => targetedBit.score y 0) β) protectedBit = 1 / 4) ∧
      meanSqDeviance (uniformResponses (Fin 2 × Fin 2)) targetedBit = 1 / 4 ∧
      Tendsto (fun β => meanSqDeviance (tiltPMF (uniformResponses (Fin 2 × Fin 2))
        (fun y => targetedBit.score y 0) β) targetedBit) atTop (𝓝 0) := by
  have hM : ∀ y, targetedBit.score y 0 ≤ 1 := fun y => (targetedBit.score_mem y 0).2
  have hA : ∃ y, targetedBit.score y 0 = 1 := ⟨(1, 0), by simp [targetedBit_score, bitScore]⟩
  obtain ⟨hfixed, hlim⟩ := modular_homogenization (uniformResponses (Fin 2 × Fin 2))
    uniformPairs_ne_zero targetedBit one_pos pairBits_independent (g := fun v => v 0) hM hA
  refine ⟨fun β => (hfixed β).2.2.trans protectedBit_base_meanSq, targetedBit_base_meanSq,
    hlim.2 ?_⟩
  rintro ⟨a, b⟩ ⟨c, d⟩ hy hz
  simp only [targetedBit_score] at hy hz ⊢
  rw [hy, hz]

/-- **Sanity check for `map_argmaxPMF_of_behaviorIndependent` and
`meanSqDeviance_argmaxPMF_of_independent`.** For the two independent bits and the reward "first
bit", conditioning on the maximizers keeps the law of the protected bit and its mean square
deviance `1/4`. -/
theorem pairBits_argmax_protected :
    (argmaxPMF (uniformResponses (Fin 2 × Fin 2)) uniformPairs_ne_zero
        (fun y => targetedBit.score y 0) 1 ⟨(1, 0), by simp [targetedBit_score, bitScore]⟩).map
        protectedBit.score = (uniformResponses (Fin 2 × Fin 2)).map protectedBit.score ∧
      meanSqDeviance (argmaxPMF (uniformResponses (Fin 2 × Fin 2)) uniformPairs_ne_zero
        (fun y => targetedBit.score y 0) 1 ⟨(1, 0), by simp [targetedBit_score, bitScore]⟩)
        protectedBit = 1 / 4 := by
  have hM : ∀ y, targetedBit.score y 0 ≤ 1 := fun y => (targetedBit.score_mem y 0).2
  refine ⟨map_argmaxPMF_of_behaviorIndependent _ uniformPairs_ne_zero targetedBit protectedBit
    (g := fun v => v 0) hM _ pairBits_independent, ?_⟩
  rw [meanSqDeviance_argmaxPMF_of_independent _ uniformPairs_ne_zero targetedBit protectedBit
    (g := fun v => v 0) hM _ pairBits_independent, protectedBit_base_meanSq]

end Independent

/-! ### Coupled axes: emergent homogenization -/

section Coupled

/-- **Two coupled axes on three responses.** The responses score `(0, 0)`, `(0, 1)` and
`(1, 1)`. Axis `0` is targeted and axis `1` is protected. A response that shows the targeted
behavior always shows the protected one. -/
noncomputable def coupledAxes : BehaviorCharacterization (Fin 3) 2 where
  score y := ![![0, 0, 1] y, ![0, 1, 1] y]
  score_mem y i := by fin_cases i <;> fin_cases y <;> norm_num

/-- The targeted axis of `coupledAxes`. -/
noncomputable def coupledTargeted : BehaviorCharacterization (Fin 3) 1 :=
  selectAxes coupledAxes ![0]

/-- The protected axis of `coupledAxes`. -/
noncomputable def coupledProtected : BehaviorCharacterization (Fin 3) 1 :=
  selectAxes coupledAxes ![1]

/-- The targeted scores are `0, 0, 1`. -/
theorem coupledTargeted_score (y : Fin 3) :
    coupledTargeted.score y = fun _ => (![0, 0, 1] : Fin 3 → ℝ) y := by
  funext i
  fin_cases i
  rfl

/-- The protected scores are `0, 1, 1`. -/
theorem coupledProtected_score (y : Fin 3) :
    coupledProtected.score y = fun _ => (![0, 1, 1] : Fin 3 → ℝ) y := by
  funext i
  fin_cases i
  rfl

/-- **The targeted reward**: the targeted score itself. It never reads the protected axis. -/
noncomputable def coupledReward (y : Fin 3) : ℝ := coupledTargeted.score y 0

/-- The reward is `0, 0, 1`. -/
theorem coupledReward_eq (y : Fin 3) : coupledReward y = (![0, 0, 1] : Fin 3 → ℝ) y := by
  rw [coupledReward, coupledTargeted_score]

/-- The protected mean square deviance under the uniform base is `2/9`. -/
theorem coupled_base_meanSq :
    meanSqDeviance (uniformResponses (Fin 3)) coupledProtected = 2 / 9 := by
  rw [meanSqDeviance_eq_sub_sq]
  simp only [expectation_eq_sum, defaultBehavior, Fin.sum_univ_three, Fin.sum_univ_one,
    uniformThree_toReal, coupledProtected_score]
  norm_num

/-- The tilted model of the coupled example: masses `1, 1, e^β` over `2 + e^β`. -/
theorem coupledTilt_toReal (β : ℝ) (y : Fin 3) :
    (tiltPMF (uniformResponses (Fin 3)) coupledReward β y).toReal =
      ![1 / (2 + exp β), 1 / (2 + exp β), exp β / (2 + exp β)] y := by
  have he := exp_pos β
  rw [tiltPMF_toReal, tilt_eq, tiltNorm, Fin.sum_univ_three]
  simp only [uniformThree_toReal, coupledReward_eq]
  fin_cases y <;>
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero,
      mul_one, exp_zero]
    field_simp
    ring

/-- **The protected mean square deviance at strength `β`** is `(1 + e^β)/(2 + e^β)²`. -/
theorem coupled_tilt_meanSq (β : ℝ) :
    meanSqDeviance (tiltPMF (uniformResponses (Fin 3)) coupledReward β) coupledProtected =
      (1 + exp β) / (2 + exp β) ^ 2 := by
  have he := exp_pos β
  rw [meanSqDeviance_eq_sub_sq]
  simp only [expectation_eq_sum, defaultBehavior, Fin.sum_univ_three, Fin.sum_univ_one,
    coupledTilt_toReal, coupledProtected_score]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- **Emergent homogenization in the coupled example.** The reward reads only the targeted axis.
The protected mean square deviance is `2/9` at the base and `(1 + e^β)/(2 + e^β)²` at strength
`β`, and it tends to `0`: the only reward maximizer scores `1` on the protected axis. This is
the sanity instance of `emergent_homogenization`, whose hypotheses all hold here. -/
theorem coupled_emergent_collapse :
    meanSqDeviance (uniformResponses (Fin 3)) coupledProtected = 2 / 9 ∧
      (∀ β : ℝ, meanSqDeviance (tiltPMF (uniformResponses (Fin 3)) coupledReward β)
        coupledProtected = (1 + exp β) / (2 + exp β) ^ 2) ∧
      Tendsto (fun β => meanSqDeviance (tiltPMF (uniformResponses (Fin 3)) coupledReward β)
        coupledProtected) atTop (𝓝 0) := by
  have hM : ∀ y, coupledTargeted.score y 0 ≤ 1 := fun y => (coupledTargeted.score_mem y 0).2
  have hA : ∃ y, coupledTargeted.score y 0 = 1 := ⟨2, by simp [coupledTargeted_score]⟩
  have h := emergent_homogenization (uniformResponses (Fin 3)) uniformThree_ne_zero
    coupledTargeted coupledProtected (g := fun v => v 0) hM hA one_pos
  refine ⟨coupled_base_meanSq, coupled_tilt_meanSq, h.2.2.2 ?_⟩
  intro y z hy hz
  simp only [coupledTargeted_score] at hy hz
  rw [coupledProtected_score, coupledProtected_score]
  revert hy hz
  fin_cases y <;> fin_cases z <;> norm_num

/-- **The coupled axes are dependent.** Full emergent collapse of a diverse protected axis forces
dependence (`not_behaviorIndependent_of_emergent_collapse`). -/
theorem coupled_not_independent :
    ¬ BehaviorIndependent (uniformResponses (Fin 3)) coupledProtected.score
      coupledTargeted.score :=
  not_behaviorIndependent_of_emergent_collapse (uniformResponses (Fin 3)) uniformThree_ne_zero
    coupledTargeted coupledProtected (g := fun v => v 0) (M := 1)
    (fun y => (coupledTargeted.score_mem y 0).2) ⟨2, by simp [coupledTargeted_score]⟩
    (by rw [coupled_base_meanSq]; norm_num) coupled_emergent_collapse.2.2

end Coupled

end LeanInterp.Bridges
