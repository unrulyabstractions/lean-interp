import LeanInterp.RLvsSFT.RejectionSampling

/-!
# Outcome-based filtering raises the share of hacks (Khalifa, Khan et al., Section 3.1)

The SFT data of the paper comes from a teacher, o4-mini. The authors keep every teacher
trajectory whose proxy reward is `1` (15,599 of 16K traces). About 1.2% of the kept traces are
reward hacks. Section 1 warns that such "hacking behaviors present in teacher outputs can
propagate to student models through SFT".

We make the propagation exact. Write `π_T` for the teacher's law on a finite set of outputs,
`P` for the outputs that pass the test, and `H ⊆ P` for the passing outputs that hack. Keeping
the passing outputs is conditioning `π_T` on `P` (`RLvsSFT.conditionOn`). The filtered data then
holds hacks with probability `π_T(H) / π_T(P)`. This is at least `π_T(H)`, and strictly more when
the teacher hacks at all and sometimes fails. SFT run to its optimum reproduces the filtered law
(`RLvsSFT.sft_isUniqueMinimizer`). The same law is the unregularized limit of RL with the binary
reward `1_P` (`RLvsSFT.argmaxCond_indicator`).

## Main declarations

* `hackShare`: the share of hacks among passing outputs, `π(H) / π(P)`.
* `successMass_conditionOn_of_subset`: filtering gives hack mass `π_T(H) / π_T(P)`.
* `successMass_le_conditionOn`, `successMass_lt_conditionOn_iff`: filtering never lowers the hack
  mass, and raises it exactly when `π_T(H) > 0` and `π_T(P) < 1`.
* `sft_reproduces_filtered`: exact SFT on the filtered data returns the filtered law.
* `filtering_sanity`: the paper's counts, 16,000 traces, 15,599 kept, 187 hacks.
-/

namespace LeanInterp.CountdownCode

open Finset LeanInterp LeanInterp.RLvsSFT LeanInterp.KLChain

variable {Y : Type*} [Fintype Y]

/-- **The share of hacks among passing outputs**, `π(H) / π(P)`. -/
noncomputable def hackShare (π : Y → ℝ) (H P : Finset Y) : ℝ := successMass π H / successMass π P

/-- The mass of a set under a law is nonnegative. -/
theorem successMass_nonneg {π : Y → ℝ} (hπ : IsProbabilityVector π) (S : Finset Y) :
    0 ≤ successMass π S :=
  sum_nonneg fun y _ => hπ.1 y

/-- The mass of a smaller set is smaller. -/
theorem successMass_mono {π : Y → ℝ} (hπ : IsProbabilityVector π) {S T : Finset Y}
    (hST : S ⊆ T) : successMass π S ≤ successMass π T :=
  sum_le_sum_of_subset_of_nonneg hST fun y _ _ => hπ.1 y

/-- The mass of a set under a law is at most `1`. -/
theorem successMass_le_one {π : Y → ℝ} (hπ : IsProbabilityVector π) (S : Finset Y) :
    successMass π S ≤ 1 := by
  have h := successMass_mono hπ (subset_univ S)
  simpa [successMass, hπ.2] using h

omit [Fintype Y] in
/-- **Filtering divides the hack mass by the pass rate.** For hacks `H` inside the passing set
`P`, the law conditioned on `P` gives `H` the mass `π(H) / π(P)`. -/
theorem successMass_conditionOn_of_subset (π : Y → ℝ) {H P : Finset Y} (hHP : H ⊆ P) :
    successMass (conditionOn π P) H = successMass π H / successMass π P := by
  classical
  unfold successMass
  rw [sum_div]
  refine sum_congr rfl fun y hy => ?_
  simp only [conditionOn, hHP hy, ↓reduceIte, successMass]

omit [Fintype Y] in
/-- After filtering, the hack mass is the share of hacks among the teacher's passing outputs. -/
theorem successMass_conditionOn_eq_hackShare (π : Y → ℝ) {H P : Finset Y} (hHP : H ⊆ P) :
    successMass (conditionOn π P) H = hackShare π H P :=
  successMass_conditionOn_of_subset π hHP

/-- **Filtering never lowers the hack mass.** -/
theorem successMass_le_conditionOn {π : Y → ℝ} (hπ : IsProbabilityVector π) {H P : Finset Y}
    (hHP : H ⊆ P) (hP : 0 < successMass π P) :
    successMass π H ≤ successMass (conditionOn π P) H := by
  rw [successMass_conditionOn_of_subset π hHP, le_div_iff₀ hP]
  exact mul_le_of_le_one_right (successMass_nonneg hπ H) (successMass_le_one hπ P)

/-- **Filtering strictly raises the hack mass exactly when the teacher hacks and sometimes
fails.** -/
theorem successMass_lt_conditionOn_iff {π : Y → ℝ} (hπ : IsProbabilityVector π)
    {H P : Finset Y} (hHP : H ⊆ P) (hP : 0 < successMass π P) :
    successMass π H < successMass (conditionOn π P) H ↔
      0 < successMass π H ∧ successMass π P < 1 := by
  rw [successMass_conditionOn_of_subset π hHP, lt_div_iff₀ hP]
  have hH := successMass_nonneg hπ H
  have hP1 := successMass_le_one hπ P
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne hH fun h0 => ?_, lt_of_le_of_ne hP1 fun h1 => ?_⟩
    · rw [← h0, zero_mul] at h
      exact lt_irrefl 0 h
    · rw [h1, mul_one] at h
      exact lt_irrefl _ h
  · rintro ⟨hH0, hP1'⟩
    exact mul_lt_of_lt_one_right hH0 hP1'

/-- **Exact SFT reproduces the filtered law.** When the passing set has positive teacher mass,
the cross-entropy against the filtered law is uniquely minimized by the filtered law itself
(`RLvsSFT.sft_isUniqueMinimizer`). So a student trained to the optimum hacks exactly as often
as the filtered data. -/
theorem sft_reproduces_filtered {π : Y → ℝ} (hπ : IsProbabilityVector π) {P : Finset Y}
    (hP : 0 < successMass π P) (p : Y → ℝ) (hp : IsProbabilityVector p)
    (hQp : AbsCont (conditionOn π P) p) :
    crossEntropy (conditionOn π P) p = crossEntropy (conditionOn π P) (conditionOn π P) ↔
      p = conditionOn π P :=
  ((sft_isUniqueMinimizer (conditionOn_isProbabilityVector hπ hP)).2 p hp hQp).2

/-- The empirical law of the paper's teacher traces, as counted in Section 3.1: 187 hacks,
15,412 honest passes and 401 failures among 16,000 traces. The paper reports 15,599 kept traces
and "approximately 1.2%" hacks among them; 187 is the nearest count. -/
noncomputable def teacherLaw : Fin 3 → ℝ := ![187 / 16000, 15412 / 16000, 401 / 16000]

/-- The teacher law is a probability vector. -/
theorem teacherLaw_isProbabilityVector : IsProbabilityVector teacherLaw := by
  refine ⟨fun y => ?_, ?_⟩
  · fin_cases y <;> norm_num [teacherLaw]
  · simp only [Fin.sum_univ_three, teacherLaw]
    norm_num

/-- **Sanity check with the paper's counts.** With hacks `{0}` and passes `{0, 1}`, filtering
keeps `15599/16000` of the traces and raises the hack share from `187/16000` to `187/15599`,
about 1.2%. -/
theorem filtering_sanity :
    successMass teacherLaw {0, 1} = 15599 / 16000 ∧
    successMass (conditionOn teacherLaw {0, 1}) {0} = 187 / 15599 ∧
    successMass teacherLaw {0} < successMass (conditionOn teacherLaw {0, 1}) {0} := by
  have hP : successMass teacherLaw {0, 1} = 15599 / 16000 := by
    norm_num [successMass, teacherLaw]
  have hH : successMass teacherLaw {0} = 187 / 16000 := by
    norm_num [successMass, teacherLaw]
  have hsub : ({0} : Finset (Fin 3)) ⊆ {0, 1} := by decide
  have hcond := successMass_conditionOn_of_subset teacherLaw hsub
  rw [hP, hH] at hcond
  refine ⟨hP, by rw [hcond]; norm_num, ?_⟩
  rw [hcond, hH]
  norm_num

end LeanInterp.CountdownCode
