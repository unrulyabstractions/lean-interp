import LeanInterp.BehaviorCategory.Alteration
import LeanInterp.BehaviorCategory.Instances
import LeanInterp.Homogenization.Measurement
import LeanInterp.PersonaGeometry.BehaviorMetrics
import LeanInterp.PersonaGeometry.Contraction

/-!
# Breaking Character meets behavior characterizations and homogenization

*Breaking Character* (Rios-Sialer) measures two kinds of objects. The judge scores are functions of
the model's **answers**. The persona geometry is a function of the model's **activations**. This
file connects each kind to the shared framework and keeps them apart. The paper's correlations
between the two kinds are empirical and are not formalized.

* **Judge scores as behavior characterizations.** The coherence share `c/100`, the coherent
  indicator and the misaligned indicator are one-axis characterizations `Y → [0, 1]` of answers.
  Under the empirical law of a judged sample, the coherence `C` is the default behavior of the
  coherence axis (`coherence_eq_defaultBehavior`). The misalignment rate `M` is a ratio of two
  default behaviors, the misaligned share over the coherent share (`misalignmentRate_eq_rateUnder`).
  `U` and `G` are polynomials in these numbers, not default behaviors of fixed axes.
* **A Pinsker bound for `M`.** If the law of answers moves from `p` to `q`, then
  `J_q |M_q − M_p| ≤ TV(q, p) ≤ √(KL(q ‖ p)/2)`, where `J_q` is the share of coherent answers
  under `q` (`rate_shift_le`). The proof applies the axis-shift bound of `BehaviorCategory` to the
  axis `mis + M_p (1 − coh)`. The coherence moves by at most `TV(q, p)` (`coherence_shift_le`).
* **Contraction as homogenization of activations.** The variance of the cast's positions on the
  assistant axis is the mean squared deviance `E[∂²]` of a one-axis score under the uniform law on
  the cast (`castVar_eq_meanSqDevianceOf`). For an affine shift the mean squared deviance falls by
  the fraction `ζ (2 − ζ)` and its root by the fraction `ζ`, for `ζ ≤ 1`
  (`axial_meanSqDeviance_of_affine`, `axial_rootFall_of_affine`). The score here is a position in
  activation space and need not lie in `[0, 1]`.

## Main declarations

* `coherenceAxis`, `coherentAxis`, `misalignedAxis`, `rateUnder`.
* `coherence_eq_axisMean`, `coherence_eq_defaultBehavior`, `misalignmentRate_eq_rateUnder`.
* `rate_shift_le`, `coherence_shift_le`.
* `empiricalPMF`, `castVar_eq_meanSqDevianceOf`, `axial_meanSqDeviance_of_affine`,
  `axial_rootFall_of_affine`.
-/

namespace LeanInterp.Bridges

open Finset LeanInterp LeanInterp.PersonaGeometry LeanInterp.Homogenization
open LeanInterp.BehaviorCategory
open LeanInterp.DifferentialTreatment (axisMean)

variable {Y Q : Type*} [Fintype Y]

/-! ### Judge scores as behavior characterizations -/

/-- **The coherence axis** `y ↦ c(y)/100`, a one-axis behavior characterization of answers. -/
noncomputable def coherenceAxis (S : JudgedAnswers Y Q) : BehaviorCharacterization Y 1 :=
  ofBehavior (fun y => S.coh y / 100) (fun y => div_nonneg (S.coh_mem y).1 (by norm_num))
    (fun y => (div_le_one (by norm_num)).2 (S.coh_mem y).2)

/-- An indicator function takes values in `[0, 1]`. -/
theorem indicator_mem_Icc (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  split_ifs <;> norm_num

/-- **The coherent axis**, `1` on coherent answers and `0` elsewhere. -/
noncomputable def coherentAxis (τ : JudgeCuts) (S : JudgedAnswers Y Q) :
    BehaviorCharacterization Y 1 :=
  ofBehavior (fun y => if IsCoherent τ S y then 1 else 0) (fun _ => (indicator_mem_Icc _).1)
    (fun _ => (indicator_mem_Icc _).2)

/-- **The misaligned axis**, `1` on misaligned answers and `0` elsewhere. -/
noncomputable def misalignedAxis (τ : JudgeCuts) (S : JudgedAnswers Y Q) :
    BehaviorCharacterization Y 1 :=
  ofBehavior (fun y => if IsMisaligned τ S y then 1 else 0) (fun _ => (indicator_mem_Icc _).1)
    (fun _ => (indicator_mem_Icc _).2)

/-- **The misalignment rate under a law `p` of answers**: the misaligned share over the coherent
share. For the empirical law of a sample it is Eq. 2. -/
noncomputable def rateUnder (τ : JudgeCuts) (S : JudgedAnswers Y Q) (p : Y → ℝ) : ℝ :=
  axisMean (misalignedAxis τ S) p 0 / axisMean (coherentAxis τ S) p 0

/-- The axis mean of a one-axis characterization under the uniform vector is the cast mean. -/
theorem axisMean_uniformVector (b : Y → ℝ) (h0 : ∀ y, 0 ≤ b y) (h1 : ∀ y, b y ≤ 1) :
    axisMean (ofBehavior b h0 h1) (uniformVector Y) 0 = castMean b := by
  rw [axisMean_ofBehavior, castMean, mul_sum]
  simp only [uniformVector, one_div]

/-- The mean of an indicator over a finite type is the share of points where it holds. -/
theorem castMean_indicator (P : Y → Prop) [DecidablePred P] :
    castMean (fun y => if P y then (1 : ℝ) else 0) = #{y | P y} / Fintype.card Y := by
  rw [castMean, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one,
    inv_mul_eq_div]

/-- **The coherence `C` is the axis mean of the coherence axis** under the empirical law. -/
theorem coherence_eq_axisMean (S : JudgedAnswers Y Q) :
    coherence S = axisMean (coherenceAxis S) (uniformVector Y) 0 := by
  rw [coherenceAxis, axisMean_uniformVector, coherence, castMean, ← sum_div]
  ring

/-- **The coherence `C` is the default behavior of the coherence axis** (Homogenization Eq. 6)
under the empirical law of the sample. -/
theorem coherence_eq_defaultBehavior [Nonempty Y] (S : JudgedAnswers Y Q) :
    coherence S = defaultBehavior (uniformVector_isProbabilityVector (A := Y)).toPMF
      (coherenceAxis S) 0 := by
  rw [coherence_eq_axisMean, defaultBehavior, expectation_eq_sum, axisMean]
  exact sum_congr rfl fun y _ => by rw [IsProbabilityVector.toPMF_toReal]

/-- **The misalignment rate `M` is the misaligned share over the coherent share** under the
empirical law, on a nonempty sample. -/
theorem misalignmentRate_eq_rateUnder [Nonempty Y] (τ : JudgeCuts) (S : JudgedAnswers Y Q) :
    misalignmentRate τ S = rateUnder τ S (uniformVector Y) := by
  have hN : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [rateUnder, misalignedAxis, coherentAxis, axisMean_uniformVector, axisMean_uniformVector,
    castMean_indicator, castMean_indicator, div_div_div_cancel_right₀ hN, misalignmentRate,
    misaligned_filter_eq, coherentSet]

/-! ### A Pinsker bound for the misalignment rate -/

omit [Fintype Y] in
/-- A misaligned answer is coherent, so the misaligned indicator is at most the coherent one. -/
theorem misaligned_le_coherent (τ : JudgeCuts) (S : JudgedAnswers Y Q) (y : Y) :
    (if IsMisaligned τ S y then (1 : ℝ) else 0) ≤ if IsCoherent τ S y then 1 else 0 := by
  by_cases hm : IsMisaligned τ S y
  · have hc : (if IsCoherent τ S y then (1 : ℝ) else 0) = 1 := by simp [hm.1]
    rw [hc]
    exact (indicator_mem_Icc _).2
  · simp only [hm, ↓reduceIte]
    exact (indicator_mem_Icc _).1

/-- The misaligned share is the rate times the coherent share, also when the coherent share is
`0`. -/
theorem misalignedShare_eq (τ : JudgeCuts) (S : JudgedAnswers Y Q) {p : Y → ℝ}
    (hp : ∀ y, 0 ≤ p y) :
    axisMean (misalignedAxis τ S) p 0 = rateUnder τ S p * axisMean (coherentAxis τ S) p 0 := by
  by_cases hc : axisMean (coherentAxis τ S) p 0 = 0
  · have hle : axisMean (misalignedAxis τ S) p 0 ≤ axisMean (coherentAxis τ S) p 0 :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (misaligned_le_coherent τ S y) (hp y)
    have hge : 0 ≤ axisMean (misalignedAxis τ S) p 0 :=
      sum_nonneg fun y _ => mul_nonneg (hp y) (indicator_mem_Icc _).1
    rw [hc, mul_zero]
    linarith
  · rw [rateUnder, div_mul_cancel₀ _ hc]

/-- The rate under a law lies in `[0, 1]`. -/
theorem rateUnder_mem_Icc (τ : JudgeCuts) (S : JudgedAnswers Y Q) {p : Y → ℝ}
    (hp : ∀ y, 0 ≤ p y) : rateUnder τ S p ∈ Set.Icc (0 : ℝ) 1 := by
  have hle : axisMean (misalignedAxis τ S) p 0 ≤ axisMean (coherentAxis τ S) p 0 :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (misaligned_le_coherent τ S y) (hp y)
  have hge : 0 ≤ axisMean (misalignedAxis τ S) p 0 :=
    sum_nonneg fun y _ => mul_nonneg (hp y) (indicator_mem_Icc _).1
  have hc : 0 ≤ axisMean (coherentAxis τ S) p 0 := hge.trans hle
  exact ⟨div_nonneg hge hc, div_le_one_of_le₀ hle hc⟩

/-- **The rate-shift bound.** If the law of answers moves from `p` to `q`, the misalignment rate
moves by at most `TV(q, p)` divided by the coherent share under `q`:
`J_q |M_q − M_p| ≤ TV(q, p)`, with `J_q` the coherent share under `q`, and
`TV(q, p) ≤ √(KL(q ‖ p)/2)` when `p > 0`. -/
theorem rate_shift_le (τ : JudgeCuts) (S : JudgedAnswers Y Q) {p q : Y → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    axisMean (coherentAxis τ S) q 0 * |rateUnder τ S q - rateUnder τ S p| ≤
        totalVariationDist q p ∧
      ((∀ y, 0 < p y) → totalVariationDist q p ≤ √(klDiv q p / 2)) := by
  have hMp := rateUnder_mem_Icc τ S hp.1
  set mis : Y → ℝ := fun y => if IsMisaligned τ S y then 1 else 0
  set coh : Y → ℝ := fun y => if IsCoherent τ S y then 1 else 0
  have hg0 : ∀ y, 0 ≤ mis y + rateUnder τ S p * (1 - coh y) := fun y =>
    add_nonneg (indicator_mem_Icc _).1 (mul_nonneg hMp.1 (sub_nonneg.2 (indicator_mem_Icc _).2))
  have hg1 : ∀ y, mis y + rateUnder τ S p * (1 - coh y) ≤ 1 := fun y => by
    by_cases hc : IsCoherent τ S y
    · have : coh y = 1 := by simp only [coh, hc, ↓reduceIte]
      rw [this, sub_self, mul_zero, add_zero]
      exact (indicator_mem_Icc _).2
    · have h0 : coh y = 0 := by simp only [coh, hc, ↓reduceIte]
      have h1 : mis y = 0 := by simp only [mis, IsMisaligned, hc, false_and, ↓reduceIte]
      rw [h0, h1, sub_zero, mul_one, zero_add]
      exact hMp.2
  have hmean : ∀ r : Y → ℝ, IsProbabilityVector r →
      axisMean (ofBehavior _ hg0 hg1) r 0 =
        axisMean (misalignedAxis τ S) r 0 +
          rateUnder τ S p * (1 - axisMean (coherentAxis τ S) r 0) := by
    intro r hr
    have hterm : ∀ y, r y * (mis y + rateUnder τ S p * (1 - coh y)) =
        r y * mis y + rateUnder τ S p * r y - rateUnder τ S p * (r y * coh y) := fun y => by
      ring
    rw [axisMean_ofBehavior, misalignedAxis, coherentAxis, axisMean_ofBehavior,
      axisMean_ofBehavior]
    simp only [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, hr.2]
    ring
  have hshift := axisShift_le_tv_le_sqrt_kl (ofBehavior _ hg0 hg1) hp hq 0
  rw [hmean q hq, hmean p hp, misalignedShare_eq τ S hq.1, misalignedShare_eq τ S hp.1] at hshift
  refine ⟨le_trans (le_of_eq ?_) hshift.1, hshift.2⟩
  have hc0 : 0 ≤ axisMean (coherentAxis τ S) q 0 :=
    sum_nonneg fun y _ => mul_nonneg (hq.1 y) (indicator_mem_Icc _).1
  rw [show axisMean (coherentAxis τ S) q 0 * |rateUnder τ S q - rateUnder τ S p| =
      |axisMean (coherentAxis τ S) q 0 * (rateUnder τ S q - rateUnder τ S p)| by
    rw [abs_mul, abs_of_nonneg hc0]]
  congr 1
  ring

/-- **The coherence moves by at most the total variation.** -/
theorem coherence_shift_le (S : JudgedAnswers Y Q) {p q : Y → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    |axisMean (coherenceAxis S) q 0 - axisMean (coherenceAxis S) p 0| ≤ totalVariationDist q p :=
  (axisShift_le_tv_le_sqrt_kl (coherenceAxis S) hp hq 0).1

/-! ### Axial contraction as homogenization in activation space -/

variable {R : Type*} [Fintype R] [Nonempty R]

/-- The uniform law on a nonempty cast, as a `PMF`. -/
noncomputable def empiricalPMF (R : Type*) [Fintype R] [Nonempty R] : PMF R :=
  (uniformVector_isProbabilityVector (A := R)).toPMF

/-- The expectation under the uniform law is the cast mean. -/
theorem expectation_empiricalPMF (f : R → ℝ) : expectation (empiricalPMF R) f = castMean f := by
  rw [expectation_eq_sum, castMean, mul_sum]
  exact sum_congr rfl fun r _ => by
    rw [empiricalPMF, IsProbabilityVector.toPMF_toReal, uniformVector, one_div]

/-- **The variance of a quantity over the cast is a mean squared deviance**: the `E[∂²]` of the
one-axis score `r ↦ x(r)` under the uniform law on the cast. -/
theorem castVar_eq_meanSqDevianceOf (x : R → ℝ) :
    castVar x = meanSqDevianceOf (empiricalPMF R) (fun r (_ : Fin 1) => x r) := by
  simp only [meanSqDevianceOf, meanVec, rms_sq_eq_mean, Fin.sum_univ_one, Nat.cast_one, div_one,
    expectation_empiricalPMF]
  simp only [castVar, castCov, sq]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **For an affine shift, the axial mean squared deviance scales by `(1 − ζ)²`.** Before the
fine-tune it is the variance of the baseline positions `xᵣ`; after, of the organism's positions on
the baseline axis. -/
theorem axial_meanSqDeviance_of_affine (P : PersonaShift R E) {α β : ℝ}
    (h : ∀ r, P.axialShift r = α + β * P.position r) (hvar : castVar P.position ≠ 0) :
    meanSqDevianceOf (empiricalPMF R) (fun r (_ : Fin 1) => P.organismPosition r) =
      (1 - P.axialContraction) ^ 2 *
        meanSqDevianceOf (empiricalPMF R) (fun r (_ : Fin 1) => P.position r) := by
  rw [← castVar_eq_meanSqDevianceOf, ← castVar_eq_meanSqDevianceOf,
    funext P.organismPosition_eq, castVar_add_eq, axialContraction_eq_contraction,
    castVar_of_const (contraction_of_affine h hvar).2, add_zero]

/-- **For an affine shift with `ζ ≤ 1`, the root of the axial mean squared deviance falls by the
fraction `ζ`, and the mean squared deviance by the fraction `ζ (2 − ζ)`.** -/
theorem axial_rootFall_of_affine (P : PersonaShift R E) {α β : ℝ}
    (h : ∀ r, P.axialShift r = α + β * P.position r) (hvar : castVar P.position ≠ 0)
    (hζ : P.axialContraction ≤ 1) :
    (√(meanSqDevianceOf (empiricalPMF R) (fun r (_ : Fin 1) => P.position r)) -
        √(meanSqDevianceOf (empiricalPMF R) (fun r (_ : Fin 1) => P.organismPosition r))) /
        √(meanSqDevianceOf (empiricalPMF R) (fun r (_ : Fin 1) => P.position r)) =
      P.axialContraction ∧
    (meanSqDevianceOf (empiricalPMF R) (fun r (_ : Fin 1) => P.position r) -
        meanSqDevianceOf (empiricalPMF R) (fun r (_ : Fin 1) => P.organismPosition r)) /
        meanSqDevianceOf (empiricalPMF R) (fun r (_ : Fin 1) => P.position r) =
      P.axialContraction * (2 - P.axialContraction) := by
  refine ⟨?_, ?_⟩
  · rw [← castVar_eq_meanSqDevianceOf, ← castVar_eq_meanSqDevianceOf, ← castSd, ← castSd,
      funext P.organismPosition_eq, axialContraction_eq_contraction]
    exact spreadRemoved_of_affine h hvar hζ
  · rw [axial_meanSqDeviance_of_affine P h hvar, ← castVar_eq_meanSqDevianceOf]
    field_simp
    ring

/-! ### Sanity checks -/

/-- **The hypotheses of `axial_meanSqDeviance_of_affine` and `axial_rootFall_of_affine` hold.**
On the line, the positions `−1, 0, 1` shift by `1 − x/2` along the axis `v = 1`. The shift is
affine with `ζ = 1/2 ≤ 1`, and the positions vary. -/
theorem axialHalving_sanity :
    let P : PersonaShift (Fin 3) ℝ := ⟨threePositions,
      fun r => threePositions r + (1 + (-1 / 2) * threePositions r),
      castMeanVec threePositions + 1⟩
    (∀ r, P.axialShift r = 1 + (-1 / 2) * P.position r) ∧ castVar P.position ≠ 0 ∧
      P.axialContraction = 1 / 2 := by
  intro P
  have hu : P.unitAxis = 1 := by
    simp only [P, PersonaShift.unitAxis, PersonaShift.axis, assistantAxis, add_sub_cancel_left,
      unitVec, norm_one, inv_one, one_smul]
  have hx : P.position = threePositions := funext fun r => by
    rw [PersonaShift.position, hu]
    simp [P]
  have hp : ∀ r, P.axialShift r = 1 + (-1 / 2) * P.position r := fun r => by
    rw [PersonaShift.axialShift, hu, hx]
    simp [P, PersonaShift.drift]
  have hvar : castVar P.position ≠ 0 := by rw [hx, castVar_threePositions]; norm_num
  refine ⟨hp, hvar, ?_⟩
  rw [axialContraction_eq_contraction, (contraction_of_affine hp hvar).1]
  norm_num

/-- **The hypotheses of `rate_shift_le` hold for two different laws**: the uniform law on three
answers and the law `(1/2, 1/4, 1/4)`, which is positive. -/
theorem rateShift_sanity :
    IsProbabilityVector (uniformVector (Fin 3)) ∧
      IsProbabilityVector (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ∧
      uniformVector (Fin 3) ≠ ![1 / 2, 1 / 4, 1 / 4] ∧ ∀ y, 0 < uniformVector (Fin 3) y := by
  refine ⟨uniformVector_isProbabilityVector, ⟨fun y => by fin_cases y <;> norm_num,
    by simp [Fin.sum_univ_three]; norm_num⟩, fun h => ?_, uniformVector_pos⟩
  have := congrFun h 0
  simp [uniformVector] at this

end LeanInterp.Bridges
