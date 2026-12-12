import LeanInterp.Bridges.HomogenizationModularExamples
import LeanInterp.Bridges.HomogenizationAnchoredExists
import LeanInterp.Bridges.HomogenizationAnchoredRigid

/-!
# Bridge: steering versus anchoring the protected axes (Rios-Sialer, Section 8 and Appendix A)

`HomogenizationAnchored.lean` maximizes `E_q[r] − (1/β) KL(q ‖ P₀)` over the distributions `q`
that meet an **anchor** `E_q[φ] = μ`. Can an anchor protect the protected axes `B_U` while a
targeted reward homogenizes the targeted axes `B_T`?

* **Anchoring the protected default is not enough.** `anchoring_mean_not_diversity`: three
  responses with targeted scores `0, 1, 1` and protected scores `1/2, 0, 1`, under the uniform
  base, with the targeted reward `1 − B_T`. The anchored maximizer keeps the protected default at
  `1/2`, but its protected mean square deviance is `1/(2(e^β + 2))`, below the base value `1/6`,
  and it tends to `0`. The same model shows that a fixed protected default does not need
  independence: the protected axis is mean independent of the targeted one
  (`anchorProtected_meanIndependent`) but not independent (`anchorAxes_not_independent`).
* **Anchoring the first two protected moments is enough.** `meanSqDeviance_eq_of_moments`: two
  models with the same protected default and the same protected second moment `E[‖B_U‖²]` have
  the same protected mean square deviance. `exists_anchoredMaximizer_preserving_meanSq`: with the
  features `(B_U, ‖B_U‖²)` (`momentFeature`) the anchored problem has a maximizer for every
  `β > 0`, and it keeps the protected default and the protected mean square deviance.
* **The price.** `anchor_moments_freeze`: in the three-response model the moment anchor pins
  every anchored distribution to the base, so the targeted behavior cannot move at all.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-! ### Anchoring two moments preserves the diversity -/

section Moments

omit [Fintype Y] in
/-- **Two moments fix the mean square deviance.** If `Q` and `P` have the same default on `B` and
the same second moment `E[∑ᵢ Bᵢ²]`, they have the same mean square deviance. This is
`E[∂²] = (E[∑ᵢ Bᵢ²] − ∑ᵢ μᵢ²) / n`. -/
theorem meanSqDeviance_eq_of_moments [Finite Y] {Q P : PMF Y} {B : BehaviorCharacterization Y n}
    (hμ : defaultBehavior Q B = defaultBehavior P B)
    (h2 : expectation Q (fun y => ∑ i, B.score y i ^ 2) =
      expectation P (fun y => ∑ i, B.score y i ^ 2)) :
    meanSqDeviance Q B = meanSqDeviance P B := by
  have hdiv : ∀ R : PMF Y, expectation R (fun y => (∑ i, B.score y i ^ 2) / n) =
      (n : ℝ)⁻¹ * expectation R (fun y => ∑ i, B.score y i ^ 2) := fun R => by
    rw [← expectation_const_mul]
    simp only [div_eq_inv_mul]
  rw [meanSqDeviance_eq_sub_sq, meanSqDeviance_eq_sub_sq, hdiv, hdiv, h2, hμ]

/-- **The moment features** `(B(y), ‖B(y)‖²) ∈ ℝⁿ⁺¹`: the scores followed by their sum of
squares. Anchoring them fixes the default and the second moment. -/
noncomputable def momentFeature (B : BehaviorCharacterization Y n) (y : Y) : Fin (n + 1) → ℝ :=
  Fin.snoc (B.score y) (∑ i, B.score y i ^ 2)

/-- **The moment anchor preserves the default and the mean square deviance.** A probability
vector `q` that matches the base means of the moment features has the base default and the base
mean square deviance. -/
theorem moments_of_isAnchored {P : PMF Y} {B : BehaviorCharacterization Y n} {q : Y → ℝ}
    (hq : IsProbabilityVector q)
    (ha : IsAnchored (momentFeature B) (fun i => ∑ y, (P y).toReal * momentFeature B y i) q) :
    defaultBehavior hq.toPMF B = defaultBehavior P B ∧
      meanSqDeviance hq.toPMF B = meanSqDeviance P B := by
  have hμ : defaultBehavior hq.toPMF B = defaultBehavior P B := funext fun i => by
    have h := ha (Fin.castSucc i)
    simp only [momentFeature, Fin.snoc_castSucc] at h
    simp only [defaultBehavior, expectation_eq_sum, IsProbabilityVector.toPMF_toReal, h]
  refine ⟨hμ, meanSqDeviance_eq_of_moments hμ ?_⟩
  have h := ha (Fin.last n)
  simp only [momentFeature, Fin.snoc_last] at h
  simp only [expectation_eq_sum, IsProbabilityVector.toPMF_toReal, h]

/-- **An anchored maximizer that keeps the protected diversity.** Let `P₀` have full support,
let `r` be any reward and `β > 0`. Anchor the moment features of the protected
characterization `B_U` at their base means. Some multiplier `ν` makes the anchored tilt an
anchored maximizer, and that maximizer keeps the protected default and the protected mean square
deviance. -/
theorem exists_anchoredMaximizer_preserving_meanSq (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (r : Y → ℝ) (BU : BehaviorCharacterization Y n) {β : ℝ} (hβ : 0 < β) :
    ∃ (ν : Fin (n + 1) → ℝ) (hq : IsProbabilityVector
        (anchoredTilt (fun y => (P y).toReal) r (momentFeature BU) β ν)),
      IsAnchoredMaximizer (fun y => (P y).toReal) r (momentFeature BU)
          (fun i => ∑ y, (P y).toReal * momentFeature BU y i) β
          (anchoredTilt (fun y => (P y).toReal) r (momentFeature BU) β ν) ∧
        defaultBehavior hq.toPMF BU = defaultBehavior P BU ∧
        meanSqDeviance hq.toPMF BU = meanSqDeviance P BU := by
  obtain ⟨ν, hν, hmax⟩ := exists_isAnchoredMaximizer (isProbabilityVector_pmf P)
    (pmf_toReal_pos hP) r (momentFeature BU) hβ
  exact ⟨ν, hmax.1, hmax, moments_of_isAnchored hmax.1 hν⟩

end Moments

/-! ### Anchoring the protected default does not protect the diversity -/

section MeanOnly

/-- **A protected axis with a fixed mean and a movable spread.** Three responses. The targeted
axis scores `0, 1, 1` and the protected axis scores `1/2, 0, 1`. Given the targeted score, the
protected score has mean `1/2` either way, but a spread only when the targeted score is `1`. -/
noncomputable def anchorAxes : BehaviorCharacterization (Fin 3) 2 where
  score y := ![![0, 1, 1] y, ![1 / 2, 0, 1] y]
  score_mem y i := by fin_cases i <;> fin_cases y <;> norm_num

/-- The targeted axis of `anchorAxes`. -/
noncomputable def anchorTargeted : BehaviorCharacterization (Fin 3) 1 := selectAxes anchorAxes ![0]

/-- The protected axis of `anchorAxes`. -/
noncomputable def anchorProtected : BehaviorCharacterization (Fin 3) 1 :=
  selectAxes anchorAxes ![1]

/-- The targeted scores are `0, 1, 1`. -/
theorem anchorTargeted_score (y : Fin 3) :
    anchorTargeted.score y = fun _ => (![0, 1, 1] : Fin 3 → ℝ) y := by
  funext i
  fin_cases i
  rfl

/-- The protected scores are `1/2, 0, 1`. -/
theorem anchorProtected_score (y : Fin 3) :
    anchorProtected.score y = fun _ => (![1 / 2, 0, 1] : Fin 3 → ℝ) y := by
  funext i
  fin_cases i
  rfl

/-- **The targeted reward** `1 − B_T`: it pays for the response that lacks the targeted
behavior. It never reads the protected axis. -/
noncomputable def anchorReward (y : Fin 3) : ℝ := 1 - anchorTargeted.score y 0

/-- The reward is `1, 0, 0`. -/
theorem anchorReward_eq (y : Fin 3) : anchorReward y = (![1, 0, 0] : Fin 3 → ℝ) y := by
  rw [anchorReward, anchorTargeted_score]
  fin_cases y <;> norm_num

/-- The uniform base as a vector of probabilities. -/
noncomputable def uniformThreeReal : Fin 3 → ℝ := fun y => (uniformResponses (Fin 3) y).toReal

/-- The tilt of the uniform base by the reward: masses `e^β, 1, 1` over `e^β + 2`. -/
theorem anchorTilt_eq (β : ℝ) (y : Fin 3) :
    tilt uniformThreeReal anchorReward β y =
      ![exp β / (exp β + 2), 1 / (exp β + 2), 1 / (exp β + 2)] y := by
  have he := exp_pos β
  rw [tilt_eq, tiltNorm, Fin.sum_univ_three]
  simp only [uniformThreeReal, uniformThree_toReal, anchorReward_eq]
  fin_cases y <;>
  · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero,
      mul_one, exp_zero]
    field_simp
    ring

/-- The base mean of the protected axis is `1/2`. -/
theorem anchor_base_target (i : Fin 1) :
    ∑ y, uniformThreeReal y * anchorProtected.score y i = 1 / 2 := by
  simp only [uniformThreeReal, uniformThree_toReal, Fin.sum_univ_three, anchorProtected_score]
  norm_num

/-- **The tilt meets the protected anchor.** At every strength the tilt keeps the protected mean
at its base value `1/2`. -/
theorem anchorTilt_isAnchored (β : ℝ) :
    IsAnchored anchorProtected.score (fun i => ∑ y, uniformThreeReal y * anchorProtected.score y i)
      (tilt uniformThreeReal anchorReward β) := fun i => by
  have he := exp_pos β
  rw [show (fun i => ∑ y, uniformThreeReal y * anchorProtected.score y i) i = 1 / 2 from
    anchor_base_target i, Fin.sum_univ_three]
  simp only [anchorTilt_eq, anchorProtected_score, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- The anchored score with multiplier `0` is the reward, so the anchored tilt with `ν = 0` is
the plain tilt. -/
theorem anchoredTilt_zero_multiplier (P r : Y → ℝ) (φ : Y → Fin n → ℝ) (β : ℝ) :
    anchoredTilt P r φ β 0 = tilt P r β := by
  have h : anchoredScore r φ β 0 = r := funext fun y => by simp [anchoredScore]
  rw [anchoredTilt, h]

/-- The uniform base on three responses is a probability vector with positive entries. -/
theorem uniformThreeReal_isProbabilityVector : IsProbabilityVector uniformThreeReal :=
  isProbabilityVector_pmf _

/-- The probabilities of the tilted model as a `PMF`. -/
theorem anchorTiltPMF_toReal (β : ℝ) (y : Fin 3) :
    (tiltPMF (uniformResponses (Fin 3)) anchorReward β y).toReal =
      ![exp β / (exp β + 2), 1 / (exp β + 2), 1 / (exp β + 2)] y := by
  rw [tiltPMF_toReal]
  exact anchorTilt_eq β y

/-- The base protected default is `1/2`. -/
theorem anchor_base_default :
    defaultBehavior (uniformResponses (Fin 3)) anchorProtected = fun _ => 1 / 2 :=
  funext fun i => by
    rw [defaultBehavior, expectation_eq_sum]
    exact anchor_base_target i

/-- The base protected mean square deviance is `1/6`. -/
theorem anchor_base_meanSq : meanSqDeviance (uniformResponses (Fin 3)) anchorProtected = 1 / 6 := by
  rw [meanSqDeviance_eq_sub_sq, anchor_base_default]
  simp only [expectation_eq_sum, Fin.sum_univ_three, Fin.sum_univ_one, uniformThree_toReal,
    anchorProtected_score]
  norm_num

/-- **The tilt keeps the protected default.** -/
theorem anchor_tilt_default (β : ℝ) :
    defaultBehavior (tiltPMF (uniformResponses (Fin 3)) anchorReward β) anchorProtected =
      defaultBehavior (uniformResponses (Fin 3)) anchorProtected := funext fun i => by
  rw [defaultBehavior, defaultBehavior, expectation_tiltPMF, expectation_eq_sum]
  exact anchorTilt_isAnchored β i

/-- **The protected mean square deviance at strength `β`** is `1/(2(e^β + 2))`. -/
theorem anchor_tilt_meanSq (β : ℝ) :
    meanSqDeviance (tiltPMF (uniformResponses (Fin 3)) anchorReward β) anchorProtected =
      1 / (2 * (exp β + 2)) := by
  have he := exp_pos β
  rw [meanSqDeviance_eq_sub_sq, anchor_tilt_default, anchor_base_default]
  simp only [expectation_eq_sum, Fin.sum_univ_three, Fin.sum_univ_one, anchorTiltPMF_toReal,
    anchorProtected_score, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- **Anchoring the protected default does not protect the protected diversity.** In the
three-response model, for every `β > 0`:

1. the tilt by the targeted reward is an anchored maximizer under the anchor "protected mean
   equals its base value" (and the only one, by `IsAnchoredMaximizer.eq_anchoredTilt`);
2. its protected default is the base default;
3. its protected mean square deviance is `1/(2(e^β + 2))`, strictly below the base value `1/6`;
4. as `β → ∞` the protected mean square deviance tends to `0`. -/
theorem anchoring_mean_not_diversity {β : ℝ} (hβ : 0 < β) :
    IsAnchoredMaximizer uniformThreeReal anchorReward anchorProtected.score
        (fun i => ∑ y, uniformThreeReal y * anchorProtected.score y i) β
        (tilt uniformThreeReal anchorReward β) ∧
      defaultBehavior (tiltPMF (uniformResponses (Fin 3)) anchorReward β) anchorProtected =
        defaultBehavior (uniformResponses (Fin 3)) anchorProtected ∧
      meanSqDeviance (tiltPMF (uniformResponses (Fin 3)) anchorReward β) anchorProtected =
        1 / (2 * (exp β + 2)) ∧
      1 / (2 * (exp β + 2)) < meanSqDeviance (uniformResponses (Fin 3)) anchorProtected ∧
      Tendsto (fun s => meanSqDeviance (tiltPMF (uniformResponses (Fin 3)) anchorReward s)
        anchorProtected) atTop (𝓝 0) := by
  have hmax : IsAnchoredMaximizer uniformThreeReal anchorReward anchorProtected.score
      (fun i => ∑ y, uniformThreeReal y * anchorProtected.score y i) β
      (tilt uniformThreeReal anchorReward β) := by
    rw [← anchoredTilt_zero_multiplier (φ := anchorProtected.score)]
    refine anchoredTilt_isAnchoredMaximizer uniformThreeReal_isProbabilityVector
      (fun y => pmf_toReal_pos uniformThree_ne_zero y) _ _ _ hβ 0 ?_
    rw [anchoredTilt_zero_multiplier]
    exact anchorTilt_isAnchored β
  have hlt : 1 / (2 * (exp β + 2)) < meanSqDeviance (uniformResponses (Fin 3)) anchorProtected := by
    have h1 : 1 < exp β := by linarith [Real.add_one_lt_exp hβ.ne']
    rw [anchor_base_meanSq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlim : Tendsto (fun s : ℝ => 1 / (2 * (exp s + 2))) atTop (𝓝 0) := by
    have h := ((tendsto_exp_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).const_mul_atTop
      two_pos).inv_tendsto_atTop
    exact h.congr fun s => by rw [Pi.inv_apply, one_div]
  refine ⟨hmax, anchor_tilt_default β, anchor_tilt_meanSq β, hlt, ?_⟩
  simpa only [anchor_tilt_meanSq] using hlim

/-- **The protected axis is mean independent of the targeted axis.** Given either targeted
score, the protected score has mean `1/2`. -/
theorem anchorProtected_meanIndependent (i : Fin 1) :
    MeanIndependent (uniformResponses (Fin 3)) (fun y => anchorProtected.score y i)
      anchorTargeted.score := fun h => by
  rw [covariance_eq_sub]
  simp only [expectation_eq_sum, Fin.sum_univ_three, uniformThree_toReal, anchorProtected_score,
    anchorTargeted_score, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Every targeted reward keeps the protected default** in this model
(`defaultBehavior_tilt_fixed_iff`). -/
theorem anchor_default_fixed (g : (Fin 1 → ℝ) → ℝ) (β : ℝ) :
    defaultBehavior (tiltPMF (uniformResponses (Fin 3)) (fun y => g (anchorTargeted.score y)) β)
      anchorProtected = defaultBehavior (uniformResponses (Fin 3)) anchorProtected :=
  (defaultBehavior_tilt_fixed_iff _ _).2 anchorProtected_meanIndependent g β

/-- **Mean independence is weaker than independence.** The protected axis is not independent of
the targeted axis: independence would keep the protected mean square deviance at `1/6`
(`meanSqDeviance_tilt_of_independent`), but at `β = 1` it is below `1/6`. -/
theorem anchorAxes_not_independent :
    ¬ BehaviorIndependent (uniformResponses (Fin 3)) anchorProtected.score
      anchorTargeted.score := fun h => by
  have hfix := meanSqDeviance_tilt_of_independent (uniformResponses (Fin 3)) h
    (fun v => 1 - v 0) 1
  change meanSqDeviance (tiltPMF _ anchorReward 1) _ = _ at hfix
  have hlt := (anchoring_mean_not_diversity one_pos).2.2
  rw [← hlt.1, hfix] at hlt
  exact lt_irrefl _ hlt.2.1

/-- The augmented moment features `(1, B_U, B_U²)` of the three responses. -/
theorem anchor_augmented_moment (y : Fin 3) :
    augmentedFeature (momentFeature anchorProtected) y 0 = 1 ∧
      augmentedFeature (momentFeature anchorProtected) y 1 = (![1 / 2, 0, 1] : Fin 3 → ℝ) y ∧
      augmentedFeature (momentFeature anchorProtected) y 2 =
        (![1 / 2, 0, 1] : Fin 3 → ℝ) y ^ 2 := by
  refine ⟨rfl, rfl, ?_⟩
  change ∑ i, anchorProtected.score y i ^ 2 = _
  rw [Fin.sum_univ_one, anchorProtected_score]

/-- The augmented moment features are linearly independent: the protected scores `1/2, 0, 1`
are distinct, so `(1, u, u²)` at these three values form an invertible Vandermonde matrix. -/
theorem anchor_moment_linearIndependent :
    LinearIndependent ℝ (augmentedFeature (momentFeature anchorProtected)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  have h2 := congrFun hw 2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    (anchor_augmented_moment _).1, (anchor_augmented_moment _).2.1,
    (anchor_augmented_moment _).2.2, Pi.zero_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  intro y
  fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith

/-- **The price of anchoring two moments.** In the three-response model, every maximizer anchored
to the base means of the moment features `(B_U, B_U²)` is the base itself, at every `β`. The
targeted behavior cannot move at all. -/
theorem anchor_moments_freeze {β : ℝ} {Q : Fin 3 → ℝ}
    (hQ : IsAnchoredMaximizer uniformThreeReal anchorReward (momentFeature anchorProtected)
      (fun i => ∑ y, uniformThreeReal y * momentFeature anchorProtected y i) β Q) :
    Q = uniformThreeReal :=
  anchoredMaximizer_eq_base anchor_moment_linearIndependent uniformThreeReal_isProbabilityVector hQ

/-- **Sanity check for `exists_anchoredMaximizer_preserving_meanSq`.** Its hypotheses hold for
the three-response model at `β = 1`: the uniform base has full support. The moment-anchored
maximizer keeps the protected mean square deviance at `1/6`. -/
theorem anchor_moments_sanity :
    ∃ (ν : Fin 2 → ℝ) (hq : IsProbabilityVector (anchoredTilt uniformThreeReal anchorReward
        (momentFeature anchorProtected) 1 ν)),
      meanSqDeviance hq.toPMF anchorProtected = 1 / 6 := by
  obtain ⟨ν, hq, -, -, hsq⟩ := exists_anchoredMaximizer_preserving_meanSq
    (uniformResponses (Fin 3)) uniformThree_ne_zero anchorReward anchorProtected one_pos
  exact ⟨ν, hq, hsq.trans anchor_base_meanSq⟩

end MeanOnly

end LeanInterp.Bridges
