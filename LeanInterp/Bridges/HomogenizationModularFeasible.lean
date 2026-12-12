import LeanInterp.Bridges.HomogenizationModularExamples
import LeanInterp.BehaviorDynamics.Pinsker

/-!
# Bridge: when modular homogenization is possible, and per-axis budgets (Section 8)

`HomogenizationModular.lean` asks when a targeted reward keeps the whole protected law fixed.
Here we ask a weaker question about the large-strength limit: can some reward homogenize the
targeted axes `B_T` while the protected axes `B_U` stay diverse?

* `modular_limit_iff`: for a reward `r` with maximum `M`, the targeted mean square deviance tends
  to `0` and the protected one does not exactly when `B_T` is constant on `{r = M}` and `B_U` is
  not.
* `exists_modular_reward_iff`, `exists_targeted_modular_reward`: **feasibility.** Some reward does
  this exactly when two responses share a targeted vector and differ on the protected one, that
  is when `B_U` is not a function of `B_T` on the support. A reward of the targeted behavior alone
  then suffices.
* `squareAxes_affinelyIndependent`, `squareAxes_no_modular_reward`: **affine independence of the
  axes is not enough.** Targeted scores `0, 1/2, 1` and protected scores their squares: the axes
  are affinely independent, yet no reward homogenizes the targeted axis and keeps the protected
  one diverse.

Per-axis budgets for the protected diversity:

* `hasDerivAt_axisVariance_tilt`: the variance of axis `i` moves at rate
  `Cov_β((B_i − μ_i)², r)`.
* `abs_axisVariance_sub_le_tv`, `abs_axisVariance_sub_le_sqrt_kl`: any two models have axis
  variances within `3 TV` of each other, so within `3 √(KL/2)` by Pinsker's inequality.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization

variable {Y : Type*} [Fintype Y] {n nT nU : ℕ}

/-! ### When is modular homogenization possible in the limit? -/

section Feasible

variable (P : PMF Y) (hP : ∀ y, P y ≠ 0) (BT : BehaviorCharacterization Y nT)
  (BU : BehaviorCharacterization Y nU)
include hP

/-- **The modular limit.** For a full-support base and a reward `r` with attained maximum `M`, the
targeted mean square deviance tends to `0` while the protected one does not exactly when `B_T`
is constant on the maximizers and `B_U` is not. Both characterizations need an axis. -/
theorem modular_limit_iff {r : Y → ℝ} {M : ℝ} (hM : ∀ y, r y ≤ M) (hA : ∃ y, r y = M)
    (hT : 0 < nT) (hU : 0 < nU) :
    (Tendsto (fun β => meanSqDeviance (tiltPMF P r β) BT) atTop (𝓝 0) ∧
        ¬ Tendsto (fun β => meanSqDeviance (tiltPMF P r β) BU) atTop (𝓝 0)) ↔
      (∀ y z, r y = M → r z = M → BT.score y = BT.score z) ∧
        ∃ y z, r y = M ∧ r z = M ∧ BU.score y ≠ BU.score z := by
  rw [tendsto_meanSqDeviance_tilt_atTop_zero_iff P hP hM hA BT hT,
    tendsto_meanSqDeviance_tilt_atTop_zero_iff P hP hM hA BU hU]
  push Not
  rfl

/-- **Feasibility of modular homogenization.** Some reward on the responses makes the targeted
mean square deviance tend to `0` and keeps the protected one away from `0` exactly when two
responses share a targeted vector and differ on the protected one. -/
theorem exists_modular_reward_iff [Nonempty Y] (hT : 0 < nT) (hU : 0 < nU) :
    (∃ r : Y → ℝ, Tendsto (fun β => meanSqDeviance (tiltPMF P r β) BT) atTop (𝓝 0) ∧
        ¬ Tendsto (fun β => meanSqDeviance (tiltPMF P r β) BU) atTop (𝓝 0)) ↔
      ∃ y z, BT.score y = BT.score z ∧ BU.score y ≠ BU.score z := by
  classical
  constructor
  · rintro ⟨r, hlim⟩
    obtain ⟨y₀, hy₀⟩ := Finite.exists_max r
    obtain ⟨hTconst, y, z, hy, hz, hne⟩ :=
      (modular_limit_iff P hP BT BU hy₀ ⟨y₀, rfl⟩ hT hU).1 hlim
    exact ⟨y, z, hTconst y z hy hz, hne⟩
  · rintro ⟨y, z, hyz, hne⟩
    refine ⟨fun w => if BT.score w = BT.score y then 1 else 0, ?_⟩
    refine (modular_limit_iff P hP BT BU (M := 1) (fun w => by split_ifs <;> norm_num)
      ⟨y, by simp⟩ hT hU).2 ⟨fun a b ha hb => ?_, y, z, by simp, by simp [← hyz], hne⟩
    have ha' : BT.score a = BT.score y := by by_contra h; simp [h] at ha
    have hb' : BT.score b = BT.score y := by by_contra h; simp [h] at hb
    rw [ha', hb']

/-- **A reward of the targeted behavior suffices.** If two responses share a targeted vector and
differ on the protected one, the reward "targeted vector equals that shared vector" homogenizes
the targeted axes in the limit and keeps the protected axes diverse. -/
theorem exists_targeted_modular_reward (hT : 0 < nT) (hU : 0 < nU) {y z : Y}
    (hyz : BT.score y = BT.score z) (hne : BU.score y ≠ BU.score z) :
    ∃ g : (Fin nT → ℝ) → ℝ,
      Tendsto (fun β => meanSqDeviance (tiltPMF P (fun w => g (BT.score w)) β) BT) atTop
          (𝓝 0) ∧
        ¬ Tendsto (fun β => meanSqDeviance (tiltPMF P (fun w => g (BT.score w)) β) BU) atTop
          (𝓝 0) := by
  classical
  refine ⟨fun v => if v = BT.score y then 1 else 0, ?_⟩
  refine (modular_limit_iff P hP BT BU (M := 1) (fun w => by dsimp only; split_ifs <;> norm_num)
    ⟨y, by simp⟩ hT hU).2 ⟨fun a b ha hb => ?_, y, z, by simp, by simp [← hyz], hne⟩
  have ha' : BT.score a = BT.score y := by by_contra h; simp [h] at ha
  have hb' : BT.score b = BT.score y := by by_contra h; simp [h] at hb
  rw [ha', hb']

end Feasible

/-- **Sanity check for `exists_targeted_modular_reward`.** For the two independent bits, the
pairs `(1, 0)` and `(1, 1)` share the targeted bit and differ on the protected one, so a reward
of the targeted bit homogenizes the targeted axis and keeps the protected axis diverse. -/
theorem pairBits_targeted_modular_reward :
    ∃ g : (Fin 1 → ℝ) → ℝ,
      Tendsto (fun β => meanSqDeviance (tiltPMF (uniformResponses (Fin 2 × Fin 2))
        (fun w => g (targetedBit.score w)) β) targetedBit) atTop (𝓝 0) ∧
      ¬ Tendsto (fun β => meanSqDeviance (tiltPMF (uniformResponses (Fin 2 × Fin 2))
        (fun w => g (targetedBit.score w)) β) protectedBit) atTop (𝓝 0) := by
  refine exists_targeted_modular_reward _ uniformPairs_ne_zero targetedBit protectedBit one_pos
    one_pos (y := (1, 0)) (z := (1, 1)) (by rw [targetedBit_score, targetedBit_score]) ?_
  rw [protectedBit_score, protectedBit_score]
  intro h
  have := congrFun h 0
  norm_num [bitScore] at this

/-! ### Affine independence does not make modular homogenization possible -/

section Square

/-- **A protected axis that is the square of the targeted one.** Three responses score
`(0, 0)`, `(1/2, 1/4)` and `(1, 1)`: axis `0` is targeted and axis `1` is its square. -/
noncomputable def squareAxes : BehaviorCharacterization (Fin 3) 2 where
  score y := ![![0, 1 / 2, 1] y, ![0, 1 / 4, 1] y]
  score_mem y i := by fin_cases i <;> fin_cases y <;> norm_num

/-- **The two axes are affinely independent** on all three responses: `1`, `b` and `b²` at
`b = 0, 1/2, 1` are linearly independent. -/
theorem squareAxes_affinelyIndependent : AffinelyIndependentAxes Set.univ squareAxes := by
  rw [AffinelyIndependentAxes, Fintype.linearIndependent_iff]
  intro g hg
  have hpt : ∀ y : Fin 3, g 0 + ∑ j : Fin 2, g j.succ * squareAxes.score y j = 0 := fun y => by
    rw [← affineFamily_sum_apply Set.univ squareAxes g ⟨y, Set.mem_univ y⟩, hg]
    rfl
  have h0 := hpt 0
  have h1 := hpt 1
  have h2 := hpt 2
  simp only [Fin.sum_univ_two, squareAxes, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  simp only [show (Fin.succ (0 : Fin 2) : Fin (2 + 1)) = 1 from rfl,
    show (Fin.succ (1 : Fin 2) : Fin (2 + 1)) = 2 from rfl] at h0 h1 h2
  have e0 : g 0 = 0 := by linarith
  have e1 : g 1 = 0 := by linarith
  have e2 : g 2 = 0 := by linarith
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- The targeted axis of `squareAxes`. -/
noncomputable def squareTargeted : BehaviorCharacterization (Fin 3) 1 := selectAxes squareAxes ![0]

/-- The protected axis of `squareAxes`. -/
noncomputable def squareProtected : BehaviorCharacterization (Fin 3) 1 :=
  selectAxes squareAxes ![1]

/-- **No reward homogenizes the targeted axis and spares the protected one.** Under the uniform
base, for every reward `r` on the three responses, it is not the case that the targeted mean
square deviance tends to `0` while the protected one does not. The protected score is a function
of the targeted score, so no two responses share a targeted score and differ on the protected
one. This holds although the axes are affinely independent. -/
theorem squareAxes_no_modular_reward :
    ¬ ∃ r : Fin 3 → ℝ,
      Tendsto (fun β => meanSqDeviance (tiltPMF (uniformResponses (Fin 3)) r β) squareTargeted)
          atTop (𝓝 0) ∧
        ¬ Tendsto (fun β => meanSqDeviance (tiltPMF (uniformResponses (Fin 3)) r β)
          squareProtected) atTop (𝓝 0) := by
  rw [exists_modular_reward_iff _ uniformThree_ne_zero squareTargeted squareProtected one_pos
    one_pos]
  rintro ⟨y, z, hyz, hne⟩
  apply hne
  have h := congrFun hyz 0
  funext i
  fin_cases i
  fin_cases y <;> fin_cases z <;>
    first | rfl | (exfalso; revert h; norm_num [squareTargeted, selectAxes, squareAxes])

end Square

/-! ### A per-axis budget for the protected diversity -/

section AxisBudget

omit [Fintype Y] in
/-- The mean square deviance of the one-axis characterization `selectAxes B ![i]` is the variance
of axis `i`. -/
theorem meanSqDeviance_selectAxes_single [Finite Y] (Q : PMF Y)
    (B : BehaviorCharacterization Y n) (i : Fin n) :
    meanSqDeviance Q (selectAxes B ![i]) = axisVariance Q B i := by
  rw [meanSqDeviance_eq_avg_axisVariance Q _ one_pos, Fin.sum_univ_one, Nat.cast_one, div_one]
  rfl

/-- **The response of one axis variance.** Under the tilt by any reward `r`, the variance of
axis `i` has derivative `Cov_β((B_i − μ_i(P_β))², r)`. -/
theorem hasDerivAt_axisVariance_tilt (P : PMF Y) (r : Y → ℝ) (B : BehaviorCharacterization Y n)
    (i : Fin n) (β : ℝ) :
    HasDerivAt (fun s => axisVariance (tiltPMF P r s) B i)
      (covariance (tiltPMF P r β)
        (fun y => (B.score y i - defaultBehavior (tiltPMF P r β) B i) ^ 2) r) β := by
  have h := hasDerivAt_meanSqDeviance_tilt_sumSq P r (selectAxes B ![i]) β
  simp only [meanSqDeviance_selectAxes_single, Fin.sum_univ_one, Nat.cast_one, div_one] at h
  exact h

omit [Fintype Y] in
/-- An axis variance is the second moment minus the squared default. -/
theorem axisVariance_eq_sub [Finite Y] (Q : PMF Y) (B : BehaviorCharacterization Y n)
    (i : Fin n) :
    axisVariance Q B i = expectation Q (fun y => B.score y i ^ 2) - defaultBehavior Q B i ^ 2 := by
  rw [axisVariance, expectation_sq_sub, defaultBehavior]
  ring

/-- **Axis variances move by at most three times the total variation.** For any two models `Q`
and `P` and any axis `i`, `|Var_Q(B_i) − Var_P(B_i)| ≤ 3 TV(Q, P)`. -/
theorem abs_axisVariance_sub_le_tv (Q P : PMF Y) (B : BehaviorCharacterization Y n)
    (i : Fin n) :
    |axisVariance Q B i - axisVariance P B i| ≤
      3 * totalVariationDist (fun y => (Q y).toReal) (fun y => (P y).toReal) := by
  have hq := isProbabilityVector_pmf Q
  have hp := isProbabilityVector_pmf P
  set tv := totalVariationDist (fun y => (Q y).toReal) (fun y => (P y).toReal)
  have h0 := fun y => (B.score_mem y i).1
  have h1 := fun y => (B.score_mem y i).2
  have hsq : |expectation Q (fun y => B.score y i ^ 2) -
      expectation P (fun y => B.score y i ^ 2)| ≤ tv := by
    simp only [expectation_eq_sum]
    exact abs_expect_sub_le_tv hp hq (fun y => sq_nonneg _)
      (fun y => pow_le_one₀ (h0 y) (h1 y))
  have hmean : |defaultBehavior Q B i - defaultBehavior P B i| ≤ tv := by
    simp only [defaultBehavior, expectation_eq_sum]
    exact abs_expect_sub_le_tv hp hq h0 h1
  have hsum : |defaultBehavior Q B i + defaultBehavior P B i| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(defaultBehavior_mem_Icc Q B i).1, (defaultBehavior_mem_Icc Q B i).2,
      (defaultBehavior_mem_Icc P B i).1, (defaultBehavior_mem_Icc P B i).2]
  have hdiff : |defaultBehavior Q B i ^ 2 - defaultBehavior P B i ^ 2| ≤ 2 * tv := by
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul hsum hmean (abs_nonneg _) (by norm_num)
  rw [axisVariance_eq_sub, axisVariance_eq_sub]
  calc |expectation Q (fun y => B.score y i ^ 2) - defaultBehavior Q B i ^ 2 -
        (expectation P (fun y => B.score y i ^ 2) - defaultBehavior P B i ^ 2)|
      = |(expectation Q (fun y => B.score y i ^ 2) - expectation P (fun y => B.score y i ^ 2)) -
          (defaultBehavior Q B i ^ 2 - defaultBehavior P B i ^ 2)| := by ring_nf
    _ ≤ tv + 2 * tv := (abs_sub _ _).trans (add_le_add hsq hdiff)
    _ = 3 * tv := by ring

/-- **A KL budget for each protected axis variance.** For a full-support base `P` and any model
`Q`, `|Var_Q(B_i) − Var_P(B_i)| ≤ 3 √(KL(Q ‖ P)/2)`, by Pinsker's inequality. -/
theorem abs_axisVariance_sub_le_sqrt_kl (Q P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) (i : Fin n) :
    |axisVariance Q B i - axisVariance P B i| ≤
      3 * √(klDiv (fun y => (Q y).toReal) (fun y => (P y).toReal) / 2) := by
  refine (abs_axisVariance_sub_le_tv Q P B i).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hpin := pinsker_finite (isProbabilityVector_pmf P) (isProbabilityVector_pmf Q)
    (pmf_toReal_pos hP)
  have habs := Real.abs_le_sqrt (x := totalVariationDist (fun y => (Q y).toReal)
    (fun y => (P y).toReal)) (y := klDiv (fun y => (Q y).toReal) (fun y => (P y).toReal) / 2)
    (by linarith)
  rwa [abs_of_nonneg (totalVariationDist_nonneg _ _)] at habs

end AxisBudget

end LeanInterp.Bridges
