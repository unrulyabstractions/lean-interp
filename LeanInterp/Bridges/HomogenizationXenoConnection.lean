import LeanInterp.Bridges.HomogenizationTilt

/-!
# Bridge: the two definitions of xeno-reproduction (Rios-Sialer, Appendix A, Eqs. A.1 to A.8)

Appendix A of the homogenization paper defines xeno-reproduction twice.

* **Distribution level** (Eq. A.6). Draw an intervention `w` from a pool with probability
  `π(w) ∝ exp(τ ρ_χ(w))`. The score is `ρ_χ = λ_b ρ_b + λ_s ρ_s + λ_d ρ_d + λ_c γ_c`
  (Eq. A.5) with tunable weights `λ`. The **balance** `ρ_b` (Eq. A.1) is the entropy of the
  profile of the new default. The **disruption** `ρ_s` (Eq. A.2) is how far the default moves
  from the base default. The **divergence** `ρ_d` (Eq. A.3) combines the mean and the variance
  of the deviance from the new default. The **constraint** `γ_c` (Eq. A.4) rewards or penalizes
  chosen axes.
* **Trajectory level** (Eq. A.8). Reweight the base model:
  `P(y | x, w) ∝ P(y | x, w₀) exp(β r_χ(y))`, where the stray reward `r_χ` (Eq. A.7) is the
  deviance of `y` from the base default behavior. In Lean the stray reward is
  `localDeviance P B`, the deviance from the default of the base model `P`.

The paper calls `τ` and `β` temperatures. Both multiply the score, so a larger value gives a
sharper tilt. `RLForLLM` uses the reciprocal `1 / τ` as its KL strength.

We prove how the two definitions are connected.

1. **One variational principle.** For any prior with full support, the tilt
   `prior · exp(T · score) / Z` is the unique maximizer of `E_q[score] − (1/T) KL(q ‖ prior)`
   (`tilt_isUniqueMaximizer`). Eq. A.6 is the instance with a uniform prior
   (`poolPolicy_isUniqueMaximizer_of_tilt`). Eq. A.8 is the instance with the base model as
   prior (`trajectoryTilt_isUniqueMaximizer`).
2. **Embedding.** Make one intervention per trajectory: the point intervention that always
   outputs that trajectory. Its disruption score `ρ_s` is exactly the stray reward of the
   trajectory (`disruptionScore_pointIntervention`). The two-stage draw (intervention, then
   trajectory) of the distribution-level tilt with the base prior is the trajectory-level tilt
   (`trajectory_eq_pointPool`). On this pool only the disruption term counts. The other change
   is the prior. A uniform prior gives the same law exactly when the base model is uniform
   (`tilt_eq_poolPolicy_iff`). Otherwise we absorb the base prior into the extra score
   `(1/τ) log P(y | x, w₀)` (`poolPolicy_add_log_prior`).
3. **Score link.** For any reweighting `Q` of the base model, the disruption score is at most
   the mean stray reward under `Q`: `ρ_s(Q) ≤ E_Q[r_χ]` (`disruptionScore_le_meanStray`). This
   is Jensen's inequality for the norm of Eq. 8. The bound `ρ_s ≤ C · E_Q[r_χ]` holds with
   `C = 1`, because the disruption score and the deviance use the same norm. A strict example
   and the failure of monotonicity in `β` are in `HomogenizationXenoExample.lean`.
4. **Divergence.** The deviance from the reoriented default is at most the stray reward plus
   the disruption, so at most twice the mean stray reward (`expectedDeviance_le_two_meanStray`).
   In mean square there is an exact identity: `E_Q[∂_Q²] = E_Q[r_χ²] − ρ_s(Q)²`
   (`meanSq_reoriented_eq`). It fixes the second moment of the deviance in `ρ_d`. The variance
   also needs `E_Q[∂_Q]²`, which we only bound.

We find no clean relation between the tilt and the balance score `ρ_b`. The balance depends on
the profile of the new default. The tilt moves that profile in no fixed direction. We do not
formalize it here.
-/

namespace LeanInterp.Bridges

open Finset Real LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM

/-! ### 1. One variational principle for both levels -/

section Variational

variable {Y : Type*} [Fintype Y]

/-- **The xeno-reproduction objective** `E_q[score] − (1/T) KL(q ‖ prior)`. A distribution `q`
earns its mean score and pays a KL penalty for leaving the prior. The strength `T` sets the
trade-off: `τ` at the distribution level (Eq. A.6), `β` at the trajectory level (Eq. A.8). A
larger `T` makes the penalty weaker. It is `RLForLLM.klRegularizedObjective` with the KL
strength `1 / T`. -/
noncomputable def xenoObjective (prior score : Y → ℝ) (T : ℝ) (q : Y → ℝ) : ℝ :=
  klRegularizedObjective prior score T⁻¹ q

/-- The objective written out. -/
theorem xenoObjective_eq (prior score : Y → ℝ) (T : ℝ) (q : Y → ℝ) :
    xenoObjective prior score T q = ∑ y, q y * score y - T⁻¹ * klDiv q prior :=
  rfl

/-- The tilt attains the value `(1/T) log Z`, with `Z` the partition function. -/
theorem xenoObjective_tilt {P : Y → ℝ} (hP : IsProbabilityVector P) (hpos : ∀ y, 0 < P y)
    (score : Y → ℝ) {T : ℝ} (hT : 0 < T) :
    xenoObjective P score T (tilt P score T) = T⁻¹ * log (partitionFunction P score T⁻¹) :=
  klRegularizedObjective_gibbsPolicy hP hpos (inv_pos.2 hT)

/-- **One variational principle for both formulations.** Let the prior `P` be a distribution
with full support on a finite set, let `score` be any real function and let `T > 0`. Then the
tilt `P · exp(T · score) / Z` is a distribution, it maximizes the xeno-reproduction objective
`E_q[score] − (1/T) KL(q ‖ P)` over all distributions `q`, and it is the only maximizer. -/
theorem tilt_isUniqueMaximizer {P : Y → ℝ} (hP : IsProbabilityVector P) (hpos : ∀ y, 0 < P y)
    (score : Y → ℝ) {T : ℝ} (hT : 0 < T) :
    IsProbabilityVector (tilt P score T) ∧
    (∀ q, IsProbabilityVector q →
      xenoObjective P score T q ≤ xenoObjective P score T (tilt P score T)) ∧
    ∀ q, IsProbabilityVector q →
      (xenoObjective P score T q = xenoObjective P score T (tilt P score T) ↔
        q = tilt P score T) := by
  have hβ : 0 < T⁻¹ := inv_pos.2 hT
  rw [xenoObjective_tilt hP hpos score hT]
  exact ⟨tilt_isProbabilityVector hP score T, fun q hq => klRegularizedObjective_le hP hpos hβ hq,
    fun q hq => klRegularizedObjective_eq_max_iff hP hpos hβ hq⟩

/-- **Eq. A.6 as a corollary.** With the uniform prior on a pool of interventions, score `ρ_χ`
and temperature `τ`, the variational principle gives back `poolPolicy_isUniqueMaximizer`:
the policy `π(w) ∝ exp(τ ρ_χ(w))` is the unique maximizer of `E_q[ρ_χ] − (1/τ) KL(q ‖ uniform)`
with maximum `(1/τ) log Z`. -/
theorem poolPolicy_isUniqueMaximizer_of_tilt {W : Type*} [Fintype W] [Nonempty W] (ρ : W → ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    (∀ q, IsProbabilityVector q →
      klRegularizedObjective (uniformVector W) ρ τ⁻¹ q ≤
        τ⁻¹ * log (partitionFunction (uniformVector W) ρ τ⁻¹)) ∧
    ∀ q, IsProbabilityVector q →
      (klRegularizedObjective (uniformVector W) ρ τ⁻¹ q =
          τ⁻¹ * log (partitionFunction (uniformVector W) ρ τ⁻¹) ↔
        q = poolPolicy ρ τ) := by
  have href := uniformVector_isProbabilityVector (A := W)
  have hpos := fun w => uniformVector_pos (A := W) w
  obtain ⟨-, hle, hiff⟩ := tilt_isUniqueMaximizer href hpos ρ hτ
  rw [xenoObjective_tilt href hpos ρ hτ] at hle hiff
  rw [tilt_uniform_eq_poolPolicy] at hiff
  exact ⟨hle, hiff⟩

variable {n : ℕ}

/-- **Eq. A.8 as a corollary.** Let the base model `P` have full support, and let `β > 0`. The
trajectory-level reweighting `P(y) exp(β r_χ(y)) / Z`, with the stray reward `r_χ` of Eq. A.7,
is the unique maximizer of `E_q[r_χ] − (1/β) KL(q ‖ P)`. -/
theorem trajectoryTilt_isUniqueMaximizer (P : PMF Y) (hP : ∀ y, P y ≠ 0)
    (B : BehaviorCharacterization Y n) {β : ℝ} (hβ : 0 < β) :
    let base : Y → ℝ := fun y => (P y).toReal
    (∀ q, IsProbabilityVector q →
      xenoObjective base (localDeviance P B) β q ≤
        xenoObjective base (localDeviance P B) β (tilt base (localDeviance P B) β)) ∧
    ∀ q, IsProbabilityVector q →
      (xenoObjective base (localDeviance P B) β q =
          xenoObjective base (localDeviance P B) β (tilt base (localDeviance P B) β) ↔
        q = tilt base (localDeviance P B) β) := by
  intro base
  have hpos : ∀ y, 0 < base y := fun y =>
    ENNReal.toReal_pos (hP y) (P.apply_ne_top y)
  exact (tilt_isUniqueMaximizer (isProbabilityVector_pmf P) hpos _ hβ).2

/-- The tilted `PMF` of `HomogenizationTilt` has the tilt as its vector of probabilities. -/
theorem tiltPMF_toReal (P : PMF Y) (r : Y → ℝ) (t : ℝ) (y : Y) :
    (tiltPMF P r t y).toReal = tilt (fun y => (P y).toReal) r t y :=
  IsProbabilityVector.toPMF_toReal _ y

end Variational

/-! ### 2. Trajectory level as distribution level on point interventions -/

section Embedding

variable {Y : Type*} {n : ℕ}

/-- **The point intervention** at a trajectory `y`: the intervened model that always outputs
`y`. We take one point intervention per trajectory. The trajectory-level formulation then
becomes a search over this pool. -/
noncomputable def pointIntervention (y : Y) : PMF Y := PMF.pure y

/-- **Disruption score** `ρ_s(w) = ‖⟨B⟩(w) − ⟨B⟩(w₀)‖_θ` (Eq. A.2). Here `P` is the base model
`w₀`, `Q` the intervened model `w`, and the norm is the dimension-normalized norm of Eq. 8. -/
noncomputable def disruptionScore [Finite Y] (P Q : PMF Y) (B : BehaviorCharacterization Y n) : ℝ :=
  rms fun i => defaultBehavior Q B i - defaultBehavior P B i

/-- The disruption score is nonnegative. -/
theorem disruptionScore_nonneg [Finite Y] (P Q : PMF Y) (B : BehaviorCharacterization Y n) :
    0 ≤ disruptionScore P Q B :=
  rms_nonneg _

/-- The disruption score of the unintervened model is zero. -/
theorem disruptionScore_self [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n) :
    disruptionScore P P B = 0 := by
  simp [disruptionScore, rms]

/-- An expectation under a point mass is the value at the point. -/
theorem expectation_pure [Finite Y] (y : Y) (f : Y → ℝ) : expectation (PMF.pure y) f = f y := by
  have := Fintype.ofFinite Y
  classical
  rw [expectation_eq_sum, Fintype.sum_eq_single y fun i hi => by simp [PMF.pure_apply, hi]]
  simp

/-- The default behavior of a point intervention is the score of its trajectory. -/
theorem defaultBehavior_pointIntervention [Finite Y] (B : BehaviorCharacterization Y n) (y : Y) :
    defaultBehavior (pointIntervention y) B = B.score y := by
  have := Fintype.ofFinite Y
  funext i
  exact expectation_pure y _

/-- **On point interventions, disruption is the stray reward.** The disruption score (Eq. A.2)
of the point intervention at `y` is the deviance of `y` from the base default, which is the
stray reward `r_χ(y)` of Eq. A.7. -/
theorem disruptionScore_pointIntervention [Finite Y] (P : PMF Y) (B : BehaviorCharacterization Y n)
    (y : Y) : disruptionScore P (pointIntervention y) B = localDeviance P B y := by
  have := Fintype.ofFinite Y
  rw [disruptionScore, defaultBehavior_pointIntervention]
  rfl

/-- **A point intervention has no divergence.** Its only trajectory sits on its own default, so
its expected deviance (the `E[∂]` part of Eq. A.3) is zero. -/
theorem expectedDeviance_pointIntervention [Finite Y] (B : BehaviorCharacterization Y n) (y : Y) :
    expectedDeviance (pointIntervention y) B = 0 := by
  have := Fintype.ofFinite Y
  rw [expectedDeviance, pointIntervention, expectation_pure, localDeviance,
    ← pointIntervention, defaultBehavior_pointIntervention]
  simp [deviance, orientation, rms]

/-- **Embedding of the trajectory level into the distribution level.** Take the pool of point
interventions, one per trajectory. Score each by its disruption `ρ_s`, which is its stray
reward. Run Eq. A.6 with its uniform prior replaced by the base model, at strength `β`. Then
draw a trajectory from the chosen intervention. The resulting law of trajectories is the
trajectory-level xeno-reproduction of Eq. A.8. -/
theorem trajectory_eq_pointPool [Fintype Y] (P : PMF Y) (B : BehaviorCharacterization Y n) (β : ℝ) :
    (tiltPMF P (fun y => disruptionScore P (pointIntervention y) B) β).bind pointIntervention =
      tiltPMF P (localDeviance P B) β := by
  simp only [disruptionScore_pointIntervention]
  exact PMF.bind_pure _

/-- **The base prior as an extra score.** The uniform pool policy of Eq. A.6, run with the score
`r(y) + (1/τ) log P(y)`, equals the tilt of a full-support base model `P` by `r`. Only the
positivity of `P` is used. So the base-model prior of Eq. A.8 is a uniform prior plus the score
term `(1/τ) log P(y | x, w₀)`. -/
theorem poolPolicy_add_log_prior [Fintype Y] {P : Y → ℝ} (hpos : ∀ y, 0 < P y)
    (r : Y → ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    poolPolicy (fun y => r y + τ⁻¹ * log (P y)) τ = tilt P r τ := by
  have hexp : ∀ y, exp (τ * (r y + τ⁻¹ * log (P y))) = P y * exp (τ * r y) := fun y => by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hτ, one_mul, exp_add, exp_log (hpos y), mul_comm]
  funext y
  simp only [poolPolicy, hexp, tilt_eq, tiltNorm]

/-- **On point interventions, the prior is the only difference.** For a base model `P` (any
distribution), the
trajectory-level tilt of `P` by a reward `r` equals the uniform pool policy with the same score
and strength exactly when `P` is uniform. Proof idea: equal laws force `P` to be a constant
`c`, and summing to one forces `c = 1 / |Y|`. -/
theorem tilt_eq_poolPolicy_iff [Fintype Y]
    {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (τ : ℝ) :
    tilt P r τ = poolPolicy r τ ↔ P = uniformVector Y := by
  have : Nonempty Y := hP.nonempty
  refine ⟨fun h => ?_, fun h => h ▸ tilt_uniform_eq_poolPolicy r τ⟩
  have hZ := tiltNorm_pos hP r τ
  have hS : 0 < ∑ w, exp (τ * r w) := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  set c := tiltNorm P r τ / ∑ w, exp (τ * r w)
  have hconst : ∀ y, P y = c := fun y => by
    have hy := congrFun h y
    rw [tilt_eq, poolPolicy] at hy
    have he := (exp_pos (τ * r y)).ne'
    field_simp at hy
    simp only [c]
    field_simp
    linarith [hy]
  have hc : (Fintype.card Y : ℝ) * c = 1 := by
    have := hP.2
    simp only [hconst, sum_const, card_univ, nsmul_eq_mul] at this
    exact this
  funext y
  rw [hconst, uniformVector]
  have hn : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp
  linarith [hc]

end Embedding

/-! ### 3. Disruption is at most the mean stray reward -/

section ScoreLink

variable {Y : Type*} {n : ℕ}

/-- The dimension-normalized norm of Eq. 8 is the Euclidean norm divided by `√n`. -/
theorem rms_eq_norm (v : Fin n → ℝ) :
    rms v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ / Real.sqrt n := by
  rw [rms, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Triangle inequality** for the norm of Eq. 8. -/
theorem rms_add_le (u v : Fin n → ℝ) : rms (u + v) ≤ rms u + rms v := by
  simp only [rms_eq_norm, WithLp.toLp_add, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

/-- The norm of Eq. 8 is symmetric under negation. -/
theorem rms_neg (v : Fin n → ℝ) : rms (-v) = rms v := by
  simp only [rms_eq_norm, WithLp.toLp_neg, norm_neg]

/-- **Jensen's inequality** for the norm of Eq. 8. The norm of a nonnegative combination of
vectors is at most the same combination of their norms. -/
theorem rms_sum_mul_le [Fintype Y] (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y) (v : Y → Fin n → ℝ) :
    rms (fun i => ∑ y, q y * v y i) ≤ ∑ y, q y * rms (v y) := by
  have hv : (fun i => ∑ y, q y * v y i) = ∑ y, q y • v y := by
    funext i
    simp [Finset.sum_apply]
  rw [hv, rms_eq_norm, WithLp.toLp_sum]
  simp only [WithLp.toLp_smul, rms_eq_norm, mul_div_assoc', ← sum_div]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (le_of_eq ?_)) (Real.sqrt_nonneg _)
  exact sum_congr rfl fun y _ => by rw [norm_smul, Real.norm_of_nonneg (hq y)]

/-- **The shift of the default is the mean orientation.** Under any model `Q`, the new default
minus the base default is the `Q`-average of the orientation `B(y) − ⟨B⟩_P` (Eq. 10). -/
theorem defaultBehavior_sub_eq [Fintype Y]
    (P Q : PMF Y) (B : BehaviorCharacterization Y n) (i : Fin n) :
    defaultBehavior Q B i - defaultBehavior P B i =
      ∑ y, (Q y).toReal * orientation B (defaultBehavior P B) y i := by
  have hQ := (isProbabilityVector_pmf Q).2
  simp only [defaultBehavior, expectation_eq_sum, orientation, mul_sub, sum_sub_distrib,
    ← sum_mul, hQ, one_mul]

/-- **Disruption is at most the mean stray reward** (Eqs. A.2 and A.7). For any intervened model
`Q` and base model `P`, the shift of the default `‖⟨B⟩_Q − ⟨B⟩_P‖_θ` is at most the mean, under
`Q`, of the deviance from the base default. The constant is `1`: both sides use the norm of
Eq. 8. -/
theorem disruptionScore_le_meanStray [Finite Y] (P Q : PMF Y) (B : BehaviorCharacterization Y n) :
    disruptionScore P Q B ≤ expectation Q (localDeviance P B) := by
  have := Fintype.ofFinite Y
  rw [disruptionScore, expectation_eq_sum]
  simp only [defaultBehavior_sub_eq]
  exact rms_sum_mul_le _ (fun _ => ENNReal.toReal_nonneg) _

/-- **The score link for the trajectory-level intervention.** Let `w_β` be the intervention that
reweights the base model by `exp(β r_χ)` (Eq. A.8). Its disruption score `ρ_s(w_β)` is at most
its mean stray reward `E_{w_β}[r_χ]`. -/
theorem disruption_tilt_le_meanStray [Fintype Y]
    (P : PMF Y) (B : BehaviorCharacterization Y n) (β : ℝ) :
    disruptionScore P (tiltPMF P (localDeviance P B) β) B ≤
      expectation (tiltPMF P (localDeviance P B) β) (localDeviance P B) :=
  disruptionScore_le_meanStray P _ B

end ScoreLink

/-! ### 4. Divergence from the reoriented default -/

section Divergence

variable {Y : Type*} {n : ℕ}

/-- **Reoriented deviance against stray reward, pointwise.** The deviance of `y` from the new
default `⟨B⟩_Q` is at most its deviance from the base default plus the disruption score. -/
theorem localDeviance_le_stray_add_disruption [Finite Y]
    (P Q : PMF Y) (B : BehaviorCharacterization Y n)
    (y : Y) : localDeviance Q B y ≤ localDeviance P B y + disruptionScore P Q B := by
  have hsplit : orientation B (defaultBehavior Q B) y =
      orientation B (defaultBehavior P B) y +
        -(fun i => defaultBehavior Q B i - defaultBehavior P B i) := by
    funext i
    simp only [orientation, Pi.add_apply, Pi.neg_apply]
    ring
  rw [localDeviance, deviance, hsplit, disruptionScore, ← rms_neg (fun i => _ - _)]
  exact rms_add_le _ _

/-- **The divergence term is at most twice the mean stray reward.** Under any model `Q`, the
expected deviance from its own default (the `E[∂]` part of Eq. A.3) is at most the mean stray
reward plus the disruption score, so at most twice the mean stray reward. -/
theorem expectedDeviance_le_two_meanStray [Finite Y]
    (P Q : PMF Y) (B : BehaviorCharacterization Y n) :
    expectedDeviance Q B ≤ expectation Q (localDeviance P B) + disruptionScore P Q B ∧
    expectedDeviance Q B ≤ 2 * expectation Q (localDeviance P B) := by
  have := Fintype.ofFinite Y
  have h1 : expectedDeviance Q B ≤ expectation Q (localDeviance P B) + disruptionScore P Q B := by
    calc expectedDeviance Q B
        ≤ expectation Q (fun y => localDeviance P B y + disruptionScore P Q B) :=
          expectation_mono' Q (localDeviance_le_stray_add_disruption P Q B)
      _ = _ := by rw [expectation_add', expectation_const]
  exact ⟨h1, by linarith [disruptionScore_le_meanStray P Q B]⟩

/-- The expectation of a finite sum over axes is the sum of the expectations. -/
theorem expectation_sum_axes [Finite Y] (Q : PMF Y) (f : Y → Fin n → ℝ) :
    expectation Q (fun y => ∑ i, f y i) = ∑ i, expectation Q (fun y => f y i) := by
  have := Fintype.ofFinite Y
  simp only [expectation_eq_sum, mul_sum]
  exact sum_comm

/-- One axis of the parallel-axis identity (the bias-variance split of a mean square distance):
`E[(b − c)²] = E[(b − m)²] + (m − c)²` with `m` the mean of `b`. -/
theorem expectation_sq_sub_eq [Finite Y] (Q : PMF Y) (b : Y → ℝ) (c : ℝ) :
    expectation Q (fun y => (b y - c) ^ 2) =
      expectation Q (fun y => (b y - expectation Q b) ^ 2) + (expectation Q b - c) ^ 2 := by
  rw [expectation_sq_sub, expectation_sq_sub]
  ring

/-- **The parallel-axis identity for deviance.** Under any model `Q`,
the mean square deviance from its own default equals the mean square stray reward minus the
square of the disruption score: `E_Q[∂_Q²] = E_Q[r_χ²] − ρ_s(Q)²`. This links the second moment
in the divergence score (Eq. A.3) to the stray reward (Eq. A.7) and to the disruption (Eq. A.2).
Proof idea: on each axis apply `expectation_sq_sub_eq` with `m` the new default and `c` the
base default, then sum over the axes and divide by `n`. With no axes every term is `0`. -/
theorem meanSq_reoriented_eq [Finite Y] (P Q : PMF Y) (B : BehaviorCharacterization Y n) :
    expectation Q (fun y => localDeviance Q B y ^ 2) =
      expectation Q (fun y => localDeviance P B y ^ 2) - disruptionScore P Q B ^ 2 := by
  have := Fintype.ofFinite Y
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [localDeviance, deviance, disruptionScore, rms]
  simp only [localDeviance, deviance, disruptionScore, rms_sq hn, orientation]
  have hdiv : ∀ f : Y → ℝ, expectation Q (fun y => f y / n) = expectation Q f / n := fun f => by
    simp only [div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]
    exact expectation_const_mul Q _ f
  rw [hdiv, hdiv, expectation_sum_axes, expectation_sum_axes, ← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [expectation_sq_sub_eq Q (fun y => B.score y i) (defaultBehavior P B i)]
  simp only [defaultBehavior]
  ring

end Divergence

end LeanInterp.Bridges
