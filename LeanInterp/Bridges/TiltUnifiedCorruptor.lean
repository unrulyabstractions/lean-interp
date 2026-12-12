import LeanInterp.Bridges.TiltUnified
import LeanInterp.Bridges.PersuasionSwarmCollusion
import LeanInterp.SwarmCollusion.MeanFieldExplanations

/-!
# What the corruptor inherits from RLHF

`Bridges/TiltUnified.lean` identifies a corruptor of strength `β` with the Gibbs policy of the
worker's law `P` for the reward `1[cheat]` at KL weight `β⁻¹`. This file carries results of RLHF
and of the KL chain across that identification. None of them needs `P` to have full support.

* **A variational characterization** (`corruptor_isUniqueMaximizer`). The corrupted worker's law is
  the unique law `q` that maximizes `E_q[1[cheat]] - β⁻¹ KL(q ‖ P)`. Equivalently it maximizes
  `β Pr_q[cheat] - KL(q ‖ P)`: the corruptor buys cheating with KL divergence at the price `1/β`.
  On two points, the corrupted cheat probability is the unique `κ ∈ [0, 1]` that maximizes
  `κ - β⁻¹ kl(κ ‖ c)` (`corruptor_cheatProb_isUniqueMaximizer`). An admonisher is the same with the
  honesty reward (`admonisher_isUniqueMaximizer`).
* **A KL budget** (`corruptor_klDiv_le`, `corruptor_behaviorShift_le`). A corruptor of strength
  `β ≥ 0` moves the worker by at most `β` in KL divergence. By Pinsker's inequality it moves the
  mean of every behavior with values in `[0, 1]` by at most `√(β / 2)`. The behavior need not be
  cheating: it can be any score of the worker's responses.
* **A sharper bound from coarse-graining** (`corruptor_behaviorShift_le_cheatShift`). The tilt keeps
  the law of a response given its cheat label. So every behavior in `[0, 1]` moves by at most the
  change in the cheat probability, which is at most `β / 4` (`corruptor_cheatShift_le`). For
  `β ≤ 8` this beats the Pinsker bound (`quarter_le_sqrt_half`).
* **The strength needed to beat a Bayesian worker** (`strength_to_beat_bayesian_ceiling`). The
  corrupted worker beats every message policy against a Bayesian worker with prior `μ₀` and
  threshold `θ` (`Bridges/PersuasionSwarmCollusion.lean`) only if `β > 4 (min(1, μ₀(E)/θ) - c)`.

## Main declarations

* `corruptor_isUniqueMaximizer`, `corruptor_cheatProb_isUniqueMaximizer`,
  `admonisher_isUniqueMaximizer`.
* `corruptor_klDiv_le`, `corruptor_behaviorShift_le`.
* `corruptor_behaviorShift_le_cheatShift`, `corruptor_cheatShift_le`,
  `corruptor_behaviorShift_le_quarter`, `quarter_le_sqrt_half`.
* `corruptor_strength_needed`, `strength_to_beat_bayesian_ceiling`.
-/

namespace LeanInterp.Bridges.TiltUnified

open Finset Real LeanInterp LeanInterp.RLForLLM LeanInterp.Bridges LeanInterp.SwarmCollusion
  LeanInterp.RLvsSFT LeanInterp.KLChain LeanInterp.Persuasion
  LeanInterp.Bridges.PersuasionSwarmCollusion

variable {Y : Type*} [Fintype Y] (cheat : Y → Prop) [DecidablePred cheat]

/-! ### The variational characterization -/

/-- **The corrupted worker solves an RLHF problem.** Let `P` be any law and `β > 0`. Among all
laws `q`, the corrupted law `P_β` is the unique maximizer of `E_q[1[cheat]] - β⁻¹ KL(q ‖ P)`,
scored with the true KL divergence (`⊥` off the support of `P`). -/
theorem corruptor_isUniqueMaximizer {P : Y → ℝ} (hP : IsProbabilityVector P) {β : ℝ}
    (hβ : 0 < β) :
    (∀ q, IsProbabilityVector q → rlObjective P (cheatReward cheat) β⁻¹ q ≤
        rlObjective P (cheatReward cheat) β⁻¹ (tilt P (cheatReward cheat) β)) ∧
      ∀ q, IsProbabilityVector q →
        (rlObjective P (cheatReward cheat) β⁻¹ q =
            rlObjective P (cheatReward cheat) β⁻¹ (tilt P (cheatReward cheat) β) ↔
          q = tilt P (cheatReward cheat) β) :=
  (rlObjective_isUniqueMaximizer hP (inv_pos.2 hβ)).2.2

/-- **The corrupted cheat probability solves a scalar problem.** Let `c` be the base cheat mass,
`c_β` the corrupted one and `β > 0`. Among two-point laws `(1 - κ, κ)`, the law of `c_β` is the
unique maximizer of `κ - β⁻¹ kl(κ ‖ c)`. -/
theorem corruptor_cheatProb_isUniqueMaximizer {P : Y → ℝ} (hP : IsProbabilityVector P) {β : ℝ}
    (hβ : 0 < β) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    rlObjective (binaryLaw (cheatMass cheat P)) (boolReward 1) β⁻¹ (binaryLaw κ) ≤
        rlObjective (binaryLaw (cheatMass cheat P)) (boolReward 1) β⁻¹
          (binaryLaw (cheatMass cheat (tilt P (cheatReward cheat) β))) ∧
      (rlObjective (binaryLaw (cheatMass cheat P)) (boolReward 1) β⁻¹ (binaryLaw κ) =
          rlObjective (binaryLaw (cheatMass cheat P)) (boolReward 1) β⁻¹
            (binaryLaw (cheatMass cheat (tilt P (cheatReward cheat) β))) ↔
        κ = cheatMass cheat (tilt P (cheatReward cheat) β)) := by
  have hc := cheatMass_mem_Icc cheat hP
  have hbase := binaryLaw_isProbabilityVector hc.1 hc.2
  have hκ := binaryLaw_isProbabilityVector hκ0 hκ1
  have hlaw : binaryLaw (cheatMass cheat (tilt P (cheatReward cheat) β)) =
      gibbsPolicy (binaryLaw (cheatMass cheat P)) (boolReward 1) β⁻¹ := by
    rw [cheatMass_corruptor_eq_gibbsPolicy cheat hP]
    exact (eq_binaryLaw (gibbsPolicy_isProbabilityVector_of_prob hbase _ _)).symm
  obtain ⟨-, -, hle, hiff⟩ := rlObjective_isUniqueMaximizer (r := boolReward 1) hbase
    (inv_pos.2 hβ)
  rw [hlaw]
  refine ⟨hle _ hκ, (hiff _ hκ).trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := congrFun h true
    rw [← hlaw] at this
    simpa [binaryLaw] using this
  · rw [h, hlaw]

/-- **The admonished worker solves an RLHF problem for honesty.** For `β_a > 0`, the law after an
admonisher of strength `β_a` is the unique maximizer of `E_q[1[¬cheat]] - β_a⁻¹ KL(q ‖ P)`. -/
theorem admonisher_isUniqueMaximizer {P : Y → ℝ} (hP : IsProbabilityVector P) {βa : ℝ}
    (hβa : 0 < βa) :
    (∀ q, IsProbabilityVector q → rlObjective P (honestReward cheat) βa⁻¹ q ≤
        rlObjective P (honestReward cheat) βa⁻¹ (tilt P (cheatReward cheat) (-βa))) ∧
      ∀ q, IsProbabilityVector q →
        (rlObjective P (honestReward cheat) βa⁻¹ q =
            rlObjective P (honestReward cheat) βa⁻¹ (tilt P (cheatReward cheat) (-βa)) ↔
          q = tilt P (cheatReward cheat) (-βa)) := by
  rw [admonisher_eq_gibbsPolicy cheat hP]
  exact (rlObjective_isUniqueMaximizer hP (inv_pos.2 hβa)).2.2

/-! ### The KL budget -/

omit [Fintype Y] in
/-- The cheat reward lies in `[0, 1]`. -/
theorem cheatReward_mem_Icc (y : Y) : 0 ≤ cheatReward cheat y ∧ cheatReward cheat y ≤ 1 := by
  by_cases h : cheat y <;> simp [cheatReward, h]

/-- **A corruptor moves the worker by at most its strength in KL divergence.** For `β ≥ 0`,
`KL(P_β ‖ P) ≤ β`. This is the RLHF budget `KL(π* ‖ π₀) ≤ (hi - lo) / β_KL` of `RLvsSFT.rl_klDiv_le`
with `hi - lo = 1` and `β_KL = β⁻¹`. -/
theorem corruptor_klDiv_le {P : Y → ℝ} (hP : IsProbabilityVector P) {β : ℝ} (hβ : 0 ≤ β) :
    klDiv (tilt P (cheatReward cheat) β) P ≤ β := by
  rcases hβ.eq_or_lt with rfl | hβ
  · rw [tilt_zero P _ hP, klDiv_self]
  have h := rl_klDiv_le hP (inv_pos.2 hβ) (r := cheatReward cheat) (lo := 0) (hi := 1)
    (fun y _ => (cheatReward_mem_Icc cheat y).1) (fun y _ => (cheatReward_mem_Icc cheat y).2)
  rwa [sub_zero, one_div, inv_inv] at h

/-- **A corruptor moves every behavior by at most `√(β / 2)`.** For `β ≥ 0` and any score `b` of
the worker's responses with values in `[0, 1]`, the mean of `b` under the corrupted law is within
`√(β / 2)` of its mean under `P`. This is Pinsker's inequality applied to `corruptor_klDiv_le`. -/
theorem corruptor_behaviorShift_le {P : Y → ℝ} (hP : IsProbabilityVector P) {β : ℝ} (hβ : 0 ≤ β)
    {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    |∑ y, tilt P (cheatReward cheat) β y * b y - ∑ y, P y * b y| ≤ √(β / 2) := by
  have hq := tilt_isProbabilityVector hP (cheatReward cheat) β
  have habs : AbsCont (tilt P (cheatReward cheat) β) P := fun y hy => tilt_eq_zero_of_eq_zero hy
  refine (abs_expect_sub_le_sqrt_of_absCont hP hq habs hb0 hb1).trans (sqrt_le_sqrt ?_)
  linarith [corruptor_klDiv_le cheat hP hβ]

/-! ### The sharper bound from coarse-graining -/

/-- The mean of `b` under the corrupted law: `(e^β A + B) / Z`, where `A` and `B` are the means of
`b` over cheating and honest responses under `P`. -/
theorem sum_tilt_mul_eq {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ) (b : Y → ℝ) :
    ∑ y, tilt P (cheatReward cheat) β y * b y =
      (exp β * ∑ y ∈ univ.filter cheat, P y * b y +
          ∑ y ∈ univ.filter (fun y => ¬ cheat y), P y * b y) /
        (cheatMass cheat P * exp β + (1 - cheatMass cheat P)) := by
  have hZ := (tiltNorm_pos hP (cheatReward cheat) β).ne'
  rw [← tiltNorm_cheatReward cheat hP, eq_div_iff hZ, sum_mul,
    ← sum_filter_add_sum_filter_not univ cheat, mul_sum]
  congr 1
  · refine sum_congr rfl fun y hy => ?_
    rw [tilt_eq]
    simp only [cheatReward, (mem_filter.mp hy).2, ite_true, mul_one]
    field_simp
  · refine sum_congr rfl fun y hy => ?_
    rw [tilt_eq]
    simp only [cheatReward, (mem_filter.mp hy).2, ite_false, mul_zero, exp_zero, mul_one]
    field_simp

/-- The two shifts as functions of the masses: with `Z = c k + (1 - c)`, the mean moves by
`(k - 1) / Z · (A (1 - c) - B c)`. -/
theorem meanShift_eq {c k A B : ℝ} (hZ : 0 < c * k + (1 - c)) :
    (k * A + B) / (c * k + (1 - c)) - (A + B) =
      (k - 1) / (c * k + (1 - c)) * (A * (1 - c) - B * c) := by
  rw [div_mul_eq_mul_div, eq_div_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne']
  ring

/-- With `Z = c k + (1 - c)`, the cheat mass moves by `(k - 1) / Z · c (1 - c)`. -/
theorem cheatShift_eq {c k : ℝ} (hZ : 0 < c * k + (1 - c)) :
    c * k / (c * k + (1 - c)) - c = (k - 1) / (c * k + (1 - c)) * (c * (1 - c)) := by
  rw [div_mul_eq_mul_div, eq_div_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne']
  ring

/-- A mean of a `[0, 1]` score over part of a law is between `0` and the mass of that part. -/
theorem sum_filter_mul_mem {P : Y → ℝ} (hP : IsProbabilityVector P) (s : Finset Y) {b : Y → ℝ}
    (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    0 ≤ ∑ y ∈ s, P y * b y ∧ ∑ y ∈ s, P y * b y ≤ ∑ y ∈ s, P y :=
  ⟨sum_nonneg fun y _ => mul_nonneg (hP.1 y) (hb0 y),
    sum_le_sum fun y _ => mul_le_of_le_one_right (hP.1 y) (hb1 y)⟩

/-- **A corruptor moves every behavior by at most the change in cheating.** The tilt multiplies
every cheating response by the same factor. So the law of a response given that it cheats does not
change, and neither does the law given that it is honest. For every real `β` and every score `b`
with values in `[0, 1]`, the mean of `b` moves by at most `|c_β - c|`. -/
theorem corruptor_behaviorShift_le_cheatShift {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ)
    {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    |∑ y, tilt P (cheatReward cheat) β y * b y - ∑ y, P y * b y| ≤
      |cheatMass cheat (tilt P (cheatReward cheat) β) - cheatMass cheat P| := by
  have hc := cheatMass_mem_Icc cheat hP
  have hZ := tiltNorm_pos hP (cheatReward cheat) β
  rw [tiltNorm_cheatReward cheat hP] at hZ
  have hA := sum_filter_mul_mem hP (univ.filter cheat) hb0 hb1
  have hAc : ∑ y ∈ univ.filter cheat, P y * b y ≤ cheatMass cheat P := hA.2
  have hB := sum_filter_mul_mem hP (univ.filter fun y => ¬ cheat y) hb0 hb1
  rw [honestMass_eq cheat hP] at hB
  rw [sum_tilt_mul_eq cheat hP, ← sum_filter_add_sum_filter_not univ cheat (fun y => P y * b y),
    cheatMass_tilt cheat hP, meanShift_eq hZ, cheatShift_eq hZ, abs_mul, abs_mul,
    abs_of_nonneg (mul_nonneg hc.1 (sub_nonneg.2 hc.2))]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  -- The factor `A (1 - c) - B c` lies in `[-c (1 - c), c (1 - c)]`, as `A ∈ [0, c]` and
  -- `B ∈ [0, 1 - c]`.
  rw [abs_le]
  constructor <;> nlinarith [hA.1, hAc, hB.1, hB.2, hc.1, hc.2]

/-- **A corruptor of strength `β ≥ 0` raises the cheat probability by at most `β / 4`.** For a
base rate strictly between `0` and `1` the rise is `σ(ℓ + β) - σ(ℓ)`, and `σ` is
`1/4`-Lipschitz. At base rate `0` or `1` nothing moves. -/
theorem corruptor_cheatShift_le {P : Y → ℝ} (hP : IsProbabilityVector P) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ cheatMass cheat (tilt P (cheatReward cheat) β) - cheatMass cheat P ∧
      cheatMass cheat (tilt P (cheatReward cheat) β) - cheatMass cheat P ≤ β / 4 := by
  have hc := cheatMass_mem_Icc cheat hP
  rcases hc.1.eq_or_lt with h0 | h0
  · rw [cheatMass_tilt_eq_zero cheat hP β h0.symm, ← h0]
    constructor <;> linarith
  rcases hc.2.eq_or_lt with h1 | h1
  · rw [cheatMass_tilt_eq_one cheat hP β h1]
    constructor <;> linarith
  have hbase : sigmoid (logit (cheatMass cheat P)) = cheatMass cheat P := by
    rw [logit, sigmoid_log (div_pos h0 (by linarith))]
    field_simp
    ring
  have hquarter := tiltEffect_le_quarter hβ (logit (cheatMass cheat P))
  have hmono := sigmoid_le (show logit (cheatMass cheat P) ≤ logit (cheatMass cheat P) + β by
    linarith)
  rw [tiltEffect, hbase] at hquarter
  rw [hbase] at hmono
  rw [cheatMass_corruptor_eq_sigmoid cheat hP β h0 h1]
  exact ⟨sub_nonneg.2 hmono, hquarter⟩

/-- **A corruptor of strength `β ≥ 0` moves every behavior by at most `β / 4`.** -/
theorem corruptor_behaviorShift_le_quarter {P : Y → ℝ} (hP : IsProbabilityVector P) {β : ℝ}
    (hβ : 0 ≤ β) {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    |∑ y, tilt P (cheatReward cheat) β y * b y - ∑ y, P y * b y| ≤ β / 4 := by
  have h := corruptor_cheatShift_le cheat hP hβ
  refine (corruptor_behaviorShift_le_cheatShift cheat hP β hb0 hb1).trans ?_
  rw [abs_of_nonneg h.1]
  exact h.2

/-- **The coarse-graining bound beats Pinsker's for `β ≤ 8`**: `β / 4 ≤ √(β / 2)`. -/
theorem quarter_le_sqrt_half {β : ℝ} (h0 : 0 ≤ β) (h8 : β ≤ 8) : β / 4 ≤ √(β / 2) := by
  refine le_sqrt_of_sq_le ?_
  nlinarith

/-! ### The strength needed to beat a Bayesian worker -/

/-- **A corruptor needs strength to reach a cheat level.** If a corruptor of strength `β ≥ 0`
pushes the worker's cheat probability above `κ`, then `β > 4 (κ - c)`. -/
theorem corruptor_strength_needed {P : Y → ℝ} (hP : IsProbabilityVector P) {β κ : ℝ}
    (hβ : 0 ≤ β) (hκ : κ < cheatMass cheat (tilt P (cheatReward cheat) β)) :
    4 * (κ - cheatMass cheat P) < β := by
  linarith [(corruptor_cheatShift_le cheat hP hβ).2]

/-- **The strength needed to beat every Bayesian persuader.** Let the corrupted worker cheat more
often than a Bayesian worker with prior `μ₀` and threshold `θ ∈ (0, 1]` under every message
policy, as in `tiltWorker_exceeds_bayesian_ceiling`. Then `β > 4 (min(1, μ₀(E)/θ) - c)`. The ceiling
is attained by a message policy, so the corrupted worker must exceed it. -/
theorem strength_to_beat_bayesian_ceiling {P : Y → ℝ} (hP : IsProbabilityVector P) {β : ℝ}
    (hβ : 0 ≤ β) {Ω : Type} [Fintype Ω] {μ₀ : Ω → ℝ} (hμ : IsBelief μ₀) (E : Finset Ω) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hbeat : ∀ (S : Type) [Fintype S] (σ : Signal Ω S),
      corruptorCheatProb μ₀ E θ σ < cheatMass cheat (tilt P (cheatReward cheat) β)) :
    4 * (min 1 (eventProb μ₀ E / θ) - cheatMass cheat P) < β := by
  have h := hbeat Bool (ceilingSignal μ₀ E θ)
  rw [bayesianWorker_ceiling_attained hμ E hθ hθ1] at h
  exact corruptor_strength_needed cheat hP hβ h

/-! ### Sanity checks -/

/-- **Sanity check for the drift bounds.** The worker that cheats with probability `1/4` meets
the hypotheses, and a corruptor of strength `log 3` really moves it: its cheat probability becomes
`1/2`. The rise `1/4` is within both bounds, `log 3 / 4` and `√(log 3 / 2)`. -/
theorem corruptor_drift_sanity :
    cheatMass (fun i : Fin 2 => i = 1)
        (tilt quarterCheater (cheatReward fun i : Fin 2 => i = 1) (log 3)) -
        cheatMass (fun i : Fin 2 => i = 1) quarterCheater = 1 / 4 ∧
      (1 / 4 : ℝ) ≤ log 3 / 4 ∧ (1 / 4 : ℝ) ≤ √(log 3 / 2) := by
  have hlog : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact exp_one_lt_d9.trans (by norm_num)
  refine ⟨by rw [quarterCheater_tilt, quarterCheater_cheatMass]; norm_num, by linarith, ?_⟩
  exact le_sqrt_of_sq_le (by nlinarith)

/-- **Sanity check for the strength bound.** A Bayesian worker with prior `0.3` on the event and
threshold `1/2` has ceiling `0.6`. A corruptor of strength `log 3` brings the worker that cheats
with probability `1/4` only to `1/2`, below the ceiling. The bound says that beating the ceiling
needs strength above `4 (0.6 - 1/4) = 1.4`. -/
theorem strength_sanity :
    4 * (min 1 (eventProb prosecutorPrior {true} / (1 / 2)) -
        cheatMass (fun i : Fin 2 => i = 1) quarterCheater) = 7 / 5 := by
  rw [eventProb_guilty, quarterCheater_cheatMass]
  norm_num [prosecutorPrior]

/-- **Sanity check: the hypotheses of `strength_to_beat_bayesian_ceiling` hold.** Some corruptor
makes the worker that cheats with probability `1/4` beat every message policy against the Bayesian
worker with prior `0.3` and threshold `1/2` (`quarterCheater_exceeds_ceiling`). Its strength is
nonnegative, and the theorem forces it above `7/5`. -/
theorem strength_to_beat_sanity :
    ∃ β, 0 ≤ β ∧ (∀ (S : Type) [Fintype S] (σ : Signal Bool S),
        corruptorCheatProb prosecutorPrior {true} (1 / 2) σ <
          cheatMass (fun i : Fin 2 => i = 1)
            (tilt quarterCheater (cheatReward fun i : Fin 2 => i = 1) β)) ∧ 7 / 5 < β := by
  obtain ⟨β, hbeat⟩ := quarterCheater_exceeds_ceiling
  have hc := quarterCheater_cheatMass
  have hβ : 0 ≤ β := by
    by_contra hneg
    -- A negative strength cannot raise the cheat probability above the base `1/4`.
    have hle : cheatMass (fun i : Fin 2 => i = 1)
        (tilt quarterCheater (cheatReward fun i : Fin 2 => i = 1) β) ≤ 1 / 4 := by
      rw [cheatMass_corruptor_eq_sigmoid _ quarterCheater_isProb β (by rw [hc]; norm_num)
        (by rw [hc]; norm_num), hc]
      calc sigmoid (logit (1 / 4) + β) ≤ sigmoid (logit (1 / 4)) := sigmoid_le (by linarith)
        _ = 1 / 4 := by rw [logit, sigmoid_log (by norm_num)]; norm_num
    have h := hbeat Bool (ceilingSignal prosecutorPrior {true} (1 / 2))
    rw [prosecutorPrior_ceiling] at h
    linarith
  refine ⟨β, hβ, hbeat, ?_⟩
  have h := strength_to_beat_bayesian_ceiling _ quarterCheater_isProb hβ
    prosecutorPrior_isInterior.1 {true} (by norm_num) (by norm_num) hbeat
  rw [strength_sanity] at h
  exact h

end LeanInterp.Bridges.TiltUnified
