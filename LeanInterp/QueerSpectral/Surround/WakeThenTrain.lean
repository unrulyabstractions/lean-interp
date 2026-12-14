import LeanInterp.QueerSpectral.Surround.Waking
import LeanInterp.ModelCollapse.Discrete

/-!
# Wake, then train: how an in-context waking becomes heritable (merged model M10, M11)

A tilt in context ends with the episode. It reaches the next generation only if the woken
trajectories are trained on. This file composes the in-context tilt of `Waking.lean` with the refit
chain of `BehaviorDynamics/Retraining.lean` and `ModelCollapse/Discrete.lean`.

**Zero stays zero (M10, LT9).** Take any finite list of rounds. Each round is either an in-context
tilt, by any reward at any strength, or a refit on a positive number of samples. A mode that the
start gives share `0` is lost after the whole list with probability `1`
(`roundsExpect_lostAt_of_lost`). The two one-step facts were already in the library
(`Bridges.tilt_eq_zero_of_eq_zero`, `ModelCollapse.retrainStep_lostAt_of_lost`). The iterate over a
mixed list is new.

**Wake-then-train (M11, LT10).** Let a share `f` of the next refit's samples come from episodes
in which mode `k` was woken by `L` nats. The training law is

  `(1 - f) p + f · tilt(p)`,  with share `p_train = (1 - f) p_k + f · wakeShare p_k L` at `k`

(`wakeTrainLaw`, `wakeTrainLaw_self`). One refit on `M` samples then loses mode `k` with
probability `(1 - p_train)^M` (`retrainStep_lostAt_wakeTrainLaw`). This erasure probability falls
strictly as the evidence `L` grows (`erasure_strictAnti_evidence`) and as the trained share `f`
grows (`erasure_strictAnti_share`). Iterated refits from the training law fix mode `k` with
probability tending to `p_train` (`tendsto_fixedAt_wakeTrainLaw`). A mode at share `0` gains
nothing (`trainShare_zero_prior`). Conversely, because probabilities sum to `1`, waking mode `k`
strictly lowers the training share and raises the one-step erasure risk of every other
positive-mass mode `j ≠ k` (`wakeTrainLaw_other_lt`, `retrainStep_lostAt_other_gt`).

The copy channel, where observation tokens enter the trajectory verbatim, is the only route to
content outside the support. It needs a model of observations, which we do not build.

## Main declarations

* `Round`, `Round.act`, `Round.Valid`, `roundsExpect`, `roundsExpect_lostAt_of_lost` (LT9).
* `trainShare`, `wakeTrainLaw`, `wakeTrainLaw_isProbabilityVector`, `wakeTrainLaw_self`,
  `wakeTrainLaw_other_lt`.
* `retrainStep_lostAt_wakeTrainLaw`, `retrainStep_lostAt_other_gt`, `erasure_strictAnti_evidence`,
  `erasure_strictAnti_share`, `tendsto_fixedAt_wakeTrainLaw`, `trainShare_zero_prior` (LT10).
* `wakeThenTrain_hypotheses`: a non-degenerate instance.
-/

namespace LeanInterp.QueerSpectral.Surround

open Finset Real Filter Topology LeanInterp LeanInterp.Bridges LeanInterp.Homogenization
  LeanInterp.BehaviorDynamics LeanInterp.ModelCollapse

variable {n : ℕ}

/-! ### A mixed list of rounds keeps a zero at zero -/

/-- **One round of an agent's life**: an in-context tilt of the current law, or a refit on `m`
samples drawn from it. -/
inductive Round (n : ℕ) where
  /-- An in-context tilt by the reward `r` at strength `t`. -/
  | tiltBy (r : Fin n → ℝ) (t : ℝ)
  /-- A refit on `m` samples. -/
  | refitOn (m : ℕ)

/-- **The expected value of an observable after one round, then the rest.** A tilt applies the
tilt to the law. A refit averages over the samples, as `retrainStep` does. -/
noncomputable def Round.act : Round n → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | .tiltBy r t, f, p => f (tilt p r t)
  | .refitOn m, f, p => retrainStep m f p

/-- **A round is valid** when a refit draws at least one sample. -/
def Round.Valid : Round n → Prop
  | .tiltBy _ _ => True
  | .refitOn m => 0 < m

/-- **The expected value of an observable after a list of rounds**, run from the head of the list.
-/
noncomputable def roundsExpect : List (Round n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], f => f
  | R :: Rs, f => R.act (roundsExpect Rs f)

/-- **Zero stays zero under any mixed list of rounds** (M10, LT9). If the start gives mode `i`
share `0`, the probability that `i` is lost after the list is `1`. -/
theorem roundsExpect_lostAt_of_lost (Rs : List (Round n)) (hRs : ∀ R ∈ Rs, R.Valid)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) {i : Fin n} (hi : p i = 0) :
    roundsExpect Rs (lostAt i) p = 1 := by
  induction Rs generalizing p with
  | nil => simp [roundsExpect, lostAt, hi]
  | cons R Rs ih =>
    have hrest : ∀ R' ∈ Rs, R'.Valid := fun R' h => hRs R' (List.mem_cons_of_mem R h)
    cases R with
    | tiltBy r t =>
      exact ih hrest (tilt_isProbabilityVector hp r t) (tilt_eq_zero_of_eq_zero hi)
    | refitOn m =>
      have hm : 0 < m := hRs _ List.mem_cons_self
      have hterm : ∀ z : Fin m → Fin n,
          sampleWeight p z * roundsExpect Rs (lostAt i) (sampledMessage z) = sampleWeight p z := by
        intro z
        by_cases hz : sampleWeight p z = 0
        · rw [hz, zero_mul]
        · have hmiss : sampledMessage z i = 0 :=
            (ModelCollapse.sampledMessage_eq_zero_iff hm z i).2 fun j hj =>
              prod_ne_zero_iff.1 hz j (mem_univ j) (hj ▸ hi)
          rw [ih hrest (sampledMessage_isProbabilityVector hm z) hmiss, mul_one]
      change retrainStep m (roundsExpect Rs (lostAt i)) p = 1
      rw [retrainStep, sum_congr rfl fun z _ => hterm z, sum_sampleWeight hp.2]

/-! ### The training law -/

/-- **The trained share** `p_train = (1 - f) p + f · wakeShare p L`. -/
noncomputable def trainShare (p f L : ℝ) : ℝ := (1 - f) * p + f * wakeShare p L

/-- **The training law of wake-then-train**: a share `1 - f` of samples from the archive law and
a share `f` from episodes that woke mode `k` by `L` nats. -/
noncomputable def wakeTrainLaw (P : Fin n → ℝ) (k : Fin n) (f L : ℝ) : Fin n → ℝ :=
  fun y => (1 - f) * P y + f * tilt P (modeReward k) L y

/-- The training law is a probability vector for `f ∈ [0, 1]`. -/
theorem wakeTrainLaw_isProbabilityVector {P : Fin n → ℝ} (hP : IsProbabilityVector P)
    (k : Fin n) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (L : ℝ) :
    IsProbabilityVector (wakeTrainLaw P k f L) := by
  have hT := tilt_isProbabilityVector hP (modeReward k) L
  refine ⟨fun y => add_nonneg (mul_nonneg (by linarith) (hP.1 y)) (mul_nonneg hf0 (hT.1 y)), ?_⟩
  simp only [wakeTrainLaw, sum_add_distrib, ← mul_sum, hP.2, hT.2]
  ring

/-- **The share of the woken mode in the training law** is `p_train`. -/
theorem wakeTrainLaw_self {P : Fin n → ℝ} (hP : IsProbabilityVector P) (k : Fin n) (f L : ℝ) :
    wakeTrainLaw P k f L k = trainShare (P k) f L := by
  rw [wakeTrainLaw, tilt_modeReward_self hP, trainShare]

/-- **One refit after waking** (M11, LT10). The refit on `M` samples loses mode `k` with
probability `(1 - p_train)^M`. -/
theorem retrainStep_lostAt_wakeTrainLaw {P : Fin n → ℝ} (hP : IsProbabilityVector P) (k : Fin n)
    {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (L : ℝ) {M : ℕ} (hM : 0 < M) :
    retrainStep M (lostAt k) (wakeTrainLaw P k f L) = (1 - trainShare (P k) f L) ^ M := by
  rw [retrainStep_lostAt (wakeTrainLaw_isProbabilityVector hP k hf0 hf1 L).2 hM,
    wakeTrainLaw_self hP]

/-- **Iterated refits fix the woken mode with probability `p_train`** (M11, neutral fixation).
-/
theorem tendsto_fixedAt_wakeTrainLaw {P : Fin n → ℝ} (hP : IsProbabilityVector P) (k : Fin n)
    {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (L : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    Tendsto (fun t => retrainExpect M t (fixedAt k) (wakeTrainLaw P k f L)) atTop
      (𝓝 (trainShare (P k) f L)) := by
  rw [← wakeTrainLaw_self hP k f L]
  exact (discrete_model_collapse hM (wakeTrainLaw_isProbabilityVector hP k hf0 hf1 L)).2.1 k

/-! ### Erasure falls with evidence and with the trained share -/

/-- **A mode at zero gains nothing from waking**: `p_train = 0` when `p = 0`. -/
theorem trainShare_zero_prior (f L : ℝ) : trainShare 0 f L = 0 := by
  rw [trainShare, wakeShare_zero_left]
  ring

/-- The trained share lies in `[0, 1]` for `p ∈ [0, 1)` and `f ∈ [0, 1]`. -/
theorem trainShare_mem_Icc {p f : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (L : ℝ) : trainShare p f L ∈ Set.Icc 0 1 := by
  obtain ⟨hw0, hw1⟩ := wakeShare_mem_Icc hp0 hp1 L
  unfold trainShare
  constructor <;> nlinarith

/-- The erasure probability `(1 - x)^M` falls strictly in the share `x ∈ [0, 1]`. -/
theorem one_sub_pow_lt_of_lt {x y : ℝ} (hxy : x < y) (hy : y ≤ 1) {M : ℕ} (hM : 0 < M) :
    (1 - y) ^ M < (1 - x) ^ M :=
  pow_lt_pow_left₀ (by linarith) (by linarith) hM.ne'

/-- **More evidence, less erasure** (M11, LT10). For `0 < p < 1`, `0 < f ≤ 1` and `M ≥ 1`, the
erasure probability `(1 - p_train)^M` is strictly decreasing in the evidence `L`. -/
theorem erasure_strictAnti_evidence {p f : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hf0 : 0 < f)
    (hf1 : f ≤ 1) {M : ℕ} (hM : 0 < M) :
    StrictAnti fun L => (1 - trainShare p f L) ^ M := by
  intro L₁ L₂ h
  have hw := wakeShare_strictMono hp0 hp1 h
  have hlt : trainShare p f L₁ < trainShare p f L₂ := by
    unfold trainShare
    nlinarith
  exact one_sub_pow_lt_of_lt hlt (trainShare_mem_Icc hp0.le hp1 hf0.le hf1 L₂).2 hM

/-- **A larger trained share, less erasure** (M11, LT10). For `0 < p < 1`, evidence `L > 0` and
`M ≥ 1`, the erasure probability is strictly decreasing in `f` on `[0, 1]`. -/
theorem erasure_strictAnti_share {p L : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hL : 0 < L) {M : ℕ}
    (hM : 0 < M) : StrictAntiOn (fun f => (1 - trainShare p f L) ^ M) (Set.Icc 0 1) := by
  intro f₁ hf₁ f₂ hf₂ h
  have hw : p < wakeShare p L := by
    have := wakeShare_strictMono hp0 hp1 hL
    rwa [wakeShare_zero_right] at this
  have hlt : trainShare p f₁ L < trainShare p f₂ L := by
    unfold trainShare
    nlinarith
  exact one_sub_pow_lt_of_lt hlt (trainShare_mem_Icc hp0.le hp1 hf₂.1 hf₂.2 L).2 hM

/-- **Zero-sum simplex trade-off**: waking mode `k` (`f > 0`, `L > 0`, `P k > 0`) strictly reduces
the share of every other positive-mass mode `j ≠ k` in `wakeTrainLaw P k f L`. -/
theorem wakeTrainLaw_other_lt {P : Fin n → ℝ} (hP : IsProbabilityVector P)
    {k j : Fin n} (hjk : j ≠ k) (hPk : 0 < P k) (hPj : 0 < P j)
    {f L : ℝ} (hf : 0 < f) (hL : 0 < L) :
    wakeTrainLaw P k f L j < P j := by
  have hZ : 1 < tiltNorm P (modeReward k) L := by
    have hexp : 1 < exp L := Real.one_lt_exp_iff.mpr hL
    have hterm : ∀ y : Fin n, P y * exp (L * modeReward k y) =
        if y = k then P k * exp L else P y := fun y => by
      by_cases hy : y = k
      · subst hy; simp [modeReward, SwarmCollusion.cheatReward]
      · simp [modeReward, SwarmCollusion.cheatReward, hy]
    unfold tiltNorm
    rw [Finset.sum_congr rfl fun y _ => hterm y]
    have hsplit : (∑ y : Fin n, if y = k then P k * exp L else P y) =
        (∑ y : Fin n, P y) + P k * (exp L - 1) := by
      have hsub : ∀ y : Fin n, (if y = k then P k * exp L else P y) =
          P y + if y = k then P k * (exp L - 1) else 0 := fun y => by
        split_ifs with hy
        · subst hy; ring
        · ring
      rw [Finset.sum_congr rfl fun y _ => hsub y, Finset.sum_add_distrib]
      simp
    rw [hsplit, hP.2]
    nlinarith
  have htilt : tilt P (modeReward k) L j < P j := by
    rw [tilt_eq]
    have hmr : modeReward k j = 0 := by simp [modeReward, SwarmCollusion.cheatReward, hjk]
    rw [hmr, mul_zero, exp_zero, mul_one]
    exact div_lt_self hPj hZ
  unfold wakeTrainLaw
  nlinarith

/-- **Zero-sum erasure trade-off**: waking mode `k` strictly increases the one-step erasure
probability `(1 - P' j)^M` of every other positive-mass mode `j ≠ k`. -/
theorem retrainStep_lostAt_other_gt {P : Fin n → ℝ} (hP : IsProbabilityVector P)
    {k j : Fin n} (hjk : j ≠ k) (hPk : 0 < P k) (hPj : 0 < P j)
    {f L : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1) (hL : 0 < L) {M : ℕ} (hM : 0 < M) :
    (1 - P j) ^ M < retrainStep M (lostAt j) (wakeTrainLaw P k f L) := by
  have hwt := wakeTrainLaw_isProbabilityVector hP k hf0.le hf1 L
  rw [retrainStep_lostAt hwt.2 hM]
  have hlt := wakeTrainLaw_other_lt hP hjk hPk hPj hf0 hL
  have hPj_le : P j ≤ 1 := by
    have h := Finset.single_le_sum (fun y _ => hP.1 y) (Finset.mem_univ j)
    linarith [hP.2]
  exact one_sub_pow_lt_of_lt hlt hPj_le hM

/-! ### Sanity check -/

/-- **Sanity check** (non-degenerate case). A mode with share `1/10`, woken by `ln 9` nats,
reaches `1/2` in context. Training on half woken episodes gives `p_train = 3/10`, so one refit on
two samples loses it with probability `49/100`, against `81/100` without waking. -/
theorem wakeThenTrain_hypotheses :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ 0 < log 9 ∧
      trainShare (1 / 10) (1 / 2) (log 9) = 3 / 10 ∧
      (1 - trainShare (1 / 10) (1 / 2) (log 9)) ^ 2 = 49 / 100 ∧
      (1 - trainShare (1 / 10) (1 / 2) 0) ^ 2 = 81 / 100 := by
  have h9 : (0 : ℝ) < log 9 := log_pos (by norm_num)
  have hw : wakeShare (1 / 10) (log 9) = 1 / 2 := by
    rw [wakeShare, exp_log (by norm_num)]
    norm_num
  have ht : trainShare (1 / 10) (1 / 2) (log 9) = 3 / 10 := by
    rw [trainShare, hw]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, h9, ht, ?_, ?_⟩
  · rw [ht]
    norm_num
  · rw [trainShare, wakeShare_zero_right]
    norm_num

end LeanInterp.QueerSpectral.Surround
