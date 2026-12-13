import LeanInterp.SwarmCollusion.Tilt

/-!
# Waking a faint mode in context (merged model M9, M10, M15)

An agent acts in an environment and reads the observations back in context. We idealize
in-context learning as Bayesian updating over the latent modes the network implements. The prior
is the archive law `p`. Each round the agent acts and observes. The observation has likelihood
`L(o | k)` under mode `k`. The posterior is `p(k) L(o | k)` normalized. This is the exponential
**tilt** of `Bridges/HomogenizationTilt.lean` by the log likelihood, at strength `1`
(`SeeingDoing.bayes_eq_tilt` proves the identification).

* **Log odds add** (M9, LT8). Tilts compose by adding their rewards (`tilt_tilt_add`). After any
  list of observations, the posterior is the tilt by the summed log likelihoods
  (`posterior_eq_tilt`). So the posterior log odds of two modes are the prior log odds plus the
  summed log likelihood ratios (`log_posterior_ratio`).
* **The wake-up threshold** (M9, LT8). Let each round favor a faint mode `k` over every other
  mode by the same log likelihood ratio `ℓ > 0`. After `n` rounds its share is
  `wakeShare p (n ℓ) = p e^{nℓ} / (p e^{nℓ} + 1 - p)` (`tilt_iterate_modeReward_self`). It
  reaches `1/2` exactly when `n ≥ ln((1 - p)/p) / ℓ` (`wake_threshold`). The cost in rounds is
  logarithmic in the prior odds.
* **Zero cannot wake** (M10). A mode with prior `0` keeps share `0` under every tilt
  (`wakeShare_zero_left`, and `Bridges.tilt_eq_zero_of_eq_zero` for many modes). A tilt can only
  reweight what the archive already holds. Interaction wakes what the archive kept faintly, not
  what it erased.
* **The Gaussian count** (M15, LT14). For an amplitude with prior variance `σ²` read through a
  gain `c` with noise variance `τ²`, `n` observations recover the fraction
  `n σ² c² / (τ² + n σ² c²)` of it (`gaussianGain`). This reaches `1/2` exactly when
  `n ≥ τ²/(σ² c²)` (`half_le_gaussianGain_iff`). If `σ² = 0` or `c = 0` nothing is recovered.

The reading of these facts as Laplanche's two moments (a trace implanted, later reactivated) is
ours. Exact Bayes is an idealization of in-context learning, and support means the support of the
algorithm the network implements.

## Main declarations

* `tilt_tilt_add`, `posterior`, `posterior_eq_tilt`, `log_tilt_ratio`, `log_posterior_ratio`.
* `modeReward`, `wakeShare`, `tilt_modeReward_self`, `tilt_iterate_modeReward_self`.
* `wakeShare_zero_left`, `wakeShare_zero_right`, `wakeShare_strictMono`, `le_wakeShare`,
  `wakeShare_le_one`.
* `half_le_wakeShare_iff`, `wake_threshold` (LT8).
* `gaussianGain`, `half_le_gaussianGain_iff`, `half_le_gaussianGain_iff_stationary`,
  `gaussianGain_eq_zero_of` (LT14).
* `waking_hypotheses`: a non-degenerate instance.
-/

namespace LeanInterp.QueerSpectral.Surround

open Finset Real LeanInterp LeanInterp.Bridges LeanInterp.SwarmCollusion

/-! ### Bayesian updating is a tilt, and log odds add -/

section Posterior

variable {Y : Type*} [Fintype Y]

/-- **Two tilts are one tilt by the summed reward**:
`tilt (tilt P r s) r' t = tilt P (s r + t r') 1`. -/
theorem tilt_tilt_add {P : Y → ℝ} (hP : IsProbabilityVector P) (r r' : Y → ℝ) (s t : ℝ) :
    tilt (tilt P r s) r' t = tilt P (fun y => s * r y + t * r' y) 1 := by
  funext y
  have hZ := tiltNorm_pos hP r s
  have hnorm : tiltNorm (tilt P r s) r' t =
      tiltNorm P (fun y => s * r y + t * r' y) 1 / tiltNorm P r s := by
    rw [tiltNorm, tiltNorm, sum_div]
    exact sum_congr rfl fun z _ => by rw [tilt_eq, one_mul, exp_add]; ring
  have hZ' := tiltNorm_pos hP (fun y => s * r y + t * r' y) 1
  rw [tilt_eq, hnorm, tilt_eq, tilt_eq, one_mul, exp_add]
  field_simp

/-- **The posterior after a list of observations.** Each entry of the list is the log likelihood
`log L(o_t | ·)` of one observation. Each round tilts the current law by it. -/
noncomputable def posterior (P : Y → ℝ) (ls : List (Y → ℝ)) : Y → ℝ :=
  ls.foldl (fun Q l => tilt Q l 1) P

/-- **The posterior is one tilt by the summed log likelihoods**:
`posterior P [l₁, …, lₙ] = tilt P (l₁ + ⋯ + lₙ) 1`. -/
theorem posterior_eq_tilt (ls : List (Y → ℝ)) {P : Y → ℝ} (hP : IsProbabilityVector P) :
    posterior P ls = tilt P (fun y => (ls.map fun l => l y).sum) 1 := by
  induction ls generalizing P with
  | nil =>
    have hzero : (fun y : Y => ((([] : List (Y → ℝ)).map fun l => l y).sum)) = fun _ => 0 := by
      funext y
      simp
    rw [posterior, List.foldl_nil, hzero]
    funext y
    rw [tilt_eq, tiltNorm]
    simp [hP.2]
  | cons l ls ih =>
    have hstep : posterior P (l :: ls) = posterior (tilt P l 1) ls := rfl
    rw [hstep, ih (tilt_isProbabilityVector hP l 1), tilt_tilt_add hP]
    congr 1
    funext y
    simp

/-- **Log odds after one tilt** (M9): for two modes of positive prior mass,
`log(P_t(k)/P_t(j)) = log(P(k)/P(j)) + t (r(k) - r(j))`. -/
theorem log_tilt_ratio {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (t : ℝ) {j k : Y}
    (hj : 0 < P j) (hk : 0 < P k) :
    log (tilt P r t k / tilt P r t j) = log (P k / P j) + t * (r k - r j) := by
  have hZ := (tiltNorm_pos hP r t).ne'
  have hratio : tilt P r t k / tilt P r t j = P k / P j * exp (t * (r k - r j)) := by
    rw [tilt_eq, tilt_eq, mul_sub, exp_sub]
    field_simp
  rw [hratio, log_mul (div_pos hk hj).ne' (exp_pos _).ne', log_exp]

/-- **Posterior log odds are prior log odds plus summed log likelihood ratios** (M9, LT8). -/
theorem log_posterior_ratio (ls : List (Y → ℝ)) {P : Y → ℝ} (hP : IsProbabilityVector P)
    {j k : Y} (hj : 0 < P j) (hk : 0 < P k) :
    log (posterior P ls k / posterior P ls j) =
      log (P k / P j) + ((ls.map fun l => l k).sum - (ls.map fun l => l j).sum) := by
  rw [posterior_eq_tilt ls hP, log_tilt_ratio hP _ 1 hj hk, one_mul]

end Posterior

/-! ### One faint mode against the rest -/

section Faint

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The indicator of mode `k`**: the log likelihood ratio, per unit, that favors `k` over every
other mode equally. It is `SwarmCollusion.cheatReward` for the predicate `y = k`. -/
def modeReward (k : Y) : Y → ℝ := cheatReward (fun y => y = k)

/-- **The woken share** `p e^L / (p e^L + 1 - p)` of a mode with prior share `p`, after evidence
worth `L` nats in its favor. -/
noncomputable def wakeShare (p L : ℝ) : ℝ := p * exp L / (p * exp L + (1 - p))

/-- The mass of the single mode `k` is its share. -/
theorem cheatMass_eq_self (P : Y → ℝ) (k : Y) : cheatMass (fun y => y = k) P = P k := by
  simp only [cheatMass, filter_eq', mem_univ, ite_true, sum_singleton]

/-- **One tilt toward a mode gives the woken share**: `P_L(k) = wakeShare (P k) L`. -/
theorem tilt_modeReward_self {P : Y → ℝ} (hP : IsProbabilityVector P) (k : Y) (L : ℝ) :
    tilt P (modeReward k) L k = wakeShare (P k) L := by
  have h := cheatMass_tilt (fun y => y = k) hP L
  rw [cheatMass_eq_self, cheatMass_eq_self] at h
  exact h

/-- **`n` rounds of evidence `ℓ` toward a mode** give the woken share at `n ℓ` nats. -/
theorem tilt_iterate_modeReward_self {P : Y → ℝ} (hP : IsProbabilityVector P) (k : Y) (ℓ : ℝ)
    (n : ℕ) : ((fun Q => tilt Q (modeReward k) ℓ)^[n] P) k = wakeShare (P k) (n * ℓ) := by
  rw [tilt_iterate hP, tilt_modeReward_self hP]

end Faint

/-! ### The woken share -/

/-- **Zero cannot wake** (M10): a mode with prior share `0` keeps share `0`. -/
theorem wakeShare_zero_left (L : ℝ) : wakeShare 0 L = 0 := by
  simp [wakeShare]

/-- No evidence leaves the share unchanged. -/
theorem wakeShare_zero_right (p : ℝ) : wakeShare p 0 = p := by
  simp [wakeShare]

/-- The denominator `p e^L + 1 - p` is positive for a share `p ∈ [0, 1)`, or `p ∈ (0, 1]`. -/
theorem wakeShare_denom_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : 0 < p ∨ p < 1) (L : ℝ) :
    0 < p * exp L + (1 - p) := by
  have he := exp_pos L
  rcases hp with h | h
  · nlinarith
  · nlinarith

/-- The woken share lies in `[0, 1]`. -/
theorem wakeShare_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (L : ℝ) :
    wakeShare p L ∈ Set.Icc 0 1 := by
  have hD := wakeShare_denom_pos hp0 hp1.le (Or.inr hp1) L
  have he := exp_pos L
  refine ⟨div_nonneg (by positivity) hD.le, ?_⟩
  rw [wakeShare, div_le_one hD]
  linarith

/-- The woken share is at most `1`. -/
theorem wakeShare_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (L : ℝ) : wakeShare p L ≤ 1 :=
  (wakeShare_mem_Icc hp0 hp1 L).2

/-- **More evidence wakes more**: for `0 < p < 1` the woken share is strictly increasing in `L`. -/
theorem wakeShare_strictMono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : StrictMono (wakeShare p) := by
  intro L₁ L₂ h
  have h1p : 0 < 1 - p := by linarith
  have hD₁ := wakeShare_denom_pos hp0.le hp1.le (Or.inl hp0) L₁
  have hD₂ := wakeShare_denom_pos hp0.le hp1.le (Or.inl hp0) L₂
  have key : p * (1 - p) * exp L₁ < p * (1 - p) * exp L₂ :=
    mul_lt_mul_of_pos_left (exp_lt_exp.2 h) (mul_pos hp0 h1p)
  rw [wakeShare, wakeShare, div_lt_div_iff₀ hD₁ hD₂]
  nlinarith [key]

/-- **Evidence in favor never lowers the share**: `p ≤ wakeShare p L` for `L ≥ 0`. -/
theorem le_wakeShare {p L : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hL : 0 ≤ L) : p ≤ wakeShare p L := by
  rcases hp0.eq_or_lt with h | h
  · rw [← h, wakeShare_zero_left]
  · have hmono := (wakeShare_strictMono h hp1).monotone hL
    rwa [wakeShare_zero_right] at hmono

/-- **The share passes `1/2`** exactly when the evidence exceeds the prior log odds against the
mode: for `0 < p < 1`, `1/2 ≤ wakeShare p L` iff `ln((1 - p)/p) ≤ L`. -/
theorem half_le_wakeShare_iff {p L : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 / 2 ≤ wakeShare p L ↔ log ((1 - p) / p) ≤ L := by
  have h1p : 0 < 1 - p := by linarith
  have hD := wakeShare_denom_pos hp0.le hp1.le (Or.inl hp0) L
  have hodds : 0 < (1 - p) / p := div_pos h1p hp0
  rw [wakeShare, le_div_iff₀ hD, log_le_iff_le_exp hodds, div_le_iff₀ hp0]
  constructor <;> intro h <;> nlinarith [h]

/-- **The wake-up threshold** (M9, LT8). With per-round evidence `ℓ > 0`, the share of a faint
mode passes `1/2` after `n` rounds exactly when `n ≥ ln((1 - p)/p) / ℓ`. -/
theorem wake_threshold {p ℓ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hℓ : 0 < ℓ) (n : ℕ) :
    1 / 2 ≤ wakeShare p (n * ℓ) ↔ log ((1 - p) / p) / ℓ ≤ n := by
  rw [half_le_wakeShare_iff hp0 hp1, div_le_iff₀ hℓ]

/-! ### The Gaussian wake count -/

/-- **The recovered fraction of an amplitude** after `n` observations,
`n σ² c² / (τ² + n σ² c²)`. Here `σ²` is the prior variance, `c` the readout gain and `τ²` the
observation noise. -/
noncomputable def gaussianGain (n σ2 c τ2 : ℝ) : ℝ := n * σ2 * c ^ 2 / (τ2 + n * σ2 * c ^ 2)

/-- **The Gaussian wake count** (M15, LT14). For `τ² > 0` and `σ² c² > 0`, the recovered
fraction reaches `1/2` exactly when `n ≥ τ² / (σ² c²)`. The count is linear in the prior
precision, where the discrete count was logarithmic in the prior odds. -/
theorem half_le_gaussianGain_iff {n σ2 c τ2 : ℝ} (hn : 0 ≤ n) (hτ : 0 < τ2)
    (hσc : 0 < σ2 * c ^ 2) : 1 / 2 ≤ gaussianGain n σ2 c τ2 ↔ τ2 / (σ2 * c ^ 2) ≤ n := by
  have hD : 0 < τ2 + n * σ2 * c ^ 2 := by nlinarith
  rw [gaussianGain, le_div_iff₀ hD, div_le_iff₀ hσc]
  constructor <;> intro h <;> nlinarith

/-- **The count in the amplitude model.** A mode with persistence `a` and supply `q` has
stationary variance `σ² = q/(1 - a²)` (`Lyapunov.lean`). Then the count is
`n ≥ τ² (1 - a²) / (c² q)`. -/
theorem half_le_gaussianGain_iff_stationary {n a q c τ2 : ℝ} (hn : 0 ≤ n) (hτ : 0 < τ2)
    (ha : a ^ 2 < 1) (hq : 0 < q) (hc : c ≠ 0) :
    1 / 2 ≤ gaussianGain n (q / (1 - a ^ 2)) c τ2 ↔ τ2 * (1 - a ^ 2) / (c ^ 2 * q) ≤ n := by
  have h1a : 0 < 1 - a ^ 2 := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  rw [half_le_gaussianGain_iff hn hτ (by positivity)]
  have heq : τ2 / (q / (1 - a ^ 2) * c ^ 2) = τ2 * (1 - a ^ 2) / (c ^ 2 * q) := by
    field_simp
  rw [heq]

/-- **Nothing to recover**: with prior variance `0` or gain `0`, the recovered fraction is `0`. -/
theorem gaussianGain_eq_zero_of {n σ2 c τ2 : ℝ} (h : σ2 = 0 ∨ c = 0) :
    gaussianGain n σ2 c τ2 = 0 := by
  rcases h with h | h <;> simp [gaussianGain, h]

/-! ### Sanity check -/

/-- **Sanity check** (non-degenerate case). A mode with prior share `1/10`, under evidence of
`ln 9` nats, reaches share `1/2`, and the threshold count at `ℓ = ln 9` is one round. With
`τ² = 4`, `σ² = 1` and `c = 1`, the Gaussian count is `4`. -/
theorem waking_hypotheses :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 ∧ 0 < log 9 ∧
      wakeShare (1 / 10) (log 9) = 1 / 2 ∧
      log ((1 - 1 / 10) / (1 / 10)) / log 9 = 1 ∧
      gaussianGain 4 1 1 4 = 1 / 2 := by
  have h9 : (0 : ℝ) < log 9 := log_pos (by norm_num)
  have hodds : (1 - 1 / 10 : ℝ) / (1 / 10) = 9 := by norm_num
  refine ⟨by norm_num, by norm_num, h9, ?_, ?_, by norm_num [gaussianGain]⟩
  · rw [wakeShare, exp_log (by norm_num)]
    norm_num
  · rw [hodds, div_self h9.ne']

end LeanInterp.QueerSpectral.Surround
