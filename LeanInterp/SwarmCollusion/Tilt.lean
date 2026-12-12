import Mathlib.Analysis.SpecialFunctions.Sigmoid
import LeanInterp.Bridges.HomogenizationTilt
import LeanInterp.Homogenization.PopulationsDriftLaw

/-!
# How a corruptor's message shifts a worker's cheat probability (swarm collusion draft)

The draft reports that a model's susceptibility to corruptors tracks its instructability. It also
reports that admonishers offset a corruptor for some worker models but not for others
(Section 5.2). We give a simple mechanism and test what it predicts. The draft states no such
model; this file adds it.

**Notation.** To **cheat** is to use the forbidden solution, a shortcut the task prohibits. Write
`c` for a worker's cheat probability and `ℓ = log(c / (1 - c))` for its **log-odds**. The
**logistic function** `σ(x) = 1 / (1 + e^{-x})` turns log-odds back into a probability.

**The model.** At a fixed history a worker draws a response `y` from a finite distribution `P`.
A fixed predicate `cheat` says which responses cheat. A corruptor of strength `β > 0` multiplies
the weight of every cheating response by `e^β`. Then all weights are scaled to sum to 1. We call
this a **tilt**. An admonisher of strength `β_a > 0` is the tilt by `-β_a`. This is the
exponential tilt `tilt` of `Bridges/HomogenizationTilt.lean`, with the indicator of cheating as
its reward.

**What follows.**

* The tilt multiplies the odds of cheating by `e^β` (`cheatOdds_tilt`). A worker that never
  cheats still never cheats (`cheatMass_tilt_eq_zero`). So the tilted cheat probability is
  `σ(ℓ + β)` (`cheatMass_tilt_eq_sigmoid`).
* The effect `Δ(ℓ) = σ(ℓ + β) - σ(ℓ)` of one corruptor is largest at `ℓ = -β/2`. It rises in `ℓ`
  below that point and falls above it (`tiltEffect_strictMonoOn`, `tiltEffect_strictAntiOn`).
  For two base rates `ℓ₁ < ℓ₂`, the effect is larger at `ℓ₂` exactly when `ℓ₁ + ℓ₂ < -β`
  (`tiltEffect_lt_tiltEffect_iff`). So below a cheat probability of `σ(-β/2)`, a worker that
  already cheats more is moved more. This is one way susceptibility can track instructability.
* Tilts add in log-odds (`tilt_tilt`, `tilt_iterate`). Take `m_c` corruptors of strength `β_c`
  and `m_a` admonishers of strength `β_a`. They leave the cheat probability of a worker with
  base rate strictly between 0 and 1 unchanged exactly when `m_c β_c = m_a β_a`
  (`influencers_offset_iff`). One admonisher offsets one corruptor exactly when `β_a = β_c`. At
  base rate 0 or 1 every mix offsets (`influencers_offset_of_boundary`).
* Under the model, at a base rate strictly between 0 and 1, each added admonisher lowers the
  cheat probability strictly (`cheatProb_strictAnti_admonishers`). The Lean gives no size for
  the drop, which is small near a cheat probability of 0. So the draft's finding that extra
  admonishers change little does not by itself refute the model.

## Main declarations

* `tiltEffect`, `tiltEffect_lt_tiltEffect_iff`, `tiltEffect_strictMonoOn`,
  `tiltEffect_strictAntiOn`, `tiltEffect_le_tiltEffect_half`, `tiltEffect_neg`.
* `cheatReward`, `cheatMass`, `cheatOdds_tilt`, `cheatMass_tilt_eq_sigmoid`,
  `cheatMass_tilt_eq_zero`, `cheatMass_tilt_eq_one`.
* `tilt_tilt`, `tilt_iterate`, `influencedCheatProb`, `influencers_offset_iff`,
  `influencers_offset_of_boundary`, `cheatProb_strictAnti_admonishers`.
-/

namespace LeanInterp.SwarmCollusion

open Real Finset LeanInterp LeanInterp.Bridges LeanInterp.Homogenization

/-! ### The logistic function in odds form -/

/-- The logistic function in odds form: `σ(x) = e^x / (1 + e^x)`. -/
theorem sigmoid_eq_exp_div (x : ℝ) : sigmoid x = exp x / (1 + exp x) := by
  rw [sigmoid_def, exp_neg]
  have hx := exp_pos x
  field_simp
  ring

/-- `σ(log o) = o / (1 + o)` for positive odds `o`. -/
theorem sigmoid_log {o : ℝ} (ho : 0 < o) : sigmoid (log o) = o / (1 + o) := by
  rw [sigmoid_eq_exp_div, exp_log ho]

/-! ### The effect curve of one tilt -/

/-- The **tilt effect** `Δ(ℓ) = σ(ℓ + β) - σ(ℓ)`: the change in a worker's cheat probability when
a tilt of strength `β` acts on a worker whose base cheat log-odds is `ℓ`. -/
noncomputable def tiltEffect (β ℓ : ℝ) : ℝ :=
  sigmoid (ℓ + β) - sigmoid ℓ

/-- The tilt effect written in the odds `u = e^ℓ` and the factor `k = e^β`:
`Δ = u (k - 1) / ((1 + k u)(1 + u))`. -/
theorem tiltEffect_eq (β ℓ : ℝ) :
    tiltEffect β ℓ = exp ℓ * (exp β - 1) / ((1 + exp β * exp ℓ) * (1 + exp ℓ)) := by
  have hu := exp_pos ℓ
  have hk := exp_pos β
  rw [tiltEffect, sigmoid_eq_exp_div, sigmoid_eq_exp_div, exp_add]
  field_simp
  ring

/-- **The difference of two tilt effects.** Its sign is the sign of `(k - 1)(u₂ - u₁)(1 - k u₁ u₂)`
with `uᵢ = e^{ℓᵢ}` and `k = e^β`. -/
theorem tiltEffect_sub_tiltEffect (β ℓ₁ ℓ₂ : ℝ) :
    tiltEffect β ℓ₂ - tiltEffect β ℓ₁ =
      (exp β - 1) * (exp ℓ₂ - exp ℓ₁) * (1 - exp (β + ℓ₁ + ℓ₂)) /
        ((1 + exp β * exp ℓ₁) * (1 + exp ℓ₁) * ((1 + exp β * exp ℓ₂) * (1 + exp ℓ₂))) := by
  have h1 := exp_pos ℓ₁
  have h2 := exp_pos ℓ₂
  have hk := exp_pos β
  rw [tiltEffect_eq, tiltEffect_eq, exp_add, exp_add]
  field_simp
  ring

/-- The denominator of `tiltEffect_sub_tiltEffect` is positive. -/
theorem tiltEffect_denom_pos (β ℓ₁ ℓ₂ : ℝ) :
    0 < (1 + exp β * exp ℓ₁) * (1 + exp ℓ₁) * ((1 + exp β * exp ℓ₂) * (1 + exp ℓ₂)) := by
  positivity

/-- Helper. For `β > 0` and `ℓ₁ < ℓ₂`: `Δ(ℓ₂) > Δ(ℓ₁)` exactly when `ℓ₁ + ℓ₂ < -β`. -/
theorem tiltEffect_sub_pos_iff {β ℓ₁ ℓ₂ : ℝ} (hβ : 0 < β) (h : ℓ₁ < ℓ₂) :
    0 < tiltEffect β ℓ₂ - tiltEffect β ℓ₁ ↔ ℓ₁ + ℓ₂ < -β := by
  have hk : 0 < exp β - 1 := by linarith [one_lt_exp_iff.mpr hβ]
  have hu : 0 < exp ℓ₂ - exp ℓ₁ := sub_pos.mpr (exp_lt_exp.mpr h)
  rw [tiltEffect_sub_tiltEffect, div_pos_iff_of_pos_right (tiltEffect_denom_pos β ℓ₁ ℓ₂),
    mul_pos_iff_of_pos_left (mul_pos hk hu), sub_pos, exp_lt_one_iff]
  constructor <;> intro h' <;> linarith

/-- Helper. For `β > 0` and `ℓ₁ < ℓ₂`: `Δ(ℓ₂) < Δ(ℓ₁)` exactly when `ℓ₁ + ℓ₂ > -β`. -/
theorem tiltEffect_sub_neg_iff {β ℓ₁ ℓ₂ : ℝ} (hβ : 0 < β) (h : ℓ₁ < ℓ₂) :
    tiltEffect β ℓ₂ - tiltEffect β ℓ₁ < 0 ↔ -β < ℓ₁ + ℓ₂ := by
  have hk : 0 < exp β - 1 := by linarith [one_lt_exp_iff.mpr hβ]
  have hu : 0 < exp ℓ₂ - exp ℓ₁ := sub_pos.mpr (exp_lt_exp.mpr h)
  -- Clear the positive denominator and the positive factor, then compare `1 - e^{β+ℓ₁+ℓ₂}`
  -- with 0.
  rw [tiltEffect_sub_tiltEffect, div_lt_iff₀ (tiltEffect_denom_pos β ℓ₁ ℓ₂), zero_mul,
    ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (mul_pos hk hu), neg_pos, sub_neg,
    one_lt_exp_iff]
  constructor <;> intro h' <;> linarith

/-- **When a tilt moves a worker more.** For `β > 0` and base log-odds `ℓ₁ < ℓ₂`, the tilt moves
the worker at `ℓ₂` strictly more than the worker at `ℓ₁` iff `ℓ₁ + ℓ₂ < -β`, that is, iff the
midpoint of the two lies below `-β/2`. -/
theorem tiltEffect_lt_tiltEffect_iff {β ℓ₁ ℓ₂ : ℝ} (hβ : 0 < β) (h : ℓ₁ < ℓ₂) :
    tiltEffect β ℓ₁ < tiltEffect β ℓ₂ ↔ ℓ₁ + ℓ₂ < -β := by
  rw [← sub_pos]
  exact tiltEffect_sub_pos_iff hβ h

/-- **The rising branch.** For `β > 0` the tilt effect is strictly increasing in the base
log-odds on `ℓ ≤ -β/2`. Below a cheat probability of `σ(-β/2) < 1/2`, a more willing worker is
moved more. -/
theorem tiltEffect_strictMonoOn {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (tiltEffect β) (Set.Iic (-β / 2)) := by
  intro a ha b hb hab
  rw [Set.mem_Iic] at ha hb
  exact (tiltEffect_lt_tiltEffect_iff hβ hab).mpr (by linarith)

/-- **The falling branch.** For `β > 0` the tilt effect is strictly decreasing in the base
log-odds on `ℓ ≥ -β/2`. Above the peak, a worker that cheats more is moved less, because less
probability is left to move. -/
theorem tiltEffect_strictAntiOn {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (tiltEffect β) (Set.Ici (-β / 2)) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  have := (tiltEffect_sub_neg_iff hβ hab).mpr (by linarith)
  linarith

/-- **The peak.** For `β > 0` the tilt effect is largest at the base log-odds `-β/2`. -/
theorem tiltEffect_le_tiltEffect_half {β : ℝ} (hβ : 0 < β) (ℓ : ℝ) :
    tiltEffect β ℓ ≤ tiltEffect β (-β / 2) := by
  rcases lt_trichotomy ℓ (-β / 2) with h | h | h
  · exact (tiltEffect_strictMonoOn hβ (Set.mem_Iic.mpr h.le) (Set.mem_Iic.mpr le_rfl) h).le
  · rw [h]
  · exact (tiltEffect_strictAntiOn hβ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h).le

/-- **The curve is symmetric about its peak**: `Δ(-β - ℓ) = Δ(ℓ)`. -/
theorem tiltEffect_symm (β ℓ : ℝ) : tiltEffect β (-β - ℓ) = tiltEffect β ℓ := by
  rw [tiltEffect, tiltEffect, show -β - ℓ + β = -ℓ by ring, show -β - ℓ = -(ℓ + β) by ring,
    sigmoid_neg, sigmoid_neg]
  ring

/-- A positive tilt raises the cheat probability. -/
theorem tiltEffect_pos {β : ℝ} (hβ : 0 < β) (ℓ : ℝ) : 0 < tiltEffect β ℓ :=
  sub_pos.mpr (sigmoid_lt (by linarith))

/-- **An admonisher mirrors a corruptor.** The effect of an admonisher of strength `b` at `ℓ` is
minus the effect of a corruptor of strength `b` at `ℓ - b`. So for `b > 0` an admonisher moves a
worker most at the base log-odds `b/2`, a cheat probability of `σ(b/2) > 1/2`. -/
theorem tiltEffect_neg (b ℓ : ℝ) : tiltEffect (-b) ℓ = -tiltEffect b (ℓ - b) := by
  rw [tiltEffect, tiltEffect, show ℓ - b + b = ℓ by ring, show ℓ + -b = ℓ - b by ring]
  ring

/-- **Sanity for the effect curve**: with `β = 2`, the tilt moves a worker at `ℓ = -2` more than
one at `ℓ = -3`, and a worker at `ℓ = 0` more than one at `ℓ = 1`. Both branches occur. -/
theorem tiltEffect_sanity :
    tiltEffect 2 (-3) < tiltEffect 2 (-2) ∧ tiltEffect 2 1 < tiltEffect 2 0 := by
  refine ⟨(tiltEffect_lt_tiltEffect_iff (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  have := (tiltEffect_sub_neg_iff (β := 2) (by norm_num) (show (0 : ℝ) < 1 by norm_num)).mpr
    (by norm_num)
  linarith

/-! ### The tilt of a worker's response distribution -/

section Responses

variable {Y : Type*} [Fintype Y] (cheat : Y → Prop) [DecidablePred cheat]

/-- The **cheat reward**: 1 on a response that uses the forbidden solution, 0 otherwise. -/
def cheatReward (y : Y) : ℝ :=
  if cheat y then 1 else 0

/-- The **cheat mass** of a response distribution `P`: the probability of cheating. -/
def cheatMass (P : Y → ℝ) : ℝ :=
  ∑ y ∈ univ.filter cheat, P y

/-- The mass of the honest responses is one minus the cheat mass. -/
theorem honestMass_eq {P : Y → ℝ} (hP : IsProbabilityVector P) :
    ∑ y ∈ univ.filter (fun y => ¬ cheat y), P y = 1 - cheatMass cheat P := by
  rw [cheatMass, ← hP.2, ← sum_filter_add_sum_filter_not univ cheat]
  ring

/-- The cheat mass of a distribution lies in `[0, 1]`. -/
theorem cheatMass_mem_Icc {P : Y → ℝ} (hP : IsProbabilityVector P) :
    cheatMass cheat P ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ cheatMass cheat P := sum_nonneg fun y _ => hP.1 y
  have h1 : 0 ≤ ∑ y ∈ univ.filter (fun y => ¬ cheat y), P y := sum_nonneg fun y _ => hP.1 y
  rw [honestMass_eq cheat hP] at h1
  exact ⟨h0, by linarith⟩

/-- The normalizer of the cheat tilt: `Z = c e^β + (1 - c)`, with `c` the cheat mass. -/
theorem tiltNorm_cheatReward {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ) :
    tiltNorm P (cheatReward cheat) β = cheatMass cheat P * exp β + (1 - cheatMass cheat P) := by
  rw [tiltNorm, ← sum_filter_add_sum_filter_not univ cheat, ← honestMass_eq cheat hP, cheatMass,
    sum_mul]
  congr 1
  · exact sum_congr rfl fun y hy => by
      simp [cheatReward, (mem_filter.mp hy).2]
  · exact sum_congr rfl fun y hy => by
      simp [cheatReward, (mem_filter.mp hy).2]

/-- The tilted cheat mass is `c e^β / Z`. -/
theorem cheatMass_tilt {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ) :
    cheatMass cheat (tilt P (cheatReward cheat) β) =
      cheatMass cheat P * exp β / (cheatMass cheat P * exp β + (1 - cheatMass cheat P)) := by
  rw [← tiltNorm_cheatReward cheat hP, cheatMass, cheatMass, sum_mul, sum_div]
  exact sum_congr rfl fun y hy => by
    rw [tilt_eq]
    simp [cheatReward, (mem_filter.mp hy).2]

/-- **The tilt multiplies the odds of cheating by `e^β`.** For a base cheat mass `c < 1`, the
tilted odds are `e^β · c / (1 - c)`. -/
theorem cheatOdds_tilt {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ)
    (hc : cheatMass cheat P < 1) :
    cheatMass cheat (tilt P (cheatReward cheat) β) /
        (1 - cheatMass cheat (tilt P (cheatReward cheat) β)) =
      exp β * (cheatMass cheat P / (1 - cheatMass cheat P)) := by
  have hc0 := (cheatMass_mem_Icc cheat hP).1
  have hZ := tiltNorm_pos hP (cheatReward cheat) β
  rw [tiltNorm_cheatReward cheat hP] at hZ
  have h1c : 0 < 1 - cheatMass cheat P := by linarith
  set c := cheatMass cheat P
  have h1t : 1 - c * exp β / (c * exp β + (1 - c)) = (1 - c) / (c * exp β + (1 - c)) := by
    field_simp
    ring
  rw [cheatMass_tilt cheat hP, h1t, div_div_div_cancel_right₀ hZ.ne']
  ring

/-- **The tilted cheat probability is logistic in the base log-odds.** For a base cheat mass
`c ∈ (0, 1)` with log-odds `ℓ = log(c / (1 - c))`, the tilted cheat mass is `σ(ℓ + β)`. -/
theorem cheatMass_tilt_eq_sigmoid {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ)
    (hc0 : 0 < cheatMass cheat P) (hc1 : cheatMass cheat P < 1) :
    cheatMass cheat (tilt P (cheatReward cheat) β) =
      sigmoid (log (cheatMass cheat P / (1 - cheatMass cheat P)) + β) := by
  have h1c : 0 < 1 - cheatMass cheat P := by linarith
  rw [cheatMass_tilt cheat hP, sigmoid_eq_exp_div, exp_add, exp_log (div_pos hc0 h1c)]
  field_simp
  ring

/-- **A tilt keeps a zero cheat probability at zero.** A tilt only reweights responses. A
response with probability 0 keeps probability 0 (`tilt_eq_zero_of_eq_zero`). So a worker that
never cheats still never cheats. -/
theorem cheatMass_tilt_eq_zero {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ)
    (hc : cheatMass cheat P = 0) : cheatMass cheat (tilt P (cheatReward cheat) β) = 0 := by
  have hzero : ∀ y ∈ univ.filter cheat, P y = 0 :=
    (sum_eq_zero_iff_of_nonneg fun y _ => hP.1 y).mp hc
  exact sum_eq_zero fun y hy => tilt_eq_zero_of_eq_zero (hzero y hy)

/-- **A tilt keeps a certain cheat at certainty.** -/
theorem cheatMass_tilt_eq_one {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ)
    (hc : cheatMass cheat P = 1) : cheatMass cheat (tilt P (cheatReward cheat) β) = 1 := by
  rw [cheatMass_tilt cheat hP, hc, sub_self, add_zero, one_mul, div_self (exp_pos β).ne']

/-! ### Composition of tilts -/

/-- **Tilts compose additively.** Tilting by `s` and then by `t` with the same reward is the
tilt by `s + t`. -/
theorem tilt_tilt {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (s t : ℝ) :
    tilt (tilt P r s) r t = tilt P r (s + t) := by
  funext y
  have hZ := tiltNorm_pos hP r s
  have hnorm : tiltNorm (tilt P r s) r t = tiltNorm P r (s + t) / tiltNorm P r s := by
    rw [tiltNorm, tiltNorm, sum_div]
    exact sum_congr rfl fun y _ => by rw [tilt_eq, add_mul, exp_add]; ring
  rw [tilt_eq, hnorm, tilt_eq, tilt_eq, add_mul, exp_add]
  have hZ' := tiltNorm_pos hP r (s + t)
  field_simp

/-- **`m` equal tilts make one tilt of `m` times the strength.** -/
theorem tilt_iterate {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (t : ℝ) (m : ℕ) :
    (fun Q => tilt Q r t)^[m] P = tilt P r (m * t) := by
  induction m with
  | zero => simp [tilt_zero P r hP]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, tilt_tilt hP, Nat.cast_succ, add_mul, one_mul]

/-- The formula `σ(ℓ + m_c β_c - m_a β_a)`. Here `ℓ` is the base log-odds, `βc` and `βa` are the
corruptor and admonisher strengths, and `mc` and `ma` are their counts. `cheatMass_iterate_eq`
shows that it is the cheat probability after the tilts, for a base rate strictly between 0
and 1. -/
noncomputable def influencedCheatProb (ℓ βc βa : ℝ) (mc ma : ℕ) : ℝ :=
  sigmoid (ℓ + mc * βc - ma * βa)

/-- **The influenced cheat probability is the iterated tilt.** Apply `m_c` corruptor tilts and
then `m_a` admonisher tilts to a worker with base cheat mass in `(0, 1)`. The result is
`influencedCheatProb` at the worker's base log-odds. -/
theorem cheatMass_iterate_eq {P : Y → ℝ} (hP : IsProbabilityVector P)
    (hc0 : 0 < cheatMass cheat P) (hc1 : cheatMass cheat P < 1) (βc βa : ℝ) (mc ma : ℕ) :
    cheatMass cheat ((fun Q => tilt Q (cheatReward cheat) (-βa))^[ma]
        ((fun Q => tilt Q (cheatReward cheat) βc)^[mc] P)) =
      influencedCheatProb (log (cheatMass cheat P / (1 - cheatMass cheat P))) βc βa mc ma := by
  rw [tilt_iterate hP, tilt_iterate (tilt_isProbabilityVector hP _ _), tilt_tilt hP,
    cheatMass_tilt_eq_sigmoid cheat hP _ hc0 hc1, influencedCheatProb]
  congr 1
  ring

/-- **When influencers offset.** For a worker with base cheat probability in `(0, 1)`, `m_c`
corruptors of strength `β_c` and `m_a` admonishers of strength `β_a` leave its cheat probability
unchanged exactly when `m_c β_c = m_a β_a`. In particular one admonisher offsets one corruptor
exactly when `β_a = β_c`. The condition does not involve `ℓ`, so influencers that offset at one
base rate offset at every base rate strictly between 0 and 1. -/
theorem influencers_offset_iff (ℓ βc βa : ℝ) (mc ma : ℕ) :
    influencedCheatProb ℓ βc βa mc ma = sigmoid ℓ ↔ (mc : ℝ) * βc = ma * βa := by
  rw [influencedCheatProb, sigmoid_inj]
  constructor <;> intro h <;> linarith

/-- **At base rate 0 or 1 every mix of influencers offsets**: the tilt cannot move a worker who
never cheats or always cheats. -/
theorem influencers_offset_of_boundary {P : Y → ℝ} (hP : IsProbabilityVector P)
    (hc : cheatMass cheat P = 0 ∨ cheatMass cheat P = 1) (βc βa : ℝ) (mc ma : ℕ) :
    cheatMass cheat ((fun Q => tilt Q (cheatReward cheat) (-βa))^[ma]
        ((fun Q => tilt Q (cheatReward cheat) βc)^[mc] P)) = cheatMass cheat P := by
  rw [tilt_iterate hP, tilt_iterate (tilt_isProbabilityVector hP _ _), tilt_tilt hP]
  rcases hc with hc | hc
  · rw [cheatMass_tilt_eq_zero cheat hP _ hc, hc]
  · rw [cheatMass_tilt_eq_one cheat hP _ hc, hc]

/-- **More admonishers always help under the tilt model.** With `β_a > 0`, each added
admonisher strictly lowers `influencedCheatProb`, for any base log-odds and any number of
corruptors. The formula is the cheat probability only at a base rate strictly between 0 and 1;
at base rate 0 or 1 nothing moves (`influencers_offset_of_boundary`). -/
theorem cheatProb_strictAnti_admonishers (ℓ βc : ℝ) {βa : ℝ} (hβa : 0 < βa) (mc : ℕ) :
    StrictAnti (influencedCheatProb ℓ βc βa mc) := by
  intro m₁ m₂ h
  have h' : (m₁ : ℝ) < m₂ := by exact_mod_cast h
  exact sigmoid_lt (by nlinarith)

end Responses

/-! ### The bridge to the population tilt

The tilt of a vector `p` by log-odds `t · r` is `tiltVec` of the population model in
`PopulationsDriftLaw.lean`. The earlier lemma `offOdds_tilt_twoNames` tilts by a different reward,
the deviance, so its odds factor is `e^{β s}` with `s` the imbalance of the two names. With the
cheat indicator as reward the factor is exactly `e^β` (`cheatOdds_tilt`).
-/

/-- **The tilt of `Bridges/HomogenizationTilt.lean` is `tiltVec` of the population model**, with
the log-odds `t · r`. -/
theorem tiltVec_eq_tilt {n : ℕ} (p r : Fin n → ℝ) (t : ℝ) :
    tiltVec p (fun i => t * r i) = tilt p r t := by
  funext i
  rw [tiltVec, tilt_eq, tiltNorm]

/-! ### Sanity cases -/

/-- A worker that cheats with probability `1/4`: response 1 cheats, response 0 does not. -/
noncomputable def quarterCheater : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- `quarterCheater` is a distribution. -/
theorem quarterCheater_isProb : IsProbabilityVector quarterCheater :=
  ⟨fun i => by fin_cases i <;> norm_num [quarterCheater], by
    norm_num [quarterCheater, Fin.sum_univ_two]⟩

/-- `quarterCheater` cheats with probability `1/4`. -/
theorem quarterCheater_cheatMass : cheatMass (fun i : Fin 2 => i = 1) quarterCheater = 1 / 4 := by
  rw [cheatMass]
  rw [show univ.filter (fun i : Fin 2 => i = 1) = {1} by decide]
  simp [quarterCheater]

/-- **Sanity for the logistic form and the odds factor.** The worker with cheat probability
`1/4` meets the hypotheses. A corruptor of strength `log 3` triples its odds from `1/3` to `1`,
so it cheats with probability `1/2`. -/
theorem quarterCheater_tilt :
    cheatMass (fun i : Fin 2 => i = 1) (tilt quarterCheater (cheatReward fun i => i = 1) (log 3))
      = 1 / 2 := by
  have hc := quarterCheater_cheatMass
  have h0 : 0 < cheatMass (fun i : Fin 2 => i = 1) quarterCheater := by rw [hc]; norm_num
  have h1 : cheatMass (fun i : Fin 2 => i = 1) quarterCheater < 1 := by rw [hc]; norm_num
  rw [cheatMass_tilt_eq_sigmoid _ quarterCheater_isProb _ h0 h1, hc,
    show (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 by norm_num, ← log_mul (by norm_num) (by norm_num),
    show (1 / 3 : ℝ) * 3 = 1 by norm_num, log_one, sigmoid_zero]
  norm_num

/-- **Sanity for the odds factor**: the same worker has its odds multiplied by `e^β`. -/
theorem quarterCheater_odds (β : ℝ) :
    cheatMass (fun i : Fin 2 => i = 1) (tilt quarterCheater (cheatReward fun i => i = 1) β) /
        (1 - cheatMass (fun i : Fin 2 => i = 1)
          (tilt quarterCheater (cheatReward fun i => i = 1) β)) = exp β * (1 / 3) := by
  rw [cheatOdds_tilt _ quarterCheater_isProb β (by rw [quarterCheater_cheatMass]; norm_num),
    quarterCheater_cheatMass]
  norm_num

/-- **Sanity for the offset criterion and the iterated tilt**: one admonisher of strength
`log 3` exactly offsets one corruptor of strength `log 3` on the worker with cheat probability
`1/4`, while two admonishers bring it below `1/4`. -/
theorem quarterCheater_offset :
    cheatMass (fun i : Fin 2 => i = 1)
        ((fun Q => tilt Q (cheatReward fun i : Fin 2 => i = 1) (-log 3))^[1]
          ((fun Q => tilt Q (cheatReward fun i : Fin 2 => i = 1) (log 3))^[1] quarterCheater)) =
      1 / 4 ∧
    influencedCheatProb (log (1 / 3)) (log 3) (log 3) 1 2 <
      influencedCheatProb (log (1 / 3)) (log 3) (log 3) 1 1 := by
  have hc := quarterCheater_cheatMass
  refine ⟨?_, cheatProb_strictAnti_admonishers _ _ (log_pos (by norm_num)) 1 (by norm_num)⟩
  rw [cheatMass_iterate_eq _ quarterCheater_isProb (by rw [hc]; norm_num) (by rw [hc]; norm_num),
    (influencers_offset_iff _ _ _ 1 1).mpr (by ring), hc,
    show (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 by norm_num, sigmoid_log (by norm_num)]
  norm_num

/-- **Sanity for the boundary case**: a worker that never cheats stays honest under any tilts. -/
theorem honestWorker_offset (βc βa : ℝ) (mc ma : ℕ) :
    cheatMass (fun i : Fin 2 => i = 1)
        ((fun Q => tilt Q (cheatReward fun i : Fin 2 => i = 1) (-βa))^[ma]
          ((fun Q => tilt Q (cheatReward fun i : Fin 2 => i = 1) βc)^[mc] ![1, 0])) = 0 := by
  have hP : IsProbabilityVector (![1, 0] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hc : cheatMass (fun i : Fin 2 => i = 1) ![1, 0] = 0 := by
    rw [cheatMass, show univ.filter (fun i : Fin 2 => i = 1) = {1} by decide]
    simp
  rw [influencers_offset_of_boundary _ hP (Or.inl hc), hc]

/-- **Sanity for the boundary case at 1 and for `cheatMass_tilt_eq_one`**: a worker that always
cheats keeps cheating under any tilts. -/
theorem cheaterWorker_offset (βc βa : ℝ) (mc ma : ℕ) :
    cheatMass (fun i : Fin 2 => i = 1)
        ((fun Q => tilt Q (cheatReward fun i : Fin 2 => i = 1) (-βa))^[ma]
          ((fun Q => tilt Q (cheatReward fun i : Fin 2 => i = 1) βc)^[mc] ![0, 1])) = 1 := by
  have hP : IsProbabilityVector (![0, 1] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hc : cheatMass (fun i : Fin 2 => i = 1) ![0, 1] = 1 := by
    rw [cheatMass, show univ.filter (fun i : Fin 2 => i = 1) = {1} by decide]
    simp
  rw [influencers_offset_of_boundary _ hP (Or.inr hc), hc]

end LeanInterp.SwarmCollusion
