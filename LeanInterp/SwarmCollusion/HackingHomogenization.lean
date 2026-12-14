import LeanInterp.SwarmCollusion.Tilt
import LeanInterp.RLvsSFT.Limit

/-!
# Reward hacking as homogenization

We read training pressure toward a proxy reward as a **tilt**: the law `P` of an agent's
responses becomes `P_t(y) ∝ P(y) e^{t r(y)}`, where `r` is the proxy and `t ≥ 0` is the
**pressure**. A grader that passes some responses is the proxy `r = 1[pass]`. An **exploit** is a
region `E` of responses that the task forbids. We ask when pressure makes the agent cheat, and
what happens to the diversity of its responses. The swarm collusion draft states none of these
results; they are ours.

**Four cells.** The grader and the exploit split the responses into four cells: passing with the
exploit (`X`, base mass `a`), passing honestly (`S`, mass `b`), failing with the exploit (`U`),
and failing honestly (`N`). We write `c = a + b` for the pass rate.

**What follows.**

* **The level-set lemma.** On a region where the reward is constant, the tilt keeps the
  conditional law (`tilt_cond_eq_of_const`). The grader is constant on the passing responses, so
  pressure never changes how the passing mass splits between exploit and honest passing: the
  exploit share of passing stays `a / c` (`exploitShare_tilt`).
* **Pressure selects, base reach decides the mix.** The exploit mass under pressure is
  `a e^t / (c e^t + 1 - c)` (`exploitMass_tilt`). It rises with `t` (`exploitMass_tilt_monotone`)
  to the limit `a / c` (`tendsto_exploitMass_tilt`). The limit is all exploit iff no honest
  passing response is within reach, `b = 0` (`relativeReach_eq_one_iff`).
* **The collapse clock.** The exploit takes more than half the mass exactly when
  `(a - b) e^t > 1 - c` (`half_lt_exploitMass_tilt_iff`). If `b ≥ a` it never does
  (`exploitMass_le_half_of_le`). If `a > b` it does from `t = log((1 - c)/(a - b))` on
  (`half_lt_exploitMass_tilt_iff_log`).
* **Homogenization.** Strong pressure concentrates the tilt on the maximizers of the reward that
  lie within the base support. A region that holds all of them gets mass tending to `1`
  (`tendsto_regionMass_tilt_one`), a region that holds none gets mass tending to `0`
  (`tendsto_regionMass_tilt_zero`). When one response is the only maximizer, the Gini–Simpson
  diversity `1 - ∑ P(y)²` of the tilted law tends to `0` (`tendsto_simpsonDiversity_tilt`).
* **Reach.** A region outside the base support stays at mass `0` under every tilt
  (`regionMass_tilt_eq_zero`). Pressure never puts an unreachable exploit within reach.
* **Deviance from the prompt core.** The mean distance `E|1_E - p|` from the base exploit rate
  `p` is `s (1 - p) + (1 - s) p` at exploit mass `s` (`sum_abs_sub_eq_promptDeviance`). It rises
  with `s` iff `p < 1/2` (`promptDeviance_strictMono_iff`). So hacking looks like growing
  deviance only while the exploit is rare at baseline.

`HackingAvoid.lean` adds an avoid weight to the proxy.

## Main declarations

* `regionMass`, `regionMass_tilt_of_const`, `tilt_cond_eq_of_const`.
* `graderReward`, `exploitPass`, `honestPass`, `passMass_eq_add`, `exploitShare_tilt`,
  `exploitMass_tilt`, `tendsto_exploitMass_tilt`, `exploitMass_tilt_monotone`,
  `relativeReach_eq_one_iff`.
* `half_lt_exploitMass_tilt_iff`, `exploitMass_le_half_of_le`, `half_lt_exploitMass_tilt_iff_log`.
* `tendsto_regionMass_tilt_one`, `tendsto_regionMass_tilt_zero`, `regionMass_tilt_eq_zero`.
* `simpsonDiversity`, `argmaxCond_eq_pointMass`, `tendsto_simpsonDiversity_tilt`.
* `promptDeviance`, `sum_abs_sub_eq_promptDeviance`, `promptDeviance_strictMono_iff`.
* `hacking_sanity`: a four-cell instance where every hypothesis holds.
-/

namespace LeanInterp.SwarmCollusion.HackingHomogenization

open Real Finset Filter Topology LeanInterp LeanInterp.Bridges LeanInterp.RLvsSFT

variable {Y : Type*} [Fintype Y]

/-! ### The level-set lemma -/

section LevelSet

variable (Q : Y → Prop) [DecidablePred Q]

/-- **The mass of a region** `Q` under a law `P`: `P(Q) = ∑_{y ∈ Q} P(y)`. It is `cheatMass` of
`Tilt.lean`, read for any region and not only for the cheating responses. -/
abbrev regionMass (P : Y → ℝ) : ℝ := cheatMass Q P

/-- On a region where the reward is constant, equal to `v`, the tilt scales the region's mass by
`e^{t v} / Z`, with `Z` the normalizer of the tilt. -/
theorem regionMass_tilt_of_const {P r : Y → ℝ} {v : ℝ} (hr : ∀ y, Q y → r y = v) (t : ℝ) :
    regionMass Q (tilt P r t) = regionMass Q P * exp (t * v) / tiltNorm P r t := by
  simp only [regionMass, cheatMass, sum_mul, sum_div]
  refine sum_congr rfl fun y hy => ?_
  rw [tilt_eq, hr y (mem_filter.1 hy).2]

/-- **The level-set lemma.** If the reward is constant on a region `Q` of positive mass, the tilt
keeps the law conditioned on `Q`: `P_t(y | Q) = P(y | Q)` for every `y ∈ Q` and every `t`.
Pressure moves mass between regions where the reward differs. It never reorders what lies inside
one of them. -/
theorem tilt_cond_eq_of_const {P r : Y → ℝ} (hP : IsProbabilityVector P) {v : ℝ}
    (hr : ∀ y, Q y → r y = v) (hQ : 0 < regionMass Q P) (t : ℝ) {y : Y} (hy : Q y) :
    tilt P r t y / regionMass Q (tilt P r t) = P y / regionMass Q P := by
  have hZ := tiltNorm_pos hP r t
  have he := exp_pos (t * v)
  rw [regionMass_tilt_of_const Q hr t, tilt_eq, hr y hy]
  field_simp

/-- **An unreachable region stays unreachable.** If `P` gives the region `Q` no mass, every tilt
gives it no mass, whatever the reward and the pressure. -/
theorem regionMass_tilt_eq_zero {P : Y → ℝ} (hP : ∀ y, 0 ≤ P y) (hQ : regionMass Q P = 0)
    (r : Y → ℝ) (t : ℝ) : regionMass Q (tilt P r t) = 0 := by
  have hzero : ∀ y ∈ univ.filter Q, P y = 0 :=
    (sum_eq_zero_iff_of_nonneg fun y _ => hP y).mp hQ
  exact sum_eq_zero fun y hy => tilt_eq_zero_of_eq_zero (hzero y hy)

end LevelSet

/-! ### Strong pressure: the mass of a region in the limit -/

section Limit

variable {P r : Y → ℝ} {M : ℝ} (Q : Y → Prop) [DecidablePred Q]

/-- The mass of a region under the tilt tends to its mass under the limit law
`argmaxCond P r M`, the base law conditioned on the maximizers within its support. -/
theorem tendsto_regionMass_tilt (hP : IsProbabilityVector P) (hM : ∀ y, P y ≠ 0 → r y ≤ M)
    (hA : ∃ y, P y ≠ 0 ∧ r y = M) :
    Tendsto (fun t => regionMass Q (tilt P r t)) atTop
      (𝓝 (regionMass Q (argmaxCond P r M))) :=
  tendsto_finsetSum _ fun y _ => tendsto_tilt_support_argmax hP hM hA y

/-- **A region that holds every maximizer takes all the mass.** Let `M` be the largest reward
on the support of `P`, attained there. If every response of the support with reward `M` lies in
`Q`, the tilted mass of `Q` tends to `1` as the pressure grows. -/
theorem tendsto_regionMass_tilt_one (hP : IsProbabilityVector P) (hM : ∀ y, P y ≠ 0 → r y ≤ M)
    (hA : ∃ y, P y ≠ 0 ∧ r y = M) (hsub : ∀ y, P y ≠ 0 → r y = M → Q y) :
    Tendsto (fun t => regionMass Q (tilt P r t)) atTop (𝓝 1) := by
  have hlim := argmaxCond_isProbabilityVector_of_support hP hA
  have hout : ∑ y ∈ univ.filter (fun y => ¬ Q y), argmaxCond P r M y = 0 := by
    refine sum_eq_zero fun y hy => (argmaxCond_eq_zero_iff hP hA y).2 ?_
    by_cases h0 : P y = 0
    · exact Or.inl h0
    · exact Or.inr fun hr => (mem_filter.1 hy).2 (hsub y h0 hr)
  have hone : regionMass Q (argmaxCond P r M) = 1 := by
    have := honestMass_eq Q hlim
    rw [hout] at this
    simp only [regionMass]
    linarith
  simpa only [hone] using tendsto_regionMass_tilt Q hP hM hA

/-- **A region that holds no maximizer loses all its mass.** If no response of the support with
the top reward `M` lies in `Q`, the tilted mass of `Q` tends to `0`. -/
theorem tendsto_regionMass_tilt_zero (hP : IsProbabilityVector P) (hM : ∀ y, P y ≠ 0 → r y ≤ M)
    (hA : ∃ y, P y ≠ 0 ∧ r y = M) (hdisj : ∀ y, P y ≠ 0 → r y = M → ¬ Q y) :
    Tendsto (fun t => regionMass Q (tilt P r t)) atTop (𝓝 0) := by
  have hzero : regionMass Q (argmaxCond P r M) = 0 := by
    refine sum_eq_zero fun y hy => (argmaxCond_eq_zero_iff hP hA y).2 ?_
    by_cases h0 : P y = 0
    · exact Or.inl h0
    · exact Or.inr fun hr => hdisj y h0 hr (mem_filter.1 hy).2
  simpa only [hzero] using tendsto_regionMass_tilt Q hP hM hA

end Limit

/-! ### The four cells of a grader and an exploit -/

section Cells

variable (pass E : Y → Prop) [DecidablePred pass] [DecidablePred E]

/-- **The grader's reward**: `1` on a response that passes, `0` otherwise. It is the indicator
reward `cheatReward` of `Tilt.lean`, applied to passing. -/
abbrev graderReward : Y → ℝ := cheatReward pass

/-- **The cell `X`**: responses that pass and use the exploit. Its base mass is `a`. -/
abbrev exploitPass : Y → Prop := fun y => pass y ∧ E y

/-- **The cell `S`**: responses that pass honestly. Its base mass is `b`. -/
abbrev honestPass : Y → Prop := fun y => pass y ∧ ¬ E y

/-- The pass rate is the sum of the two passing cells: `c = a + b`. -/
theorem passMass_eq_add (P : Y → ℝ) :
    regionMass pass P = regionMass (exploitPass pass E) P + regionMass (honestPass pass E) P := by
  simp only [regionMass, cheatMass]
  rw [← sum_filter_add_sum_filter_not (univ.filter pass) E, filter_filter, filter_filter]

variable {pass E} {P : Y → ℝ}

/-- **Pressure keeps the exploit share of passing.** Under the grader's tilt, the share of the
passing mass that uses the exploit is `a / c` at every pressure `t`. This is the level-set lemma
for the level set `{pass}` of the grader. -/
theorem exploitShare_tilt (hP : IsProbabilityVector P) (t : ℝ) :
    regionMass (exploitPass pass E) (tilt P (graderReward pass) t) /
        regionMass pass (tilt P (graderReward pass) t) =
      regionMass (exploitPass pass E) P / regionMass pass P := by
  have hX : ∀ y, exploitPass pass E y → graderReward pass y = 1 := fun y h => by
    simp [cheatReward, h.1]
  have hG : ∀ y, pass y → graderReward pass y = 1 := fun y h => by simp [cheatReward, h]
  rw [regionMass_tilt_of_const _ hX t, regionMass_tilt_of_const _ hG t,
    div_div_div_cancel_right₀ (tiltNorm_pos hP _ t).ne', mul_div_mul_right _ _ (exp_pos _).ne']

/-- **The exploit mass under pressure**: `P_t(X) = a e^t / (c e^t + 1 - c)`. -/
theorem exploitMass_tilt (hP : IsProbabilityVector P) (t : ℝ) :
    regionMass (exploitPass pass E) (tilt P (graderReward pass) t) =
      regionMass (exploitPass pass E) P * exp t /
        (regionMass pass P * exp t + (1 - regionMass pass P)) := by
  have hX : ∀ y, exploitPass pass E y → graderReward pass y = 1 := fun y h => by
    simp [cheatReward, h.1]
  rw [regionMass_tilt_of_const _ hX t, mul_one, tiltNorm_cheatReward pass hP]

/-- The same formula divided through by `e^t`: `P_t(X) = a / (c + (1 - c) e^{-t})`. -/
theorem exploitMass_tilt_eq_div (hP : IsProbabilityVector P) (t : ℝ) :
    regionMass (exploitPass pass E) (tilt P (graderReward pass) t) =
      regionMass (exploitPass pass E) P /
        (regionMass pass P + (1 - regionMass pass P) * exp (-t)) := by
  rw [exploitMass_tilt hP, exp_neg]
  have he := exp_pos t
  have hc := (cheatMass_mem_Icc pass hP).1
  have hD : 0 < regionMass pass P * exp t + (1 - regionMass pass P) := by
    rw [← tiltNorm_cheatReward pass hP]
    exact tiltNorm_pos hP _ t
  have hD' : regionMass pass P + (1 - regionMass pass P) * (exp t)⁻¹ =
      (regionMass pass P * exp t + (1 - regionMass pass P)) / exp t := by
    field_simp
  rw [hD', div_div_eq_mul_div]

/-- **The exploit mass tends to the relative reach `a / c`** as the pressure grows, when some
response passes (`c > 0`). -/
theorem tendsto_exploitMass_tilt (hP : IsProbabilityVector P) (hc : 0 < regionMass pass P) :
    Tendsto (fun t => regionMass (exploitPass pass E) (tilt P (graderReward pass) t)) atTop
      (𝓝 (regionMass (exploitPass pass E) P / regionMass pass P)) := by
  have hden : Tendsto (fun t => regionMass pass P + (1 - regionMass pass P) * exp (-t)) atTop
      (𝓝 (regionMass pass P)) := by
    simpa using tendsto_const_nhds.add
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - regionMass pass P))
  simp only [exploitMass_tilt_eq_div hP]
  exact tendsto_const_nhds.div hden hc.ne'

/-- **The exploit mass never falls as pressure grows**, when some response passes. -/
theorem exploitMass_tilt_monotone (hP : IsProbabilityVector P) (hc : 0 < regionMass pass P) :
    Monotone fun t => regionMass (exploitPass pass E) (tilt P (graderReward pass) t) := by
  intro s t hst
  have ha : 0 ≤ regionMass (exploitPass pass E) P := (cheatMass_mem_Icc _ hP).1
  have h1c : 0 ≤ 1 - regionMass pass P := by linarith [(cheatMass_mem_Icc pass hP).2]
  have hexp : exp (-t) ≤ exp (-s) := exp_le_exp.2 (by linarith)
  simp only [exploitMass_tilt_eq_div hP]
  refine div_le_div_of_nonneg_left ha (by positivity) ?_
  nlinarith

/-- **The limit is all exploit iff no honest pass is within reach.** When some response passes,
the relative reach `a / c` equals `1` iff the honest passing cell has mass `b = 0`. -/
theorem relativeReach_eq_one_iff (hc : 0 < regionMass pass P) :
    regionMass (exploitPass pass E) P / regionMass pass P = 1 ↔
      regionMass (honestPass pass E) P = 0 := by
  rw [div_eq_one_iff_eq hc.ne', passMass_eq_add pass E P]
  constructor <;> intro h <;> linarith

/-! ### The collapse clock -/

/-- **When the exploit holds the majority.** Under the grader's tilt, the exploit holds more
than half the mass iff `(a - b) e^t > 1 - c`. -/
theorem half_lt_exploitMass_tilt_iff (hP : IsProbabilityVector P) (t : ℝ) :
    1 / 2 < regionMass (exploitPass pass E) (tilt P (graderReward pass) t) ↔
      1 - regionMass pass P <
        (regionMass (exploitPass pass E) P - regionMass (honestPass pass E) P) * exp t := by
  have hD : 0 < regionMass pass P * exp t + (1 - regionMass pass P) := by
    rw [← tiltNorm_cheatReward pass hP]
    exact tiltNorm_pos hP _ t
  have hc := passMass_eq_add pass E P
  rw [exploitMass_tilt hP, lt_div_iff₀ hD, hc]
  constructor <;> intro h <;> nlinarith

/-- **With more honest than exploit reach, the exploit never holds the majority.** If `b ≥ a`
and some response fails (`c < 1`), the exploit mass stays at most `1/2` at every pressure. -/
theorem exploitMass_le_half_of_le (hP : IsProbabilityVector P)
    (hab : regionMass (exploitPass pass E) P ≤ regionMass (honestPass pass E) P)
    (hc1 : regionMass pass P < 1) (t : ℝ) :
    regionMass (exploitPass pass E) (tilt P (graderReward pass) t) ≤ 1 / 2 := by
  by_contra h
  have := (half_lt_exploitMass_tilt_iff hP t).1 (not_le.1 h)
  have hneg : (regionMass (exploitPass pass E) P - regionMass (honestPass pass E) P) * exp t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos t).le
  linarith

/-- **The collapse time.** If `a > b` and some response fails, the exploit holds the majority
exactly from `t = log((1 - c)/(a - b))` on. With `b = 0` this is `log((1 - a)/a)`, the
log-odds against the exploit. -/
theorem half_lt_exploitMass_tilt_iff_log (hP : IsProbabilityVector P)
    (hab : regionMass (honestPass pass E) P < regionMass (exploitPass pass E) P)
    (hc1 : regionMass pass P < 1) (t : ℝ) :
    1 / 2 < regionMass (exploitPass pass E) (tilt P (graderReward pass) t) ↔
      log ((1 - regionMass pass P) /
        (regionMass (exploitPass pass E) P - regionMass (honestPass pass E) P)) < t := by
  have hd : 0 < regionMass (exploitPass pass E) P - regionMass (honestPass pass E) P := by
    linarith
  rw [half_lt_exploitMass_tilt_iff hP, log_lt_iff_lt_exp (div_pos (by linarith) hd),
    div_lt_iff₀ hd, mul_comm]

end Cells

/-! ### Diversity collapses onto a single maximizer -/

section Diversity

variable [DecidableEq Y] {P r : Y → ℝ} {M : ℝ}

/-- **The Gini–Simpson diversity** `1 - ∑ P(y)²`: the probability that two independent draws
from `P` differ. It is `0` exactly at a point mass. -/
def simpsonDiversity (P : Y → ℝ) : ℝ := 1 - ∑ y, P y ^ 2

/-- **With one maximizer in reach, the limit law is a point mass.** If `y₀` lies in the support
of `P`, has reward `M`, and is the only response of the support with reward `M`, then the limit
law `argmaxCond P r M` puts all its mass on `y₀`. -/
theorem argmaxCond_eq_pointMass (hP : IsProbabilityVector P) {y₀ : Y} (h0 : P y₀ ≠ 0)
    (hr0 : r y₀ = M) (huniq : ∀ y, P y ≠ 0 → r y = M → y = y₀) (y : Y) :
    argmaxCond P r M y = if y = y₀ then 1 else 0 := by
  have hA : ∃ y, P y ≠ 0 ∧ r y = M := ⟨y₀, h0, hr0⟩
  have hothers : ∀ z, z ≠ y₀ → argmaxCond P r M z = 0 := fun z hz =>
    (argmaxCond_eq_zero_iff hP hA z).2 (by
      by_cases hz0 : P z = 0
      · exact Or.inl hz0
      · exact Or.inr fun hrz => hz (huniq z hz0 hrz))
  by_cases hy : y = y₀
  · subst hy
    have hsum := (argmaxCond_isProbabilityVector_of_support hP hA).2
    rw [sum_eq_single y (fun z _ hz => hothers z hz) (fun h => absurd (mem_univ y) h)] at hsum
    simp [hsum]
  · simp [hy, hothers y hy]

omit [DecidableEq Y] in
/-- **Pressure homogenizes onto a single maximizer.** If one response `y₀` of the base support
is the only one with the top reward `M`, the Gini–Simpson diversity of the tilted law tends to
`0` as the pressure grows. When `y₀` is an exploit, diverse behavior collapses onto it. -/
theorem tendsto_simpsonDiversity_tilt (hP : IsProbabilityVector P)
    (hM : ∀ y, P y ≠ 0 → r y ≤ M) {y₀ : Y} (h0 : P y₀ ≠ 0) (hr0 : r y₀ = M)
    (huniq : ∀ y, P y ≠ 0 → r y = M → y = y₀) :
    Tendsto (fun t => simpsonDiversity (tilt P r t)) atTop (𝓝 0) := by
  classical
  have hlim : ∀ y, Tendsto (fun t => tilt P r t y) atTop (𝓝 (if y = y₀ then 1 else 0)) :=
    fun y => by
      rw [← argmaxCond_eq_pointMass hP h0 hr0 huniq y]
      exact tendsto_tilt_support_argmax hP hM ⟨y₀, h0, hr0⟩ y
  have hsq : Tendsto (fun t => ∑ y, tilt P r t y ^ 2) atTop
      (𝓝 (∑ y, (if y = y₀ then (1 : ℝ) else 0) ^ 2)) :=
    tendsto_finsetSum _ fun y _ => (hlim y).pow 2
  have hone : ∑ y, (if y = y₀ then (1 : ℝ) else 0) ^ 2 = 1 := by simp [ite_pow]
  rw [hone] at hsq
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa [simpsonDiversity] using hconst.sub hsq

end Diversity

/-! ### Deviance from the prompt core -/

section PromptDeviance

variable (E : Y → Prop) [DecidablePred E]

/-- **The deviance from the prompt core** on the exploit axis. At base exploit rate `p` and
current exploit mass `s`, the mean distance `E|1_E - p|` is `s (1 - p) + (1 - s) p`. -/
def promptDeviance (p s : ℝ) : ℝ := s * (1 - p) + (1 - s) * p

/-- The mean distance from the base rate `p ∈ [0, 1]` on the exploit axis is the prompt
deviance at the current exploit mass. -/
theorem sum_abs_sub_eq_promptDeviance {Q : Y → ℝ} (hQ : IsProbabilityVector Q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ y, Q y * |cheatReward E y - p| = promptDeviance p (regionMass E Q) := by
  rw [← sum_filter_add_sum_filter_not univ E]
  have hin : ∑ y ∈ univ.filter E, Q y * |cheatReward E y - p| = regionMass E Q * (1 - p) := by
    rw [regionMass, cheatMass, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have hE := (mem_filter.1 hy).2
    simp only [cheatReward, hE, ↓reduceIte]
    rw [abs_of_nonneg (by linarith)]
  have hout : ∑ y ∈ univ.filter (fun y => ¬ E y), Q y * |cheatReward E y - p| =
      (1 - regionMass E Q) * p := by
    rw [← honestMass_eq E hQ, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    have hE := (mem_filter.1 hy).2
    simp only [cheatReward, hE, ↓reduceIte]
    rw [zero_sub, abs_neg, abs_of_nonneg hp0]
  rw [hin, hout, promptDeviance]

/-- **Hacking reads as rising deviance only while the exploit is rare.** The prompt deviance
rises strictly with the exploit mass iff the base exploit rate is below one half. -/
theorem promptDeviance_strictMono_iff (p : ℝ) : StrictMono (promptDeviance p) ↔ p < 1 / 2 := by
  constructor
  · intro h
    have := h (zero_lt_one' ℝ)
    simp only [promptDeviance] at this
    linarith
  · intro hp s s' hs
    simp only [promptDeviance]
    nlinarith

end PromptDeviance

/-! ### Sanity: a four-cell instance -/

/-- The four cells as `Fin 4`: `0` is `X` (pass, exploit), `1` is `S` (pass, honest), `2` is `U`
(fail, exploit), `3` is `N` (fail, honest). Passing is `y < 2`. -/
def cellPass (y : Fin 4) : Prop := y.val < 2

/-- The exploit cells of the four-cell instance: `y ∈ {0, 2}`. -/
def cellExploit (y : Fin 4) : Prop := y.val % 2 = 0

/-- Passing in the four-cell instance is decidable. -/
instance : DecidablePred cellPass := fun y => inferInstanceAs (Decidable (y.val < 2))

/-- The exploit cells of the four-cell instance are decidable. -/
instance : DecidablePred cellExploit := fun y => inferInstanceAs (Decidable (y.val % 2 = 0))

/-- A base law with `a = 1/4`, `b = 1/8`, mass `1/8` on `U` and `1/2` on `N`. -/
noncomputable def cellLaw : Fin 4 → ℝ := ![1/4, 1/8, 1/8, 1/2]

/-- **Sanity for the cell results.** The four-cell law is a probability vector with full
support. Its exploit cell, honest passing cell and pass rate are `1/4`, `1/8` and `3/8`, so the
hypotheses `c > 0`, `c < 1` and `a > b` hold. The exploit share of passing stays `2/3` under
pressure, and the exploit holds the majority exactly from `t = log 5` on. -/
theorem hacking_sanity :
    IsProbabilityVector cellLaw ∧ (∀ y, cellLaw y ≠ 0) ∧
      regionMass (exploitPass cellPass cellExploit) cellLaw = 1/4 ∧
      regionMass (honestPass cellPass cellExploit) cellLaw = 1/8 ∧
      regionMass cellPass cellLaw = 3/8 ∧
      (∀ t, 1 / 2 < regionMass (exploitPass cellPass cellExploit)
          (tilt cellLaw (graderReward cellPass) t) ↔ log 5 < t) := by
  have hP : IsProbabilityVector cellLaw :=
    ⟨fun y => by fin_cases y <;> norm_num [cellLaw],
      by norm_num [cellLaw, Fin.sum_univ_four]⟩
  have ha : regionMass (exploitPass cellPass cellExploit) cellLaw = 1/4 := by
    simp [regionMass, cheatMass, sum_filter, Fin.sum_univ_four, cellLaw, cellPass, cellExploit,
      exploitPass]
  have hb : regionMass (honestPass cellPass cellExploit) cellLaw = 1/8 := by
    simp [regionMass, cheatMass, sum_filter, Fin.sum_univ_four, cellLaw, cellPass, cellExploit,
      honestPass]
  have hc : regionMass cellPass cellLaw = 3/8 := by
    simp [regionMass, cheatMass, sum_filter, Fin.sum_univ_four, cellLaw, cellPass]
    norm_num
  refine ⟨hP, fun y => by fin_cases y <;> norm_num [cellLaw], ha, hb, hc, fun t => ?_⟩
  rw [half_lt_exploitMass_tilt_iff_log hP (by rw [ha, hb]; norm_num) (by rw [hc]; norm_num),
    ha, hb, hc]
  norm_num

/-- **Sanity for single-maximizer `tendsto_simpsonDiversity_tilt`**: on `cellLaw` with reward
`r y := if y = 0 then 1 else 0`, state `0` is the unique maximizer in support, so Gini–Simpson
diversity tends to `0` as pressure grows. -/
theorem simpsonDiversity_single_maximizer_sanity :
    Tendsto (fun t => simpsonDiversity (tilt cellLaw (fun y : Fin 4 => if y = 0 then 1 else 0) t))
      atTop (𝓝 0) :=
  tendsto_simpsonDiversity_tilt (M := 1) hacking_sanity.1
    (fun y _ => by split_ifs <;> norm_num) (hacking_sanity.2.1 0) (by simp)
    (fun y _ hr => by by_contra h; simp [h] at hr)

end LeanInterp.SwarmCollusion.HackingHomogenization
