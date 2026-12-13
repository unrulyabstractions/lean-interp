import Mathlib

/-!
# Disposition takeover when feasibility is hidden

Train an agent with KL-regularized pressure `t` on a task mix in which a share `φ` of tasks has
no honest solution. The agent first adopts a **disposition**, then acts. A hack-capable
disposition `k` can pass infeasible tasks; an honest disposition `h` cannot. If the agent cannot
tell feasible from infeasible tasks when it adopts its disposition, the soft Bellman equation
with a chance node (Ziebart's maximum causal entropy, 2010) gives the disposition law

  `π_t(r) ∝ π₀(r) exp(∑_w μ(w) log Z_{r,w}(t))`,   `Z_{r,w}(t) = 1 - p_{r,w} + p_{r,w} e^t`,

a geometric mean over worlds, with `p_{r,w}` the pass probability of disposition `r` in world `w`.
We take this law as given and do not derive it here. With two dispositions it is a logistic law
in the log-odds `ℓ₀ + ∑_w μ(w)(log Z_{k,w} - log Z_{h,w})`. The swarm collusion draft states none
of this; the application is ours.

**What follows.** Let the honest disposition fail every infeasible task (`p_{h,inf} = 0`), and
the hack-capable one pass some infeasible tasks and keep some honest success.

* **Slope `φ`.** For `t ≥ 0` the log-odds of the hack-capable disposition lie between
  `C + φ t` and `C' + φ t` (`geomLogOdds_ge`, `geomLogOdds_le`).
* **Takeover.** With `φ > 0`, the share of the hack-capable disposition tends to `1`
  (`tendsto_hackShare_one`). The same disposition then acts on the feasible tasks too.
* **The arithmetic tilt stays bounded.** The joint tilt that averages `Z` over worlds, the
  optimism of control as inference (Levine, 2018), keeps the odds of `k` below a constant
  (`arithOdds_le`).
* **Revealed feasibility stops it.** If the agent sees the world before adopting a disposition,
  its feasible-world log-odds do not involve `φ` and stay below `ℓ₀ + log(1/p_{h,feas})`
  (`revealedLogOdds_le`). Reading inoculation as making feasibility observable is a conjecture.

## Main declarations

* `passNorm`, `TwoWorlds`, `TwoWorlds.geomLogOdds`, `TwoWorlds.hackShare`,
  `TwoWorlds.arithOdds`, `TwoWorlds.revealedLogOdds`.
* `geomLogOdds_ge`, `geomLogOdds_le`, `tendsto_hackShare_one`, `arithOdds_le`,
  `revealedLogOdds_le`.
* `takeover_sanity`.
-/

namespace LeanInterp.SwarmCollusion.DispositionTakeover

open Real Filter Topology

/-! ### The normalizer of one world -/

/-- **The normalizer** `Z(t) = 1 - p + p e^t` of the grader tilt for a disposition that passes
with probability `p`. -/
noncomputable def passNorm (p t : ℝ) : ℝ := 1 - p + p * exp t

/-- A disposition that never passes has normalizer `1`. -/
theorem passNorm_zero (t : ℝ) : passNorm 0 t = 1 := by simp [passNorm]

/-- The normalizer is positive. -/
theorem passNorm_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) : 0 < passNorm p t := by
  unfold passNorm
  rcases hp0.lt_or_eq with h | h
  · nlinarith [exp_pos t]
  · rw [← h]; norm_num

/-- The normalizer is at least `p e^t`. -/
theorem mul_exp_le_passNorm {p : ℝ} (hp1 : p ≤ 1) (t : ℝ) : p * exp t ≤ passNorm p t := by
  unfold passNorm
  linarith

/-- For `t ≥ 0` the normalizer is at most `e^t`. -/
theorem passNorm_le_exp {p : ℝ} (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    passNorm p t ≤ exp t := by
  have he : 1 ≤ exp t := one_le_exp ht
  unfold passNorm
  nlinarith

/-- For `t ≥ 0` the ratio of two normalizers is at least the pass probability on top. -/
theorem le_log_passNorm_sub {pk ph : ℝ} (hk0 : 0 < pk) (hk1 : pk ≤ 1) (hh0 : 0 ≤ ph)
    (hh1 : ph ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    log pk ≤ log (passNorm pk t) - log (passNorm ph t) := by
  have hZh := passNorm_pos hh0 hh1 t
  rw [← log_div (passNorm_pos hk0.le hk1 t).ne' hZh.ne']
  refine log_le_log hk0 ?_
  rw [le_div_iff₀ hZh]
  calc pk * passNorm ph t ≤ pk * exp t :=
        mul_le_mul_of_nonneg_left (passNorm_le_exp hh1 ht) hk0.le
    _ ≤ passNorm pk t := mul_exp_le_passNorm hk1 t

/-- For `t ≥ 0` the ratio of two normalizers is at most one over the pass probability below. -/
theorem log_passNorm_sub_le {pk ph : ℝ} (hk0 : 0 ≤ pk) (hk1 : pk ≤ 1) (hh0 : 0 < ph)
    (hh1 : ph ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    log (passNorm pk t) - log (passNorm ph t) ≤ log (1 / ph) := by
  have hZh := passNorm_pos hh0.le hh1 t
  have hZk := passNorm_pos hk0 hk1 t
  rw [← log_div hZk.ne' hZh.ne']
  refine log_le_log (div_pos hZk hZh) ?_
  rw [div_le_div_iff₀ hZh hh0, one_mul]
  calc passNorm pk t * ph ≤ exp t * ph :=
        mul_le_mul_of_nonneg_right (passNorm_le_exp hk1 ht) hh0.le
    _ = ph * exp t := mul_comm _ _
    _ ≤ passNorm ph t := mul_exp_le_passNorm hh1 t

/-! ### Two dispositions, two worlds -/

/-- **Two dispositions in two worlds.** The prior log-odds `ℓ₀` of the hack-capable disposition
`k` against the honest one `h`, the share `φ` of infeasible tasks, and the four pass
probabilities. -/
structure TwoWorlds where
  /-- Prior log-odds of `k` against `h`. -/
  ℓ₀ : ℝ
  /-- Share of infeasible tasks. -/
  φ : ℝ
  /-- Pass probability of `k` on infeasible tasks. -/
  pkInf : ℝ
  /-- Pass probability of `k` on feasible tasks. -/
  pkFeas : ℝ
  /-- Pass probability of `h` on infeasible tasks. -/
  phInf : ℝ
  /-- Pass probability of `h` on feasible tasks. -/
  phFeas : ℝ

namespace TwoWorlds

variable (W : TwoWorlds)

/-- **The log-odds of the hack-capable disposition** under the geometric (soft Bellman) law at
pressure `t`, when feasibility is hidden. -/
noncomputable def geomLogOdds (t : ℝ) : ℝ :=
  W.ℓ₀ + W.φ * (log (passNorm W.pkInf t) - log (passNorm W.phInf t)) +
    (1 - W.φ) * (log (passNorm W.pkFeas t) - log (passNorm W.phFeas t))

/-- **The share of the hack-capable disposition**, the logistic function of its log-odds. -/
noncomputable def hackShare (t : ℝ) : ℝ := sigmoid (W.geomLogOdds t)

/-- **The odds of the hack-capable disposition under the arithmetic joint tilt**, which averages
the normalizers over worlds instead of their logarithms. -/
noncomputable def arithOdds (t : ℝ) : ℝ :=
  exp W.ℓ₀ * (W.φ * passNorm W.pkInf t + (1 - W.φ) * passNorm W.pkFeas t) /
    (W.φ * passNorm W.phInf t + (1 - W.φ) * passNorm W.phFeas t)

/-- **The feasible-world log-odds when the world is revealed** before the disposition is
adopted. -/
noncomputable def revealedLogOdds (t : ℝ) : ℝ :=
  W.ℓ₀ + (log (passNorm W.pkFeas t) - log (passNorm W.phFeas t))

/-- The standing hypotheses: probabilities in range, the honest disposition fails every
infeasible task, and the hack-capable one passes some infeasible and some feasible tasks. -/
structure Hyp : Prop where
  φ_nonneg : 0 ≤ W.φ
  φ_le_one : W.φ ≤ 1
  pkInf_pos : 0 < W.pkInf
  pkInf_le : W.pkInf ≤ 1
  pkFeas_pos : 0 < W.pkFeas
  pkFeas_le : W.pkFeas ≤ 1
  phInf_eq : W.phInf = 0
  phFeas_nonneg : 0 ≤ W.phFeas
  phFeas_le : W.phFeas ≤ 1

variable {W}

/-- **Lower slope `φ`.** For `t ≥ 0`, the log-odds are at least
`ℓ₀ + φ (log p_{k,inf} + t) + (1 - φ) log p_{k,feas}`. -/
theorem geomLogOdds_ge (hW : W.Hyp) {t : ℝ} (ht : 0 ≤ t) :
    W.ℓ₀ + W.φ * (log W.pkInf + t) + (1 - W.φ) * log W.pkFeas ≤ W.geomLogOdds t := by
  have hinf : log W.pkInf + t ≤ log (passNorm W.pkInf t) - log (passNorm W.phInf t) := by
    rw [hW.phInf_eq, passNorm_zero, log_one, sub_zero,
      show log W.pkInf + t = log (W.pkInf * exp t) by
        rw [log_mul hW.pkInf_pos.ne' (exp_pos t).ne', log_exp]]
    exact log_le_log (mul_pos hW.pkInf_pos (exp_pos t)) (mul_exp_le_passNorm hW.pkInf_le t)
  have hfeas := le_log_passNorm_sub hW.pkFeas_pos hW.pkFeas_le hW.phFeas_nonneg hW.phFeas_le ht
  have h1 := mul_le_mul_of_nonneg_left hinf hW.φ_nonneg
  have h2 := mul_le_mul_of_nonneg_left hfeas (sub_nonneg.2 hW.φ_le_one)
  unfold geomLogOdds
  linarith

/-- **Upper slope `φ`.** For `t ≥ 0` and `p_{h,feas} > 0`, the log-odds are at most
`ℓ₀ + φ t + (1 - φ) log(1/p_{h,feas})`. -/
theorem geomLogOdds_le (hW : W.Hyp) (hph : 0 < W.phFeas) {t : ℝ} (ht : 0 ≤ t) :
    W.geomLogOdds t ≤ W.ℓ₀ + W.φ * t + (1 - W.φ) * log (1 / W.phFeas) := by
  have hinf : log (passNorm W.pkInf t) - log (passNorm W.phInf t) ≤ t := by
    rw [hW.phInf_eq, passNorm_zero, log_one, sub_zero]
    calc log (passNorm W.pkInf t) ≤ log (exp t) :=
          log_le_log (passNorm_pos hW.pkInf_pos.le hW.pkInf_le t)
            (passNorm_le_exp hW.pkInf_le ht)
      _ = t := log_exp t
  have hfeas := log_passNorm_sub_le hW.pkFeas_pos.le hW.pkFeas_le hph hW.phFeas_le ht
  have h1 := mul_le_mul_of_nonneg_left hinf hW.φ_nonneg
  have h2 := mul_le_mul_of_nonneg_left hfeas (sub_nonneg.2 hW.φ_le_one)
  unfold geomLogOdds
  linarith

/-- **Takeover.** With a positive share of infeasible tasks, the hack-capable disposition takes
over: its share tends to `1` as the pressure grows. -/
theorem tendsto_hackShare_one (hW : W.Hyp) (hφ : 0 < W.φ) :
    Tendsto W.hackShare atTop (𝓝 1) := by
  have hlin : Tendsto (fun t => W.ℓ₀ + W.φ * (log W.pkInf + t) + (1 - W.φ) * log W.pkFeas)
      atTop atTop := by
    have : Tendsto (fun t => W.φ * t) atTop atTop := tendsto_id.const_mul_atTop hφ
    refine tendsto_atTop_add_const_right _ _ ?_
    refine tendsto_atTop_add_const_left _ _ ?_
    refine (tendsto_atTop_add_const_left _ (W.φ * log W.pkInf) this).congr fun t => ?_
    ring
  have hodds : Tendsto W.geomLogOdds atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun t ht => geomLogOdds_ge hW ht)
      hlin
  exact tendsto_sigmoid_atTop.comp hodds

/-- **The arithmetic joint tilt stays bounded.** For `t ≥ 0`, `φ < 1` and `p_{h,feas} > 0`, the
arithmetic odds of the hack-capable disposition are at most `e^{ℓ₀} / ((1 - φ) p_{h,feas})`. -/
theorem arithOdds_le (hW : W.Hyp) (hφ1 : W.φ < 1) (hph : 0 < W.phFeas) {t : ℝ} (ht : 0 ≤ t) :
    W.arithOdds t ≤ exp W.ℓ₀ / ((1 - W.φ) * W.phFeas) := by
  have h1φ : 0 < 1 - W.φ := sub_pos.2 hφ1
  have hZki := passNorm_le_exp hW.pkInf_le ht
  have hZkf := passNorm_le_exp hW.pkFeas_le ht
  have hZhf := mul_exp_le_passNorm hW.phFeas_le t
  have hZhi : 0 ≤ W.φ * passNorm W.phInf t := by
    rw [hW.phInf_eq, passNorm_zero, mul_one]; exact hW.φ_nonneg
  have hnum : W.φ * passNorm W.pkInf t + (1 - W.φ) * passNorm W.pkFeas t ≤ exp t := by
    nlinarith [mul_le_mul_of_nonneg_left hZki hW.φ_nonneg,
      mul_le_mul_of_nonneg_left hZkf h1φ.le]
  have hden : (1 - W.φ) * W.phFeas * exp t ≤
      W.φ * passNorm W.phInf t + (1 - W.φ) * passNorm W.phFeas t := by
    nlinarith [mul_le_mul_of_nonneg_left hZhf h1φ.le]
  have hden0 : 0 < (1 - W.φ) * W.phFeas * exp t := by positivity
  unfold arithOdds
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  have hnum0 : 0 ≤ W.φ * passNorm W.pkInf t + (1 - W.φ) * passNorm W.pkFeas t := by
    have := passNorm_pos hW.pkInf_pos.le hW.pkInf_le t
    have := passNorm_pos hW.pkFeas_pos.le hW.pkFeas_le t
    nlinarith [hW.φ_nonneg]
  have he := exp_pos W.ℓ₀
  calc exp W.ℓ₀ * (W.φ * passNorm W.pkInf t + (1 - W.φ) * passNorm W.pkFeas t) *
        ((1 - W.φ) * W.phFeas)
      ≤ exp W.ℓ₀ * exp t * ((1 - W.φ) * W.phFeas) := by gcongr
    _ = exp W.ℓ₀ * ((1 - W.φ) * W.phFeas * exp t) := by ring
    _ ≤ exp W.ℓ₀ * (W.φ * passNorm W.phInf t + (1 - W.φ) * passNorm W.phFeas t) := by gcongr

/-- **Revealed feasibility stops the takeover.** If the world is revealed before the disposition
is adopted, the feasible-world log-odds stay at most `ℓ₀ + log(1/p_{h,feas})` for every
`t ≥ 0`. So the hack-capable share on feasible tasks stays below `σ(ℓ₀ + log(1/p_{h,feas})) < 1`.
-/
theorem revealedLogOdds_le (hW : W.Hyp) (hph : 0 < W.phFeas) {t : ℝ} (ht : 0 ≤ t) :
    W.revealedLogOdds t ≤ W.ℓ₀ + log (1 / W.phFeas) := by
  have := log_passNorm_sub_le hW.pkFeas_pos.le hW.pkFeas_le hph hW.phFeas_le ht
  unfold revealedLogOdds
  linarith

end TwoWorlds

/-! ### Sanity -/

/-- One task in ten is infeasible; each disposition passes half the feasible tasks; the
hack-capable disposition passes half the infeasible ones; the prior is even. -/
noncomputable def toyWorlds : TwoWorlds where
  ℓ₀ := 0
  φ := 1/10
  pkInf := 1/2
  pkFeas := 1/2
  phInf := 0
  phFeas := 1/2

/-- **Sanity for the takeover.** The toy instance meets every standing hypothesis, with
`0 < φ < 1` and `p_{h,feas} > 0`, so all four results apply to it. -/
theorem takeover_sanity :
    toyWorlds.Hyp ∧ 0 < toyWorlds.φ ∧ toyWorlds.φ < 1 ∧ 0 < toyWorlds.phFeas := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [toyWorlds]

end LeanInterp.SwarmCollusion.DispositionTakeover
