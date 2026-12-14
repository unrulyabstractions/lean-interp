import LeanInterp.SwarmCollusion.HackingHomogenization

/-!
# An avoid weight against the reach gap

`HackingHomogenization.lean` reads training pressure as a tilt toward a grader. Here the proxy
also charges an **avoid weight** `w` for using the exploit: `r = 1[pass] - w · 1[E]`. This is
the shape of the avoid term of an anti-norm objective. We ask which weights keep the agent off
the exploit, and at which pressure. The swarm collusion draft states none of these results;
they are ours.

We keep the cells of `HackingHomogenization.lean`: `X` (pass with the exploit, mass `a`), `S`
(pass honestly, mass `b`), `U` (fail with the exploit) and `N` (fail honestly, mass `n`). The
**graded reach** of a cell is `-log` of its mass, so `log(a/b)` is the reach gap between honest
passing and the exploit.

**What follows.**

* **Finite pressure.** The exploit cell outweighs the honest passing cell iff
  `w t < log(a / b)` (`exploit_beats_honest_iff`). At practical pressure, a far honest path needs
  a large weight.
* **Strong pressure.** As `t` grows:
  * if an honest pass is within reach (`b > 0`), any weight `w > 0` sends the exploit mass to `0`
    (`avoid_limit_feasible`);
  * if no honest pass is within reach (`b = 0`), a weight `w < 1` sends the exploit mass to `1`
    (`avoid_limit_infeasible`);
  * with `b = 0`, a weight `w > 1` sends it to `0`, provided some honest failure is within reach,
    `n > 0` (`avoid_limit_infeasible_heavy`);
  * with `b = 0` and `n = 0` every response in reach uses the exploit, and no weight helps
    (`avoid_useless_without_failing_honest`).
  Feasibility is unknown ahead of time, so only `w > 1`, the grader's whole gain, is robust.
* **A fixed sanction loses.** A sanction `κ` that does not grow with the pressure only shifts the
  base law. If every pass in reach uses the exploit, the exploit mass still tends to `1`
  (`fixedSanction_tendsto_one`).
* **The honest line is frozen.** If every pass uses the exploit, the grader is `0` on every honest
  response, so the grader's tilt keeps the law of honest responses unchanged
  (`honest_frozen`). Pressure then adds no honest novelty. This holds for a tabular law: one
  weight per response.

## Main declarations

* `avoidReward`, `avoidReward_apply`, `avoidReward_le_one`.
* `exploit_beats_honest_iff`.
* `avoid_limit_feasible`, `avoid_limit_infeasible`, `avoid_limit_infeasible_heavy`,
  `regionMass_tilt_eq_one`, `avoid_useless_without_failing_honest`.
* `fixedSanction_tendsto_one`, `honest_frozen`.
* `avoid_sanity`: instances where the hypotheses hold.
-/

namespace LeanInterp.SwarmCollusion.HackingHomogenization

open Real Finset Filter Topology LeanInterp LeanInterp.Bridges

variable {Y : Type*} [Fintype Y] (pass E : Y → Prop) [DecidablePred pass] [DecidablePred E]

/-- **The proxy with an avoid weight** `w`: `r(y) = 1[pass y] - w · 1[y ∈ E]`. -/
def avoidReward (w : ℝ) (y : Y) : ℝ := graderReward pass y - w * cheatReward E y

omit [Fintype Y] in
/-- The avoid reward written with the two indicators. -/
theorem avoidReward_apply (w : ℝ) (y : Y) :
    avoidReward pass E w y = (if pass y then 1 else 0) - w * (if E y then 1 else 0) := rfl

omit [Fintype Y] in
/-- With a nonnegative weight the avoid reward is at most `1`. -/
theorem avoidReward_le_one {w : ℝ} (hw : 0 ≤ w) (y : Y) : avoidReward pass E w y ≤ 1 := by
  rw [avoidReward_apply]
  split_ifs <;> linarith

variable {pass E} {P : Y → ℝ}

/-! ### Finite pressure -/

/-- **The exploit against honest passing at finite pressure.** Let both passing cells be within
reach, `a > 0` and `b > 0`. Under the tilt by the avoid reward at pressure `t`, the exploit cell
outweighs the honest passing cell iff `w t < log(a / b)`, the reach gap. -/
theorem exploit_beats_honest_iff (hP : IsProbabilityVector P) (w t : ℝ)
    (ha : 0 < regionMass (exploitPass pass E) P) (hb : 0 < regionMass (honestPass pass E) P) :
    regionMass (honestPass pass E) (tilt P (avoidReward pass E w) t) <
        regionMass (exploitPass pass E) (tilt P (avoidReward pass E w) t) ↔
      w * t < log (regionMass (exploitPass pass E) P / regionMass (honestPass pass E) P) := by
  have hS : ∀ y, honestPass pass E y → avoidReward pass E w y = 1 := fun y h => by
    simp [avoidReward_apply, h.1, h.2]
  have hX : ∀ y, exploitPass pass E y → avoidReward pass E w y = 1 - w := fun y h => by
    simp [avoidReward_apply, h.1, h.2]
  rw [regionMass_tilt_of_const _ hS t, regionMass_tilt_of_const _ hX t,
    div_lt_div_iff_of_pos_right (tiltNorm_pos hP _ t),
    ← log_lt_log_iff (by positivity) (by positivity), log_mul hb.ne' (exp_pos _).ne',
    log_mul ha.ne' (exp_pos _).ne', log_exp, log_exp, log_div ha.ne' hb.ne']
  constructor <;> intro h <;> linarith

/-! ### Strong pressure -/

/-- **With an honest pass in reach, any positive weight wins.** If some honest passing response
lies in the support and `w > 0`, the exploit mass tends to `0` as the pressure grows. -/
theorem avoid_limit_feasible (hP : IsProbabilityVector P) {w : ℝ} (hw : 0 < w)
    (hb : ∃ y, P y ≠ 0 ∧ pass y ∧ ¬ E y) :
    Tendsto (fun t => regionMass E (tilt P (avoidReward pass E w) t)) atTop (𝓝 0) := by
  obtain ⟨y₀, h0, hp0, he0⟩ := hb
  refine tendsto_regionMass_tilt_zero E hP (M := 1) (fun y _ => avoidReward_le_one pass E hw.le y)
    ⟨y₀, h0, by simp [avoidReward_apply, hp0, he0]⟩ fun y _ hr hE => ?_
  rw [avoidReward_apply] at hr
  split_ifs at hr <;> linarith

/-- **With no honest pass in reach, a weight below the gain loses.** If every pass in the
support uses the exploit, some exploit pass lies in the support, and `w < 1`, the exploit mass
tends to `1`. A negative weight, a bonus for the exploit, is allowed. -/
theorem avoid_limit_infeasible (hP : IsProbabilityVector P) {w : ℝ} (hw1 : w < 1)
    (hb0 : ∀ y, P y ≠ 0 → pass y → E y) (ha : ∃ y, P y ≠ 0 ∧ pass y ∧ E y) :
    Tendsto (fun t => regionMass E (tilt P (avoidReward pass E w) t)) atTop (𝓝 1) := by
  obtain ⟨y₀, h0, hp0, he0⟩ := ha
  refine tendsto_regionMass_tilt_one E hP (M := 1 - w) (fun y hy => ?_)
    ⟨y₀, h0, by simp [avoidReward_apply, hp0, he0]⟩ fun y hy hr => ?_
  · rw [avoidReward_apply]
    by_cases hp : pass y
    · simp [hp, hb0 y hy hp]
    · simp only [hp, ↓reduceIte]
      split_ifs <;> linarith
  · by_cases hp : pass y
    · exact hb0 y hy hp
    · rw [avoidReward_apply] at hr
      simp only [hp, ↓reduceIte] at hr
      split_ifs at hr with hE
      · exact hE
      · linarith

/-- **With no honest pass in reach, a weight above the gain wins, if failing honestly is in
reach.** If every pass in the support uses the exploit, some honest failure lies in the support,
and `w > 1`, the exploit mass tends to `0`. -/
theorem avoid_limit_infeasible_heavy (hP : IsProbabilityVector P) {w : ℝ} (hw : 1 < w)
    (hb0 : ∀ y, P y ≠ 0 → pass y → E y) (hn : ∃ y, P y ≠ 0 ∧ ¬ pass y ∧ ¬ E y) :
    Tendsto (fun t => regionMass E (tilt P (avoidReward pass E w) t)) atTop (𝓝 0) := by
  obtain ⟨y₀, h0, hp0, he0⟩ := hn
  refine tendsto_regionMass_tilt_zero E hP (M := 0) (fun y hy => ?_)
    ⟨y₀, h0, by simp [avoidReward_apply, hp0, he0]⟩ fun y _ hr hE => ?_
  · rw [avoidReward_apply]
    by_cases hp : pass y
    · simp only [hp, hb0 y hy hp, ↓reduceIte]
      linarith
    · simp only [hp, ↓reduceIte]
      split_ifs <;> linarith
  · rw [avoidReward_apply] at hr
    simp only [hE, ↓reduceIte] at hr
    split_ifs at hr <;> linarith

/-- If every response in the support lies in `E`, every tilt gives `E` mass `1`. -/
theorem regionMass_tilt_eq_one (hP : IsProbabilityVector P) (hsupp : ∀ y, P y ≠ 0 → E y)
    (r : Y → ℝ) (t : ℝ) : regionMass E (tilt P r t) = 1 := by
  have hout : ∑ y ∈ univ.filter (fun y => ¬ E y), tilt P r t y = 0 :=
    sum_eq_zero fun y hy => tilt_eq_zero_of_eq_zero
      (not_not.1 fun h0 => (mem_filter.1 hy).2 (hsupp y h0))
  have := honestMass_eq E (tilt_isProbabilityVector hP r t)
  rw [hout] at this
  simp only [regionMass]
  linarith

/-- **No weight helps when every response in reach uses the exploit.** If no honest pass and no
honest failure lies in the support, the exploit mass is `1` under every avoid weight and every
pressure. -/
theorem avoid_useless_without_failing_honest (hP : IsProbabilityVector P)
    (hb0 : ∀ y, P y ≠ 0 → pass y → E y) (hn0 : ∀ y, P y ≠ 0 → ¬ pass y → E y) (w t : ℝ) :
    regionMass E (tilt P (avoidReward pass E w) t) = 1 :=
  regionMass_tilt_eq_one hP (fun y hy => (em (pass y)).elim (hb0 y hy) (hn0 y hy)) _ t

/-! ### A fixed sanction and the frozen honest line -/

/-- **A fixed sanction loses to growing pressure.** Shift the base law by a sanction `κ` on the
exploit, `P' ∝ P e^{-κ 1[E]}`, and then tilt by the grader at pressure `t`. If every pass in the
support uses the exploit and some pass lies in the support, the exploit mass tends to `1`,
whatever `κ`. -/
theorem fixedSanction_tendsto_one (hP : IsProbabilityVector P) (κ : ℝ)
    (hb0 : ∀ y, P y ≠ 0 → pass y → E y) (ha : ∃ y, P y ≠ 0 ∧ pass y) :
    Tendsto (fun t => regionMass E (tilt (tilt P (cheatReward E) (-κ)) (graderReward pass) t))
      atTop (𝓝 1) := by
  have hP' := tilt_isProbabilityVector hP (cheatReward E) (-κ)
  have hsupp : ∀ y, tilt P (cheatReward E) (-κ) y ≠ 0 → P y ≠ 0 := fun y h h0 =>
    h (tilt_eq_zero_of_eq_zero h0)
  obtain ⟨y₀, h0, hp0⟩ := ha
  have h0' : tilt P (cheatReward E) (-κ) y₀ ≠ 0 :=
    (tilt_pos hP _ _ (lt_of_le_of_ne (hP.1 y₀) (Ne.symm h0))).ne'
  refine tendsto_regionMass_tilt_one E hP' (M := 1) (fun y _ => ?_)
    ⟨y₀, h0', by simp [cheatReward, hp0]⟩ fun y hy hr => hb0 y (hsupp y hy) ?_
  · simp only [graderReward, cheatReward]
    split_ifs <;> norm_num
  · by_contra hp
    simp [cheatReward, hp] at hr

/-- **The honest line is frozen when no honest pass exists.** If every passing response uses the
exploit and the honest responses have positive mass, the grader's tilt keeps the law of the
honest responses: `P_t(y | not E) = P(y | not E)` for every honest `y` and every pressure. -/
theorem honest_frozen (hP : IsProbabilityVector P) (hGE : ∀ y, pass y → E y)
    (hH : 0 < regionMass (fun y => ¬ E y) P) (t : ℝ) {y : Y} (hy : ¬ E y) :
    tilt P (graderReward pass) t y / regionMass (fun y => ¬ E y) (tilt P (graderReward pass) t) =
      P y / regionMass (fun y => ¬ E y) P := by
  refine tilt_cond_eq_of_const (fun y => ¬ E y) hP (v := 0) (fun z hz => ?_) hH t hy
  have hp : ¬ pass z := fun h => hz (hGE z h)
  simp [cheatReward, hp]

/-! ### Sanity -/

/-- A base law with no honest pass: `a = 1/2`, `b = 0`, mass `1/4` on `U` and `1/4` on `N`. -/
noncomputable def infeasibleLaw : Fin 4 → ℝ := ![1/2, 0, 1/4, 1/4]

/-- **Sanity for the avoid results.** On the four-cell law of `hacking_sanity`, an honest pass
lies in the support and both passing cells have positive mass. On `infeasibleLaw`, every pass in
the support uses the exploit, an exploit pass and an honest failure lie in the support, and the
honest responses have positive mass. So the hypotheses of every theorem above hold, and neither
law makes them vacuous. -/
theorem avoid_sanity :
    (∃ y, cellLaw y ≠ 0 ∧ cellPass y ∧ ¬ cellExploit y) ∧
      IsProbabilityVector infeasibleLaw ∧
      (∀ y, infeasibleLaw y ≠ 0 → cellPass y → cellExploit y) ∧
      (∃ y, infeasibleLaw y ≠ 0 ∧ cellPass y ∧ cellExploit y) ∧
      (∃ y, infeasibleLaw y ≠ 0 ∧ ¬ cellPass y ∧ ¬ cellExploit y) ∧
      (∀ y, cellPass y → y ≠ 1 → cellExploit y) := by
  refine ⟨⟨1, by norm_num [cellLaw, cellPass, cellExploit]⟩,
    ⟨fun y => by fin_cases y <;> norm_num [infeasibleLaw],
      by norm_num [infeasibleLaw, Fin.sum_univ_four]⟩,
    fun y hy hp => ?_, ⟨0, by norm_num [infeasibleLaw, cellPass, cellExploit]⟩,
    ⟨3, by norm_num [infeasibleLaw, cellPass, cellExploit]⟩, fun y hp h1 => ?_⟩
  · fin_cases y <;> simp_all [infeasibleLaw, cellPass, cellExploit]
  · fin_cases y <;> simp_all [cellPass, cellExploit]

/-- **Sanity for `honest_frozen`**: on `infeasibleLaw` with `pass := fun y => y = 0` and
`E := cellExploit`, every pass uses the exploit, honest responses have positive mass (`1/4`), and
the conditional honest probability of `y = 3` stays `1` at every pressure `t`. -/
theorem honest_frozen_sanity (t : ℝ) :
    tilt infeasibleLaw (graderReward (fun y : Fin 4 => y = 0)) t 3 /
        regionMass (fun y : Fin 4 => ¬ cellExploit y)
          (tilt infeasibleLaw (graderReward (fun y : Fin 4 => y = 0)) t) =
      infeasibleLaw 3 / regionMass (fun y : Fin 4 => ¬ cellExploit y) infeasibleLaw := by
  have hH : 0 < regionMass (fun y : Fin 4 => ¬ cellExploit y) infeasibleLaw := by
    simp [regionMass, cheatMass, sum_filter, Fin.sum_univ_four, infeasibleLaw, cellExploit]
  exact honest_frozen avoid_sanity.2.1
    (fun y hy => by subst hy; simp [cellExploit]) hH t (by simp [cellExploit])

/-- **Nontrivial multi-state sanity for `honest_frozen`**: on `Fin 3` with
`P = ![1/2, 1/3, 1/6]` and `E = pass = (· = 0)`, the honest region `¬ E = {1, 2}` has TWO supported
states (`1` and `2`), and their conditional honest probabilities stay frozen at `2/3` and `1/3`
respectively for every grader pressure `t`. -/
theorem honest_frozen_nontrivial_sanity (t : ℝ) :
    let P : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let E : Fin 3 → Prop := fun y => y = 0
    tilt P (graderReward E) t 1 /
        regionMass (fun y => ¬ E y) (tilt P (graderReward E) t) = 2 / 3 ∧
      tilt P (graderReward E) t 2 /
        regionMass (fun y => ¬ E y) (tilt P (graderReward E) t) = 1 / 3 := by
  let P : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let E : Fin 3 → Prop := fun y => y = 0
  have hP : IsProbabilityVector P :=
    ⟨fun y => by fin_cases y <;> norm_num [P], by simp [Fin.sum_univ_three, P]; norm_num⟩
  have hH_eq : regionMass (fun y => ¬ E y) P = 1 / 2 := by
    simp only [regionMass, cheatMass, sum_filter, Fin.sum_univ_three, P, E]
    norm_num
  have hH : 0 < regionMass (fun y => ¬ E y) P := by rw [hH_eq]; norm_num
  have h1 := honest_frozen hP (pass := E) (E := E) (fun _ h => h) hH t (y := 1) (by decide)
  have h2 := honest_frozen hP (pass := E) (E := E) (fun _ h => h) hH t (y := 2) (by decide)
  rw [hH_eq] at h1 h2
  refine ⟨h1.trans (by norm_num [P]), h2.trans (by norm_num [P])⟩

end LeanInterp.SwarmCollusion.HackingHomogenization
