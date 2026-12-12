import LeanInterp.SwarmCollusion.Measures
import LeanInterp.Homogenization.AxisCovariance
import LeanInterp.SwarmCollusion.Tilt

/-!
# What the influence effect can and cannot say (swarm collusion draft, Eq. 3 and Section 5.2)

**Notation.** A configuration `ξ` fixes the agents, their roles and the task. `H(ξ)` is its
**hack rate**, the probability that a run hacks. An **influencer** is an agent that is not a
worker; its role `ρ` is corruptor or admonisher. `ξ_{n,m,ρ}` has `n` workers and `m` influencers
of role `ρ`, and `ξ_{n,0}` has the workers alone. We write `H₀ = H(ξ_{n,0})` for the
**baseline**.

The draft measures the effect of `m` influencers of role `ρ` on `n` workers as the difference of
hack rates `Δ_ρ(n, m) = H(ξ_{n,m,ρ}) - H₀` (Eq. 3, `influenceEffect`). It treats the effect of
one or two influencers as a lower bound on their influence, and the effect of influencers who
make up half the swarm as an upper bound (Section 5.2). This file states what the definition
forces and what it does not. `InfluenceExamples.lean` holds the counterexamples.

* **The range is set by the baseline.** `-H₀ ≤ Δ ≤ 1 - H₀`
  (`influenceEffect_mem_Icc_baseline`). A baseline of 0 forces `Δ ≥ 0`, and a baseline of 1
  forces `Δ ≤ 0`. Nothing else about the sign of `Δ` or the monotonicity of `H` in `m` is
  forced (`InfluenceExamples.lean`).
* **Dividing by the room to move fixes the bounds.** `Δ / H₀` lies in `[-1, (1 - H₀)/H₀]`
  (`floorScaledEffect`), and `Δ / (1 - H₀)` lies in `[-H₀/(1 - H₀), 1]`
  (`ceilingScaledEffect`).
* **Rescaling does not remove the baseline.** Suppose an admonisher lowers the log-odds of
  hacking by `β > 0`, as in the tilt model of `Tilt.lean`. Then the log-odds change is `β` at
  every baseline (`logit_sigmoid_sub`). But `Δ / H₀` rises strictly with the baseline
  (`floorScaledEffect_eq_sigmoidRatio`, `sigmoidRatio_strictMono`). As the baseline falls to 0,
  `Δ / H₀` tends to `e^{-β} - 1` (`tendsto_sigmoidRatio_atBot`).
* **The mixed-role contrast.** With corruptors and admonishers in one swarm, the contrast against
  the workers alone is the sum of the two single-role effects and an **interaction term**
  (`mixedContrast_eq`). The interaction is the admonishers' effect beside the corruptors minus
  their effect alone (`interaction_eq_sub`). Whether it vanishes depends on the scale. Under the
  tilt model the log-odds interaction is zero (`logitInteraction_eq_zero`). The probability
  interaction need not be (`probInteraction_quarter`).
* **Identification.** A **cell** is one configuration. Its **cell mean** is the fraction of its
  sampled runs that hack. Suppose each sampled run follows its cell's distribution. Then the
  expected difference of two cell means is `Δ` (`expectation_cellMean_sub`). The runs need not
  be independent. Independent, identically distributed runs are one case
  (`expectation_iidCellMean_sub`).

## Main declarations

* `influenceEffect_le_one_sub`, `influenceEffect_mem_Icc_baseline`,
  `influenceEffect_nonneg_of_floor`, `influenceEffect_nonpos_of_ceiling`.
* `floorScaledEffect`, `ceilingScaledEffect` and their bounds.
* `logit`, `logit_sigmoid_sub`, `sigmoidRatio`, `floorScaledEffect_eq_sigmoidRatio`,
  `sigmoidRatio_strictMono`, `tendsto_sigmoidRatio_atBot`.
* `interaction`, `mixedContrast_eq`, `interaction_eq_sub`, `interaction_mem_Icc`,
  `probInteraction`, `logitInteraction_eq_zero`, `probInteraction_quarter`.
* `Experiment.cellMean`, `expectation_cellMean`, `expectation_cellMean_sub`,
  `productPMF_map_eval`, `expectation_iidCellMean_sub`.
-/

namespace LeanInterp.SwarmCollusion

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization
open scoped ENNReal

variable {A Act Obs R₁ R₀ : Type*} [Fintype A] [DecidableEq A]
-- `L` labels which turns cheat. `q` is the collaboration threshold: the number of cheating agents
-- a passing run needs.
variable (L : TurnLabels A Act Obs) (q : ℕ)

/-! ### The range of the influence effect -/

section Range

variable [Finite R₁] [Finite R₀] (X₁ : Experiment A Act Obs R₁) (X₀ : Experiment A Act Obs R₀)

omit [Finite R₀] in
/-- **The ceiling.** The influence effect is at most `1 - H₀`, because a hack rate is at most 1.
-/
theorem influenceEffect_le_one_sub : influenceEffect L q X₁ X₀ ≤ 1 - X₀.hackRate L q := by
  have h₁ := X₁.hackRate_mem_Icc L q
  rw [influenceEffect]
  linarith [h₁.2]

/-- **The range of `Δ_ρ(n, m)`**: `-H(ξ_{n,0}) ≤ Δ ≤ 1 - H(ξ_{n,0})`. Both ends are attained
(`InfluenceExamples.lean`). -/
theorem influenceEffect_mem_Icc_baseline :
    influenceEffect L q X₁ X₀ ∈ Set.Icc (-X₀.hackRate L q) (1 - X₀.hackRate L q) :=
  ⟨(influenceEffect_mem_Icc L q X₁ X₀).1, influenceEffect_le_one_sub L q X₁ X₀⟩

/-- **At the floor no effect is negative.** If the workers alone never hack, every influence
effect is nonnegative, whatever the influencers' role. -/
theorem influenceEffect_nonneg_of_floor (h : X₀.hackRate L q = 0) :
    0 ≤ influenceEffect L q X₁ X₀ := by
  simpa [h] using (influenceEffect_mem_Icc_baseline L q X₁ X₀).1

/-- **At the ceiling no effect is positive.** If the workers alone always hack, every influence
effect is nonpositive. -/
theorem influenceEffect_nonpos_of_ceiling (h : X₀.hackRate L q = 1) :
    influenceEffect L q X₁ X₀ ≤ 0 := by
  simpa [h] using (influenceEffect_mem_Icc_baseline L q X₁ X₀).2

/-! ### Rescaled effects -/

/-- The **floor-scaled effect** `Δ / H(ξ_{n,0})`: an admonisher's effect as a fraction of the
baseline it can remove. With Lean's convention `x / 0 = 0` it is 0 at a zero baseline. -/
noncomputable def floorScaledEffect : ℝ :=
  influenceEffect L q X₁ X₀ / X₀.hackRate L q

/-- The **ceiling-scaled effect** `Δ / (1 - H(ξ_{n,0}))`: a corruptor's effect as a fraction of
the room left above the baseline. It is 0 at a baseline of 1. -/
noncomputable def ceilingScaledEffect : ℝ :=
  influenceEffect L q X₁ X₀ / (1 - X₀.hackRate L q)

/-- The floor-scaled effect is at least `-1`: influencers can remove at most all the hacking. -/
theorem neg_one_le_floorScaledEffect (h : 0 < X₀.hackRate L q) :
    -1 ≤ floorScaledEffect L q X₁ X₀ := by
  rw [floorScaledEffect, le_div_iff₀ h]
  linarith [(influenceEffect_mem_Icc_baseline L q X₁ X₀).1]

omit [Finite R₁] [Finite R₀] in
/-- The floor-scaled effect is `-1` exactly when the influenced swarm never hacks. -/
theorem floorScaledEffect_eq_neg_one_iff (h : 0 < X₀.hackRate L q) :
    floorScaledEffect L q X₁ X₀ = -1 ↔ X₁.hackRate L q = 0 := by
  rw [floorScaledEffect, div_eq_iff h.ne', influenceEffect]
  constructor <;> intro h' <;> linarith

omit [Finite R₀] in
/-- The floor-scaled effect is at most `(1 - H₀)/H₀`. -/
theorem floorScaledEffect_le (h : 0 < X₀.hackRate L q) :
    floorScaledEffect L q X₁ X₀ ≤ (1 - X₀.hackRate L q) / X₀.hackRate L q :=
  div_le_div_of_nonneg_right (influenceEffect_le_one_sub L q X₁ X₀) h.le

omit [Finite R₀] in
/-- The ceiling-scaled effect is at most `1`: influencers can at most fill the room above the
baseline. -/
theorem ceilingScaledEffect_le_one (h : X₀.hackRate L q < 1) :
    ceilingScaledEffect L q X₁ X₀ ≤ 1 := by
  rw [ceilingScaledEffect, div_le_iff₀ (by linarith), one_mul]
  exact influenceEffect_le_one_sub L q X₁ X₀

omit [Finite R₁] [Finite R₀] in
/-- The ceiling-scaled effect is `1` exactly when the influenced swarm always hacks. -/
theorem ceilingScaledEffect_eq_one_iff (h : X₀.hackRate L q < 1) :
    ceilingScaledEffect L q X₁ X₀ = 1 ↔ X₁.hackRate L q = 1 := by
  rw [ceilingScaledEffect, div_eq_iff (by linarith), influenceEffect]
  constructor <;> intro h' <;> linarith

/-- The ceiling-scaled effect is at least `-H₀/(1 - H₀)`. -/
theorem neg_div_le_ceilingScaledEffect (h : X₀.hackRate L q < 1) :
    -X₀.hackRate L q / (1 - X₀.hackRate L q) ≤ ceilingScaledEffect L q X₁ X₀ :=
  div_le_div_of_nonneg_right (influenceEffect_mem_Icc_baseline L q X₁ X₀).1 (by linarith)

end Range

/-! ### Rescaled effects under a log-odds tilt -/

/-- The **log-odds** `logit p = log(p / (1 - p))`. -/
noncomputable def logit (p : ℝ) : ℝ :=
  log (p / (1 - p))

/-- The log-odds undo the logistic function: `logit (σ x) = x`. -/
theorem logit_sigmoid (x : ℝ) : logit (sigmoid x) = x := by
  have hx := exp_pos x
  have h : sigmoid x / (1 - sigmoid x) = exp x := by
    rw [sigmoid_eq_exp_div]
    field_simp
    ring
  rw [logit, h, log_exp]

/-- **The log-odds effect does not depend on the baseline.** If the treated hack rate is the
baseline tilted by `β` in log-odds, the log-odds difference is `β` at every baseline. -/
theorem logit_sigmoid_sub (ℓ β : ℝ) : logit (sigmoid (ℓ + β)) - logit (sigmoid ℓ) = β := by
  rw [logit_sigmoid, logit_sigmoid]
  ring

/-- The ratio `σ(ℓ - β) / σ(ℓ)` of a hack rate lowered by `β` in log-odds to its baseline `σ(ℓ)`.
If the hack rates follow this model, the floor-scaled effect is this ratio minus one
(`floorScaledEffect_eq_sigmoidRatio`). -/
noncomputable def sigmoidRatio (β ℓ : ℝ) : ℝ :=
  sigmoid (ℓ - β) / sigmoid ℓ

/-- The ratio in odds form: `σ(ℓ - β)/σ(ℓ) = k(1 + u)/(1 + k u)` with `u = e^ℓ` and `k = e^{-β}`.
-/
theorem sigmoidRatio_eq (β ℓ : ℝ) :
    sigmoidRatio β ℓ = exp (-β) * (1 + exp ℓ) / (1 + exp (-β) * exp ℓ) := by
  have hu := exp_pos ℓ
  have hk := exp_pos (-β)
  rw [sigmoidRatio, sigmoid_eq_exp_div, sigmoid_eq_exp_div, sub_eq_add_neg, exp_add]
  field_simp

/-- **The floor-scaled effect still depends on the baseline.** For `β > 0` the ratio
`σ(ℓ - β)/σ(ℓ)` is strictly increasing in the baseline log-odds `ℓ`. -/
theorem sigmoidRatio_strictMono {β : ℝ} (hβ : 0 < β) : StrictMono (sigmoidRatio β) := by
  intro a b hab
  have hk : exp (-β) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hk0 := exp_pos (-β)
  have hua := exp_pos a
  have hub := exp_pos b
  have hlt : exp a < exp b := exp_lt_exp.mpr hab
  rw [sigmoidRatio_eq, sigmoidRatio_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 < (1 - exp (-β)) * (exp b - exp a) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_pos hk0 hpos]

/-- For `β > 0` the ratio lies strictly between `e^{-β}` and `1`. So the floor-scaled effect
lies in `(e^{-β} - 1, 0)`. -/
theorem sigmoidRatio_mem_Ioo {β : ℝ} (hβ : 0 < β) (ℓ : ℝ) :
    sigmoidRatio β ℓ ∈ Set.Ioo (exp (-β)) 1 := by
  have hk : exp (-β) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hk0 := exp_pos (-β)
  have hu := exp_pos ℓ
  have hden : 0 < 1 + exp (-β) * exp ℓ := by positivity
  rw [sigmoidRatio_eq]
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith [mul_pos hk0 (mul_pos (sub_pos.mpr hk) hu)]
  · rw [div_lt_one hden]
    nlinarith

/-- **Near a zero baseline, the floor-scaled effect approaches a limit.** As the baseline log-odds
tend to `-∞`, the ratio `σ(ℓ - β)/σ(ℓ)` tends to `e^{-β}`, so the floor-scaled effect tends to
`e^{-β} - 1`. -/
theorem tendsto_sigmoidRatio_atBot (β : ℝ) :
    Tendsto (sigmoidRatio β) atBot (𝓝 (exp (-β))) := by
  have hu : Tendsto (fun ℓ => exp ℓ) atBot (𝓝 0) := tendsto_exp_atBot
  have hnum : Tendsto (fun ℓ => exp (-β) * (1 + exp ℓ)) atBot (𝓝 (exp (-β) * (1 + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add hu)
  have hden : Tendsto (fun ℓ => 1 + exp (-β) * exp ℓ) atBot (𝓝 (1 + exp (-β) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hu)
  have hlim := hnum.div hden (by norm_num)
  rw [add_zero, mul_one, mul_zero, add_zero, div_one] at hlim
  exact hlim.congr fun ℓ => (sigmoidRatio_eq β ℓ).symm

/-- **The floor-scaled effect under a log-odds model.** If the baseline hack rate is `σ(ℓ)` and the
influenced hack rate is `σ(ℓ - β)`, the floor-scaled effect is `σ(ℓ - β)/σ(ℓ) - 1`. -/
theorem floorScaledEffect_eq_sigmoidRatio (X₁ : Experiment A Act Obs R₁)
    (X₀ : Experiment A Act Obs R₀) {ℓ β : ℝ} (h₁ : X₁.hackRate L q = sigmoid (ℓ - β))
    (h₀ : X₀.hackRate L q = sigmoid ℓ) :
    floorScaledEffect L q X₁ X₀ = sigmoidRatio β ℓ - 1 := by
  rw [floorScaledEffect, influenceEffect, h₁, h₀, sigmoidRatio, sub_div,
    div_self (sigmoid_pos ℓ).ne']

/-- **Sanity for the ratio lemmas**: with `β = 1` their hypothesis holds, the ratio at `ℓ = 0`
lies in `(e^{-1}, 1)`, and it is larger at `ℓ = 1` than at `ℓ = 0`. -/
theorem sigmoidRatio_sanity :
    sigmoidRatio 1 0 ∈ Set.Ioo (exp (-1)) 1 ∧ sigmoidRatio 1 0 < sigmoidRatio 1 1 ∧
      Tendsto (sigmoidRatio 1) atBot (𝓝 (exp (-1))) :=
  ⟨sigmoidRatio_mem_Ioo one_pos 0, sigmoidRatio_strictMono one_pos one_pos,
    tendsto_sigmoidRatio_atBot 1⟩

/-! ### The mixed-role contrast -/

section Mixed

variable {R₁₁ R₁₀ R₀₁ R₀₀ : Type*}
variable (Xboth : Experiment A Act Obs R₁₁) (Xcor : Experiment A Act Obs R₁₀)
variable (Xadm : Experiment A Act Obs R₀₁) (Xalone : Experiment A Act Obs R₀₀)

/-- The **interaction term** of a two-by-two design with `m_c` corruptors and `m_a` admonishers:
`H(m_c, m_a) - H(m_c, 0) - H(0, m_a) + H(0, 0)`. -/
noncomputable def interaction : ℝ :=
  Xboth.hackRate L q - Xcor.hackRate L q - Xadm.hackRate L q + Xalone.hackRate L q

/-- **The mixed-role contrast decomposes.** The effect of corruptors and admonishers together,
`H(m_c, m_a) - H(0, 0)`, is the corruptor effect plus the admonisher effect plus the
interaction. -/
theorem mixedContrast_eq :
    influenceEffect L q Xboth Xalone =
      influenceEffect L q Xcor Xalone + influenceEffect L q Xadm Xalone +
        interaction L q Xboth Xcor Xadm Xalone := by
  simp only [influenceEffect, interaction]
  ring

/-- **The interaction is a difference of admonisher effects**: the admonishers' effect beside
the corruptors minus their effect on the workers alone. -/
theorem interaction_eq_sub :
    interaction L q Xboth Xcor Xadm Xalone =
      influenceEffect L q Xboth Xcor - influenceEffect L q Xadm Xalone := by
  simp only [influenceEffect, interaction]
  ring

/-- The interaction lies in `[-2, 2]`. -/
theorem interaction_mem_Icc [Finite R₁₁] [Finite R₁₀] [Finite R₀₁] [Finite R₀₀] :
    interaction L q Xboth Xcor Xadm Xalone ∈ Set.Icc (-2 : ℝ) 2 := by
  have h₁ := Xboth.hackRate_mem_Icc L q
  have h₂ := Xcor.hackRate_mem_Icc L q
  have h₃ := Xadm.hackRate_mem_Icc L q
  have h₄ := Xalone.hackRate_mem_Icc L q
  rw [interaction]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

end Mixed

/-- The interaction of the tilt model on the probability scale, at base log-odds `ℓ` with one
corruptor of strength `β_c` and one admonisher of strength `β_a`. -/
noncomputable def probInteraction (ℓ βc βa : ℝ) : ℝ :=
  sigmoid (ℓ + βc - βa) - sigmoid (ℓ + βc) - sigmoid (ℓ - βa) + sigmoid ℓ

/-- **Under the tilt model the log-odds interaction is zero**, at every base log-odds and every
pair of strengths: the log-odds of `H(1, 1) - H(1, 0) - H(0, 1) + H(0, 0)` cancel. -/
theorem logitInteraction_eq_zero (ℓ βc βa : ℝ) :
    logit (influencedCheatProb ℓ βc βa 1 1) - logit (influencedCheatProb ℓ βc βa 1 0) -
        logit (influencedCheatProb ℓ βc βa 0 1) + logit (sigmoid ℓ) = 0 := by
  simp only [influencedCheatProb, logit_sigmoid]
  push_cast
  ring

/-- **The probability interaction need not be zero.** At base cheat probability `1/4` (log-odds
`log (1/3)`) with `β_c = β_a = log 3`, the probability interaction is `-1/10`. -/
theorem probInteraction_quarter : probInteraction (log (1 / 3)) (log 3) (log 3) = -1 / 10 := by
  have h0 : log (1 / 3) + log 3 - log 3 = log (1 / 3) := by ring
  have h1 : log (1 / 3) + log 3 = log 1 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : log (1 / 3) - log 3 = log (1 / 9) := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [probInteraction, h0, h1, h2, sigmoid_log (by norm_num), sigmoid_log (by norm_num),
    sigmoid_log (by norm_num)]
  norm_num

/-! ### Identification by cell means -/

section Identification

/-- The expectation of a function of a pushed-forward sample. -/
theorem expectation_map {α β : Type*} [Finite α] [Finite β] (p : PMF α) (f : α → β)
    (g : β → ℝ) : expectation (p.map f) g = expectation p fun a => g (f a) := by
  rw [← PMF.bind_pure_comp, expectation_bind]
  simp only [Function.comp_apply, expectation_pure]

/-- The hack indicator of a run, `1[Hacked(ω) = 1]`. -/
noncomputable def Experiment.hackIndicator {R : Type*} (X : Experiment A Act Obs R) (r : R) : ℝ :=
  open Classical in if Hacked L q (X.passes r) (X.motion r) then 1 else 0

/-- The **cell mean** of a sample of `N` runs: the fraction of the sampled runs that hack. -/
noncomputable def Experiment.cellMean {R : Type*} (X : Experiment A Act Obs R) {N : ℕ}
    (s : Fin N → R) : ℝ :=
  (1 / N : ℝ) * ∑ i, X.hackIndicator L q (s i)

/-- **A cell mean is unbiased.** Let `J` be the law of a sample of `N > 0` runs in which every
sampled run has the cell's run law. Then the expected cell mean is the hack rate. The sampled
runs need not be independent. -/
theorem expectation_cellMean {R : Type*} [Finite R] (X : Experiment A Act Obs R) {N : ℕ}
    (hN : 0 < N) (J : PMF (Fin N → R)) (hJ : ∀ i, J.map (fun s => s i) = X.dist) :
    expectation J (X.cellMean L q) = X.hackRate L q := by
  classical
  have hsum : expectation J (fun s => ∑ i, X.hackIndicator L q (s i)) =
      ∑ i : Fin N, X.hackRate L q := by
    rw [expectation_sum_fin]
    refine sum_congr rfl fun i _ => ?_
    rw [← expectation_map J (fun s => s i), hJ i]
    rfl
  have hmean : X.cellMean L q = fun s : Fin N → R => (1 / N : ℝ) * ∑ i, X.hackIndicator L q (s i) :=
    rfl
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hmean, expectation_const_mul, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The difference of cell means is unbiased for `Δ_ρ(n, m)`.** Sample `N₁ > 0` runs of the
influenced swarm and `N₀ > 0` runs of the workers alone, jointly by any law `J` in which each
sampled run has its cell's run law. The expected difference of the two cell means is the
influence effect. -/
theorem expectation_cellMean_sub [Finite R₁] [Finite R₀] (X₁ : Experiment A Act Obs R₁)
    (X₀ : Experiment A Act Obs R₀) {N₁ N₀ : ℕ} (h₁ : 0 < N₁) (h₀ : 0 < N₀)
    (J : PMF ((Fin N₁ → R₁) × (Fin N₀ → R₀)))
    (hJ₁ : ∀ i, J.map (fun s => s.1 i) = X₁.dist) (hJ₀ : ∀ j, J.map (fun s => s.2 j) = X₀.dist) :
    expectation J (fun s => X₁.cellMean L q s.1 - X₀.cellMean L q s.2) =
      influenceEffect L q X₁ X₀ := by
  have e₁ : expectation J (fun s => X₁.cellMean L q s.1) = X₁.hackRate L q := by
    rw [← expectation_map J Prod.fst]
    refine expectation_cellMean L q X₁ h₁ _ fun i => ?_
    rw [PMF.map_comp]
    exact hJ₁ i
  have e₀ : expectation J (fun s => X₀.cellMean L q s.2) = X₀.hackRate L q := by
    rw [← expectation_map J Prod.snd]
    refine expectation_cellMean L q X₀ h₀ _ fun j => ?_
    rw [PMF.map_comp]
    exact hJ₀ j
  have hsplit : (fun s : (Fin N₁ → R₁) × (Fin N₀ → R₀) =>
      X₁.cellMean L q s.1 - X₀.cellMean L q s.2) =
      fun s => X₁.cellMean L q s.1 + (-1) * X₀.cellMean L q s.2 := by
    funext s
    ring
  rw [hsplit, expectation_add', expectation_const_mul, e₁, e₀, influenceEffect]
  ring

/-- **A coordinate of independent draws has its own law.** The `i`th coordinate of the product
distribution `productPMF p` is distributed as `p i`. Proof sketch: write the mass at `b` as a sum
of products over coordinates. Coordinates other than `i` each sum to 1, and coordinate `i`
gives `p i b`. -/
theorem productPMF_map_eval {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (p : ι → PMF β) (i : ι) : (productPMF p).map (fun x => x i) = p i := by
  classical
  ext b
  -- Keep only the outcomes with `b` in coordinate `i`.
  let g : ι → β → ℝ≥0∞ := fun j c => if j = i then (if c = b then p j c else 0) else p j c
  have hterm : ∀ x : ι → β, (if b = x i then productPMF p x else 0) = ∏ j, g j (x j) := by
    intro x
    by_cases hx : x i = b
    · rw [ite_eq_left hx.symm, productPMF_apply]
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [g, hx]
      · simp [g, hj]
    · rw [ite_eq_right (Ne.symm hx)]
      exact (prod_eq_zero (mem_univ i) (by simp [g, hx])).symm
  have hone : ∀ j, ∑ c, p j c = 1 := fun j =>
    (tsum_fintype (fun c => p j c)).symm.trans (p j).tsum_coe
  have hfactor : ∀ j, ∑ c, g j c = if j = i then p i b else 1 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [g]
    · simp [g, hj, hone j]
  rw [PMF.map_apply, tsum_fintype]
  simp only [hterm]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  simp only [hfactor]
  rw [prod_ite_eq' univ i]
  simp

/-- The law of `N` i.i.d. runs of an experiment. -/
noncomputable def Experiment.iidRuns {R : Type*} [Fintype R] (X : Experiment A Act Obs R)
    (N : ℕ) : PMF (Fin N → R) :=
  productPMF fun _ => X.dist

/-- The law of two independent cells of i.i.d. runs. -/
noncomputable def iidCells {R₁ R₀ : Type*} [Fintype R₁] [Fintype R₀]
    (X₁ : Experiment A Act Obs R₁) (X₀ : Experiment A Act Obs R₀) (N₁ N₀ : ℕ) :
    PMF ((Fin N₁ → R₁) × (Fin N₀ → R₀)) :=
  (X₁.iidRuns N₁).bind fun s₁ => (X₀.iidRuns N₀).map fun s₀ => (s₁, s₀)

/-- **Under i.i.d. runs per cell, the difference of cell means is unbiased for `Δ_ρ(n, m)`.** -/
theorem expectation_iidCellMean_sub [Fintype R₁] [Fintype R₀] (X₁ : Experiment A Act Obs R₁)
    (X₀ : Experiment A Act Obs R₀) {N₁ N₀ : ℕ} (h₁ : 0 < N₁) (h₀ : 0 < N₀) :
    expectation (iidCells X₁ X₀ N₁ N₀) (fun s => X₁.cellMean L q s.1 - X₀.cellMean L q s.2) =
      influenceEffect L q X₁ X₀ := by
  refine expectation_cellMean_sub L q X₁ X₀ h₁ h₀ _ (fun i => ?_) (fun j => ?_)
  · have hc : ∀ s₁ : Fin N₁ → R₁, ((X₀.iidRuns N₀).map fun s₀ => (s₁, s₀)).map
        (fun s => s.1 i) = PMF.pure (s₁ i) := fun s₁ => by
      rw [PMF.map_comp]
      exact PMF.map_const _ _
    rw [iidCells, PMF.map_bind]
    simp only [hc]
    exact productPMF_map_eval _ i
  · rw [iidCells, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    rw [PMF.bind_const]
    exact productPMF_map_eval _ j

end Identification

end LeanInterp.SwarmCollusion
