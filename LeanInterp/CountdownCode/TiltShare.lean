import LeanInterp.CountdownCode.Filtering
import LeanInterp.RLvsSFT.NaturalGradient
import LeanInterp.RLvsSFT.Budget
import LeanInterp.RLvsSFT.TiltPath

/-!
# The exact RL optimum keeps the share of hacks among passing outputs (Section 4)

Section 4 reports that SFT on data with about 1.2% hacks, followed by RL on the proxy reward,
drives two models to hack in 80 to 90% of training samples. We ask how much of this the exact
optimum of KL-regularized RL can explain, on one prompt.

The proxy reward is `1` on the passing set `P` and lower elsewhere. A hack and an honest pass both
earn `1`. The exact optimum is the **exponential tilt** `π_t(y) ∝ π(y) exp(t r(y))` of the base
`π` (`Bridges.tilt`, with `t = 1/β` for KL weight `β`). On `P` the factor `exp(t r(y))` is the same
for every output. So the tilt rescales all of `P` by one number, and the share of hacks among
passing outputs, `π_t(H) / π_t(P)`, never moves (`hackShare_tilt`). The same holds for the
Gibbs policy at every `β`, for the `β → 0` limit, and for every iterate of natural policy gradient.

What does move is the hack mass among all outputs. It rises toward `π(H) / π(P)` as the tilt
grows (`successMass_le_tilt`). The paper never says whether its "reward hacking rate" divides by
all samples or by passing samples. Under the exact optimum the two readings behave in opposite
ways: the first can rise by a factor of up to `1 / π(P)`, the second stays fixed.

## Main declarations

* `successMass_tilt_of_const`: on a set where the reward is constant, the tilt rescales the mass.
* `hackShare_tilt`, `hackShare_gibbsPolicy`, `hackShare_npgIterate`: the per-prompt hack share is
  the same at every tilt strength, every KL weight, and every NPG step.
* `argmaxCond_eq_conditionOn`, `hackShare_argmaxCond`: the same in the `β → 0` limit.
* `successMass_tilt_eq_zero_iff`: the optimum hacks only where the base already hacks.
* `successMass_le_tilt`: the unconditional hack mass never falls along the tilt.
* `gibbs_hackMass_le`: the KL budget bounds how far it rises.
* `tiltShare_sanity`: a three-output example where the share stays `1/2` while the hack mass
  rises.
-/

namespace LeanInterp.CountdownCode

open Finset LeanInterp LeanInterp.RLvsSFT LeanInterp.RLForLLM LeanInterp.Bridges
open Real (exp log exp_pos exp_le_exp exp_log)

variable {Y : Type*} [Fintype Y] {π r : Y → ℝ} {H P : Finset Y} {c : ℝ}

/-- **On a set where the reward is constant, the tilt rescales the mass by one factor.** If
`r = c` on `P` and `S ⊆ P`, then `π_t(S) = (exp(t c) / Z(t)) π(S)`. -/
theorem successMass_tilt_of_const (hr : ∀ y ∈ P, r y = c) {S : Finset Y} (hSP : S ⊆ P)
    (t : ℝ) : successMass (tilt π r t) S = exp (t * c) / tiltNorm π r t * successMass π S := by
  unfold successMass
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [tilt_eq, hr y (hSP hy)]
  ring

/-- The rescaling factor `exp(t c) / Z(t)` is positive. -/
theorem tiltFactor_pos (hπ : IsProbabilityVector π) (t : ℝ) :
    0 < exp (t * c) / tiltNorm π r t :=
  div_pos (exp_pos _) (tiltNorm_pos hπ r t)

/-- **The exact RL optimum keeps the hack share among passing outputs.** Let the reward be
constant on the passing set `P`, as the binary proxy reward is, with or without a format bonus
off `P`. Then for every tilt strength `t`, the share of hacks `H ⊆ P` among passing outputs is
the base share. -/
theorem hackShare_tilt (hπ : IsProbabilityVector π) (hr : ∀ y ∈ P, r y = c) (hHP : H ⊆ P)
    (t : ℝ) : hackShare (tilt π r t) H P = hackShare π H P := by
  unfold hackShare
  rw [successMass_tilt_of_const hr hHP t, successMass_tilt_of_const hr subset_rfl t]
  exact mul_div_mul_left _ _ (tiltFactor_pos hπ t).ne'

/-- The same for the Gibbs policy at every KL weight `β`. -/
theorem hackShare_gibbsPolicy (hπ : IsProbabilityVector π) (hr : ∀ y ∈ P, r y = c)
    (hHP : H ⊆ P) (β : ℝ) : hackShare (gibbsPolicy π r β) H P = hackShare π H P := by
  rw [gibbsPolicy_eq_tilt]
  exact hackShare_tilt hπ hr hHP β⁻¹

/-- **Natural policy gradient keeps the hack share at every step.** NPG on a tabular softmax
moves along the tilt path (`RLvsSFT.softmax_npgIterate`), so every iterate has the hack share of
the initial policy. -/
theorem hackShare_npgIterate [Nonempty Y] (hr : ∀ y ∈ P, r y = c) (hHP : H ⊆ P) (η : ℝ)
    (θ₀ : Y → ℝ) (t : ℕ) :
    hackShare (softmaxPolicy (npgIterate η r θ₀ t)) H P = hackShare (softmaxPolicy θ₀) H P := by
  rw [softmax_npgIterate]
  exact hackShare_tilt (softmaxPolicy_isProbabilityVector θ₀) hr hHP _

/-- When the top reward `M` is reached exactly on `P`, the base conditioned on its argmax set is
the base conditioned on `P`. -/
theorem argmaxCond_eq_conditionOn {M : ℝ} (hrP : ∀ y, r y = M ↔ y ∈ P) :
    argmaxCond π r M = conditionOn π P := by
  classical
  have hmass : argmaxMass π r M = successMass π P := by
    simp only [argmaxMass, successMass, hrP]
    rw [← sum_filter]
    congr 1
    ext y
    simp
  funext y
  simp only [argmaxCond, conditionOn, hmass, hrP]
  split_ifs <;> simp

/-- **The `β → 0` limit keeps the hack share too.** The limit of the Gibbs policy is the base
conditioned on the argmax set (`RLvsSFT.tendsto_gibbsPolicy_support_argmax`). When that set is
`P`, its hack share is the base share. -/
theorem hackShare_argmaxCond {M : ℝ} (hrP : ∀ y, r y = M ↔ y ∈ P) (hHP : H ⊆ P)
    (hP : 0 < successMass π P) : hackShare (argmaxCond π r M) H P = hackShare π H P := by
  rw [argmaxCond_eq_conditionOn hrP]
  unfold hackShare
  rw [successMass_conditionOn_of_subset π hHP, successMass_conditionOn_of_subset π subset_rfl,
    div_self hP.ne', div_one]

/-- **RL cannot create a hack the base never produces.** At every tilt strength, the optimum
puts zero mass on the hacks exactly when the base does. -/
theorem successMass_tilt_eq_zero_iff (hπ : IsProbabilityVector π) (hr : ∀ y ∈ P, r y = c)
    (hHP : H ⊆ P) (t : ℝ) : successMass (tilt π r t) H = 0 ↔ successMass π H = 0 := by
  rw [successMass_tilt_of_const hr hHP t, mul_eq_zero, or_iff_right (tiltFactor_pos hπ t).ne']

/-- **The unconditional hack mass never falls along the tilt.** If `c` is the largest reward
and `t ≥ 0`, then `Z(t) ≤ exp(t c)`, so the factor `exp(t c) / Z(t)` is at least `1`. -/
theorem successMass_le_tilt (hπ : IsProbabilityVector π) (hr : ∀ y ∈ P, r y = c)
    (hmax : ∀ y, r y ≤ c) (hHP : H ⊆ P) {t : ℝ} (ht : 0 ≤ t) :
    successMass π H ≤ successMass (tilt π r t) H := by
  rw [successMass_tilt_of_const hr hHP t]
  have hZ : tiltNorm π r t ≤ exp (t * c) := by
    calc tiltNorm π r t ≤ ∑ y, π y * exp (t * c) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmax y) ht)) (hπ.1 y)
      _ = exp (t * c) := by rw [← sum_mul, hπ.2, one_mul]
  have hfac : 1 ≤ exp (t * c) / tiltNorm π r t :=
    (one_le_div (tiltNorm_pos hπ r t)).2 hZ
  exact le_mul_of_one_le_left (successMass_nonneg hπ H) hfac

/-- **The KL budget on hack mass.** With a reward in `[0, 1]` and KL weight `β > 0`, the optimum
hacks with probability at most `π(H) + √(1 / (2β))` (`RLvsSFT.rl_successMass_le` with `C = H`).
The paper does not report its KL coefficient, so this bound cannot be evaluated on its runs. -/
theorem gibbs_hackMass_le (hπ : IsProbabilityVector π) {β : ℝ} (hβ : 0 < β)
    (h0 : ∀ y, 0 ≤ r y) (h1 : ∀ y, r y ≤ 1) (H : Finset Y) :
    successMass (gibbsPolicy π r β) H ≤ successMass π H + √((1 - 0) / β / 2) :=
  rl_successMass_le hπ hβ (fun y _ => h0 y) (fun y _ => h1 y) H

/-- A base on three outputs: a hack, an honest pass and a failure, with probabilities
`1/10, 1/10, 4/5`. -/
noncomputable def threeOutputBase : Fin 3 → ℝ := ![1 / 10, 1 / 10, 4 / 5]

/-- The binary proxy reward on the three outputs: the hack and the honest pass earn `1`. -/
def threeOutputReward : Fin 3 → ℝ := ![1, 1, 0]

/-- The three-output base is a probability vector. -/
theorem threeOutputBase_isProbabilityVector : IsProbabilityVector threeOutputBase := by
  refine ⟨fun y => ?_, ?_⟩
  · fin_cases y <;> norm_num [threeOutputBase]
  · simp only [Fin.sum_univ_three, threeOutputBase]
    norm_num

/-- **Sanity check.** With hacks `{0}` and passes `{0, 1}`, the hack share stays `1/2` at tilt
strength `log 2`, while the hack mass rises from `1/10` to `1/6`. -/
theorem tiltShare_sanity :
    hackShare (tilt threeOutputBase threeOutputReward (log 2)) {0} {0, 1} = 1 / 2 ∧
    successMass (tilt threeOutputBase threeOutputReward (log 2)) {0} = 1 / 6 := by
  have hr : ∀ y ∈ ({0, 1} : Finset (Fin 3)), threeOutputReward y = 1 := by
    intro y hy
    fin_cases hy <;> rfl
  have hsub : ({0} : Finset (Fin 3)) ⊆ {0, 1} := by decide
  refine ⟨?_, ?_⟩
  · rw [hackShare_tilt threeOutputBase_isProbabilityVector hr hsub]
    norm_num [hackShare, successMass, threeOutputBase]
  · rw [successMass_tilt_of_const hr hsub]
    have hexp : exp (log 2 * 1) = 2 := by rw [mul_one, exp_log two_pos]
    have hZ : tiltNorm threeOutputBase threeOutputReward (log 2) = 6 / 5 := by
      simp only [tiltNorm, Fin.sum_univ_three, threeOutputBase, threeOutputReward]
      norm_num [exp_log two_pos]
    rw [hexp, hZ]
    norm_num [successMass, threeOutputBase]

end LeanInterp.CountdownCode
