import LeanInterp.Bridges.RLvsSFTTilt
import LeanInterp.RLvsSFT.PassAtK

/-!
# Bridge: what natural policy gradient and xenoreproduction inherit from RLHF and homogenization

`Bridges.RLvsSFTTilt` shows that the tilts of the library agree. This file transports theorems
across that identification. A **law** is a probability distribution on a finite set of outputs.
The **coverage** of a law on a set `C` of correct outputs is `1` if the law gives some output of
`C` positive probability and `0` otherwise; **pass@k** is the chance that one of `k` independent
draws lands in `C`. Natural policy gradient (NPG) on a tabular softmax bandit
plays, after `t` steps of size `η`, the tilt of its initial policy `π₀` at strength `t η`
(`RLvsSFT.softmax_npgIterate`). Xenoreproduction (`BehaviorDynamics.xeno`) plays, after `n`
rounds at strength `t`, the tilt of its start at strength `n t` (`BehaviorDynamics.xeno_eq_tilt`).

The NPG results concern exact natural policy gradient on a tabular softmax bandit. Most of them
are known, and we formalize them here. Each transport is one rewrite by
the identification plus an existing lemma. The reading of NPG as KL-regularized policy iteration,
or mirror descent with the KL divergence, is due to Agarwal, Kakade, Lee and Mahajan (2021). The
KL budget is the RLHF budget of `RLvsSFT.Budget`, and the behavior bound adds Pinsker's
inequality (Pinsker 1964). The counterexample on the stray reward is ours.

## Natural policy gradient

* `npg_isUniqueMaximizer`: **NPG iterates are RLHF optima.** For `η > 0` and `t ≥ 1` steps, the
  NPG policy is the unique maximizer of `E_q[r] − (1/(t η)) KL(q ‖ π₀)`. The KL weight `1/(t η)`
  falls as `t` grows.
* `npg_step_isUniqueMaximizer`: **each NPG step is a KL-proximal step.** Step `t + 1` maximizes
  `E_q[r] − (1/η) KL(q ‖ π_t)`, the KL penalty measured from the previous policy.
* `npg_descent_eq_gibbsPolicy`: for every `η`, the NPG policy is the Gibbs policy of `−r` at KL
  weight `1/(t (−η))`. For `η < 0` (descent on the return) that weight is positive.
* `npg_klDiv_le`, `npg_behaviorShift_le`: **NPG drifts at most linearly.** With rewards in
  `[lo, hi]`, `KL(π_t ‖ π₀) ≤ t η (hi − lo)`, and the mean of every behavior with values in
  `[0, 1]` moves by at most `√(t η (hi − lo) / 2)`. These are the KL budget of `RLvsSFT.Budget`.
* `npg_correctReward_passAtK_mono`: with the correctness reward and `η ≥ 0`, pass@k never falls
  along NPG.
* `npg_lowers_reoriented_deviance`: **NPG on the stray reward can lower the homogenization
  deviance.** The **stray reward** of a response (Homogenization, Eq. A.7) is its deviance from
  the base model's default behavior. One NPG step on it from the base `true ↦ 1/10, false ↦ 9/10`
  raises the return from `9/50` to `73/82`. It lowers the expected deviance from the new default,
  the **reoriented deviance**, from `9/50` to `81/3362` (`Bridges.reoriented_deviance_not_mono`).

## Xenoreproduction

These need no full support, because they come from the support-free results of `RLvsSFT`.

* `xeno_isUniqueMaximizer`: `n ≥ 1` rounds at strength `t > 0` give the unique RLHF optimum at
  KL weight `1/(n t)`.
* `xeno_klDiv_le`, `xeno_behaviorShift_le`: the KL divergence from the start grows at most
  linearly in the number of rounds. Behavior means move at most like the square root of the
  number of rounds.
* `xeno_passAtK_le_coverage`, `coverage_xeno`: pass@k after any number of rounds is at most the
  coverage of the start, and the coverage never changes.
-/

namespace LeanInterp.Bridges.RLvsSFTTilt

open Finset Real LeanInterp LeanInterp.RLForLLM LeanInterp.RLvsSFT LeanInterp.BehaviorDynamics
  LeanInterp.Homogenization LeanInterp.KLChain

/-! ### The Gibbs policy of a full-support base is the unique maximizer -/

section Gibbs

variable {Y : Type*} [Fintype Y]

/-- **The Gibbs variational principle, as a unique-maximizer statement.** For a full-support base
`P` and a KL weight `β > 0`, the Gibbs policy scores at least as much as every law, and only it
ties. This repackages `RLForLLM.gibbs_variational_principle`. -/
theorem gibbs_isUniqueMaximizer {P : Y → ℝ} (hP : IsProbabilityVector P) (hpos : ∀ y, 0 < P y)
    (r : Y → ℝ) {β : ℝ} (hβ : 0 < β) :
    (∀ q, IsProbabilityVector q →
      klRegularizedObjective P r β q ≤ klRegularizedObjective P r β (gibbsPolicy P r β)) ∧
    ∀ q, IsProbabilityVector q →
      (klRegularizedObjective P r β q = klRegularizedObjective P r β (gibbsPolicy P r β) ↔
        q = gibbsPolicy P r β) := by
  rw [klRegularizedObjective_gibbsPolicy hP hpos hβ]
  exact ⟨fun q hq => klRegularizedObjective_le hP hpos hβ hq,
    fun q hq => klRegularizedObjective_eq_max_iff hP hpos hβ hq⟩

/-- The KL weight `1/(k s)` of `k ≥ 1` steps or rounds at strength `s > 0` is positive. -/
theorem klWeight_pos {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) : 0 < ((k : ℝ) * s)⁻¹ :=
  inv_pos.2 (mul_pos (Nat.cast_pos.2 hk) hs)

/-- Tilting by `r` at strength `−s` is tilting by `−r` at strength `s`. -/
theorem tilt_neg (P r : Y → ℝ) (s : ℝ) : tilt P r (-s) = tilt P (fun y => -r y) s := by
  have hexp : ∀ y, exp (-s * r y) = exp (s * -r y) := fun y => by ring_nf
  funext y
  simp only [tilt_eq, tiltNorm, hexp]

end Gibbs

/-! ### Natural policy gradient iterates are RLHF optima -/

section NPG

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- **NPG iterates are RLHF optima.** Let `η > 0` and `t ≥ 1`. After `t` NPG steps of size `η`
from logits `θ₀`, the policy is the unique maximizer, over all laws `q`, of the KL-regularized
objective `E_q[r] − (1/(t η)) KL(q ‖ π₀)`, where `π₀ = softmax θ₀`. So NPG traces the RLHF
optima of its initial policy, with KL weight `1/(t η)` falling as the number of steps grows. -/
theorem npg_isUniqueMaximizer {η : ℝ} (hη : 0 < η) (r θ₀ : Y → ℝ) {t : ℕ} (ht : 0 < t) :
    (∀ q, IsProbabilityVector q →
      klRegularizedObjective (softmaxPolicy θ₀) r (t * η)⁻¹ q ≤
        klRegularizedObjective (softmaxPolicy θ₀) r (t * η)⁻¹
          (softmaxPolicy (npgIterate η r θ₀ t))) ∧
    ∀ q, IsProbabilityVector q →
      (klRegularizedObjective (softmaxPolicy θ₀) r (t * η)⁻¹ q =
          klRegularizedObjective (softmaxPolicy θ₀) r (t * η)⁻¹
            (softmaxPolicy (npgIterate η r θ₀ t)) ↔
        q = softmaxPolicy (npgIterate η r θ₀ t)) := by
  have hβ := klWeight_pos hη ht
  rw [softmax_npgIterate_eq_gibbsPolicy]
  exact gibbs_isUniqueMaximizer (softmaxPolicy_isProbabilityVector θ₀) (softmaxPolicy_pos θ₀) r hβ

/-- **One more NPG step tilts the current policy at strength `η`.** -/
theorem softmax_npgIterate_succ (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) :
    softmaxPolicy (npgIterate η r θ₀ (t + 1)) =
      gibbsPolicy (softmaxPolicy (npgIterate η r θ₀ t)) r η⁻¹ := by
  have hstep : npgIterate η r θ₀ (t + 1) = npgIterate η r (npgIterate η r θ₀ t) 1 := by
    rw [npgIterate, npgIterate, Function.iterate_succ_apply']
    rfl
  rw [hstep, softmax_npgIterate_eq_gibbsPolicy, Nat.cast_one, one_mul]

/-- **Each NPG step is a KL-proximal step.** For `η > 0`, the policy after step `t + 1` is the
unique maximizer of `E_q[r] − (1/η) KL(q ‖ π_t)`, where `π_t` is the policy after step `t`. This is
the mirror-descent reading of NPG: maximize the reward while staying close, in KL, to the previous
policy. -/
theorem npg_step_isUniqueMaximizer {η : ℝ} (hη : 0 < η) (r θ₀ : Y → ℝ) (t : ℕ) :
    (∀ q, IsProbabilityVector q →
      klRegularizedObjective (softmaxPolicy (npgIterate η r θ₀ t)) r η⁻¹ q ≤
        klRegularizedObjective (softmaxPolicy (npgIterate η r θ₀ t)) r η⁻¹
          (softmaxPolicy (npgIterate η r θ₀ (t + 1)))) ∧
    ∀ q, IsProbabilityVector q →
      (klRegularizedObjective (softmaxPolicy (npgIterate η r θ₀ t)) r η⁻¹ q =
          klRegularizedObjective (softmaxPolicy (npgIterate η r θ₀ t)) r η⁻¹
            (softmaxPolicy (npgIterate η r θ₀ (t + 1))) ↔
        q = softmaxPolicy (npgIterate η r θ₀ (t + 1))) := by
  rw [softmax_npgIterate_succ]
  exact gibbs_isUniqueMaximizer (softmaxPolicy_isProbabilityVector _) (softmaxPolicy_pos _) r
    (inv_pos.2 hη)

/-- **NPG descent is RLHF on the negated reward.** For every step size `η`, the NPG policy after
`t` steps is the Gibbs policy of `π₀` for the reward `−r` at KL weight `1/(t (−η))`. When `η < 0`
and `t ≥ 1` that weight is positive, so `npg_isUniqueMaximizer` applies to `−r` and `−η`. -/
theorem npg_descent_eq_gibbsPolicy (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) :
    softmaxPolicy (npgIterate η r θ₀ t) =
      gibbsPolicy (softmaxPolicy θ₀) (fun y => -r y) (t * -η)⁻¹ := by
  rw [softmax_npgIterate, ← tilt_eq_gibbsPolicy, ← tilt_neg, mul_neg, neg_neg]

/-! ### The KL budget along NPG -/

/-- `(hi − lo) / (t η)⁻¹ = t η (hi − lo)`: the KL weight `(t η)⁻¹` turns the budget of
`RLvsSFT.Budget` into a bound linear in `t`. -/
theorem div_inv_mul_eq (t η d : ℝ) : d / (t * η)⁻¹ = t * η * d := by
  rw [div_inv_eq_mul, mul_comm]

/-- **NPG drifts at most linearly in KL.** Let `η > 0` and every reward lie in `[lo, hi]`. After
`t` NPG steps, `KL(π_t ‖ π₀) ≤ t η (hi − lo)`. This is the RLHF budget `KL(π* ‖ π₀) ≤ (hi − lo) / β`
(`RLvsSFT.rl_klDiv_le`) at `β = 1/(t η)`. -/
theorem npg_klDiv_le {η : ℝ} (hη : 0 < η) {r : Y → ℝ} {lo hi : ℝ} (hlo : ∀ a, lo ≤ r a)
    (hhi : ∀ a, r a ≤ hi) (θ₀ : Y → ℝ) (t : ℕ) :
    klDiv (softmaxPolicy (npgIterate η r θ₀ t)) (softmaxPolicy θ₀) ≤ t * η * (hi - lo) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [npgIterate]
  have hβ := klWeight_pos hη ht
  rw [softmax_npgIterate_eq_gibbsPolicy, ← div_inv_mul_eq]
  exact rl_klDiv_le (softmaxPolicy_isProbabilityVector θ₀) hβ (fun a _ => hlo a) (fun a _ => hhi a)

/-- **Behavior means move at most like the square root of the number of steps.** Under the
hypotheses of `npg_klDiv_le`, every behavior `b` with values in `[0, 1]` has, after `t` NPG steps,
a mean within `√(t η (hi − lo) / 2)` of its mean under `π₀`. -/
theorem npg_behaviorShift_le {η : ℝ} (hη : 0 < η) {r : Y → ℝ} {lo hi : ℝ} (hlo : ∀ a, lo ≤ r a)
    (hhi : ∀ a, r a ≤ hi) (θ₀ : Y → ℝ) (t : ℕ) {b : Y → ℝ} (hb0 : ∀ y, 0 ≤ b y)
    (hb1 : ∀ y, b y ≤ 1) :
    |∑ y, softmaxPolicy (npgIterate η r θ₀ t) y * b y - ∑ y, softmaxPolicy θ₀ y * b y| ≤
      √(t * η * (hi - lo) / 2) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [npgIterate]
  have hβ := klWeight_pos hη ht
  rw [softmax_npgIterate_eq_gibbsPolicy, ← div_inv_mul_eq]
  exact rl_behaviorShift_le (softmaxPolicy_isProbabilityVector θ₀) hβ (fun a _ => hlo a)
    (fun a _ => hhi a) hb0 hb1

open scoped Classical in
/-- **With the correctness reward, pass@k never falls along NPG.** Run NPG with step size
`η ≥ 0` on the reward `1_C`, the indicator of the correct answers. Each step tilts the current
policy toward `C` (`softmax_npgIterate_succ`), and such a tilt does not lower pass@k
(`RLvsSFT.rl_correctReward_passAtK_mono`). So pass@k is monotone in the number of steps, at
every `k`. -/
theorem npg_correctReward_passAtK_mono {η : ℝ} (hη : 0 ≤ η) (C : Finset Y) (θ₀ : Y → ℝ)
    (k : ℕ) :
    Monotone fun t => passAtK (softmaxPolicy
      (npgIterate η (fun y => if y ∈ C then 1 else 0) θ₀ t)) C k := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [softmax_npgIterate_succ, gibbsPolicy_eq_tilt, inv_inv]
  exact rl_correctReward_passAtK_mono (softmaxPolicy_isProbabilityVector _) C hη k

end NPG

/-! ### NPG on the stray reward can lower the reoriented deviance -/

section StrayReward

/-- A softmax policy as a `PMF`, the form that Homogenization's deviance takes. -/
noncomputable def policyPMF {Y : Type*} [Fintype Y] [Nonempty Y] (θ : Y → ℝ) : PMF Y :=
  (softmaxPolicy_isProbabilityVector θ).toPMF

/-- Two `PMF`s are equal when their real entries are. -/
theorem toPMF_eq_of_toReal {Y : Type*} [Fintype Y] {p : Y → ℝ} (hp : IsProbabilityVector p)
    {P : PMF Y} (h : ∀ y, (P y).toReal = p y) : hp.toPMF = P :=
  PMF.ext fun y => by
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (P.apply_ne_top y),
      hp.toPMF_toReal, h]

/-- The logits `ln (1/10)` for `true` and `ln (9/10)` for `false`. Their softmax is the base
`baseTenth` of `Bridges.HomogenizationTilt`, `true ↦ 1/10, false ↦ 9/10`. -/
noncomputable def tenthLogits : Bool → ℝ := fun y => log (baseTenth y).toReal

/-- The stray reward of Eq. A.7 on the base `baseTenth`: the deviance of each response from the
base default on the **even-split axis**, the one-axis characterization that scores `true` as `1`
and `false` as `0`. -/
noncomputable def strayTenth : Bool → ℝ := localDeviance baseTenth evenSplit

/-- The softmax of `tenthLogits` is the base `baseTenth`, read in `ℝ`. -/
theorem softmax_tenthLogits : softmaxPolicy tenthLogits = fun y => (baseTenth y).toReal :=
  softmaxPolicy_log (isProbabilityVector_pmf baseTenth) fun y =>
    ENNReal.toReal_pos (baseTenth_ne_zero y) (baseTenth.apply_ne_top y)

/-- The policy of `tenthLogits` is the base `baseTenth`. -/
theorem policyPMF_tenthLogits : policyPMF tenthLogits = baseTenth := by
  unfold policyPMF
  exact toPMF_eq_of_toReal _ fun y => by rw [softmax_tenthLogits]

/-- One NPG step of size `strongTilt = (5/4) ln 729` on the stray reward plays the tilt of the
base at that strength. -/
theorem policyPMF_npg_tenth :
    policyPMF (npgIterate strongTilt strayTenth tenthLogits 1) =
      tiltPMF baseTenth strayTenth strongTilt := by
  unfold policyPMF
  refine toPMF_eq_of_toReal _ fun y => ?_
  rw [tiltPMF_toReal, softmax_npgIterate, softmax_tenthLogits, Nat.cast_one, one_mul]

/-- **NPG on the stray reward can lower the homogenization deviance.** Start NPG from the base
`true ↦ 1/10, false ↦ 9/10` on `Bool`. Use the stray reward of Eq. A.7, the deviance of each
response from the base default on the even-split axis. One step of size `strongTilt` raises the
return, the mean stray reward, from `9/50` to `73/82`. The return rises, as
`RLvsSFT.npg_return_monotone` requires. The expected deviance from the new default, the quantity of
Homogenization Eq. 15, falls from `9/50` to `81/3362`. This is
`Bridges.reoriented_deviance_not_mono` read along NPG. -/
theorem npg_lowers_reoriented_deviance :
    softmaxReturn strayTenth tenthLogits = 9 / 50 ∧
    softmaxReturn strayTenth (npgIterate strongTilt strayTenth tenthLogits 1) = 73 / 82 ∧
    expectedDeviance (policyPMF tenthLogits) evenSplit = 9 / 50 ∧
    expectedDeviance (policyPMF (npgIterate strongTilt strayTenth tenthLogits 1)) evenSplit =
      81 / 3362 := by
  obtain ⟨h0, h1, h2, h3, -⟩ := reoriented_deviance_not_mono
  have hret : ∀ θ, softmaxReturn strayTenth θ = expectation (policyPMF θ) strayTenth := fun θ => by
    rw [expectation_eq_sum, softmaxReturn]
    exact sum_congr rfl fun y _ => by rw [policyPMF, IsProbabilityVector.toPMF_toReal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hret, policyPMF_tenthLogits]; exact h0
  · rw [hret, policyPMF_npg_tenth]; exact h1
  · rw [policyPMF_tenthLogits]; exact h2
  · rw [policyPMF_npg_tenth]; exact h3

end StrayReward

/-! ### Xenoreproduction inherits the support-free RL results -/

section Xeno

variable {Y : Type*} [Fintype Y] {r : Y → ℝ} {t : ℝ} {q₀ : Y → ℝ}

/-- **`n` rounds of xenoreproduction are one Gibbs policy**, at KL weight `(n t)⁻¹`. -/
theorem xeno_eq_gibbsPolicy (hq₀ : IsProbabilityVector q₀) (n : ℕ) :
    xeno r t q₀ n = gibbsPolicy q₀ r (n * t)⁻¹ := by
  rw [xeno_eq_tilt hq₀]
  rfl

/-- **Xenoreproduction reaches an RLHF optimum, without full support.** Let `t > 0` and `n ≥ 1`.
After `n` rounds from any start `q₀`, the law is the unique maximizer of
`E_q[r] − (1/(n t)) KL(q ‖ q₀)`, with the true KL (a law with mass off the support of `q₀` scores
`⊥`). It puts no mass where `q₀` puts none. -/
theorem xeno_isUniqueMaximizer (hq₀ : IsProbabilityVector q₀) (ht : 0 < t) {n : ℕ}
    (hn : 0 < n) :
    AbsCont (xeno r t q₀ n) q₀ ∧
    (∀ q, IsProbabilityVector q →
      rlObjective q₀ r (n * t)⁻¹ q ≤ rlObjective q₀ r (n * t)⁻¹ (xeno r t q₀ n)) ∧
    ∀ q, IsProbabilityVector q →
      (rlObjective q₀ r (n * t)⁻¹ q = rlObjective q₀ r (n * t)⁻¹ (xeno r t q₀ n) ↔
        q = xeno r t q₀ n) := by
  have hβ := klWeight_pos ht hn
  rw [xeno_eq_gibbsPolicy hq₀]
  exact (rlObjective_isUniqueMaximizer (r := r) hq₀ hβ).2

/-- **The KL divergence of xenoreproduction grows at most linearly in the rounds.** Let `t > 0`
and the reward lie in `[lo, hi]` on the support of `q₀`. Then `KL(q_n ‖ q₀) ≤ n t (hi − lo)`. -/
theorem xeno_klDiv_le (hq₀ : IsProbabilityVector q₀) (ht : 0 < t) {lo hi : ℝ}
    (hlo : ∀ y, q₀ y ≠ 0 → lo ≤ r y) (hhi : ∀ y, q₀ y ≠ 0 → r y ≤ hi) (n : ℕ) :
    klDiv (xeno r t q₀ n) q₀ ≤ n * t * (hi - lo) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [xeno]
  have hβ := klWeight_pos ht hn
  rw [xeno_eq_gibbsPolicy hq₀, ← div_inv_mul_eq]
  exact rl_klDiv_le hq₀ hβ hlo hhi

/-- **Behavior means under xenoreproduction move at most like the square root of the rounds.**
Under the hypotheses of `xeno_klDiv_le`, every behavior with values in `[0, 1]` has, after `n`
rounds, a mean within `√(n t (hi − lo) / 2)` of its mean under `q₀`. -/
theorem xeno_behaviorShift_le (hq₀ : IsProbabilityVector q₀) (ht : 0 < t) {lo hi : ℝ}
    (hlo : ∀ y, q₀ y ≠ 0 → lo ≤ r y) (hhi : ∀ y, q₀ y ≠ 0 → r y ≤ hi) (n : ℕ) {b : Y → ℝ}
    (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    |∑ y, xeno r t q₀ n y * b y - ∑ y, q₀ y * b y| ≤ √(n * t * (hi - lo) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [xeno]
  have hβ := klWeight_pos ht hn
  rw [xeno_eq_gibbsPolicy hq₀, ← div_inv_mul_eq]
  exact rl_behaviorShift_le hq₀ hβ hlo hhi hb0 hb1

/-- **Xenoreproduction cannot raise pass@k above the starting coverage**, after any number of
rounds, at any strength and any `k`. -/
theorem xeno_passAtK_le_coverage (hq₀ : IsProbabilityVector q₀) (n : ℕ) (C : Finset Y) (k : ℕ) :
    passAtK (xeno r t q₀ n) C k ≤ coverage q₀ C := by
  rw [xeno_eq_gibbsPolicy hq₀]
  exact rl_passAtK_le_coverage hq₀ r _ C k

/-- **Xenoreproduction keeps the coverage of the start exactly**, after any number of rounds. -/
theorem coverage_xeno (hq₀ : IsProbabilityVector q₀) (n : ℕ) (C : Finset Y) :
    coverage (xeno r t q₀ n) C = coverage q₀ C := by
  rw [xeno_eq_gibbsPolicy hq₀]
  exact coverage_gibbsPolicy hq₀ r _ C

end Xeno

/-! ### Sanity checks -/

/-- **Sanity check for the NPG budget.** On the base `(1/4, 1/4, 1/2)` with reward `(0, 1, 2)`,
step size `1` and bounds `0 ≤ r ≤ 2`, the hypotheses of `npg_klDiv_le` hold. Two steps move the
policy away from the base, and the bound gives `KL ≤ 4`. -/
theorem npgTransport_budget_sanity :
    (∀ a, (0 : ℝ) ≤ spreadReward a) ∧ (∀ a, spreadReward a ≤ 2) ∧
    softmaxPolicy (npgIterate 1 spreadReward skewedLogits 2) ≠ softmaxPolicy skewedLogits ∧
    klDiv (softmaxPolicy (npgIterate 1 spreadReward skewedLogits 2)) (softmaxPolicy skewedLogits)
      ≤ 4 := by
  have hlo : ∀ a, (0 : ℝ) ≤ spreadReward a := fun a => by fin_cases a <;> simp [spreadReward]
  have hhi : ∀ a, spreadReward a ≤ 2 := fun a => by fin_cases a <;> simp [spreadReward]
  obtain ⟨hgibbs, -, hne⟩ := rlvssftTilt_sanity
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rw [hgibbs, softmax_skewedLogits]; exact hne
  · have h := npg_klDiv_le one_pos hlo hhi skewedLogits 2
    norm_num at h
    exact h

/-- **Sanity check for the xeno transport.** Start from `(1/2, 1/2, 0)`, which lacks full support,
with reward `(0, 1, 100)` and strength `1`. The reward lies in `[0, 1]` on the support, so the
hypotheses of `xeno_klDiv_le` hold. One round moves the law. The coverage of the missing output
`2` stays `0`. -/
theorem xenoTransport_sanity :
    (∀ y, halfHalfZero y ≠ 0 → (0 : ℝ) ≤ (![0, 1, 100] : Fin 3 → ℝ) y) ∧
    (∀ y, halfHalfZero y ≠ 0 → (![0, 1, 100] : Fin 3 → ℝ) y ≤ 1) ∧
    xeno ![0, 1, 100] 1 halfHalfZero 1 ≠ halfHalfZero ∧
    coverage (xeno ![0, 1, 100] 1 halfHalfZero 1) {2} = 0 := by
  have href := halfHalfZero_isProbabilityVector
  obtain ⟨-, hmove, -⟩ := rlObjective_sanity
  refine ⟨fun y _ => by fin_cases y <;> norm_num, fun y hy => ?_, ?_, ?_⟩
  · fin_cases y <;> simp_all [halfHalfZero]
  · rw [xeno_eq_gibbsPolicy href]
    norm_num
    exact hmove
  · rw [coverage_xeno href]
    simp [coverage, halfHalfZero]

end LeanInterp.Bridges.RLvsSFTTilt
