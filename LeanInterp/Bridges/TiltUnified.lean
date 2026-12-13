import LeanInterp.SwarmCollusion.InfluenceEffect
import LeanInterp.Bridges.RLvsSFTTiltTransport

/-!
# One tilt across the library: the corruptor is a Gibbs policy

**Glossary.**

* A **law** is a probability vector on a finite set of responses.
* KL-regularized RLHF scores a law `q` by `E_q[r] - λ KL(q ‖ P)`. Here `r` is a reward, `P` is a
  base law and the **KL weight** `λ` is the price paid per unit of KL divergence from `P`.
* The **Gibbs policy** `RLForLLM.gibbsPolicy P r λ` is the law `P(y) exp(r(y) / λ) / Z`. For
  `λ > 0` it is the unique maximizer of that score.
* The **tilt** of `P` by `r` at **strength** `t` is `P(y) exp(t r(y)) / Z`. It is the Gibbs policy
  at KL weight `λ = 1 / t`. Lean defines it that way (`Bridges.tilt P r t = gibbsPolicy P r t⁻¹`).
  Lean reads `1 / 0` as `0`, so both give the base law `P` at strength `0`.
* In the swarm collusion draft a **worker** answers a task. A **corruptor** pushes it toward
  cheating, and an **admonisher** pushes it away. The **cheat mass** of a law is its probability of
  a cheating response. In this file `β` is always the strength of a corruptor, a tilt strength.
* `σ(x) = 1 / (1 + e^{-x})` is the logistic function and `logit c = log(c / (1 - c))` is its
  inverse on `(0, 1)`.

The corruptor of `SwarmCollusion/Tilt.lean` is a modeling choice of this library: we model a
corruptor as an exponential tilt toward cheating. This file writes it as a Gibbs policy, in two
ways. On whole responses, the corrupted worker plays the RLHF optimum for the reward `1[cheat]` at
KL weight `1/β`. This first identification holds by definition, because the tilt is defined as a
Gibbs policy (`corruptor_response_eq_gibbsPolicy` is `rfl`). The corruptor buys cheating with KL
divergence at the price `1/β`. On the two
labels `{honest, cheat}`, the cheat probability is the Gibbs policy of the two-point base law. The
second identification is a case of a general fact. **Coarse-graining** keeps only a label of each
response, such as cheat or honest. A tilt commutes with coarse-graining when the reward depends
only on the label (`gibbsPolicy_pushforward`).

## Conventions and where they diverge

* **Strength and KL weight.** A corruptor of strength `β` is the Gibbs policy at KL weight `β⁻¹`
  (`corruptor_eq_gibbsPolicy`). This holds for every real `β`.
* **Negative strength.** An admonisher is a tilt of strength `-β_a`. It is the Gibbs policy of the
  honesty reward `1[¬cheat]` at the positive KL weight `β_a⁻¹` (`admonisher_eq_gibbsPolicy`). The
  Gibbs policy at a negative KL weight need not be an RLHF optimum: the objective then rewards
  distance from the base (`gibbsPolicy_negWeight_not_max`). So
  `RLForLLM.gibbs_variational_principle` needs a positive KL weight, and a negative strength is read
  through `admonisher_eq_gibbsPolicy`.
* **Zero weight.** At KL weight `0` the Gibbs policy is the base. An infinitely strong corruptor is
  the limit `β → ∞`, which drives the cheat probability to `1`
  (`corruptor_limit_ne_weight_zero`).

## Main declarations

* `pushforward`, `gibbsPolicy_pushforward`, `tilt_pushforward`.
* `binaryLaw`, `boolReward`, `gibbsPolicy_binaryLaw_true`, `gibbsPolicy_uniform_true`.
* `cheatLabel`, `corruptor_response_eq_gibbsPolicy`, `corruptor_eq_gibbsPolicy`,
  `cheatMass_corruptor_eq_gibbsPolicy`.
* `honestReward`, `admonisher_eq_gibbsPolicy`, `gibbsPolicy_negWeight_not_max`,
  `corruptor_limit_ne_weight_zero`.
-/

namespace LeanInterp.Bridges.TiltUnified

open Finset Real Filter Topology LeanInterp LeanInterp.RLForLLM LeanInterp.Bridges
  LeanInterp.SwarmCollusion LeanInterp.Bridges.RLvsSFTTilt

/-! ### A tilt commutes with coarse-graining -/

section Pushforward

variable {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z]

/-- The **pushforward** of a vector `P` on `Y` along a map `f : Y → Z`: the mass of each fibre,
`(f_* P)(z) = ∑_{f y = z} P(y)`. For a law `P`, it is the law of the label `f y` when `y ∼ P`. -/
def pushforward (f : Y → Z) (P : Y → ℝ) (z : Z) : ℝ :=
  ∑ y ∈ univ.filter (fun y => f y = z), P y

/-- The partition function of the pushforward is the partition function of the base, when the
reward depends only on the label. -/
theorem partitionFunction_pushforward (f : Y → Z) (P : Y → ℝ) (r : Z → ℝ) (β : ℝ) :
    partitionFunction (pushforward f P) r β = partitionFunction P (fun y => r (f y)) β := by
  unfold partitionFunction pushforward
  rw [← sum_fiberwise univ f (fun y => P y * exp (r (f y) / β))]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

/-- **A Gibbs policy commutes with coarse-graining.** Let the reward of a response depend only on
its label `f y`. Then the label of a response drawn from the Gibbs policy has the Gibbs law of the
labels: `f_* (gibbsPolicy P (r ∘ f) β) = gibbsPolicy (f_* P) r β`. No hypothesis on `P` or `β` is
needed. -/
theorem gibbsPolicy_pushforward (f : Y → Z) (P : Y → ℝ) (r : Z → ℝ) (β : ℝ) :
    pushforward f (gibbsPolicy P (fun y => r (f y)) β) = gibbsPolicy (pushforward f P) r β := by
  funext z
  unfold gibbsPolicy
  rw [partitionFunction_pushforward, pushforward, pushforward, ← sum_div, sum_mul]
  congr 1
  exact sum_congr rfl fun y hy => by dsimp only; rw [(mem_filter.mp hy).2]

/-- **A tilt commutes with coarse-graining**, the same fact at strength `t`. -/
theorem tilt_pushforward (f : Y → Z) (P : Y → ℝ) (r : Z → ℝ) (t : ℝ) :
    pushforward f (tilt P (fun y => r (f y)) t) = tilt (pushforward f P) r t :=
  gibbsPolicy_pushforward f P r t⁻¹

end Pushforward

/-! ### Gibbs policies on two points -/

/-- The **two-point law** with probability `c` on `true` and `1 - c` on `false`. -/
def binaryLaw (c : ℝ) (b : Bool) : ℝ :=
  if b then c else 1 - c

/-- The **two-point reward** that pays `x` on `true` and `0` on `false`. -/
def boolReward (x : ℝ) (b : Bool) : ℝ :=
  if b then x else 0

/-- A two-point law with `c ∈ [0, 1]` is a probability vector. -/
theorem binaryLaw_isProbabilityVector {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    IsProbabilityVector (binaryLaw c) :=
  ⟨fun b => by cases b <;> simp [binaryLaw] <;> linarith, by simp [binaryLaw]⟩

/-- A two-point law with `c ∈ (0, 1)` has full support. -/
theorem binaryLaw_pos {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (b : Bool) : 0 < binaryLaw c b := by
  cases b <;> simp [binaryLaw] <;> linarith

/-- The uniform law on two points is the two-point law with `c = 1/2`. -/
theorem uniformVector_bool : uniformVector Bool = binaryLaw (1 / 2) := by
  funext b
  cases b <;> norm_num [uniformVector, binaryLaw]

/-- **The Gibbs policy on two points is logistic.** For a base law with `c ∈ (0, 1)` on `true`,
a reward `u` and any KL weight `β`, the Gibbs policy puts on `true` the probability
`σ(logit c + (u true - u false) / β)`. Lean reads `x / 0` as `0`, so at `β = 0` this is
`σ(logit c) = c`, the base. -/
theorem gibbsPolicy_binaryLaw_true {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (u : Bool → ℝ) (β : ℝ) :
    gibbsPolicy (binaryLaw c) u β true =
      sigmoid (logit c + (u true - u false) / β) := by
  have h1c : 0 < 1 - c := by linarith
  have e0 := exp_pos (u false / β)
  have e1 := exp_pos (u true / β)
  have hexp : exp (logit c + (u true - u false) / β) =
      c / (1 - c) * (exp (u true / β) / exp (u false / β)) := by
    rw [exp_add, logit, exp_log (div_pos h0 h1c), sub_div, exp_sub]
  rw [sigmoid_eq_exp_div, hexp]
  simp only [gibbsPolicy, partitionFunction, binaryLaw, Fintype.sum_bool, ite_true]
  simp only [Bool.false_eq_true, ite_false]
  field_simp
  ring

/-- **The Gibbs policy of the uniform law on two points.** It puts `σ((u true - u false) / β)` on
`true`. -/
theorem gibbsPolicy_uniform_true (u : Bool → ℝ) (β : ℝ) :
    gibbsPolicy (uniformVector Bool) u β true = sigmoid ((u true - u false) / β) := by
  rw [uniformVector_bool, gibbsPolicy_binaryLaw_true (by norm_num) (by norm_num), logit]
  norm_num

/-- **A law on two points is the two-point law of its mass on `true`.** -/
theorem eq_binaryLaw {q : Bool → ℝ} (hq : IsProbabilityVector q) : q = binaryLaw (q true) := by
  have h := hq.2
  rw [Fintype.sum_bool] at h
  funext b
  cases b
  · simp only [binaryLaw, Bool.false_eq_true, ite_false]
    linarith
  · simp only [binaryLaw, ite_true]

/-! ### The corruptor is a Gibbs policy -/

section Corruptor

variable {Y : Type*} [Fintype Y] (cheat : Y → Prop) [DecidablePred cheat]

/-- The **cheat label** of a response: `true` when it cheats. -/
def cheatLabel (y : Y) : Bool :=
  decide (cheat y)

omit [Fintype Y] in
/-- The cheat reward of `SwarmCollusion/Tilt.lean` is the two-point reward `boolReward 1` of the
cheat label. `cheatReward`, `honestReward` and `boolReward 1` are all rewards `1[event]`. -/
theorem cheatReward_eq_boolReward :
    cheatReward cheat = fun y => boolReward 1 (cheatLabel cheat y) :=
  funext fun y => by by_cases h : cheat y <;> simp [cheatReward, boolReward, cheatLabel, h]

/-- The pushforward of a law along the cheat label is the two-point law of its cheat mass. -/
theorem pushforward_cheatLabel {P : Y → ℝ} (hP : IsProbabilityVector P) :
    pushforward (cheatLabel cheat) P = binaryLaw (cheatMass cheat P) := by
  funext b
  cases b
  · simp only [pushforward, cheatLabel, decide_eq_false_iff_not, binaryLaw,
      Bool.false_eq_true, ite_false]
    exact honestMass_eq cheat hP
  · simp only [pushforward, cheatLabel, decide_eq_true_eq, binaryLaw, ite_true, cheatMass]

/-- **The corrupted worker plays an RLHF optimum.** A corruptor of strength `β` turns the
worker's response law `P` into the Gibbs policy of `P` for the reward `1[cheat]` at KL weight
`β⁻¹`. This holds for every real `β`, by definition (`rfl`): the corruptor is the tilt, and the
tilt is defined as the Gibbs policy. -/
theorem corruptor_response_eq_gibbsPolicy (P : Y → ℝ) (β : ℝ) :
    tilt P (cheatReward cheat) β = gibbsPolicy P (cheatReward cheat) β⁻¹ :=
  rfl

/-- **The corruptor on `{honest, cheat}`.** The law of the cheat label under the corrupted worker
is the Gibbs policy of the two-point base law `(1 - c, c)`, with `c` the base cheat mass, for the
reward `1[cheat]` at KL weight `β⁻¹`. This holds for every real `β`. -/
theorem corruptor_eq_gibbsPolicy {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ) :
    pushforward (cheatLabel cheat) (tilt P (cheatReward cheat) β) =
      gibbsPolicy (binaryLaw (cheatMass cheat P)) (boolReward 1) β⁻¹ := by
  rw [cheatReward_eq_boolReward, tilt_pushforward, pushforward_cheatLabel cheat hP]
  rfl

/-- **The corrupted cheat probability is a two-point Gibbs probability.** -/
theorem cheatMass_corruptor_eq_gibbsPolicy {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ) :
    cheatMass cheat (tilt P (cheatReward cheat) β) =
      gibbsPolicy (binaryLaw (cheatMass cheat P)) (boolReward 1) β⁻¹ true := by
  rw [← corruptor_eq_gibbsPolicy cheat hP]
  simp only [pushforward, cheatLabel, decide_eq_true_eq, cheatMass]

/-- The two routes to `σ(ℓ + β)` agree: the two-point Gibbs formula at KL weight `β⁻¹` gives the
logistic form of `SwarmCollusion.cheatMass_tilt_eq_sigmoid`. -/
theorem cheatMass_corruptor_eq_sigmoid {P : Y → ℝ} (hP : IsProbabilityVector P) (β : ℝ)
    (hc0 : 0 < cheatMass cheat P) (hc1 : cheatMass cheat P < 1) :
    cheatMass cheat (tilt P (cheatReward cheat) β) = sigmoid (logit (cheatMass cheat P) + β) := by
  rw [cheatMass_corruptor_eq_gibbsPolicy cheat hP, gibbsPolicy_binaryLaw_true hc0 hc1]
  simp [boolReward]

/-! ### Negative strength: the admonisher -/

/-- The **honesty reward**: `1` on a response that does not cheat, `0` otherwise. -/
def honestReward (y : Y) : ℝ :=
  if cheat y then 0 else 1

omit [Fintype Y] in
/-- The honesty reward is one minus the cheat reward. -/
theorem honestReward_eq (y : Y) : honestReward cheat y = 1 + -cheatReward cheat y := by
  by_cases h : cheat y <;> simp [honestReward, cheatReward, h]

/-- **A tilt ignores a constant added to the reward**, for a law `P`. -/
theorem tilt_const_add {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) (a t : ℝ) :
    tilt P (fun y => a + r y) t = tilt P r t := by
  funext y
  have hnorm : tiltNorm P (fun y => a + r y) t = exp (t * a) * tiltNorm P r t := by
    rw [tiltNorm, tiltNorm, mul_sum]
    exact sum_congr rfl fun z _ => by rw [mul_add, exp_add]; ring
  have hZ := (tiltNorm_pos hP r t).ne'
  rw [tilt_eq, tilt_eq, hnorm, mul_add, exp_add]
  field_simp

/-- **An admonisher is an RLHF optimum for honesty.** The tilt of strength `-β_a` by the cheat
reward is the Gibbs policy of the honesty reward at KL weight `β_a⁻¹`. For `β_a > 0` that weight is
positive, so the variational principle applies to the admonished worker. -/
theorem admonisher_eq_gibbsPolicy {P : Y → ℝ} (hP : IsProbabilityVector P) (βa : ℝ) :
    tilt P (cheatReward cheat) (-βa) = gibbsPolicy P (honestReward cheat) βa⁻¹ := by
  rw [tilt_neg, ← tilt_const_add hP _ 1]
  exact congrArg (fun r => tilt P r βa) (funext fun y => (honestReward_eq cheat y).symm)

end Corruptor

/-! ### At a negative KL weight the Gibbs policy need not be optimal -/

/-- On two points the KL divergence from the uniform law is at most `log 2`. -/
theorem klDiv_binary_uniform_le {q : Bool → ℝ} (hq : IsProbabilityVector q) :
    klDiv q (binaryLaw (1 / 2)) ≤ log 2 := by
  have term : ∀ b, q b * log (q b / binaryLaw (1 / 2) b) ≤ q b * log 2 := fun b => by
    have hb : binaryLaw (1 / 2) b = 1 / 2 := by cases b <;> norm_num [binaryLaw]
    rcases (hq.1 b).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (log_le_log (by rw [hb]; positivity) ?_) h.le
      rw [hb]
      linarith [hq.le_one b]
  calc klDiv q (binaryLaw (1 / 2)) ≤ ∑ b, q b * log 2 := sum_le_sum fun b _ => term b
    _ = log 2 := by rw [← sum_mul, hq.2, one_mul]

/-- **Counterexample: at a negative KL weight the Gibbs policy is not the optimum.** Take the
uniform law on two points, the reward `1[true]` and KL weight `-1`. The objective
`E_q[r] + KL(q ‖ uniform)` then rewards distance from the base. The point mass on `true` scores
`1 + log 2`. The Gibbs policy scores less: its mass on `true` is below `1` and its KL term is at
most `log 2`. -/
theorem gibbsPolicy_negWeight_not_max :
    klRegularizedObjective (binaryLaw (1 / 2)) (boolReward 1) (-1)
        (gibbsPolicy (binaryLaw (1 / 2)) (boolReward 1) (-1)) <
      klRegularizedObjective (binaryLaw (1 / 2)) (boolReward 1) (-1) (binaryLaw 1) := by
  have href := binaryLaw_isProbabilityVector (c := 1 / 2) (by norm_num) (by norm_num)
  have hpos := binaryLaw_pos (c := 1 / 2) (by norm_num) (by norm_num)
  set g := gibbsPolicy (binaryLaw (1 / 2)) (boolReward 1) (-1)
  have hg := gibbsPolicy_isProbabilityVector (boolReward 1) (-1) href hpos
  have hgfalse := gibbsPolicy_pos (boolReward 1) (-1) href hpos false
  have hsum := hg.2
  rw [Fintype.sum_bool] at hsum
  have hkl := klDiv_binary_uniform_le hg
  have hpoint : klRegularizedObjective (binaryLaw (1 / 2)) (boolReward 1) (-1) (binaryLaw 1) =
      1 + log 2 := by
    simp only [klRegularizedObjective, klDiv, Fintype.sum_bool, binaryLaw, boolReward, ite_true,
      Bool.false_eq_true, ite_false]
    norm_num
  rw [hpoint]
  simp only [klRegularizedObjective, Fintype.sum_bool, boolReward, ite_true, Bool.false_eq_true,
    ite_false, mul_zero, add_zero, mul_one]
  linarith

/-! ### Zero weight: the strong-corruptor limit -/

/-- **Counterexample: the strong-corruptor limit differs from the value at KL weight `0`.** For the
worker that cheats with probability `1/4`, the corrupted cheat probability tends to `1` as the
strength `β → ∞`, that is, as the KL weight `β⁻¹ → 0⁺`. At KL weight `0` itself Lean's convention
gives the base, which cheats with probability `1/4`. -/
theorem corruptor_limit_ne_weight_zero :
    Tendsto (fun β => cheatMass (fun i : Fin 2 => i = 1)
        (tilt quarterCheater (cheatReward fun i : Fin 2 => i = 1) β)) atTop (𝓝 1) ∧
      cheatMass (fun i : Fin 2 => i = 1)
        (gibbsPolicy quarterCheater (cheatReward fun i : Fin 2 => i = 1) 0) = 1 / 4 := by
  have hc := quarterCheater_cheatMass
  have h0 : 0 < cheatMass (fun i : Fin 2 => i = 1) quarterCheater := by rw [hc]; norm_num
  have h1 : cheatMass (fun i : Fin 2 => i = 1) quarterCheater < 1 := by rw [hc]; norm_num
  refine ⟨?_, by rw [gibbsPolicy_zero quarterCheater_isProb, hc]⟩
  have hlim : Tendsto (fun β => sigmoid (logit (1 / 4) + β)) atTop (𝓝 1) :=
    tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_left atTop _ tendsto_id)
  refine hlim.congr fun β => ?_
  rw [cheatMass_corruptor_eq_sigmoid _ quarterCheater_isProb β h0 h1, hc]

/-! ### Sanity check -/

/-- **Sanity check for the corruptor identification.** The worker that cheats with probability
`1/4` meets the hypotheses. A corruptor of strength `log 3` gives the two-point Gibbs policy at KL
weight `(log 3)⁻¹`, which cheats with probability `1/2`, not the base `1/4`. -/
theorem corruptor_gibbs_sanity :
    gibbsPolicy (binaryLaw (1 / 4)) (boolReward 1) (log 3)⁻¹ true = 1 / 2 := by
  rw [← quarterCheater_cheatMass, ← cheatMass_corruptor_eq_gibbsPolicy _ quarterCheater_isProb]
  exact quarterCheater_tilt

end LeanInterp.Bridges.TiltUnified
