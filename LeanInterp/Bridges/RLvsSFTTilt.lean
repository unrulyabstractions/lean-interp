import LeanInterp.RLvsSFT.NaturalGradientTransport
import LeanInterp.Bridges.BehaviorDynamicsTies

/-!
# Bridge: the tilts of RL versus SFT, RLHF, homogenization and behavior dynamics

A **law** is a probability distribution on a finite set `Y` of outputs, a vector of
nonnegative numbers that sum to `1`. Four folders of the library reweight a law `P` by the
exponential of a reward `r`:

* `RLForLLM.gibbsPolicy P r β`, the optimum of KL-regularized RLHF at KL weight `β`;
* `Bridges.tilt P r t`, the xenoreproduction tilt of Rios-Sialer, *The Homogenization Problem
  in LLMs*, Appendix A, which
  `RLvsSFT` uses as its tilt path and its β → ∞ and β → 0 limits;
* `Bridges.tiltMap r t`, one round of xenoreproduction as a map of the simplex
  (`BehaviorDynamicsLyapunov`), and its iterates, `BehaviorDynamics.xeno`;
* the policy `softmaxPolicy θ` of natural policy gradient (NPG) after `t` steps
  (`RLvsSFT.NaturalGradient`).

The tilt is defined as the Gibbs policy at `β = 1 / t`, so the first identification is true by
definition, for every real `t`. One round of the simplex map is also a Gibbs policy by definition
(`tiltMap_eq_gibbsPolicy` is `rfl`). The real computations are small: tilts compose additively in
the strength, and NPG adds a multiple of the reward to the logits. The NPG identity is the bandit
case of the softmax update of Agarwal, Kakade, Lee and Mahajan (2021); we formalize it here for
exact natural policy gradient on a tabular softmax bandit. The objects agree wherever both are
defined on a base of full support. We also prove the three places where they differ.

## Identifications

* `tilt_eq_gibbsPolicy`: the tilt at strength `t` is the Gibbs policy at KL weight `t⁻¹`.
* `tiltMap_eq_gibbsPolicy`, `iterate_tiltMap_eq_gibbsPolicy`: one round of the simplex map is
  the Gibbs policy at `t⁻¹`, and `n` rounds are the Gibbs policy at `(n t)⁻¹`.
* `softmax_npgIterate_eq_gibbsPolicy`: `t` NPG steps of size `η` play the Gibbs policy of the
  initial policy at KL weight `(t η)⁻¹`.
* `exists_softmax_iff`: a law is the policy of some logits exactly when it has full support. So
  every tilt of a full-support law is an NPG iterate (`tilt_eq_softmax_npgIterate`).

## Differences

* **Zero KL weight.** Lean reads `x / 0` as `0`, so `gibbsPolicy P r 0 = P` for every
  probability vector `P` (`gibbsPolicy_zero`). The tilt at strength `0` is `P` as well. But the
  KL weight `0` is not the limit `β → 0⁺`, which conditions `P` on the best outputs
  (`gibbsPolicy_zero_ne_limit`).
* **Zero mass.** A softmax policy has full support and a tilt keeps the zeros of its base. So no
  NPG run, from any logits, ever plays a tilt of a base with a zero
  (`softmax_ne_tilt_of_eq_zero`, `npg_misses_halfHalfZero`).
* **Real-valued KL off the support.** `RLForLLM.klRegularizedObjective` uses the real `klDiv`,
  which scores `ln (q / 0)` as `0`. For a base with a zero it rewards mass off the support for
  free, and the Gibbs policy is not its maximizer. `RLvsSFT.rlObjective` scores such a law `⊥`
  (`klRegularizedObjective_off_support`).
-/

namespace LeanInterp.Bridges.RLvsSFTTilt

open Finset Real Filter Topology LeanInterp LeanInterp.RLForLLM LeanInterp.RLvsSFT
  LeanInterp.BehaviorDynamics LeanInterp.KLChain

/-! ### Identifications -/

section Identify

variable {Y : Type*} [Fintype Y]

/-- **The tilt is the Gibbs policy.** Tilting by `r` at strength `t` is the KL-regularized RLHF
optimum at KL weight `β = t⁻¹`. This holds for every real `t`, including `t = 0` and negative
`t`, by definition (`rfl`): `Bridges.tilt` is defined this way. The converse direction, for every
`β`, is
`RLvsSFT.gibbsPolicy_eq_tilt`. -/
theorem tilt_eq_gibbsPolicy (P r : Y → ℝ) (t : ℝ) : tilt P r t = gibbsPolicy P r t⁻¹ := rfl

/-- **`t` NPG steps play a Gibbs policy.** After `t` natural policy gradient steps of size `η`
from logits `θ₀`, the policy is the Gibbs policy of the initial policy `softmax θ₀` with KL weight
`(t η)⁻¹`. No sign condition is needed: this is an identity of functions. The content is
`RLvsSFT.softmax_npgIterate`, the bandit case of Agarwal, Kakade, Lee and Mahajan (2021); the
step from the tilt to the Gibbs policy holds by definition. -/
theorem softmax_npgIterate_eq_gibbsPolicy [Nonempty Y] (η : ℝ) (r θ₀ : Y → ℝ) (t : ℕ) :
    softmaxPolicy (npgIterate η r θ₀ t) = gibbsPolicy (softmaxPolicy θ₀) r (t * η)⁻¹ := by
  rw [softmax_npgIterate]
  rfl

/-- **A law is a softmax policy exactly when it has full support.** The logits `ln q` give `q`
back, and a softmax policy is positive everywhere. -/
theorem exists_softmax_iff {q : Y → ℝ} (hq : IsProbabilityVector q) :
    (∃ θ : Y → ℝ, softmaxPolicy θ = q) ↔ ∀ y, 0 < q y := by
  constructor
  · rintro ⟨θ, rfl⟩
    have := hq.nonempty
    exact softmaxPolicy_pos θ
  · intro hpos
    have := hq.nonempty
    exact ⟨fun y => log (q y), softmaxPolicy_log hq hpos⟩

/-- **Every tilt of a full-support law is an NPG iterate.** Start NPG from the logits `ln P`.
After `t` steps of size `η` it plays the tilt of `P` at strength `t η`. -/
theorem tilt_eq_softmax_npgIterate [Nonempty Y] {P : Y → ℝ} (hP : IsProbabilityVector P)
    (hpos : ∀ y, 0 < P y) (η : ℝ) (r : Y → ℝ) (t : ℕ) :
    tilt P r (t * η) = softmaxPolicy (npgIterate η r (fun y => log (P y)) t) := by
  rw [softmax_npgIterate, softmaxPolicy_log hP hpos]

end Identify

section SimplexMap

variable {Y : Type} [Fintype Y]

/-- **One round of the simplex map is a Gibbs policy.** The map `tiltMap r t` of
`BehaviorDynamicsLyapunov` sends a point `q` of the simplex to the Gibbs policy of `q` at KL
weight `t⁻¹`. This holds by definition (`rfl`). -/
theorem tiltMap_eq_gibbsPolicy (r : Y → ℝ) (t : ℝ) (q : Simplex Y) :
    (tiltMap r t q).val.ofLp = gibbsPolicy q.val.ofLp r t⁻¹ := rfl

/-- **`n` rounds of the simplex map are one Gibbs policy.** Iterating `tiltMap r t` `n` times
from `q` gives the Gibbs policy of `q` at KL weight `(n t)⁻¹`. Tilts compose additively in the
strength, so `n` rounds at strength `t` are one round at strength `n t`. -/
theorem iterate_tiltMap_eq_gibbsPolicy (r : Y → ℝ) (t : ℝ) (q : Simplex Y) (n : ℕ) :
    ((tiltMap r t)^[n] q).val.ofLp = gibbsPolicy q.val.ofLp r (n * t)⁻¹ := by
  rw [iterate_tiltMap, xeno_eq_tilt q.property]
  rfl

end SimplexMap

/-! ### Difference 1: the KL weight zero is not the unregularized limit -/

section ZeroWeight

variable {Y : Type*} [Fintype Y]

/-- **At KL weight `0` the Gibbs policy is the base.** Lean reads `r y / 0` as `0`, so every
weight `exp (r y / 0)` is `1`. This matches the tilt at strength `0`, since `0⁻¹ = 0` in Lean. -/
theorem gibbsPolicy_zero {P : Y → ℝ} (hP : IsProbabilityVector P) (r : Y → ℝ) :
    gibbsPolicy P r 0 = P := by
  rw [gibbsPolicy_eq_tilt, inv_zero]
  exact tilt_zero P r hP

/-- The limit law for the fair law `(1/2, 1/2)` and the reward `(0, 1)`. `argmaxCond P r M` is `P`
conditioned on the outputs with reward `M`; here `M = 1`, so all mass goes to output `1`. -/
theorem halfHalf_argmaxCond_one : argmaxCond halfHalf ![0, 1] 1 1 = 1 := by
  simp [argmaxCond, argmaxMass, halfHalf, Fin.sum_univ_two]

/-- **Counterexample: the value at `β = 0` is not the limit `β → 0⁺`.** For the fair law
`(1/2, 1/2)` and the reward `(0, 1)`, the Gibbs policy gives output `1` probability tending to `1`
as `β → 0⁺`, the unregularized optimum. At `β = 0` itself Lean's convention gives the base,
probability `1/2`. The limit theorem `RLvsSFT.tendsto_gibbsPolicy_support_argmax` applies: the
base is a probability vector and the reward attains its maximum `1` on the support. So a theorem
about the Gibbs policy at KL weight `0` says nothing about unregularized RL. The limit theorems of
`RLvsSFT.Limit` do. -/
theorem gibbsPolicy_zero_ne_limit :
    Tendsto (fun β : ℝ => gibbsPolicy halfHalf ![0, 1] β 1) (𝓝[>] 0) (𝓝 1) ∧
      gibbsPolicy halfHalf ![0, 1] 0 1 = 1 / 2 := by
  have hP := halfHalf_isProbabilityVector
  refine ⟨?_, ?_⟩
  · have h := tendsto_gibbsPolicy_support_argmax (M := 1) hP (r := ![0, 1])
      (fun y _ => by fin_cases y <;> norm_num) ⟨1, by norm_num [halfHalf], rfl⟩ 1
    rwa [halfHalf_argmaxCond_one] at h
  · rw [gibbsPolicy_zero hP]
    rfl

end ZeroWeight

/-! ### Difference 2: NPG never plays a tilt of a base with a zero -/

section ZeroMass

variable {Y : Type*} [Fintype Y]

/-- **No softmax policy is a tilt of a base with a zero.** The tilt keeps every zero of its base
(`Bridges.tilt_eq_zero_of_eq_zero`), and a softmax policy is positive everywhere. -/
theorem softmax_ne_tilt_of_eq_zero {P : Y → ℝ} {y : Y} (hy : P y = 0) (r : Y → ℝ) (t : ℝ)
    (θ : Y → ℝ) : softmaxPolicy θ ≠ tilt P r t := fun h => by
  have : Nonempty Y := ⟨y⟩
  have hzero : softmaxPolicy θ y = 0 := by rw [h]; exact tilt_eq_zero_of_eq_zero hy
  exact (softmaxPolicy_pos θ y).ne' hzero

/-- **Counterexample: the NPG transport needs full support.** The base `(1/2, 1/2, 0)` is a
probability vector. No NPG run plays any tilt of it, whatever the logits, step size, reward and
number of steps. `RLvsSFT` proves its support results for tilts without full support. Those
results concern laws that NPG on a softmax policy never reaches. -/
theorem npg_misses_halfHalfZero (η : ℝ) (r θ₀ : Fin 3 → ℝ) (t : ℕ) (r' : Fin 3 → ℝ) (s : ℝ) :
    IsProbabilityVector halfHalfZero ∧
      softmaxPolicy (npgIterate η r θ₀ t) ≠ tilt halfHalfZero r' s :=
  ⟨halfHalfZero_isProbabilityVector,
    softmax_ne_tilt_of_eq_zero (y := 2) (by simp [halfHalfZero]) r' s _⟩

end ZeroMass

/-! ### Difference 3: the real-valued objective off the support -/

section OffSupport

/-- The point mass on output `2`, which the base `(1/2, 1/2, 0)` never produces. -/
noncomputable def pointTwo : Fin 3 → ℝ := ![0, 0, 1]

/-- The point mass on `2` is a probability vector. -/
theorem pointTwo_isProbabilityVector : IsProbabilityVector pointTwo :=
  ⟨fun y => by fin_cases y <;> norm_num [pointTwo], by
    simp only [pointTwo, Fin.sum_univ_three]; norm_num⟩

/-- The real-valued KL divergence of the point mass on `2` from `(1/2, 1/2, 0)` is `0`, because
Lean reads `ln (1 / 0)` as `ln 0 = 0`. The true divergence is `+∞`. -/
theorem klDiv_pointTwo_halfHalfZero : klDiv pointTwo halfHalfZero = 0 := by
  simp [klDiv, pointTwo, halfHalfZero, Fin.sum_univ_three]

/-- **Counterexample: the real-valued objective is maximized off the base support.** Take the
base `(1/2, 1/2, 0)`, the reward `(0, 1, 100)` and KL weight `1`. The RLForLLM objective
`E_q[r] − KL(q ‖ π₀)`, with the real-valued `klDiv`, gives the point mass on the missing output
`2` the value `100`. The Gibbs policy scores at most `1`. So without full support the Gibbs policy
does not maximize `RLForLLM.klRegularizedObjective`; `RLForLLM.klRegularizedObjective_le` assumes
full support. The objective `RLvsSFT.rlObjective` gives the point mass the value `⊥`. Its unique
maximizer is the Gibbs policy (`RLvsSFT.rlObjective_isUniqueMaximizer`). -/
theorem klRegularizedObjective_off_support :
    klRegularizedObjective halfHalfZero ![0, 1, 100] 1 (gibbsPolicy halfHalfZero ![0, 1, 100] 1) <
      klRegularizedObjective halfHalfZero ![0, 1, 100] 1 pointTwo ∧
    rlObjective halfHalfZero ![0, 1, 100] 1 pointTwo = ⊥ := by
  have href := halfHalfZero_isProbabilityVector
  -- The Gibbs policy `g` lives on outputs `0` and `1`, so it earns a mean reward at most `1`,
  -- and its KL term is nonnegative. The point mass on `2` earns `100` at no KL cost.
  set g := gibbsPolicy halfHalfZero ![0, 1, 100] 1
  have hgp := gibbsPolicy_isProbabilityVector_of_prob href ![0, 1, 100] 1
  have hg2 : g 2 = 0 := (gibbsPolicy_eq_zero_iff href _ 1 2).2 (by simp [halfHalfZero])
  have hkl : 0 ≤ klDiv g halfHalfZero :=
    klDiv_nonneg_of_absCont hgp href (gibbsPolicy_absCont href _ 1)
  have hmean : ∑ y, g y * (![0, 1, 100] : Fin 3 → ℝ) y ≤ 1 := by
    have h01 := hgp.2
    simp only [Fin.sum_univ_three, hg2] at h01 ⊢
    norm_num
    linarith [hgp.1 0]
  refine ⟨?_, ?_⟩
  · have hpt : klRegularizedObjective halfHalfZero ![0, 1, 100] 1 pointTwo = 100 := by
      simp only [klRegularizedObjective, klDiv_pointTwo_halfHalfZero]
      simp [pointTwo, Fin.sum_univ_three]
    rw [hpt]
    unfold klRegularizedObjective
    linarith
  · have hnot : ¬ AbsCont pointTwo halfHalfZero := fun h => by
      have := h 2 (by simp [halfHalfZero])
      simp [pointTwo] at this
    simp only [rlObjective, hnot, ↓reduceIte]

end OffSupport

/-! ### Sanity checks -/

/-- **Sanity check for the NPG identification.** On the base `(1/4, 1/4, 1/2)` with reward
`(0, 1, 2)`, two NPG steps of size `1` play the Gibbs policy at KL weight `1/2`. That policy
differs from the base. The base has full support, so it is a softmax policy. -/
theorem rlvssftTilt_sanity :
    softmaxPolicy (npgIterate 1 spreadReward skewedLogits 2) =
      gibbsPolicy ![1 / 4, 1 / 4, 1 / 2] spreadReward (1 / 2) ∧
    (∃ θ : Fin 3 → ℝ, softmaxPolicy θ = ![1 / 4, 1 / 4, 1 / 2]) ∧
    gibbsPolicy ![1 / 4, 1 / 4, 1 / 2] spreadReward (1 / 2) ≠ ![1 / 4, 1 / 4, 1 / 2] := by
  refine ⟨?_, ⟨skewedLogits, softmax_skewedLogits⟩, fun h => ?_⟩
  · rw [softmax_npgIterate_eq_gibbsPolicy, softmax_skewedLogits]
    norm_num
  · have h0 := congrFun h 0
    have hlt : gibbsPolicy ![1 / 4, 1 / 4, 1 / 2] spreadReward (1 / 2) 0 < 1 / 4 := by
      rw [gibbsPolicy_eq_tilt, tilt_eq, tiltNorm]
      simp only [Fin.sum_univ_three, spreadReward, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, exp_zero]
      have h2 : (1 : ℝ) < exp ((1 / 2)⁻¹ * 1) := by norm_num
      have h4 : (1 : ℝ) < exp ((1 / 2)⁻¹ * 2) := by norm_num
      -- The goal is `1/4 · 1 / (1/4 + 1/4 · e² + 1/2 · e⁴) < 1/4`, true since `e², e⁴ > 1`.
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    rw [h0] at hlt
    norm_num at hlt

end LeanInterp.Bridges.RLvsSFTTilt
