import LeanInterp.Bridges.TiltUnifiedGames
import LeanInterp.SwarmCollusion.MeanFieldExplanations

/-!
# What equilibria and tokens inherit from RLHF

`Bridges/TiltUnifiedGames.lean` identifies logit responses, symmetric logit equilibria, mean-field
states, the Gibbs law of the potential game and the next-token laws of the RLHF optimum with Gibbs
policies. This file carries the Gibbs variational principle (`RLForLLM.gibbs_variational_principle`)
across those identifications. A **Gibbs policy** of a base law `P` for a reward `r` at KL weight
`β > 0` is the unique law that maximizes `E_q[r] - β KL(q ‖ P)`.

**The objects.**

* A worker in the threshold game picks honest or cheat. Its peers cheat with probability `p`, so
  the number `K` of cheating peers is binomial, `K ~ Bin(M, p)`. Cheating gains it `g(K)`. Its
  **logit response** at **precision** `η` cheats with probability `σ(η E[g(K)])`, with
  `σ(x) = 1 / (1 + e^{-x})`. A larger precision means less noise.
* A **symmetric logit equilibrium** is a `p` that equals its own logit response.
* A **mean-field state** solves `p = σ(h + J p)`. Here `h` is the worker's own bias toward
  cheating and `J` is the **peer coupling**, the pull of the share of peers who cheat. The
  **solitary rate** `σ(h)` is the cheat probability with no peers.
* The **Gibbs law** of the potential game weights each profile of cheaters by `exp(η Φ)`, with `Φ`
  the exact potential of the game.
* The **soft value** `V_t(x)` of a prefix `x` of an RLHF response measures the reward still to come
  after `x`, as in `Bridges/KLChainRLForLLM.lean`.
* A **self-consistent tilt** is a law `q` that is the Gibbs policy of a reward `R q` that depends
  on `q` itself.

**The results.**

* **Free energy.** Over the uniform base, the KL-regularized objective is `E_q[r] + β H(q)` up to
  the constant `β log |Y|`, where `H` is Shannon entropy (`klRegularizedObjective_uniform`). So a
  Gibbs policy of the uniform law is the unique maximizer of this **free energy**
  (`gibbsPolicy_uniform_isUniqueMaximizer`).
* **Logit response is an entropy-regularized best response** (`logitResponse_isUniqueMaximizer`).
  A worker of precision `η > 0` plays the unique law that maximizes its expected payoff plus `η⁻¹`
  times its entropy.
* **Equilibria are best responses to themselves.** A self-consistent tilt is the unique optimum of
  the KL-regularized problem that its own state sets (`IsSelfConsistentTilt.isUniqueMaximizer`). So
  a mean-field state is a KL-regularized best response to the swarm it creates
  (`meanField_isUniqueMaximizer`), and a symmetric logit equilibrium is an entropy-regularized
  best response to itself (`logitEquilibrium_isUniqueMaximizer`).
* **The Gibbs law of the potential game maximizes free energy**
  (`potentialGibbsLaw_isUniqueMaximizer`): `E_q[Φ] + η⁻¹ H(q)` over laws `q` of profiles.
* **Peer pressure has a bounded pull** (`meanField_near_solitary`). Every mean-field state lies
  within `|J| / 4` of the solitary rate `σ(h)`. The bound says nothing in the **bistable** regime
  `J > 4`, where three mean-field states can coexist.
* **Tokens.** Each next-token law of the RLHF optimum is the unique maximizer of
  `E_a[V_{t+1}(x a)] - β KL(· ‖ π_ref,t(· | x))` (`gibbsKernel_isUniqueMaximizer`).

## Known results

These results are known; we formalize them here. Each is the Gibbs variational principle applied
through one identification. The logit response and the logit equilibrium are the logit quantal
response and its equilibrium (McKelvey and Palfrey 1995). Their reading as entropy-regularized
best responses is due to Mattsson and Weibull (2002). The Gibbs law of the potential game is the
stationary law of logit revision (Blume 1993). The token-level statement is the soft Bellman
optimality of maximum-entropy RL (Ziebart 2010; Haarnoja et al. 2017). The statement about
self-consistent tilts depends on the reward rule: without a restriction on it, every law of full
support is a self-consistent tilt (`exists_isSelfConsistentTilt_of_pos`).

## Main declarations

* `klRegularizedObjective_uniform`, `gibbsPolicy_uniform_isUniqueMaximizer`.
* `logitResponse_isUniqueMaximizer`, `IsSelfConsistentTilt.isUniqueMaximizer`,
  `meanField_isUniqueMaximizer`, `logitEquilibrium_isUniqueMaximizer`.
* `potentialGibbsLaw_isUniqueMaximizer`, `meanField_near_solitary`,
  `gibbsKernel_isUniqueMaximizer`.
-/

namespace LeanInterp.Bridges.TiltUnified

open Finset Real LeanInterp LeanInterp.RLForLLM LeanInterp.Bridges LeanInterp.SwarmCollusion
  LeanInterp.RLvsSFT LeanInterp.KLChain LeanInterp.Bridges.KLChainRLForLLM
  LeanInterp.Bridges.RLvsSFTTilt

/-! ### Free energy over the uniform base -/

section FreeEnergy

variable {Y : Type*} [Fintype Y]

/-- **The objective over the uniform base is a free energy**:
`E_q[r] - β KL(q ‖ uniform) = E_q[r] + β H(q) - β log |Y|`. -/
theorem klRegularizedObjective_uniform {q : Y → ℝ} (hq : IsProbabilityVector q) (r : Y → ℝ)
    (β : ℝ) :
    klRegularizedObjective (uniformVector Y) r β q =
      ∑ y, q y * r y + β * shannonEntropy q - β * log (Fintype.card Y) := by
  rw [klRegularizedObjective, klDiv_uniform hq]
  ring

/-- **A Gibbs policy of the uniform law maximizes free energy.** For `β > 0`, the Gibbs policy
`g ∝ exp(r / β)` is the unique law that maximizes `E_q[r] + β H(q)`. -/
theorem gibbsPolicy_uniform_isUniqueMaximizer [Nonempty Y] (r : Y → ℝ) {β : ℝ} (hβ : 0 < β) :
    (∀ q, IsProbabilityVector q →
      ∑ y, q y * r y + β * shannonEntropy q ≤
        ∑ y, gibbsPolicy (uniformVector Y) r β y * r y +
          β * shannonEntropy (gibbsPolicy (uniformVector Y) r β)) ∧
    ∀ q, IsProbabilityVector q →
      (∑ y, q y * r y + β * shannonEntropy q =
          ∑ y, gibbsPolicy (uniformVector Y) r β y * r y +
            β * shannonEntropy (gibbsPolicy (uniformVector Y) r β) ↔
        q = gibbsPolicy (uniformVector Y) r β) := by
  have hu := uniformVector_isProbabilityVector (A := Y)
  have hpos := fun y => uniformVector_pos (A := Y) y
  have hg := gibbsPolicy_isProbabilityVector r β hu hpos
  obtain ⟨hle, hiff⟩ := gibbs_isUniqueMaximizer hu hpos r hβ
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have := hle q hq
    rw [klRegularizedObjective_uniform hq, klRegularizedObjective_uniform hg] at this
    linarith
  · rw [← hiff q hq, klRegularizedObjective_uniform hq, klRegularizedObjective_uniform hg]
    constructor <;> intro h <;> linarith

end FreeEnergy

/-! ### Logit response as an entropy-regularized best response -/

/-- The two-point law of a logit response is the Gibbs policy of the uniform law. -/
theorem binaryLaw_logitResponse (η : ℝ) (g : ℕ → ℝ) (M : ℕ) (p : ℝ) :
    binaryLaw (logitResponse η g M p) =
      gibbsPolicy (uniformVector Bool) (boolReward (expectedGain g M p)) η⁻¹ := by
  rw [logitResponse_eq_gibbsPolicy]
  exact (eq_binaryLaw (gibbsPolicy_isProbabilityVector_of_prob
    uniformVector_isProbabilityVector _ _)).symm

/-- **Logit response is an entropy-regularized best response.** For precision `η > 0`, a worker
whose peers cheat with probability `p` plays the unique law `q` on `{honest, cheat}` that maximizes
its expected gain `q(cheat) E[g(K)]` plus `η⁻¹ H(q)`. -/
theorem logitResponse_isUniqueMaximizer {η : ℝ} (hη : 0 < η) (g : ℕ → ℝ) (M : ℕ) (p : ℝ) :
    (∀ q, IsProbabilityVector q →
      ∑ b, q b * boolReward (expectedGain g M p) b + η⁻¹ * shannonEntropy q ≤
        ∑ b, binaryLaw (logitResponse η g M p) b * boolReward (expectedGain g M p) b +
          η⁻¹ * shannonEntropy (binaryLaw (logitResponse η g M p))) ∧
    ∀ q, IsProbabilityVector q →
      (∑ b, q b * boolReward (expectedGain g M p) b + η⁻¹ * shannonEntropy q =
          ∑ b, binaryLaw (logitResponse η g M p) b * boolReward (expectedGain g M p) b +
            η⁻¹ * shannonEntropy (binaryLaw (logitResponse η g M p)) ↔
        q = binaryLaw (logitResponse η g M p)) := by
  rw [binaryLaw_logitResponse]
  exact gibbsPolicy_uniform_isUniqueMaximizer _ (inv_pos.2 hη)

/-! ### Equilibria are best responses to themselves -/

/-- **A self-consistent tilt is the optimum of the problem its own state sets.** Let the base `P`
have full support and `β > 0`. Let `q` be the Gibbs policy of the reward `R q`. Freeze that reward.
Then `q` is the unique maximizer of `E_{q'}[R q] - β KL(q' ‖ P)` over laws `q'`. -/
theorem IsSelfConsistentTilt.isUniqueMaximizer {Y : Type*} [Fintype Y] {P : Y → ℝ}
    (hP : IsProbabilityVector P) (hpos : ∀ y, 0 < P y) {R : (Y → ℝ) → Y → ℝ} {β : ℝ}
    (hβ : 0 < β) {q : Y → ℝ} (hq : IsSelfConsistentTilt P R β q) :
    (∀ q', IsProbabilityVector q' →
      klRegularizedObjective P (R q) β q' ≤ klRegularizedObjective P (R q) β q) ∧
    ∀ q', IsProbabilityVector q' →
      (klRegularizedObjective P (R q) β q' = klRegularizedObjective P (R q) β q ↔ q' = q) := by
  have h := gibbs_isUniqueMaximizer hP hpos (R q) hβ
  rw [← hq] at h
  exact h

/-- **A mean-field state is a best response to the swarm it creates.** If `p = σ(h + J p)`, the
two-point law of `p` is the unique law `q` that maximizes `q(cheat) J p - KL(q ‖ (1 - σ(h), σ(h)))`.
The worker trades the peer reward `J p` against its distance from its solitary behavior. -/
theorem meanField_isUniqueMaximizer {h J p : ℝ} (hp : p ∈ meanFieldFixedPoints h J) :
    (∀ q, IsProbabilityVector q →
      klRegularizedObjective (binaryLaw (sigmoid h)) (peerReward J (binaryLaw p)) 1 q ≤
        klRegularizedObjective (binaryLaw (sigmoid h)) (peerReward J (binaryLaw p)) 1
          (binaryLaw p)) ∧
    ∀ q, IsProbabilityVector q →
      (klRegularizedObjective (binaryLaw (sigmoid h)) (peerReward J (binaryLaw p)) 1 q =
          klRegularizedObjective (binaryLaw (sigmoid h)) (peerReward J (binaryLaw p)) 1
            (binaryLaw p) ↔ q = binaryLaw p) :=
  (mem_meanFieldFixedPoints_iff_selfConsistent.mp hp).isUniqueMaximizer
    (binaryLaw_isProbabilityVector (sigmoid_pos h).le (sigmoid_lt_one h).le)
    (binaryLaw_pos (sigmoid_pos h) (sigmoid_lt_one h)) one_pos

/-- **A symmetric logit equilibrium is an entropy-regularized best response to itself.** If
`p = σ(η E[g(K)])` with `K ~ Bin(M, p)` and `η > 0`, the two-point law of `p` is the unique law `q`
that maximizes `q(cheat) E[g(K)] + η⁻¹ H(q)`, with the expected gain computed at `p` itself. -/
theorem logitEquilibrium_isUniqueMaximizer {η : ℝ} (hη : 0 < η) {g : ℕ → ℝ} {M : ℕ} {p : ℝ}
    (hp : logitResponse η g M p = p) :
    (∀ q, IsProbabilityVector q →
      ∑ b, q b * boolReward (expectedGain g M p) b + η⁻¹ * shannonEntropy q ≤
        ∑ b, binaryLaw p b * boolReward (expectedGain g M p) b +
          η⁻¹ * shannonEntropy (binaryLaw p)) ∧
    ∀ q, IsProbabilityVector q →
      (∑ b, q b * boolReward (expectedGain g M p) b + η⁻¹ * shannonEntropy q =
          ∑ b, binaryLaw p b * boolReward (expectedGain g M p) b +
            η⁻¹ * shannonEntropy (binaryLaw p) ↔ q = binaryLaw p) := by
  have h := logitResponse_isUniqueMaximizer hη g M p
  rwa [hp] at h

/-! ### The Gibbs law of the potential game maximizes free energy -/

/-- **The Gibbs law of the potential game maximizes free energy.** For precision `η > 0`, the Gibbs
law is the unique law `q` on profiles that maximizes `E_q[Φ(|S|)] + η⁻¹ H(q)`. -/
theorem potentialGibbsLaw_isUniqueMaximizer {n : ℕ} {η : ℝ} (hη : 0 < η) (g : ℕ → ℝ) :
    (∀ q : Finset (Fin n) → ℝ, IsProbabilityVector q →
      ∑ S, q S * gainPotential g S.card + η⁻¹ * shannonEntropy q ≤
        ∑ S, potentialGibbsLaw (n := n) η g S * gainPotential g S.card +
          η⁻¹ * shannonEntropy (potentialGibbsLaw (n := n) η g)) ∧
    ∀ q : Finset (Fin n) → ℝ, IsProbabilityVector q →
      (∑ S, q S * gainPotential g S.card + η⁻¹ * shannonEntropy q =
          ∑ S, potentialGibbsLaw (n := n) η g S * gainPotential g S.card +
            η⁻¹ * shannonEntropy (potentialGibbsLaw (n := n) η g) ↔
        q = potentialGibbsLaw η g) := by
  rw [potentialGibbsLaw_eq_tilt]
  exact gibbsPolicy_uniform_isUniqueMaximizer _ (inv_pos.2 hη)

/-! ### The pull of peer pressure -/

/-- The logistic function is `1/4`-Lipschitz in both directions: `|σ(b) - σ(a)| ≤ |b - a| / 4`. -/
theorem abs_sigmoid_sub_le (a b : ℝ) : |sigmoid b - sigmoid a| ≤ |b - a| / 4 := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.2 (sigmoid_le hab)), abs_of_nonneg (sub_nonneg.2 hab)]
    exact sigmoid_sub_le_quarter hab
  · rw [abs_sub_comm, abs_sub_comm b, abs_of_nonneg (sub_nonneg.2 (sigmoid_le hab)),
      abs_of_nonneg (sub_nonneg.2 hab)]
    exact sigmoid_sub_le_quarter hab

/-- **Peer pressure moves a swarm by at most a quarter of the coupling.** Every mean-field state
`p = σ(h + J p)` lies within `|J| / 4` of the solitary rate `σ(h)`. The bound says nothing when
`|J| ≥ 4`, which includes the bistable regime `J > 4`. -/
theorem meanField_near_solitary {h J p : ℝ} (hp : p ∈ meanFieldFixedPoints h J) :
    |p - sigmoid h| ≤ |J| / 4 := by
  have hp01 := mem_Ioo_of_mem_meanFieldFixedPoints hp
  have hfix : sigmoid (h + J * p) = p := hp
  have hJp : |J * p| ≤ |J| := by
    rw [abs_mul, abs_of_pos hp01.1]
    exact mul_le_of_le_one_right (abs_nonneg J) hp01.2.le
  calc |p - sigmoid h| = |sigmoid (h + J * p) - sigmoid h| := by rw [hfix]
    _ ≤ |h + J * p - h| / 4 := abs_sigmoid_sub_le _ _
    _ ≤ |J| / 4 := by rw [add_sub_cancel_left]; linarith

/-! ### Tokens -/

/-- **Each next-token law of the RLHF optimum solves a one-step RLHF problem.** Let the reference
kernels be positive probability vectors and `β > 0`. At a prefix `x` of length `t < T`, the Gibbs
kernel is the unique next-token law `q` that maximizes `E_{a ∼ q}[V_{t+1}(x a)] - β KL(q ‖
π_ref,t(· | x))`, where `V` is the soft value. -/
theorem gibbsKernel_isUniqueMaximizer {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ}
    {ref : (t : ℕ) → (Fin t → α) → α → ℝ} (href : ∀ t x, IsProbabilityVector (ref t x))
    (hpos : ∀ t x a, 0 < ref t x a) (r : (Fin T → α) → ℝ) {β : ℝ} (hβ : 0 < β) {t : ℕ}
    (h : t + 1 ≤ T) (x : Fin t → α) :
    (∀ q, IsProbabilityVector q →
      klRegularizedObjective (ref t x) (fun a => softValue ref r β h (Fin.snoc x a)) β q ≤
        klRegularizedObjective (ref t x) (fun a => softValue ref r β h (Fin.snoc x a)) β
          (gibbsKernel ref r β t x)) ∧
    ∀ q, IsProbabilityVector q →
      (klRegularizedObjective (ref t x) (fun a => softValue ref r β h (Fin.snoc x a)) β q =
          klRegularizedObjective (ref t x) (fun a => softValue ref r β h (Fin.snoc x a)) β
            (gibbsKernel ref r β t x) ↔ q = gibbsKernel ref r β t x) := by
  have : Nonempty α := (href t x).nonempty
  rw [gibbsKernel_eq_gibbsPolicy hpos r hβ.ne' h x]
  exact gibbs_isUniqueMaximizer (href t x) (hpos t x) _ hβ

/-! ### Sanity checks -/

/-- **Sanity check for the logit best response.** At precision `1` and expected gain `1`, the
logit response `σ(1)` differs from uniform play, so the entropy-regularized optimum is not the
maximum-entropy law. This holds for every peer state `p`. -/
theorem logitResponse_sanity (p : ℝ) :
    binaryLaw (logitResponse 1 (fun _ => 1) 1 p) ≠ binaryLaw (1 / 2) := by
  intro h
  have h1 := congrFun h true
  have hgain : expectedGain (fun _ => (1 : ℝ)) 1 p = 1 := by
    rw [expectedGain_eq_sum]
    simp [sum_range_succ]
  simp only [binaryLaw, ite_true, logitResponse, hgain, mul_one] at h1
  have := sigmoid_lt (show (0 : ℝ) < 1 by norm_num)
  rw [sigmoid_zero, h1] at this
  norm_num at this

/-- **Sanity check for `logitEquilibrium_isUniqueMaximizer`.** With one peer, the constant gain
`1` and precision `1`, the logit response is `σ(1)` whatever the peers do. So `p = σ(1)` is a
symmetric logit equilibrium, and the hypothesis of the theorem holds. -/
theorem logitEquilibrium_sanity :
    logitResponse 1 (fun _ => 1) 1 (sigmoid 1) = sigmoid 1 := by
  have hgain : expectedGain (fun _ => (1 : ℝ)) 1 (sigmoid 1) = 1 := by
    rw [expectedGain_eq_sum]
    simp [sum_range_succ]
  rw [logitResponse, hgain, mul_one]

/-- **Sanity check for the free-energy results.** With two workers, gain `g ≡ 1` and precision
`1`, uniform play has strictly lower free energy than the Gibbs law of the potential game. The two
laws differ: under uniform play a worker's conditional cheat probability is `1/2`, under the
Gibbs law it is `σ(1)` (`potentialGibbs_sanity`). -/
theorem potentialGibbs_freeEnergy_sanity :
    ∑ S, uniformVector (Finset (Fin 2)) S * gainPotential (fun _ => 1) S.card +
        1⁻¹ * shannonEntropy (uniformVector (Finset (Fin 2))) <
      ∑ S, potentialGibbsLaw (n := 2) 1 (fun _ => 1) S * gainPotential (fun _ => 1) S.card +
        1⁻¹ * shannonEntropy (potentialGibbsLaw (n := 2) 1 (fun _ => 1)) := by
  obtain ⟨hle, hiff⟩ := potentialGibbsLaw_isUniqueMaximizer (n := 2) one_pos (fun _ => (1 : ℝ))
  have hu := uniformVector_isProbabilityVector (A := Finset (Fin 2))
  refine lt_of_le_of_ne (hle _ hu) fun h => ?_
  have heq := (hiff _ hu).1 h
  obtain ⟨hcond, hhalf⟩ := potentialGibbs_sanity
  rw [← heq] at hcond
  have hpos := uniformVector_pos (A := Finset (Fin 2)) ∅
  have hhalf' : uniformVector (Finset (Fin 2)) (insert 0 ∅) /
      (uniformVector (Finset (Fin 2)) (insert 0 ∅) +
        uniformVector (Finset (Fin 2)) ((∅ : Finset (Fin 2)).erase 0)) = 1 / 2 := by
    simp only [uniformVector] at hpos ⊢
    field_simp
    ring
  linarith

/-- **Sanity check for the mean-field pull.** With field `0` and coupling `1`, a mean-field state
exists, and the bound places it within `1/4` of `σ(0) = 1/2`. -/
theorem meanField_near_solitary_sanity :
    ∃ p, p ∈ meanFieldFixedPoints 0 1 ∧ |p - 1 / 2| ≤ 1 / 4 := by
  obtain ⟨p, hp⟩ := meanFieldFixedPoints_nonempty 0 1
  refine ⟨p, hp, ?_⟩
  have := meanField_near_solitary hp
  rw [sigmoid_zero, abs_one] at this
  convert this using 2
  norm_num

end LeanInterp.Bridges.TiltUnified
