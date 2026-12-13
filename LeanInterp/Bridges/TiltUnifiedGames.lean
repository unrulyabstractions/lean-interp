import LeanInterp.Bridges.TiltUnified
import LeanInterp.SwarmCollusion.CoordinationGameQRE
import LeanInterp.SwarmCollusion.CoordinationGameSelection
import LeanInterp.SwarmCollusion.MeanFieldExamples
import LeanInterp.Bridges.KLChainRLForLLM

/-!
# One tilt across the library: games, mean fields and tokens

`Bridges/TiltUnified.lean` shows that the corruptor of the swarm collusion draft is the Gibbs policy
`RLForLLM.gibbsPolicy P r β`, the optimum of KL-regularized RLHF. Here we write four more
objects as Gibbs policies. Most of these identities are known, and some hold by definition. We
formalize them here and credit the sources below.

* **Logit response.** In the threshold game (`SwarmCollusion/CoordinationGameQRE.lean`) a worker
  of precision `η` cheats with probability `σ(η E[g])`, where `E[g]` is its expected gain from
  cheating. This is the Gibbs policy of the uniform law on `{honest, cheat}`, with the payoff as
  reward, at KL weight `η⁻¹` (`logitResponse_eq_gibbsPolicy`). The identity holds for every real
  `η`, including `η = 0`, where both sides give `1/2`. The logit response is the logit quantal
  response of McKelvey and Palfrey (1995).
* **Self-consistent tilts.** A law `q` is a **self-consistent tilt** when it is the Gibbs policy of
  a reward that depends on `q` itself. The mean-field equation `p = σ(h + J p)` says exactly that
  the two-point law of `p` is a self-consistent tilt of the solitary worker's law `σ(h)`, with
  reward `J p` on cheating, at KL weight `1` (`mem_meanFieldFixedPoints_iff_selfConsistent`). The
  symmetric logit equilibria of the threshold game are self-consistent tilts of the uniform law
  (`logitEquilibrium_iff_selfConsistent`).
* **Self-consistency alone is empty.** With the reward rule unrestricted, every law of full support
  is a self-consistent tilt of every base of full support (`exists_isSelfConsistentTilt_of_pos`).
  So the content of the two identifications above lies in the specific reward rules, the peer
  reward `J p` and the expected gain.
* **The Gibbs law of the potential game.** The Gibbs weight `exp(η Φ)` of
  `SwarmCollusion/CoordinationGameSelection.lean`, normalized, is the tilt of the uniform law on
  profiles by the potential at strength `η` (`potentialGibbsLaw_eq_tilt`). Its conditional law at
  one worker is the logit response (`potentialGibbsLaw_conditional`). This is the stationary law of
  the logit revision dynamics of Blume (1993). The identification with homogenization's pool policy
  holds by definition (`potentialGibbsLaw_eq_poolPolicy`).
* **Natural policy gradient.** On the two-action bandit whose reward is the expected gain, `t`
  steps of natural policy gradient of size `η` from uniform play the logit response of precision
  `t η` (`npg_eq_logitResponse`).
* **Tokens.** The Gibbs kernel of `Bridges/KLChainRLForLLM.lean`, the next-token law of the RLHF
  optimum, is the Gibbs policy of the reference kernel with the next soft value as reward
  (`gibbsKernel_eq_gibbsPolicy`). The soft Bellman equation says its partition function is
  `exp(V_t / β)`. This is the soft Bellman recursion of Ziebart (2010) and Haarnoja et al. (2017).

## Main declarations

* `logitChoice_eq_gibbsPolicy`, `logitResponse_eq_gibbsPolicy`.
* `IsSelfConsistentTilt`, `exists_isSelfConsistentTilt_of_pos`,
  `isSelfConsistentTilt_binaryLaw_iff`, `peerReward`,
  `mem_meanFieldFixedPoints_iff_selfConsistent`, `gainReward`,
  `logitEquilibrium_iff_selfConsistent`.
* `potentialGibbsLaw`, `potentialGibbsLaw_eq_poolPolicy`, `potentialGibbsLaw_eq_tilt`,
  `potentialGibbsLaw_conditional`.
* `softmaxPolicy_zero`, `npg_eq_logitResponse`.
* `gibbsKernel_eq_gibbsPolicy`.
-/

namespace LeanInterp.Bridges.TiltUnified

open Finset Real LeanInterp LeanInterp.RLForLLM LeanInterp.Bridges LeanInterp.SwarmCollusion
  LeanInterp.RLvsSFT LeanInterp.KLChain LeanInterp.Bridges.KLChainRLForLLM

/-! ### Logit response -/

/-- **Logit choice is a Gibbs policy.** A player with two actions and payoffs `u` who picks
`true` with probability `σ(η (u true - u false))` plays the Gibbs policy of the uniform law with
reward `u` at KL weight `η⁻¹`. This holds for every real `η`: Lean reads `x / 0⁻¹` as `0`, which
is `η x` at `η = 0`. -/
theorem logitChoice_eq_gibbsPolicy (η : ℝ) (u : Bool → ℝ) :
    sigmoid (η * (u true - u false)) = gibbsPolicy (uniformVector Bool) u η⁻¹ true := by
  rw [gibbsPolicy_uniform_true, div_inv_eq_mul, mul_comm]

/-- **The logit response of the threshold game is a Gibbs policy.** A worker of precision `η`
whose `M` peers each cheat with probability `p` cheats with the probability that the Gibbs policy
of the uniform law gives to cheating. The reward pays the expected gain `E[g(K)]` on cheating and
`0` on honesty, and the KL weight is `η⁻¹`. -/
theorem logitResponse_eq_gibbsPolicy (η : ℝ) (g : ℕ → ℝ) (M : ℕ) (p : ℝ) :
    logitResponse η g M p =
      gibbsPolicy (uniformVector Bool) (boolReward (expectedGain g M p)) η⁻¹ true := by
  rw [← logitChoice_eq_gibbsPolicy, logitResponse]
  simp [boolReward]

/-! ### Self-consistent tilts: the mean field and the logit equilibrium -/

section SelfConsistent

variable {Y : Type*} [Fintype Y]

/-- A law `q` is a **self-consistent tilt** of the base `P` at KL weight `β` when it is the Gibbs
policy of a reward `R q` that depends on `q` itself. In a population, `q` is the state and `R q`
is the reward that state creates for each member. The reward rule `R` is part of the data: with
`R` unrestricted, every law of full support qualifies (`exists_isSelfConsistentTilt_of_pos`). -/
def IsSelfConsistentTilt (P : Y → ℝ) (R : (Y → ℝ) → Y → ℝ) (β : ℝ) (q : Y → ℝ) : Prop :=
  q = gibbsPolicy P (R q) β

/-- **With the reward rule unrestricted, every law of full support is a self-consistent tilt.**
Let `P` be a vector of positive entries, `q` a law of full support and `β ≠ 0`. The constant reward
rule `R _ = β log (q / P)` makes `q` the Gibbs policy of `P` at KL weight `β`. So the predicate
`IsSelfConsistentTilt` says nothing about `q` until the reward rule is fixed. The content of
`mem_meanFieldFixedPoints_iff_selfConsistent` and `logitEquilibrium_iff_selfConsistent` lies in
their specific rules `peerReward` and `gainReward`. The same reward appears in
`RLvsSFT.rl_reachable_iff`. -/
theorem exists_isSelfConsistentTilt_of_pos {P q : Y → ℝ} (hP : ∀ y, 0 < P y)
    (hq : IsProbabilityVector q) (hqpos : ∀ y, 0 < q y) {β : ℝ} (hβ : β ≠ 0) :
    ∃ R : (Y → ℝ) → Y → ℝ, IsSelfConsistentTilt P R β q := by
  refine ⟨fun _ y => β * log (q y / P y), ?_⟩
  have key : ∀ y, P y * exp (β * log (q y / P y) / β) = q y := fun y => by
    rw [mul_div_cancel_left₀ _ hβ, exp_log (div_pos (hqpos y) (hP y))]
    field_simp [(hP y).ne']
  unfold IsSelfConsistentTilt
  funext y
  simp only [gibbsPolicy, partitionFunction, key, hq.2, div_one]

end SelfConsistent

/-- **Self-consistency on two points is one equation.** For a base law `P` on two points, the
two-point law of `p` is a self-consistent tilt exactly when the Gibbs policy of its own reward
puts mass `p` on `true`. -/
theorem isSelfConsistentTilt_binaryLaw_iff {P : Bool → ℝ} (hP : IsProbabilityVector P)
    (R : (Bool → ℝ) → Bool → ℝ) (β p : ℝ) :
    IsSelfConsistentTilt P R β (binaryLaw p) ↔ gibbsPolicy P (R (binaryLaw p)) β true = p := by
  constructor
  · intro h
    have := congrFun h true
    simp only [binaryLaw, ite_true] at this
    exact this.symm
  · intro h
    have hg := RLvsSFT.gibbsPolicy_isProbabilityVector_of_prob hP (R (binaryLaw p)) β
    rw [IsSelfConsistentTilt, eq_binaryLaw hg, h]

/-- The **peer reward** of the mean field: when the state is `q`, cheating pays `J q(true)`, the
peer coupling times the share of peers who cheat. Honesty pays `0`. -/
def peerReward (J : ℝ) (q : Bool → ℝ) : Bool → ℝ :=
  boolReward (J * q true)

/-- The Gibbs policy of the solitary law `σ(h)` with the peer reward at KL weight `1` is the
mean-field map. -/
theorem gibbsPolicy_peerReward_true (h J : ℝ) (q : Bool → ℝ) :
    gibbsPolicy (binaryLaw (sigmoid h)) (peerReward J q) 1 true = meanFieldMap h J (q true) := by
  rw [gibbsPolicy_binaryLaw_true (sigmoid_pos h) (sigmoid_lt_one h), logit_sigmoid, meanFieldMap]
  simp [peerReward, boolReward]

/-- **The mean field is a self-consistent tilt.** A cheat probability `p` solves
`p = σ(h + J p)` exactly when the two-point law of `p` is the Gibbs policy, at KL weight `1`, of
the solitary worker's law `(1 - σ(h), σ(h))` with the reward `J p` on cheating. So each worker
plays the RLHF optimum for a reward set by the swarm's own state. -/
theorem mem_meanFieldFixedPoints_iff_selfConsistent {h J p : ℝ} :
    p ∈ meanFieldFixedPoints h J ↔
      IsSelfConsistentTilt (binaryLaw (sigmoid h)) (peerReward J) 1 (binaryLaw p) := by
  have hP := binaryLaw_isProbabilityVector (sigmoid_pos h).le (sigmoid_lt_one h).le
  rw [isSelfConsistentTilt_binaryLaw_iff hP, gibbsPolicy_peerReward_true]
  simp only [binaryLaw, ite_true]
  rfl

/-- The **gain reward** of the threshold game: when the state is `q`, cheating pays the expected
gain `E[g(K)]` with `K ~ Bin(M, q(true))`. Honesty pays `0`. -/
noncomputable def gainReward (g : ℕ → ℝ) (M : ℕ) (q : Bool → ℝ) : Bool → ℝ :=
  boolReward (expectedGain g M (q true))

/-- **A symmetric logit equilibrium is a self-consistent tilt.** A cheat probability `p` with
`p = σ(η E[g(K)])`, `K ~ Bin(M, p)`, is exactly a two-point law that is the Gibbs policy of the
uniform law, with its own expected gain as reward, at KL weight `η⁻¹`. -/
theorem logitEquilibrium_iff_selfConsistent (η : ℝ) (g : ℕ → ℝ) (M : ℕ) (p : ℝ) :
    logitResponse η g M p = p ↔
      IsSelfConsistentTilt (uniformVector Bool) (gainReward g M) η⁻¹ (binaryLaw p) := by
  rw [isSelfConsistentTilt_binaryLaw_iff uniformVector_isProbabilityVector,
    logitResponse_eq_gibbsPolicy]
  simp only [gainReward, binaryLaw, ite_true]

/-! ### The Gibbs law of the potential game -/

section Potential

variable {n : ℕ}

/-- The **Gibbs law** of the potential game at precision `η`: the Gibbs weight `exp(η Φ(|S|))`
of a profile `S` divided by the total weight. -/
noncomputable def potentialGibbsLaw (η : ℝ) (g : ℕ → ℝ) (S : Finset (Fin n)) : ℝ :=
  gibbsWeight η g S / ∑ T : Finset (Fin n), gibbsWeight η g T

/-- The Gibbs law of the potential game is the pool policy of homogenization's Eq. A.6, with the
potential as score and the precision as the coefficient `τ` that multiplies it. This holds by
definition (`rfl`): both are `exp(η Φ)` divided by its sum. -/
theorem potentialGibbsLaw_eq_poolPolicy (η : ℝ) (g : ℕ → ℝ) :
    potentialGibbsLaw (n := n) η g = poolPolicy (fun S => gainPotential g S.card) η :=
  rfl

/-- **The Gibbs law of the potential game is a tilt of uniform play.** It is the tilt of the
uniform law on profiles by the potential `Φ(|S|)` at strength `η`, so the Gibbs policy at KL
weight `η⁻¹`. -/
theorem potentialGibbsLaw_eq_tilt (η : ℝ) (g : ℕ → ℝ) :
    potentialGibbsLaw (n := n) η g =
      tilt (uniformVector (Finset (Fin n))) (fun S => gainPotential g S.card) η := by
  rw [potentialGibbsLaw_eq_poolPolicy, tilt_uniform_eq_poolPolicy]

/-- **The conditional law at one worker is the logit response.** Fix the other workers, `k` of
whom cheat. Under the Gibbs law, worker `i` cheats with conditional probability `σ(η g(k))`. That
is the two-point Gibbs policy of the uniform law with reward `g(k)` on cheating at KL weight
`η⁻¹`. -/
theorem potentialGibbsLaw_conditional (η : ℝ) (g : ℕ → ℝ) (S : Finset (Fin n)) (i : Fin n) :
    potentialGibbsLaw η g (insert i S) /
        (potentialGibbsLaw η g (insert i S) + potentialGibbsLaw η g (S.erase i)) =
      gibbsPolicy (uniformVector Bool) (boolReward (g (S.erase i).card)) η⁻¹ true := by
  rw [← logitChoice_eq_gibbsPolicy]
  have htot : 0 < ∑ T : Finset (Fin n), gibbsWeight η g T :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  set k := (S.erase i).card
  have hins : gibbsWeight η g (insert i S) = exp (η * gainPotential g k) * exp (η * g k) := by
    rw [gibbsWeight, card_insert_eq, gainPotential_succ, mul_add, exp_add]
  have herase : gibbsWeight η g (S.erase i) = exp (η * gainPotential g k) := rfl
  have hpos := exp_pos (η * gainPotential g k)
  have hgain : η * (boolReward (g k) true - boolReward (g k) false) = η * g k := by
    simp [boolReward]
  simp only [potentialGibbsLaw]
  rw [hins, herase, ← add_div, div_div_div_cancel_right₀ htot.ne', hgain,
    sigmoid_eq_exp_div]
  field_simp
  ring

end Potential

/-! ### Natural policy gradient on two actions -/

/-- Zero logits give the uniform law. -/
theorem softmaxPolicy_zero {Y : Type*} [Fintype Y] [Nonempty Y] :
    softmaxPolicy (fun _ : Y => (0 : ℝ)) = uniformVector Y := by
  funext y
  simp [softmaxPolicy, uniformVector]

/-- **Natural policy gradient plays the logit response.** Run `t` steps of natural policy gradient
of size `η` on the two-action bandit whose reward is the expected gain from cheating, starting from
zero logits. The policy cheats with the logit response of precision `t η`. So in exact natural
policy gradient on this tabular softmax bandit, precision is the number of steps times the step
size. The proof is `RLvsSFT.softmax_npgIterate`, the bandit case of the softmax update of Agarwal,
Kakade, Lee and Mahajan (2021). -/
theorem npg_eq_logitResponse (η : ℝ) (g : ℕ → ℝ) (M : ℕ) (p : ℝ) (t : ℕ) :
    softmaxPolicy (npgIterate η (boolReward (expectedGain g M p)) (fun _ => 0) t) true =
      logitResponse (t * η) g M p := by
  rw [softmax_npgIterate, softmaxPolicy_zero, logitResponse_eq_gibbsPolicy]
  rfl

/-! ### Tokens: the Gibbs kernel is a Gibbs policy -/

section Tokens

variable {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ}

/-- **Each next-token law of the RLHF optimum is a Gibbs policy.** Let the reference kernels be
positive and `β ≠ 0`. At a prefix `x` of length `t < T`, the Gibbs kernel is the Gibbs policy of
the reference kernel `π_ref,t(· | x)` with reward `a ↦ V_{t+1}(x a)`, the soft value of the next
prefix, at the same KL weight `β`. The soft Bellman equation identifies its partition function
with `exp(V_t(x) / β)`. -/
theorem gibbsKernel_eq_gibbsPolicy {ref : (t : ℕ) → (Fin t → α) → α → ℝ} [Nonempty α]
    (hpos : ∀ t x a, 0 < ref t x a) (r : (Fin T → α) → ℝ) {β : ℝ} (hβ : β ≠ 0) {t : ℕ}
    (h : t + 1 ≤ T) (x : Fin t → α) :
    gibbsKernel ref r β t x =
      gibbsPolicy (ref t x) (fun a => softValue ref r β h (Fin.snoc x a)) β := by
  funext a
  rw [gibbsKernel_eq_softValue hpos r hβ h x a, gibbsPolicy, partitionFunction,
    ← exp_softValue_bellman hpos r hβ h x, sub_div, exp_sub, mul_div_assoc]

end Tokens

/-! ### Sanity checks -/

/-- **Sanity check for the vacuity of self-consistency.** The base is the uniform law on two
points and the target law cheats with probability `1/4`, so the target differs from the base. Both
have full support, so some reward rule makes the target a self-consistent tilt at KL weight `1`. -/
theorem selfConsistent_vacuous_sanity :
    (∃ R : (Bool → ℝ) → Bool → ℝ,
        IsSelfConsistentTilt (uniformVector Bool) R 1 (binaryLaw (1 / 4))) ∧
      binaryLaw (1 / 4) ≠ uniformVector Bool := by
  refine ⟨exists_isSelfConsistentTilt_of_pos (fun y => uniformVector_pos y)
    (binaryLaw_isProbabilityVector (by norm_num) (by norm_num))
    (binaryLaw_pos (by norm_num) (by norm_num)) one_ne_zero, fun h => ?_⟩
  rw [uniformVector_bool] at h
  have htrue := congrFun h true
  simp only [binaryLaw, ite_true] at htrue
  norm_num at htrue

/-- **Sanity check for the mean-field identification.** With field `-3` and coupling `6`, the
cheat probability `1/2` is self-consistent, and the solitary worker's law `σ(-3)` differs from
it, so the peer reward moves the worker. -/
theorem meanField_selfConsistent_sanity :
    IsSelfConsistentTilt (binaryLaw (sigmoid (-3))) (peerReward 6) 1 (binaryLaw (1 / 2)) ∧
      sigmoid (-3) ≠ 1 / 2 := by
  refine ⟨mem_meanFieldFixedPoints_iff_selfConsistent.mp MeanFieldExamples.half_mem_six,
    fun h => ?_⟩
  have := sigmoid_lt (show (-3 : ℝ) < 0 by norm_num)
  rw [h, sigmoid_zero] at this
  norm_num at this

/-- **Sanity check for the potential game.** With two workers, gain `g ≡ 1` and precision `1`,
the conditional probability that worker `0` cheats when worker `1` is honest is `σ(1)`, strictly
above one half. -/
theorem potentialGibbs_sanity :
    potentialGibbsLaw 1 (fun _ => 1) (insert (0 : Fin 2) ∅) /
        (potentialGibbsLaw 1 (fun _ => 1) (insert (0 : Fin 2) ∅) +
          potentialGibbsLaw 1 (fun _ => 1) ((∅ : Finset (Fin 2)).erase 0)) = sigmoid 1 ∧
      1 / 2 < sigmoid 1 := by
  refine ⟨?_, ?_⟩
  · rw [potentialGibbsLaw_conditional, ← logitChoice_eq_gibbsPolicy]
    simp [boolReward]
  · have := sigmoid_lt (show (0 : ℝ) < 1 by norm_num)
    rw [sigmoid_zero] at this
    linarith

end LeanInterp.Bridges.TiltUnified
