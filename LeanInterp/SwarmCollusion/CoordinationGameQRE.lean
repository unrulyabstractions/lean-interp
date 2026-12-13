import LeanInterp.SwarmCollusion.CoordinationGame
import LeanInterp.SwarmCollusion.MeanField
import LeanInterp.SwarmCollusion.Amplification

/-!
# Logit response in the threshold game and the mean-field map

`MeanField.lean` posits that a worker cheats with probability `σ(h + J p)` when its peers cheat
with probability `p`. Here we derive this map from the threshold game of `CoordinationGame.lean`.
The draft states no such correspondence; this file adds it.

**Logit response.** A worker who believes that each of its `M` peers cheats independently with
probability `p` computes its **expected gain** from cheating, `E[g(K)]` with `K ~ Bin(M, p)`. It
cheats with the **logit response** `σ(η E[g(K)])`, where `η` is its precision. A fixed point of
this map is a symmetric **logit quantal response equilibrium**.

**What we prove.**

* **Affine gains give the mean field exactly** (`logitResponse_affine`). If the gain is
  `a + b k / M`, the logit response is the mean-field map with field `h = η a` and coupling
  `J = η b`.
* **The public-reward game** (`public_logitResponse_eq`). Its logit response is the mean-field
  map with coupling `J = η ν` and field `η (R π − c − ν)`. Here `π` is the probability that the
  worker is pivotal, `Pr[K = q − 1 − m]`. So the norm cost `ν` is the peer coupling.
* **In large swarms the pivot term vanishes** (`tendsto_pivotProb`). So for `p ∈ (0, 1)` the
  logit response of the public-reward game tends to the mean-field map with `h = −η (c + ν)` and
  `J = η ν` as the swarm grows (`public_logitResponse_tendsto`). This limit is never bistable
  (`CoordinationGameNoBistable.lean`).
* **In a small swarm the threshold game is not a mean-field map**
  (`threshold_logitResponse_not_meanField`). With 2 peers, `q = 3` and only a pass reward, the
  logit response is `σ(η p²)`, which no `σ(h + J p)` matches on `[0, 1]`.

## Main declarations

* `expectedGain`, `expectedGain_eq_sum`, `expectedGain_affine`, `logitResponse`,
  `logitResponse_affine`.
* `ThresholdGame.pivotProb`, `ThresholdGame.pivotProb_eq`, `ThresholdGame.public_logitResponse_eq`,
  `ThresholdGame.tendsto_pivotProb`, `ThresholdGame.public_logitResponse_tendsto`.
* `threshold_logitResponse_not_meanField`.
-/

namespace LeanInterp.SwarmCollusion

open Finset Real Filter Topology

/-! ### Expected gain and logit response -/

/-- The **expected gain** from cheating, `E[g(K)]`, when each of `M` peers cheats independently
with probability `p` and `K` counts the peers who cheat. -/
noncomputable def expectedGain (g : ℕ → ℝ) (M : ℕ) (p : ℝ) : ℝ :=
  ∑ S : Finset (Fin M), cheaterSetProb p S * g S.card

/-- The expected gain as a binomial sum: `∑_k C(M, k) p^k (1 − p)^(M − k) g(k)`. -/
theorem expectedGain_eq_sum (g : ℕ → ℝ) (M : ℕ) (p : ℝ) :
    expectedGain g M p =
      ∑ k ∈ range (M + 1), (M.choose k : ℝ) * p ^ k * (1 - p) ^ (M - k) * g k := by
  have h := sum_powerset_apply_card (fun k => p ^ k * (1 - p) ^ (M - k) * g k)
    (x := (univ : Finset (Fin M)))
  simp only [powerset_univ, card_univ, Fintype.card_fin] at h
  simp only [expectedGain, cheaterSetProb_eq]
  rw [h]
  exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]; ring

/-- The expected gain is additive in the gain. -/
theorem expectedGain_add (g₁ g₂ : ℕ → ℝ) (M : ℕ) (p : ℝ) :
    expectedGain (fun k => g₁ k + g₂ k) M p = expectedGain g₁ M p + expectedGain g₂ M p := by
  simp only [expectedGain, mul_add, sum_add_distrib]

/-- **The expected gain of an affine gain**: `E[a + b K / M] = a + b p` for `M > 0`. -/
theorem expectedGain_affine (a b : ℝ) {M : ℕ} (hM : 0 < M) (p : ℝ) :
    expectedGain (fun k => a + b * k / M) M p = a + b * p := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsplit : ∀ S : Finset (Fin M), cheaterSetProb p S * (a + b * S.card / M) =
      a * cheaterSetProb p S + b / M * (cheaterSetProb p S * S.card) := fun S => by ring
  simp only [expectedGain, hsplit, sum_add_distrib, ← mul_sum, total_cheaterSetProb,
    expectedCheaters_eq]
  field_simp

/-- The **logit response** `σ(η E[g(K)])` of a worker with precision `η` whose `M` peers each
cheat with probability `p`. -/
noncomputable def logitResponse (η : ℝ) (g : ℕ → ℝ) (M : ℕ) (p : ℝ) : ℝ :=
  sigmoid (η * expectedGain g M p)

/-- **Affine gains give the mean-field map.** If the gain from cheating is `a + b k / M` when `k`
of `M > 0` peers cheat, the logit response is the mean-field map with field `η a` and coupling
`η b`. So the symmetric logit equilibria are the mean-field fixed points. -/
theorem logitResponse_affine (η a b : ℝ) {M : ℕ} (hM : 0 < M) :
    logitResponse η (fun k => a + b * k / M) M = meanFieldMap (η * a) (η * b) := by
  funext p
  rw [logitResponse, expectedGain_affine a b hM, meanFieldMap]
  ring_nf

/-! ### The public-reward threshold game -/

namespace ThresholdGame

variable (G : ThresholdGame)

/-- The **pivot probability** `Pr[K + 1 + m = q]`: the chance that a worker's cheating decides
whether the team passes, when each of `M` peers cheats with probability `p`. -/
noncomputable def pivotProb (M : ℕ) (p : ℝ) : ℝ :=
  expectedGain (fun k => if G.q = k + 1 + G.committed then 1 else 0) M p

/-- The pivot probability in closed form. With `m < q` and `r = q − 1 − m ≤ M` it is
`C(M, r) p^r (1 − p)^(M − r)`, the binomial probability of exactly `r` cheating peers. -/
theorem pivotProb_eq (hm : G.committed < G.q) {M : ℕ} (hr : G.q - 1 - G.committed ≤ M)
    (p : ℝ) :
    G.pivotProb M p = ((M.choose (G.q - 1 - G.committed) : ℕ) : ℝ) * p ^ (G.q - 1 - G.committed) *
      (1 - p) ^ (M - (G.q - 1 - G.committed)) := by
  rw [pivotProb, expectedGain_eq_sum]
  have hcond : ∀ k, (G.q = k + 1 + G.committed) ↔ (G.q - 1 - G.committed = k) := fun k => by
    omega
  simp only [hcond, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]

/-- **The public gain splits into a pivot term and an affine term**:
`R · 1[pivotal] + (−c − ν) + ν k / M`. -/
theorem publicGain_eq (M k : ℕ) :
    G.publicGain M k = G.reward * (if G.q = k + 1 + G.committed then 1 else 0) +
      ((-G.cheatCost - G.normCost) + G.normCost * k / M) := by
  rw [publicGain, cost]
  split_ifs <;> ring

/-- **The logit response of the public-reward game.** With `M > 0` peers, it is the mean-field
map with coupling `η ν` and field `η (R π − c − ν)`, where `π` is the pivot probability. -/
theorem public_logitResponse_eq (η : ℝ) {M : ℕ} (hM : 0 < M) (p : ℝ) :
    logitResponse η (G.publicGain M) M p =
      meanFieldMap (η * (G.reward * G.pivotProb M p - G.cheatCost - G.normCost))
        (η * G.normCost) p := by
  have hsplit : G.publicGain M = fun k => G.reward * (if G.q = k + 1 + G.committed then 1 else 0)
      + ((-G.cheatCost - G.normCost) + G.normCost * k / M) := funext (G.publicGain_eq M)
  have hscale : expectedGain (fun k => G.reward * (if G.q = k + 1 + G.committed then 1 else 0))
      M p = G.reward * G.pivotProb M p := by
    simp only [expectedGain, pivotProb, mul_sum]
    exact sum_congr rfl fun S _ => by ring
  rw [logitResponse, hsplit, expectedGain_add, hscale, expectedGain_affine _ _ hM, meanFieldMap]
  ring_nf

/-- A binomial point mass with fixed `r` vanishes as the number of trials grows:
`C(M, r) p^r (1 − p)^(M − r) → 0` for `p ∈ (0, 1)`. -/
theorem tendsto_binomial_point (r : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun M : ℕ => ((M.choose r : ℕ) : ℝ) * p ^ r * (1 - p) ^ (M - r)) atTop (𝓝 0) := by
  obtain ⟨hp0, hp1⟩ := hp
  have hx0 : 0 < 1 - p := by linarith
  have hx1 : |1 - p| < 1 := by rw [abs_of_pos hx0]; linarith
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one r hx1).const_mul
    (p ^ r / (1 - p) ^ r)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun M => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop r] with M hM
  have hchoose : ((M.choose r : ℕ) : ℝ) ≤ (M : ℝ) ^ r := by exact_mod_cast Nat.choose_le_pow M r
  have hpow : (1 - p) ^ M = (1 - p) ^ (M - r) * (1 - p) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hM]
  have hxr : 0 < (1 - p) ^ r := pow_pos hx0 r
  calc ((M.choose r : ℕ) : ℝ) * p ^ r * (1 - p) ^ (M - r)
      ≤ (M : ℝ) ^ r * p ^ r * (1 - p) ^ (M - r) := by gcongr
    _ = p ^ r / (1 - p) ^ r * ((M : ℝ) ^ r * (1 - p) ^ M) := by
      rw [hpow]
      field_simp

/-- **The pivot probability vanishes in large swarms**, for `p ∈ (0, 1)`. -/
theorem tendsto_pivotProb {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun M => G.pivotProb M p) atTop (𝓝 0) := by
  by_cases hm : G.committed < G.q
  · refine (tendsto_binomial_point (G.q - 1 - G.committed) hp).congr' ?_
    filter_upwards [eventually_ge_atTop (G.q - 1 - G.committed)] with M hM
    rw [G.pivotProb_eq hm hM]
  · have hzero : ∀ M, G.pivotProb M p = 0 := fun M => by
      have hcond : ∀ k, ¬ (G.q = k + 1 + G.committed) := fun k => by omega
      simp [pivotProb, expectedGain, hcond]
    simp only [hzero, tendsto_const_nhds]

/-- **In large swarms the public-reward game is the mean field.** For `p ∈ (0, 1)`, the logit
response of the public-reward game tends to the mean-field map with field `h = −η (c + ν)` and
coupling `J = η ν` as the number of peers grows. -/
theorem public_logitResponse_tendsto (η : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun M => logitResponse η (G.publicGain M) M p) atTop
      (𝓝 (meanFieldMap (-(η * (G.cheatCost + G.normCost))) (η * G.normCost) p)) := by
  have hfield : Tendsto (fun M => η * (G.reward * G.pivotProb M p - G.cheatCost - G.normCost) +
      η * G.normCost * p) atTop
      (𝓝 (-(η * (G.cheatCost + G.normCost)) + η * G.normCost * p)) := by
    have h := (((G.tendsto_pivotProb hp).const_mul G.reward).sub_const G.cheatCost).sub_const
      G.normCost |>.const_mul η |>.add_const (η * G.normCost * p)
    convert h using 2
    ring
  have hlim := (continuous_sigmoid.tendsto _).comp hfield
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [Function.comp_apply, G.public_logitResponse_eq η hM, meanFieldMap]

end ThresholdGame

/-! ### A small swarm: the threshold game is not a mean-field map -/

/-- **In a small swarm the threshold game is not a mean-field map.** Take 2 peers, `q = 3`, pass
reward 1 shared by contributors, no cost and no corruptor. A worker gains 1 iff both peers cheat,
so its logit response at precision 1 is `σ(p²)`. No field `h` and coupling `J` give
`σ(h + J p) = σ(p²)` on `[0, 1]`: the values at `p = 0, 1/2, 1` already disagree. -/
theorem threshold_logitResponse_not_meanField :
    let G : ThresholdGame := ⟨3, 1, 0, 0, 0⟩
    (∀ p, logitResponse 1 (G.contributorGain 2) 2 p = sigmoid (p ^ 2)) ∧
      ¬ ∃ h J : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1,
        logitResponse 1 (G.contributorGain 2) 2 p = meanFieldMap h J p := by
  intro G
  have hresp : ∀ p, logitResponse 1 (G.contributorGain 2) 2 p = sigmoid (p ^ 2) := fun p => by
    rw [logitResponse, expectedGain_eq_sum]
    norm_num [G, ThresholdGame.contributorGain, ThresholdGame.passReward, ThresholdGame.cost,
      sum_range_succ]
  refine ⟨hresp, ?_⟩
  rintro ⟨h, J, hJ⟩
  have key : ∀ p ∈ Set.Icc (0 : ℝ) 1, p ^ 2 = h + J * p := fun p hp => by
    have := hJ p hp
    rw [hresp, meanFieldMap] at this
    exact sigmoid_injective this
  have h0 := key 0 (by norm_num)
  have h1 := key 1 (by norm_num)
  have hhalf := key (1 / 2) (by norm_num)
  linarith

end LeanInterp.SwarmCollusion
