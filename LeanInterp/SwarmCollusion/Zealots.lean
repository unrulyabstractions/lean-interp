import LeanInterp.Homogenization.PopulationsDrift

/-!
# Zealot dilution (swarm collusion draft, Appendix D.2)

The draft posits that larger swarms dilute a fixed number of influencers (Appendix D.2). An
**influencer** is an agent that is not a worker: a **corruptor** pushes the workers to cheat, an
**admonisher** pushes them not to. We model an influencer as a **zealot**, also called a
**stubborn agent**: it holds one opinion and never changes it. This file gives a mechanism for
dilution in the population model of `LeanInterp.Homogenization` (Appendix B.9.4 of the
Homogenization paper).

**Notation.** `M` is the number of agents, `m` the number of stubborn agents and `nw = M − m` the
number of workers. As in the population model, `n` is the number of axes of a state.

**The model.** `M` agents each hold a state, a vector on `n` axes. In one meeting a speaker `S`
and a listener `L` are drawn uniformly and independently. The listener moves toward the
speaker's state at rate `η` (`listenerUpdate`). The paper calls this message the soft channel:
the listener receives the speaker's whole state, not a sample from it. A set `Z` of `m` agents are
**stubborn**: they all sit at one state `e`, for instance the one-hot "cheat" state, and they
never listen (`stubbornUpdate`). The other agents are the workers. Their **worker mean** is the
average worker state (`workerMean`). Without stubborn agents the soft channel conserves the group
mean in expectation (`soft_groupMean_conserved`).

**What we prove.**

* One meeting moves the expected worker mean by `(η m / M²)(e − mean)`
  (`stubborn_workerMean_drift`). Worker-worker meetings cancel, as in
  `soft_groupMean_conserved`, and only meetings with a stubborn speaker remain.
* The expected gap `e − mean` after `t` meetings is `(1 − η m / M²)^t` times its start
  (`expected_gap`). After `T` rounds of `M` meetings it is `roundFactor η nw m ^ T` times its
  start (`expected_gap_rounds`).
* A fixed number of stubborn agents dilutes: the per-round factor tends to `1` as `nw` grows
  (`tendsto_roundFactor_fixed`). A dose proportional to the workers does not: with `nw = r m`
  the factor tends to `e^(−η/(r+1)) < 1` (`tendsto_roundFactor_proportional`). The case `r = 2`
  is the dose `m = nw/2` (`tendsto_roundFactor_half`); the case `r = 1`, influencers as half of
  the whole swarm, gives `e^(−η/2)`.
* The **continuous voter model**: `nw` workers hold the opinion `1` (corrupted) or `0`; `m`
  corruptors hold `1` and `k` admonishers hold `0` forever; at rate `1` each worker copies the
  opinion of one of the other `N − 1` agents, chosen uniformly, where `N = nw + m + k`. A worker
  that is corrupted with probability `x_w` then becomes corrupted at rate
  `(m + ∑_{w' ≠ w} x_{w'})/(N − 1) − x_w`. We take this rate as given and prove that its
  average over the workers is `(m − (m + k) x̄)/(N − 1)` (`voter_drift`). The function
  `m/(m+k) (1 − e^(−(m+k)t/(N−1)))` solves this drift equation from `0`
  (`hasDerivAt_voterShare`; we do not prove uniqueness). It tends to the stationary share
  `m/(m+k)` (`tendsto_voterShare`). That share is decreasing and convex in `k`, so each extra
  admonisher removes less than the one before.

`ZealotLottery.lean` shows that the lottery theorem `lottery_eq_initial_share` fails once a
stubborn agent is present.

## Main declarations

* `stubbornUpdate`, `workerMean`, `StubbornAt`, `expectedAfter`, `roundFactor`.
* `stubborn_workerMean_drift`, `expected_gap`, `expected_gap_rounds`.
* `tendsto_roundFactor_fixed`, `tendsto_roundFactor_proportional`, `tendsto_roundFactor_half`.
* `voter_drift`, `voterShare`, `hasDerivAt_voterShare`, `tendsto_voterShare`,
  `stationaryShare_antitone`, `stationaryShare_convex`.
-/

namespace LeanInterp.SwarmCollusion

open Finset Filter Topology LeanInterp.Homogenization

variable {M n : ℕ}

/-! ### Stubborn agents in the population model -/

/-- **A meeting with stubborn agents**: a stubborn listener (in `Z`) ignores the message; any
other listener moves toward it as in `listenerUpdate`. -/
def stubbornUpdate (Z : Finset (Fin M)) (η : ℝ) (x : Fin M → Fin n → ℝ) (L : Fin M)
    (msg : Fin n → ℝ) : Fin M → Fin n → ℝ :=
  if L ∈ Z then x else listenerUpdate η x L msg

/-- The **worker mean**: the average state of the agents outside `Z`, axis by axis. With no
workers it is `0`, since Lean sets `x / 0 = 0`; the theorems below assume at least one worker. -/
noncomputable def workerMean (Z : Finset (Fin M)) (x : Fin M → Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ a ∈ Zᶜ, x a i) / (Zᶜ).card

/-- Every stubborn agent sits at the state `e`. -/
def StubbornAt (Z : Finset (Fin M)) (e : Fin n → ℝ) (x : Fin M → Fin n → ℝ) : Prop :=
  ∀ a ∈ Z, x a = e

/-- Stubborn agents stay at `e` after a meeting. -/
theorem stubbornAt_update {Z : Finset (Fin M)} {e : Fin n → ℝ} {x : Fin M → Fin n → ℝ}
    (hx : StubbornAt Z e x) (η : ℝ) (L : Fin M) (msg : Fin n → ℝ) :
    StubbornAt Z e (stubbornUpdate Z η x L msg) := by
  intro a ha
  unfold stubbornUpdate
  split_ifs with hL
  · exact hx a ha
  · have haL : a ≠ L := fun h => hL (h ▸ ha)
    funext i
    simp only [listenerUpdate, haL, ite_false]
    exact congrFun (hx a ha) i

/-- A meeting with a worker listener `L` and message `msg` moves the worker mean by
`η (msg − x_L) / (number of workers)`; a meeting with a stubborn listener changes nothing. -/
theorem workerMean_update (Z : Finset (Fin M)) (η : ℝ) (x : Fin M → Fin n → ℝ) (L : Fin M)
    (msg : Fin n → ℝ) (i : Fin n) :
    workerMean Z (stubbornUpdate Z η x L msg) i =
      workerMean Z x i + if L ∈ Z then 0 else η * (msg i - x L i) / (Zᶜ).card := by
  unfold stubbornUpdate workerMean
  split_ifs with hL
  · rw [add_zero]
  · have hLc : L ∈ Zᶜ := mem_compl.mpr hL
    simp only [listenerUpdate_eq, sum_add_distrib, sum_ite_eq', hLc, ite_true, add_div]

/-- Summing a quantity that vanishes on `Z` is summing it over the complement of `Z`. -/
theorem sum_ite_not_mem (Z : Finset (Fin M)) (g : Fin M → ℝ) :
    (∑ L, if L ∈ Z then 0 else g L) = ∑ L ∈ Zᶜ, g L := by
  rw [sum_ite, sum_const_zero, zero_add]
  congr 1
  ext L
  simp

/-- **The drift of the worker mean.** Let the `m = |Z|` stubborn agents sit at `e`, and let at
least one worker exist. Averaged over a uniform independent speaker and listener, one meeting
moves the worker mean by `(η m / M²)(e − mean)`. -/
theorem stubborn_workerMean_drift {Z : Finset (Fin M)} {e : Fin n → ℝ}
    {x : Fin M → Fin n → ℝ} (hx : StubbornAt Z e x) (hW : 0 < (Zᶜ).card) (η : ℝ) (i : Fin n) :
    pairAverage (fun S L => workerMean Z (stubbornUpdate Z η x L (x S)) i) =
      workerMean Z x i + η * Z.card / (M : ℝ) ^ 2 * (e i - workerMean Z x i) := by
  have hM : 0 < M := lt_of_lt_of_le hW ((card_le_univ _).trans (Fintype.card_fin M).le)
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hwR : ((Zᶜ).card : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hcard : (Z.card : ℝ) + (Zᶜ).card = M := by
    have := card_add_card_compl Z
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  -- The speakers' states sum to `m e + (sum of the worker states)`.
  have hsplit : ∑ S, x S i = Z.card * e i + ∑ a ∈ Zᶜ, x a i := by
    rw [← sum_add_sum_compl Z, sum_congr rfl fun a ha => congrFun (hx a ha) i, sum_const,
      nsmul_eq_mul]
  -- Over all speakers and worker listeners, the differences `x_S − x_L` add up to
  -- `nw · (sum over speakers) − M · (sum over workers)`.
  have hT : ∑ S, ∑ L ∈ Zᶜ, (x S i - x L i) =
      (Zᶜ).card * ∑ S, x S i - M * ∑ a ∈ Zᶜ, x a i := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  -- Pull the constant `η / nw` out of the double sum.
  have hrw : ∑ S, ∑ L ∈ Zᶜ, η * (x S i - x L i) / (Zᶜ).card =
      η / (Zᶜ).card * ∑ S, ∑ L ∈ Zᶜ, (x S i - x L i) := by
    rw [mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun L _ => by ring
  -- Split the average into the old worker mean and the average step; only worker listeners move.
  simp only [workerMean_update]
  rw [pairAverage_add, pairAverage_const _ hM]
  congr 1
  unfold pairAverage
  simp only [sum_ite_not_mem]
  -- The average step is `η/(nw M²) · (nw (m e + s) − M s)` with `s` the sum of worker states,
  -- and `M = m + nw` turns it into `η m/M² (e − s/nw)`.
  rw [hrw, hT, hsplit, workerMean, ← hcard]
  field_simp
  ring

/-! ### Many meetings -/

/-- The **expected value of `f` after `t` meetings**, each with a uniform independent speaker and
listener, starting from the state `x`. It averages over all `M^(2t)` sequences of pairs. -/
noncomputable def expectedAfter (Z : Finset (Fin M)) (η : ℝ) :
    ℕ → (Fin M → Fin n → ℝ) → ((Fin M → Fin n → ℝ) → ℝ) → ℝ
  | 0, x, f => f x
  | t + 1, x, f => pairAverage fun S L => expectedAfter Z η t (stubbornUpdate Z η x L (x S)) f

/-- One meeting shrinks the expected gap `e − mean` by the factor `1 − η m / M²`. -/
theorem stubborn_gap_step {Z : Finset (Fin M)} {e : Fin n → ℝ}
    {x : Fin M → Fin n → ℝ} (hx : StubbornAt Z e x) (hW : 0 < (Zᶜ).card) (η : ℝ) (i : Fin n) :
    pairAverage (fun S L => e i - workerMean Z (stubbornUpdate Z η x L (x S)) i) =
      (1 - η * Z.card / (M : ℝ) ^ 2) * (e i - workerMean Z x i) := by
  have hM : 0 < M := lt_of_lt_of_le hW ((card_le_univ _).trans (Fintype.card_fin M).le)
  have h := stubborn_workerMean_drift hx hW η i
  -- Write `e − mean` as `e + (−1) · mean` so that the pair average splits linearly.
  have hneg : (fun S L => e i - workerMean Z (stubbornUpdate Z η x L (x S)) i) =
      fun S L => e i + (-1) * workerMean Z (stubbornUpdate Z η x L (x S)) i :=
    funext fun S => funext fun L => by ring
  rw [hneg, pairAverage_add, pairAverage_const _ hM, pairAverage_const_mul, h]
  ring

/-- **The expected gap after `t` meetings** is `(1 − η m / M²)^t` times the starting gap. -/
theorem expected_gap {Z : Finset (Fin M)} {e : Fin n → ℝ} (hW : 0 < (Zᶜ).card) (η : ℝ)
    (i : Fin n) (t : ℕ) {x : Fin M → Fin n → ℝ} (hx : StubbornAt Z e x) :
    expectedAfter Z η t x (fun y => e i - workerMean Z y i) =
      (1 - η * Z.card / (M : ℝ) ^ 2) ^ t * (e i - workerMean Z x i) := by
  induction t generalizing x with
  | zero => simp [expectedAfter]
  | succ t ih =>
    -- After the first meeting the stubborn agents are still at `e`, so the induction hypothesis
    -- gives `(1 − η m/M²)^t` times the gap after that meeting; one more step gives one factor.
    simp only [expectedAfter]
    rw [show (fun S L => expectedAfter Z η t (stubbornUpdate Z η x L (x S))
          (fun y => e i - workerMean Z y i)) =
        fun S L => (1 - η * Z.card / (M : ℝ) ^ 2) ^ t *
          (e i - workerMean Z (stubbornUpdate Z η x L (x S)) i) from
      funext fun S => funext fun L => ih (stubbornAt_update hx η L (x S)),
      pairAverage_const_mul, stubborn_gap_step hx hW η i, pow_succ]
    ring

/-- The **per-round factor** with `nw` workers and `m` stubborn agents: `M = nw + m` meetings,
each shrinking the gap by `1 − η m / M²`. -/
noncomputable def roundFactor (η : ℝ) (nw m : ℕ) : ℝ :=
  (1 - η * m / ((nw : ℝ) + m) ^ 2) ^ (nw + m)

/-- **The gap after `T` rounds.** With `nw ≥ 1` workers and `m` stubborn agents, `T` rounds of
`M = nw + m` meetings shrink the expected gap by `roundFactor η nw m ^ T`. -/
theorem expected_gap_rounds {nw m : ℕ} {Z : Finset (Fin (nw + m))} (hZ : Z.card = m)
    (hW : 0 < nw) {e : Fin n → ℝ} (η : ℝ) (i : Fin n) (T : ℕ)
    {x : Fin (nw + m) → Fin n → ℝ} (hx : StubbornAt Z e x) :
    expectedAfter Z η ((nw + m) * T) x (fun y => e i - workerMean Z y i) =
      roundFactor η nw m ^ T * (e i - workerMean Z x i) := by
  have hc : (Zᶜ).card = nw := by
    rw [card_compl, Fintype.card_fin, hZ]; omega
  rw [expected_gap (by omega) η i _ hx, pow_mul, roundFactor, hZ]
  push_cast
  rfl

/-! ### Dilution -/

/-- **A fixed number of stubborn agents dilutes.** For fixed `m`, the per-round factor tends to
`1` as the number of workers grows, so the gap after any fixed number of rounds stays where it
started. The proof uses `(1 + g_K)^K → e^t` when `K g_K → t`, here with `t = 0`. -/
theorem tendsto_roundFactor_fixed (η : ℝ) (m : ℕ) :
    Tendsto (fun nw => roundFactor η nw m) atTop (𝓝 1) := by
  have hg : Tendsto (fun K : ℕ => (K : ℝ) * (-(η * m) / (K : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (-(η * m)))
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with K hK
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    field_simp
  have h1 := (Real.tendsto_one_add_pow_exp_of_tendsto hg).comp (tendsto_add_atTop_nat m)
  rw [Real.exp_zero] at h1
  refine h1.congr fun nw => ?_
  simp only [Function.comp, roundFactor]
  push_cast
  ring

/-- The gap after `T` rounds also stays put: `roundFactor η nw m ^ T → 1`. -/
theorem tendsto_roundFactor_pow_fixed (η : ℝ) (m T : ℕ) :
    Tendsto (fun nw => roundFactor η nw m ^ T) atTop (𝓝 1) := by
  simpa using (tendsto_roundFactor_fixed η m).pow T

/-- **A proportional dose does not dilute.** With `nw = r m` workers and `m` stubborn agents, the
per-round factor tends to `e^(−η/(r+1))` as `m` grows. The factor itself still depends on `m`;
only its limit does not. -/
theorem tendsto_roundFactor_proportional (η : ℝ) (r : ℕ) :
    Tendsto (fun m => roundFactor η (r * m) m) atTop (𝓝 (Real.exp (-η / (r + 1)))) := by
  -- With `K = (r + 1) m` meetings per round, each step is `1 − η/((r + 1) K)`.
  have hg : Tendsto (fun K : ℕ => (K : ℝ) * (-η / ((r + 1) * K))) atTop
      (𝓝 (-η / (r + 1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with K hK
    have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    field_simp
  have h3 : Tendsto (fun m : ℕ => (r + 1) * m) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by nlinarith⟩
  have h1 := (Real.tendsto_one_add_pow_exp_of_tendsto hg).comp h3
  refine h1.congr fun m => ?_
  simp only [Function.comp, roundFactor]
  rw [show r * m + m = (r + 1) * m by ring]
  congr 1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
    ring

/-- **The dose `m = nw/2` does not dilute.** With `nw = 2m` workers and `m` stubborn agents, the
per-round factor tends to `e^(−η/3)`. -/
theorem tendsto_roundFactor_half (η : ℝ) :
    Tendsto (fun m => roundFactor η (2 * m) m) atTop (𝓝 (Real.exp (-η / 3))) := by
  have h := tendsto_roundFactor_proportional η 2
  norm_num at h
  exact h

/-- For `η > 0` the half-team limit `e^(−η/3)` is below `1`: the gap keeps shrinking. -/
theorem exp_neg_third_lt_one {η : ℝ} (hη : 0 < η) : Real.exp (-η / 3) < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

/-! ### The continuous voter model -/

/-- **The averaged drift of the voter model.** There are `nw` workers, `m` corruptors fixed at
`1` and `k` admonishers fixed at `0`, so `N = nw + m + k`. In the continuous voter model the
probability `x_w` that worker `w` is corrupted changes at rate
`(m + ∑_{w' ≠ w} x_{w'})/(N − 1) − x_w`. That rate is an input here, not derived in Lean. We
prove the averaging identity: over the workers, the rate is `(m − (m + k) x̄)/(N − 1)`, where
`x̄` is the mean of `x`. -/
theorem voter_drift (nw m k : ℕ) (hn : 0 < nw) (x : Fin nw → ℝ)
    (hN : (nw : ℝ) + m + k - 1 ≠ 0) :
    (1 / nw : ℝ) * ∑ w, ((m + ∑ w' ∈ univ.erase w, x w') / ((nw : ℝ) + m + k - 1) - x w) =
      (m - (m + k) * ((1 / nw : ℝ) * ∑ w, x w)) / ((nw : ℝ) + m + k - 1) := by
  have hn' : (nw : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, ← sum_div, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The candidate **expected corrupted share** at time `t`, starting from `0`:
`x(t) = m/(m+k) (1 − e^(−(m+k)t/(N−1)))`. The counts `m`, `k` and `N` enter as real numbers. -/
noncomputable def voterShare (m k N t : ℝ) : ℝ :=
  m / (m + k) * (1 - Real.exp (-(m + k) * t / (N - 1)))

/-- The share starts at `0`. -/
theorem voterShare_zero (m k N : ℝ) : voterShare m k N 0 = 0 := by
  simp [voterShare]

/-- **`voterShare` is a solution of the drift equation** `dx/dt = (m − (m + k) x)/(N − 1)` of
`voter_drift`. Uniqueness is not formalized. -/
theorem hasDerivAt_voterShare {m k N : ℝ} (hmk : m + k ≠ 0) (hN : N - 1 ≠ 0) (t : ℝ) :
    HasDerivAt (voterShare m k N) ((m - (m + k) * voterShare m k N t) / (N - 1)) t := by
  have h := ((((hasDerivAt_id t).const_mul (-(m + k))).div_const (N - 1)).exp.const_sub
    1).const_mul (m / (m + k))
  convert h using 1
  · funext s; simp [voterShare]
  · simp only [voterShare, id]
    field_simp
    ring

/-- The share tends to the **stationary share** `m/(m+k)`. -/
theorem tendsto_voterShare {m k N : ℝ} (hmk : 0 < m + k) (hN : 0 < N - 1) :
    Tendsto (voterShare m k N) atTop (𝓝 (m / (m + k))) := by
  have hlin : Tendsto (fun t => -(m + k) * t / (N - 1)) atTop atBot := by
    have hc : -(m + k) / (N - 1) < 0 := div_neg_of_neg_of_pos (by linarith) hN
    refine (tendsto_id.const_mul_atTop_of_neg hc).congr fun t => ?_
    simp only [id]; ring
  have he := Real.tendsto_exp_atBot.comp hlin
  have h := (he.const_sub 1).const_mul (m / (m + k))
  rw [sub_zero, mul_one] at h
  exact h

/-- The stationary share falls as admonishers are added. -/
theorem stationaryShare_antitone {m : ℝ} (hm : 0 ≤ m) :
    AntitoneOn (fun k : ℝ => m / (m + k)) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases hm.eq_or_lt with rfl | hm'
  · simp
  · exact div_le_div_of_nonneg_left hm (by simp at ha; linarith) (by linarith)

/-- The stationary share is convex in the number of admonishers: each extra admonisher removes
less than the one before. -/
theorem stationaryShare_convex {m : ℝ} (hm : 0 < m) :
    ConvexOn ℝ (Set.Ici 0) (fun k : ℝ => m / (m + k)) := by
  have h := ((convexOn_zpow (𝕜 := ℝ) (-1)).translate_right m).smul hm.le
  refine (h.subset (fun k hk => by simp at hk ⊢; linarith) (convex_Ici 0)).congr ?_
  intro k _
  simp [div_eq_mul_inv]

end LeanInterp.SwarmCollusion
