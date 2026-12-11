import LeanInterp.Homogenization.PopulationsGroup

/-!
# Conventions from sampling error: the two channels (Rios-Sialer, Appendix B.9.4, Eq. B.36)

Appendix B.9.4 restates the naming-game model of Tanaka et al. in the paper's notation. The
state of agent `a` is a vector `x a` on `n` axes (its default behavior). In one interaction a
speaker `S` sends a message `ŷ` to a listener `L`, and the listener moves toward it at the
adaptation rate `η` (Eq. B.36). On the **soft channel** the message is the speaker's state. On
the **sampled channel** it is the mean of `b` one-hot samples drawn from the speaker's state. We
call `b` the **bandwidth**. The **group default** `m̄` is the average state. The **between term**
is the spread of the states around `m̄`.

This file proves the exact one-step facts about the two channels. The drift law and its
consequences are in `PopulationsDriftLaw.lean`.

* The soft channel conserves the group default in expectation and never increases the between
  term in expectation.
* A sampled message has mean `x S` and squared error `(1 - ∑ᵢ x_{S,i}²) / b`.

Modelling choice. The speaker and the listener are independent and uniform on the `M` agents,
so a pair may coincide; such a pair changes nothing. We do not formalize the variant with
distinct pairs.

We measure the between term by `stateSpread`, the squared `ℓ2` spread summed over axes. The
paper's `Between` (Eq. B.35) is `stateSpread / n`.

## Main declarations

* `listenerUpdate` (Eq. B.36), `groupMean`, `concentration`, `stateSpread`, `pairAverage`.
* `betweenSpread_eq_stateSpread`: the link to Eq. B.35.
* `soft_groupMean_conserved`, `soft_stateSpread_change`, `soft_stateSpread_le`.
* `sampledMessage`, `sampleWeight`, `sampled_mean`, `sampled_sqError`.
-/

namespace LeanInterp.Homogenization

open Finset Real

variable {M n : ℕ}

/-! ### Eq. B.36: the listener update -/

/-- **Listener update** (Eq. B.36): listener `L` moves to `(1 - η) x_L + η ŷ`. Every other agent
keeps its state. -/
def listenerUpdate (η : ℝ) (x : Fin M → Fin n → ℝ) (L : Fin M) (msg : Fin n → ℝ) :
    Fin M → Fin n → ℝ :=
  fun a i => if a = L then (1 - η) * x a i + η * msg i else x a i

/-- **The group default** of a population state: the average state, axis by axis. -/
noncomputable def groupMean (x : Fin M → Fin n → ℝ) (i : Fin n) : ℝ :=
  realizedMean fun a => x a i

/-- **Concentration** `κ = ∑ᵢ m̄ᵢ²` of the group default `m̄` (Appendix B.9.4). For a
probability vector it is `1/n` when all names are equally likely and `1` when every agent uses
one name. -/
noncomputable def concentration (x : Fin M → Fin n → ℝ) : ℝ := ∑ i, groupMean x i ^ 2

/-- **The between term** of a population state: the spread of the states around the group
default, `∑ᵢ (1/M) ∑ₐ (x_{a,i} - m̄ᵢ)²`. -/
noncomputable def stateSpread (x : Fin M → Fin n → ℝ) : ℝ :=
  ∑ i, realizedVariance fun a => x a i

/-- **The paper's between term is `stateSpread / n`** (Eqs. B.35 and B.36), when each agent's
state is its default behavior. -/
theorem betweenSpread_eq_stateSpread {Y : Type*} [Finite Y] (P : Fin M → PMF Y)
    (B : BehaviorCharacterization Y n) :
    betweenSpread P B = stateSpread (fun a => defaultBehavior (P a) B) / n := by
  simp only [betweenSpread, stateSpread, realizedVariance, rms_sq_eq, groupDefault,
    realizedMean, sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring

/-- **Average over a uniform independent speaker and listener**, `(1/M²) ∑_S ∑_L f(S, L)`. -/
noncomputable def pairAverage (f : Fin M → Fin M → ℝ) : ℝ := (∑ S, ∑ L, f S L) / (M : ℝ) ^ 2

/-- The update adds `η (ŷ - x_L)` at the listener and nothing elsewhere. -/
theorem listenerUpdate_eq (η : ℝ) (x : Fin M → Fin n → ℝ) (L : Fin M) (msg : Fin n → ℝ)
    (a : Fin M) (i : Fin n) :
    listenerUpdate η x L msg a i = x a i + if a = L then η * (msg i - x L i) else 0 := by
  unfold listenerUpdate
  split_ifs with h
  · subst h; ring
  · ring

/-- **The group default moves by `(η / M) (ŷ - x_L)`.** -/
theorem groupMean_listenerUpdate (η : ℝ) (x : Fin M → Fin n → ℝ) (L : Fin M)
    (msg : Fin n → ℝ) (i : Fin n) :
    groupMean (listenerUpdate η x L msg) i = groupMean x i + η * (msg i - x L i) / M := by
  simp only [groupMean, realizedMean, listenerUpdate_eq, sum_add_distrib, sum_ite_eq',
    mem_univ, ↓reduceIte, add_div]

/-! ### Averages over a speaker and a listener -/

/-- The pair average of a constant is the constant. -/
theorem pairAverage_const (c : ℝ) (hM : 0 < M) : pairAverage (fun _ _ : Fin M => c) = c := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [pairAverage, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The pair average is additive. -/
theorem pairAverage_add (f g : Fin M → Fin M → ℝ) :
    pairAverage (fun S L => f S L + g S L) = pairAverage f + pairAverage g := by
  simp only [pairAverage, sum_add_distrib, add_div]

/-- The pair average passes through a constant factor. -/
theorem pairAverage_const_mul (c : ℝ) (f : Fin M → Fin M → ℝ) :
    pairAverage (fun S L => c * f S L) = c * pairAverage f := by
  simp only [pairAverage, ← mul_sum, mul_div_assoc]

/-- The pair average passes through a finite sum over axes. -/
theorem pairAverage_sum (f : Fin n → Fin M → Fin M → ℝ) :
    pairAverage (fun S L => ∑ i, f i S L) = ∑ i, pairAverage (f i) := by
  unfold pairAverage
  rw [← sum_div]
  congr 1
  calc ∑ S, ∑ L, ∑ i, f i S L = ∑ S, ∑ i, ∑ L, f i S L := sum_congr rfl fun S _ => sum_comm
    _ = ∑ i, ∑ S, ∑ L, f i S L := sum_comm

/-- Speaker minus listener sums to zero over all pairs. -/
theorem sum_pairs_sub (v : Fin M → ℝ) : ∑ S, ∑ L, (v S - v L) = 0 := by
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, sub_self]

/-- Over all pairs, `∑ (v_S - v_L)(v_L - v̄) = -M ∑ₐ (v_a - v̄)²`. -/
theorem sum_pairs_cross (v : Fin M → ℝ) (hM : 0 < M) :
    ∑ S, ∑ L, (v S - v L) * (v L - realizedMean v) =
      -(M * ∑ a, (v a - realizedMean v) ^ 2) := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set c : Fin M → ℝ := fun a => v a - realizedMean v
  have hc : ∑ a, c a = 0 := by
    simp only [c, sum_sub_distrib, realizedMean, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have e : ∀ S L, (v S - v L) * (v L - realizedMean v) = c S * c L - c L ^ 2 := fun S L => by
    simp only [c]; ring
  simp only [e, sum_sub_distrib, ← sum_mul_sum, hc, zero_mul, zero_sub, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- Over all pairs, `∑ (v_S - v_L)² = 2M ∑ₐ (v_a - v̄)²`. -/
theorem sum_pairs_sq (v : Fin M → ℝ) (hM : 0 < M) :
    ∑ S, ∑ L, (v S - v L) ^ 2 = 2 * M * ∑ a, (v a - realizedMean v) ^ 2 := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set c : Fin M → ℝ := fun a => v a - realizedMean v
  have hc : ∑ a, c a = 0 := by
    simp only [c, sum_sub_distrib, realizedMean, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have e : ∀ S L, (v S - v L) ^ 2 = c S ^ 2 - 2 * (c S * c L) + c L ^ 2 := fun S L => by
    simp only [c]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hc, mul_zero, sub_zero, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (M : ℝ) * ∑ x, c x ^ 2 + M * ∑ x, c x ^ 2 = 2 * M * ∑ x, c x ^ 2
  ring

/-! ### The soft channel -/

/-- **The soft channel conserves the group default in expectation** (Appendix B.9.4). Averaged
over a uniform independent speaker and listener, the step `(η/M)(x_S - x_L)` cancels. -/
theorem soft_groupMean_conserved (η : ℝ) (x : Fin M → Fin n → ℝ) (i : Fin n) (hM : 0 < M) :
    pairAverage (fun S L => groupMean (listenerUpdate η x L (x S)) i) = groupMean x i := by
  simp only [groupMean_listenerUpdate, mul_div_assoc]
  rw [pairAverage_add, pairAverage_const _ hM]
  simp only [div_eq_mul_inv, ← mul_assoc]
  rw [show (fun S L : Fin M => η * (x S i - x L i) * (M : ℝ)⁻¹) =
    fun S L => (η * (M : ℝ)⁻¹) * (x S i - x L i) from funext fun S => funext fun L => by ring,
    pairAverage_const_mul]
  have h0 : ∑ S, ∑ L, (x S i - x L i) = 0 := sum_pairs_sub fun a => x a i
  simp only [pairAverage, h0, zero_div, mul_zero, add_zero]

/-- On one axis, moving entry `L` by `d` changes the realized variance by
`(1/M) (2 d (v_L - v̄) + (1 - 1/M) d²)`. -/
theorem realizedVariance_bump (v : Fin M → ℝ) (L : Fin M) (d : ℝ) (hM : 0 < M) :
    realizedVariance (fun a => v a + if a = L then d else 0) - realizedVariance v =
      (2 * d * (v L - realizedMean v) + (1 - 1 / M) * d ^ 2) / M := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsq : ∑ a, (v a + if a = L then d else 0) ^ 2 = ∑ a, v a ^ 2 + (2 * d * v L + d ^ 2) := by
    have : ∀ a, (v a + if a = L then d else 0) ^ 2 =
        v a ^ 2 + (if a = L then 2 * d * v a + d ^ 2 else 0) := fun a => by
      split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [realizedVariance_eq _ hM, realizedVariance_eq _ hM, hsq]
  simp only [realizedMean, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp
  ring

/-- **The between term under the soft channel, in expectation** (Appendix B.9.4). Averaged
over a uniform independent speaker and listener, its change is `-(2η/M)(1 - η(1 - 1/M))` times
`stateSpread x`. -/
theorem soft_stateSpread_change (η : ℝ) (x : Fin M → Fin n → ℝ) (hM : 0 < M) :
    pairAverage (fun S L => stateSpread (listenerUpdate η x L (x S)) - stateSpread x) =
      -(2 * η / M) * (1 - η * (1 - 1 / M)) * stateSpread x := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ∀ S L, stateSpread (listenerUpdate η x L (x S)) - stateSpread x =
      ∑ i, (2 * (η * (x S i - x L i)) * (x L i - realizedMean fun a => x a i) +
        (1 - 1 / M) * (η * (x S i - x L i)) ^ 2) / M := fun S L => by
    simp only [stateSpread, listenerUpdate_eq, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => realizedVariance_bump _ L _ hM
  simp only [h]
  rw [pairAverage_sum]
  simp only [stateSpread, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  set m := realizedMean fun a => x a i
  have hc := sum_pairs_cross (fun a => x a i) hM
  have hs := sum_pairs_sq (fun a => x a i) hM
  have hsum : ∑ S, ∑ L, (2 * (η * (x S i - x L i)) * (x L i - m) +
      (1 - 1 / M) * (η * (x S i - x L i)) ^ 2) / M =
      (2 * η / M) * ∑ S, ∑ L, (x S i - x L i) * (x L i - m) +
        ((1 - 1 / M) * η ^ 2 / M) * ∑ S, ∑ L, (x S i - x L i) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun L _ => by ring
  rw [pairAverage, hsum, hc, hs, realizedVariance]
  field_simp
  ring

/-- **The soft channel never increases the between term in expectation** (Appendix B.9.4), for
an adaptation rate `η ∈ [0, 1]`. The decrease is strict when `0 < η` and the spread is
positive (`soft_stateSpread_change`). -/
theorem soft_stateSpread_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (x : Fin M → Fin n → ℝ)
    (hM : 0 < M) :
    pairAverage (fun S L => stateSpread (listenerUpdate η x L (x S)) - stateSpread x) ≤ 0 := by
  rw [soft_stateSpread_change η x hM]
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hspread : 0 ≤ stateSpread x := sum_nonneg fun i _ =>
    div_nonneg (sum_nonneg fun a _ => sq_nonneg _) hMR.le
  have hfac : 0 ≤ 1 - η * (1 - 1 / M) := by
    have : 1 / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMR]; exact_mod_cast hM
    nlinarith [one_div_pos.2 hMR]
  have : 0 ≤ 2 * η / M := by positivity
  nlinarith [mul_nonneg (mul_nonneg this hfac) hspread]

/-- Two agents on two names with opposite one-hot states. -/
def oppositePair : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- Sanity check for the soft channel: the opposite pair has between term `1/2`, and at
`η = 1/2` one interaction lowers it by `3/16` in expectation. -/
theorem soft_stateSpread_example :
    stateSpread oppositePair = 1 / 2 ∧
      pairAverage (fun S L => stateSpread (listenerUpdate (1 / 2) oppositePair L
        (oppositePair S)) - stateSpread oppositePair) = -3 / 16 := by
  have h : stateSpread oppositePair = 1 / 2 := by
    simp [stateSpread, realizedVariance, realizedMean, oppositePair, Fin.sum_univ_two]
    norm_num
  refine ⟨h, ?_⟩
  rw [soft_stateSpread_change _ _ (by norm_num), h]
  norm_num

/-! ### The sampled channel -/

/-- **Weight of a sample**: the probability of drawing the name sequence `z` in `b` independent
draws from `p`. -/
def sampleWeight {b : ℕ} (p : Fin n → ℝ) (z : Fin b → Fin n) : ℝ := ∏ j, p (z j)

/-- **The sampled message** (Appendix B.9.4): the mean of the `b` one-hot vectors of the
sampled names. It is the Monte Carlo estimator of Eq. 9 with `N = b`. We call `b` the
bandwidth. -/
noncomputable def sampledMessage {b : ℕ} (z : Fin b → Fin n) (i : Fin n) : ℝ :=
  (∑ j, if z j = i then (1 : ℝ) else 0) / b

section Sampled

variable {b : ℕ} {p : Fin n → ℝ}

/-- The sample weights add up to `1`. -/
theorem sum_sampleWeight (hp : ∑ i, p i = 1) : ∑ z : Fin b → Fin n, sampleWeight p z = 1 := by
  simp only [sampleWeight]
  rw [← Fintype.prod_sum (fun _ k => p k), hp, prod_const_one]

/-- One sampled name has the law `p`. -/
theorem sampleWeight_eval (hp : ∑ i, p i = 1) (j : Fin b) (f : Fin n → ℝ) :
    ∑ z : Fin b → Fin n, sampleWeight p z * f (z j) = ∑ k, p k * f k :=
  sum_prod_eval (fun _ k => p k) (fun _ => hp) j f

/-- **The sampled message is unbiased** (Appendix B.9.4): its mean is the speaker's state. -/
theorem sampled_mean (hp : ∑ i, p i = 1) (hb : 0 < b) (i : Fin n) :
    ∑ z : Fin b → Fin n, sampleWeight p z * sampledMessage z i = p i := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hj : ∀ j, ∑ z : Fin b → Fin n, sampleWeight p z * (if z j = i then (1 : ℝ) else 0) =
      p i := fun j => by
    have := sampleWeight_eval hp j fun k => if k = i then (1 : ℝ) else 0
    rw [this]
    simp
  simp only [sampledMessage, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  simp only [hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Let `g` have mean `0` under `p` (`hg`). Over `b` independent draws, the mean square of
`∑ⱼ g(zⱼ)` is `b` times the mean square of one draw. -/
theorem sampleWeight_sq_sum (hp : ∑ i, p i = 1) (g : Fin n → ℝ) (hg : ∑ k, p k * g k = 0) :
    ∑ z : Fin b → Fin n, sampleWeight p z * (∑ j, g (z j)) ^ 2 = b * ∑ k, p k * g k ^ 2 := by
  classical
  have hpair : ∀ j j', ∑ z : Fin b → Fin n, sampleWeight p z * (g (z j) * g (z j')) =
      if j = j' then ∑ k, p k * g k ^ 2 else 0 := fun j j' => by
    by_cases h : j = j'
    · subst h
      simp only [↓reduceIte, ← sq]
      exact sampleWeight_eval hp j fun k => g k ^ 2
    · simp only [h, ↓reduceIte]
      have := sum_prod_eval_two (fun _ k => p k) (fun _ => hp) h g g
      simp only [hg, zero_mul] at this
      exact this
  have expand : ∀ z : Fin b → Fin n, sampleWeight p z * (∑ j, g (z j)) ^ 2 =
      ∑ j, ∑ j', sampleWeight p z * (g (z j) * g (z j')) := fun z => by
    rw [sq, sum_mul_sum, mul_sum]
    simp only [mul_sum]
  rw [sum_congr rfl fun z _ => expand z, sum_comm]
  rw [sum_congr rfl fun j _ => sum_comm]
  simp only [hpair, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **The squared error of the sampled message** (Appendix B.9.4):
`E ‖ŷ - p‖² = (1 - ∑ᵢ pᵢ²) / b`. The squared error falls as `1/b`, so the error falls as
`1/√b`, as for the Monte Carlo estimator. -/
theorem sampled_sqError (hp : ∑ i, p i = 1) (hb : 0 < b) :
    ∑ z : Fin b → Fin n, sampleWeight p z * ∑ i, (sampledMessage z i - p i) ^ 2 =
      (1 - ∑ i, p i ^ 2) / b := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  set g : Fin n → Fin n → ℝ := fun i k => (if k = i then 1 else 0) - p i
  have hcenter : ∀ i, ∑ k, p k * g i k = 0 := fun i => by
    simp only [g, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
      mem_univ, ↓reduceIte, ← sum_mul, hp, one_mul, sub_self]
  have hvar : ∀ i, ∑ k, p k * g i k ^ 2 = p i * (1 - p i) := fun i => by
    have : ∀ k, p k * g i k ^ 2 = (if k = i then p k * (1 - 2 * p i) else 0) + p k * p i ^ 2 :=
      fun k => by simp only [g]; split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul, hp]
    ring
  have hmsg : ∀ z : Fin b → Fin n, ∀ i, sampledMessage z i - p i = (∑ j, g i (z j)) / b :=
    fun z i => by
      simp only [g, sampledMessage, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
  simp only [hmsg, div_pow, mul_sum]
  rw [sum_comm]
  simp only [mul_div_assoc', ← sum_div, sampleWeight_sq_sum hp _ (hcenter _), hvar]
  simp only [← mul_sum, mul_sub, mul_one, sum_sub_distrib, hp, ← sq]
  field_simp

end Sampled

/-- Sanity check for the sampled channel: two samples from `(1/4, 3/4)` have squared error
`3/16`. -/
theorem sampled_sqError_example :
    ∑ z : Fin 2 → Fin 2, sampleWeight ![1 / 4, 3 / 4] z *
      ∑ i, (sampledMessage z i - ![(1 : ℝ) / 4, 3 / 4] i) ^ 2 = 3 / 16 := by
  rw [sampled_sqError (by norm_num [Fin.sum_univ_two]) (by norm_num)]
  norm_num [Fin.sum_univ_two]

end LeanInterp.Homogenization
