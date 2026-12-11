import LeanInterp.BehaviorDynamics.Retraining

/-!
# Retraining on its own samples fixes the model on one name

We continue the retraining chain of `Retraining.lean`. A model is **fixed** when it is a point
mass: one name has share `1` and every other name has share `0`. A fixed model samples only its
name, so it stays fixed for ever. We show that the chain becomes fixed at a geometric rate, and
that name `i` wins with probability equal to its starting share. This is fixation in the
Wright-Fisher model.

The key step is a gap. After one round every share is a multiple of `1/m`. If such a model is
not fixed, its Gini-Simpson index is at least `2(m - 1)/m²`. The extreme case is one name drawn
`m - 1` times and another drawn once. So the probability of not being fixed is at
most `m² / (2(m - 1))` times the expected Gini-Simpson index after the same round. After round
`k + 1` that expectation is `(1 - 1/m)^{k+1} GS(p₀)`, and `m² / (2(m - 1)) · (1 - 1/m) = m / 2`.

## Main declarations

* `IsPointMass`, `notFixed`, `fixedAt`: fixed models, and the indicators of not being fixed and
  of being fixed on name `i`.
* `retrainStep_pointMass`, `retrainExpect_pointMass`: **a fixed model stays fixed.**
* `gap_notFixed_le`: the Gini-Simpson gap of a non-fixed empirical vector.
* `retrain_notFixed_le`: **`P(p_{k+1} is not fixed) ≤ (m/2) (1 - 1/m)^k GS(p₀)`**, for `m ≥ 2`.
  The bound is attained at `m = 2`, `k = 0` on the fair pair (`retrain_notFixed_fairPair`).
* `retrain_notFixed_antitone`: the probability of not being fixed never increases.
* `tendsto_retrain_notFixed`: it tends to `0`.
* `abs_retrain_fixedAt_sub_le`, `tendsto_retrain_fixedAt`: **name `i` wins with probability
  `p₀,ᵢ`** in the limit, with the same error bound at round `k + 1`.

We state these results at each finite round. We do not build the measure on infinite paths, so
"fixes almost surely" appears here as "the probability of not being fixed by round `k` tends to
`0`, and fixation is permanent".
-/

namespace LeanInterp.BehaviorDynamics

open Finset Filter Topology LeanInterp.Homogenization

variable {n m : ℕ}

/-! ### Fixed models -/

/-- A model is a **point mass** when some name has share `1`. We use it only on probability
vectors, where every other share is then `0` (`IsPointMass.eq_single`). On other vectors, such as
`(1, 5)`, the condition does not make a point mass. -/
def IsPointMass (q : Fin n → ℝ) : Prop := ∃ i, q i = 1

open scoped Classical in
/-- **The indicator of not being fixed**: `0` on a point mass and `1` elsewhere. Its expected
value after `k` rounds is the probability that the chain is not fixed at round `k`. -/
noncomputable def notFixed (q : Fin n → ℝ) : ℝ := if IsPointMass q then 0 else 1

open scoped Classical in
/-- **The indicator of being fixed on name `i`**: `1` when name `i` has share `1`, `0`
elsewhere. Its expected value after `k` rounds is the probability that name `i` has won by
round `k`. -/
noncomputable def fixedAt (i : Fin n) (q : Fin n → ℝ) : ℝ := if q i = 1 then 1 else 0

/-- In a probability vector, a name with share `1` leaves share `0` to every other name. -/
theorem eq_zero_of_share_eq_one {q : Fin n → ℝ} (hq : IsProbabilityVector q)
    {i j : Fin n} (hj : q j = 1) (hij : i ≠ j) : q i = 0 := by
  have hpair : q i + q j ≤ ∑ k, q k := by
    rw [← sum_pair hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hq.1 k
  have := hq.1 i
  linarith [hq.2]

/-- **A point mass is a one-hot vector**: if name `j` has share `1`, the model is
`Pi.single j 1`. -/
theorem IsPointMass.eq_single {q : Fin n → ℝ} (hq : IsProbabilityVector q) {j : Fin n}
    (hj : q j = 1) : q = Pi.single j 1 := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [hj]
  · rw [eq_zero_of_share_eq_one hq hj hij, Pi.single_eq_of_ne hij]

/-- The Gini-Simpson index of a probability vector is nonnegative: `∑ qᵢ² ≤ ∑ qᵢ = 1`. -/
theorem giniSimpson_nonneg {q : Fin n → ℝ} (hq : IsProbabilityVector q) : 0 ≤ giniSimpson q := by
  have hsq : ∑ i, q i ^ 2 ≤ ∑ i, q i := sum_le_sum fun i _ => by
    have h0 := hq.1 i
    have h1 := hq.le_one i
    nlinarith
  rw [giniSimpson, sub_nonneg, ← hq.2]
  exact hsq

/-! ### A fixed model stays fixed -/

/-- The sample weights of a point mass put all weight on the constant sample. -/
theorem sampleWeight_single (i : Fin n) (z : Fin m → Fin n) :
    sampleWeight (Pi.single i 1) z = if z = fun _ => i then 1 else 0 := by
  simp only [sampleWeight, Pi.single_apply, prod_boole, mem_univ, true_implies, funext_iff]

/-- The constant sample refits to the point mass. -/
theorem sampledMessage_const (hm : 0 < m) (i : Fin n) :
    sampledMessage (fun _ : Fin m => i) = Pi.single i 1 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  funext k
  by_cases hk : k = i
  · subst hk; simp [sampledMessage, hmR]
  · simp [sampledMessage, hk, Ne.symm hk]

/-- **A fixed model stays fixed for one round**: from a point mass, every observable keeps its
value. -/
theorem retrainStep_pointMass (hm : 0 < m) (f : (Fin n → ℝ) → ℝ) (i : Fin n) :
    retrainStep m f (Pi.single i 1) = f (Pi.single i 1) := by
  simp only [retrainStep, sampleWeight_single, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ↓reduceIte, sampledMessage_const hm]

/-- **Fixation is permanent**: from a point mass, every observable keeps its value for every
number of rounds. -/
theorem retrainExpect_pointMass (hm : 0 < m) (k : ℕ) (f : (Fin n → ℝ) → ℝ) (i : Fin n) :
    retrainExpect m k f (Pi.single i 1) = f (Pi.single i 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [retrainExpect, Function.iterate_succ_apply', retrainStep_pointMass hm]
    exact ih

/-! ### The Gini-Simpson gap of a non-fixed empirical vector -/

/-- Counting by indicators: the sum of the indicators of name `i` over the draws of `z` is the
number of draws of name `i`. -/
theorem sum_indicator_eq_card (z : Fin m → Fin n) (i : Fin n) :
    ∑ j, (if z j = i then (1 : ℝ) else 0) = ((univ.filter fun j => z j = i).card : ℝ) :=
  sum_boole _ _

/-- The draw counts of all names add up to the sample size `m`. -/
theorem sum_counts (z : Fin m → Fin n) :
    ∑ i, ∑ j, (if z j = i then (1 : ℝ) else 0) = m := by
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- **The Gini-Simpson gap**. An empirical vector of `m` draws that is not a point
mass has Gini-Simpson index at least `2(m - 1)/m²`. We state it as
`2(m - 1) · notFixed(p̂) ≤ m² · GS(p̂)`, which also covers the fixed case. -/
theorem gap_notFixed_le (hm : 0 < m) (z : Fin m → Fin n) :
    2 * ((m : ℝ) - 1) * notFixed (sampledMessage z) ≤ (m : ℝ) ^ 2 *
      giniSimpson (sampledMessage z) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hprob := sampledMessage_isProbabilityVector hm z
  unfold notFixed
  split_ifs with hfix
  · rw [mul_zero]
    exact mul_nonneg (sq_nonneg _) (giniSimpson_nonneg hprob)
  rw [mul_one]
  set c : Fin n → ℝ := fun i => ∑ j, if z j = i then (1 : ℝ) else 0 with hc
  set a : Fin n := z ⟨0, hm⟩
  -- the count of the first drawn name lies between `1` and `m - 1`
  set N := (univ.filter fun j => z j = a).card
  have hca : c a = N := sum_indicator_eq_card z a
  have hN1 : 1 ≤ N := card_pos.2 ⟨⟨0, hm⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have hNm : N ≤ m := (card_filter_le _ _).trans (by simp)
  have hNne : N ≠ m := fun h => hfix ⟨a, by
    simp only [sampledMessage]
    rw [show (∑ j, if z j = a then (1 : ℝ) else 0) = c a from rfl, hca, h, div_self hmR]⟩
  have hNle : (N : ℝ) + 1 ≤ m := by exact_mod_cast Nat.lt_of_le_of_ne hNm hNne
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  -- the other counts add up to `m - N`, so their squares add up to at most `(m - N)²`
  have hrest : ∑ i ∈ univ.erase a, c i = m - N := by
    have := add_sum_erase univ c (mem_univ a)
    rw [hca] at this
    linarith [sum_counts z]
  have hrest_sq : ∑ i ∈ univ.erase a, c i ^ 2 ≤ (m - N) ^ 2 := by
    rw [← hrest]
    exact sum_sq_le_sq_sum_of_nonneg fun i _ => sum_nonneg fun j _ => by positivity
  have hsq : ∑ i, c i ^ 2 ≤ (N : ℝ) ^ 2 + (m - N) ^ 2 := by
    rw [← add_sum_erase univ (fun i => c i ^ 2) (mem_univ a), hca]
    linarith
  have hGS : (m : ℝ) ^ 2 * giniSimpson (sampledMessage z) = m ^ 2 - ∑ i, c i ^ 2 := by
    simp only [giniSimpson, sampledMessage, div_pow, ← sum_div]
    field_simp
    rfl
  rw [hGS]
  nlinarith

/-! ### The chain fixes at a geometric rate -/

/-- **One round from any model**: the probability that the refitted model is not fixed is at
most `(m/2) GS(q)`, for `m ≥ 2`. -/
theorem retrainStep_notFixed_le (hm : 2 ≤ m) {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    retrainStep m notFixed q ≤ (m / 2) * giniSimpson q := by
  have hm0 : 0 < m := by omega
  have hm1 : (0 : ℝ) < m - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmR : (0 : ℝ) < m := by linarith
  set c : ℝ := m ^ 2 / (2 * (m - 1))
  have hpoint : ∀ z : Fin m → Fin n, notFixed (sampledMessage z) ≤
      c * giniSimpson (sampledMessage z) := fun z => by
    have h := gap_notFixed_le hm0 z
    rw [show c * giniSimpson (sampledMessage z) =
      (m ^ 2 * giniSimpson (sampledMessage z)) / (2 * (m - 1)) by ring, le_div_iff₀ (by positivity)]
    linarith
  calc retrainStep m notFixed q
      ≤ ∑ z : Fin m → Fin n, sampleWeight q z * (c * giniSimpson (sampledMessage z)) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint z) (sampleWeight_nonneg hq.1 z)
    _ = c * retrainStep m giniSimpson q := by
        rw [retrainStep, mul_sum]
        exact sum_congr rfl fun z _ => by ring
    _ = (m / 2) * giniSimpson q := by
        rw [retrain_giniSimpson hq.2 hm0]
        simp only [c]
        field_simp

/-- **The chain fixes at a geometric rate**: for `m ≥ 2` samples per round,
`P(p_{k+1} is not a point mass) ≤ (m/2) (1 - 1/m)^k GS(p₀)`. -/
theorem retrain_notFixed_le (hm : 2 ≤ m) (k : ℕ) {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    retrainExpect m (k + 1) notFixed p ≤ (m / 2) * (1 - 1 / m) ^ k * giniSimpson p := by
  have hm0 : 0 < m := by omega
  rw [retrainExpect_succ']
  calc retrainExpect m k (retrainStep m notFixed) p
      ≤ retrainExpect m k (fun q => (m / 2) * giniSimpson q) p :=
        retrainExpect_mono hm0 k (fun q hq => retrainStep_notFixed_le hm hq) hp
    _ = (m / 2) * (1 - 1 / m) ^ k * giniSimpson p := by
        rw [retrainExpect_const_mul, retrain_giniSimpson_iterate hm0 k hp.2, mul_assoc]

/-- The indicator of not being fixed lies in `[0, 1]`. -/
theorem notFixed_mem_Icc (q : Fin n → ℝ) : notFixed q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold notFixed
  split_ifs <;> norm_num

/-- The expected value of the zero observable is `0`. -/
theorem retrainExpect_const_zero (k : ℕ) (p : Fin n → ℝ) :
    retrainExpect m k (fun _ => 0) p = 0 := by
  have h := retrainExpect_const_mul (m := m) k 0 (fun _ => 0) p
  simp only [zero_mul] at h
  exact h

/-- **Not being fixed only gets rarer**: `P(p_{k+1} is not fixed) ≤ P(p_k is not fixed)`. A
fixed model stays fixed (`retrainStep_pointMass`), and an indicator averages to at most `1`. -/
theorem retrain_notFixed_antitone (hm : 0 < m) (k : ℕ) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) :
    retrainExpect m (k + 1) notFixed p ≤ retrainExpect m k notFixed p := by
  rw [retrainExpect_succ']
  refine retrainExpect_mono hm k (fun q hq => ?_) hp
  by_cases hfix : IsPointMass q
  · obtain ⟨j, hj⟩ := hfix
    rw [IsPointMass.eq_single hq hj, retrainStep_pointMass hm]
  · have hone : notFixed q = 1 := ite_eq_right hfix
    rw [hone]
    calc retrainStep m notFixed q
        ≤ ∑ z : Fin m → Fin n, sampleWeight q z * 1 :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (notFixed_mem_Icc _).2
            (sampleWeight_nonneg hq.1 z)
      _ = 1 := by simp only [mul_one, sum_sampleWeight hq.2]

/-- **The probability of not being fixed vanishes**: `P(p_k is not fixed) → 0` as `k → ∞`,
for `m ≥ 2`. This is the finite-round form of almost sure fixation; we build no path measure. -/
theorem tendsto_retrain_notFixed (hm : 2 ≤ m) {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    Tendsto (fun k => retrainExpect m k notFixed p) atTop (𝓝 0) := by
  have hm0 : 0 < m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hr1 : 1 - 1 / (m : ℝ) < 1 := by
    have : 0 < 1 / (m : ℝ) := by positivity
    linarith
  have hupper : Tendsto (fun k => (m / 2) * (1 - 1 / (m : ℝ)) ^ k * giniSimpson p) atTop
      (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ((m : ℝ) / 2)).mul_const
      (giniSimpson p)
    simpa only [mul_zero, zero_mul] using this
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun k => ?_)
    (fun k => retrain_notFixed_le hm k hp)
  have h := retrainExpect_mono hm0 (k + 1) (f := fun _ => 0) (g := notFixed)
    (fun q _ => (notFixed_mem_Icc q).1) hp
  rwa [retrainExpect_const_zero] at h

/-! ### Which name wins -/

/-- On a probability vector, a share splits into the fixed part and the unfixed part:
`qᵢ = fixedAt i q + qᵢ · notFixed q`. -/
theorem share_eq_fixedAt_add {q : Fin n → ℝ} (hq : IsProbabilityVector q) (i : Fin n) :
    q i = fixedAt i q + q i * notFixed q := by
  by_cases hi : q i = 1
  · have hfix : notFixed q = 0 := ite_eq_left ⟨i, hi⟩
    simp [fixedAt, hi, hfix]
  · have hzero : fixedAt i q = 0 := ite_eq_right hi
    rw [hzero, zero_add]
    by_cases hfix : IsPointMass q
    · obtain ⟨j, hj⟩ := hfix
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [eq_zero_of_share_eq_one hq hj hij, zero_mul]
    · rw [show notFixed q = 1 from ite_eq_right hfix, mul_one]

/-- **The winning probability of a name is its share, up to the unfixed mass**: at every round
`k`, `|P(p_k is fixed on i) - p₀,ᵢ| ≤ P(p_k is not fixed)`. The share is a martingale
(`retrain_share_iterate`), and the unfixed part `qᵢ · notFixed q` lies between `0` and
`notFixed q`. -/
theorem abs_retrain_fixedAt_sub_le_notFixed (hm : 0 < m) (k : ℕ) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) (i : Fin n) :
    |retrainExpect m k (fixedAt i) p - p i| ≤ retrainExpect m k notFixed p := by
  have hsplit : p i = retrainExpect m k (fixedAt i) p +
      retrainExpect m k (fun q => q i * notFixed q) p := by
    rw [← retrainExpect_add, ← retrain_share_iterate hm k hp.2 i]
    exact retrainExpect_congr hm k (fun q hq => share_eq_fixedAt_add hq i) hp
  have hlow := retrainExpect_mono hm k (f := fun _ => 0) (g := fun q => q i * notFixed q)
    (fun q hq => mul_nonneg (hq.1 i) (notFixed_mem_Icc q).1) hp
  rw [retrainExpect_const_zero] at hlow
  have hhigh := retrainExpect_mono hm k (f := fun q => q i * notFixed q) (g := notFixed)
    (fun q hq => mul_le_of_le_one_left (notFixed_mem_Icc q).1 (hq.le_one i)) hp
  rw [abs_le]
  constructor <;> linarith

/-- **Name `i` wins with probability close to its starting share**: for `m ≥ 2`,
`|P(p_{k+1} is fixed on i) - p₀,ᵢ| ≤ (m/2) (1 - 1/m)^k GS(p₀)`. -/
theorem abs_retrain_fixedAt_sub_le (hm : 2 ≤ m) (k : ℕ) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) (i : Fin n) :
    |retrainExpect m (k + 1) (fixedAt i) p - p i| ≤
      (m / 2) * (1 - 1 / m) ^ k * giniSimpson p :=
  (abs_retrain_fixedAt_sub_le_notFixed (by omega) (k + 1) hp i).trans
    (retrain_notFixed_le hm k hp)

/-- **Name `i` wins with probability equal to its starting share**:
`P(p_k is fixed on i) → p₀,ᵢ` as `k → ∞`, for `m ≥ 2`. -/
theorem tendsto_retrain_fixedAt (hm : 2 ≤ m) {p : Fin n → ℝ} (hp : IsProbabilityVector p)
    (i : Fin n) : Tendsto (fun k => retrainExpect m k (fixedAt i) p) atTop (𝓝 (p i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _)
    (fun k => abs_retrain_fixedAt_sub_le_notFixed (by omega) k hp i)
    (tendsto_retrain_notFixed hm hp)

/-! ### Sanity checks -/

/-- With two names and two draws, a sample is fixed exactly when both draws agree. -/
theorem notFixed_sampledMessage_two (z : Fin 2 → Fin 2) :
    notFixed (sampledMessage z) = if z 0 = z 1 then 0 else 1 := by
  unfold notFixed IsPointMass
  simp only [sampledMessage, Fin.sum_univ_two, Fin.exists_fin_two]
  generalize z 0 = a
  generalize z 1 = b
  fin_cases a <;> fin_cases b <;> norm_num

/-- **The fixation bound is attained** (`m = 2`, `k = 0`, the fair pair). One round of two draws
leaves the model unfixed with probability `1/2`, which equals `(m/2) (1 - 1/m)^0 GS(p₀)`. -/
theorem retrain_notFixed_fairPair :
    retrainExpect 2 1 notFixed fairPair = 1 / 2 ∧
      ((2 : ℕ) / 2 : ℝ) * (1 - 1 / ((2 : ℕ) : ℝ)) ^ 0 * giniSimpson fairPair = 1 / 2 := by
  have hw : ∀ z : Fin 2 → Fin 2, sampleWeight fairPair z = 1 / 4 := fun z => by
    have hhalf : ∀ k : Fin 2, fairPair k = 1 / 2 := fun k => by fin_cases k <;> rfl
    simp only [sampleWeight, Fin.prod_univ_two, hhalf]
    norm_num
  refine ⟨?_, by rw [retrain_fairPair.1]; norm_num⟩
  change retrainStep 2 notFixed fairPair = 1 / 2
  simp only [retrainStep, hw, notFixed_sampledMessage_two]
  -- enumerate the four samples as pairs of names
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 2))
    (fun z => 1 / 4 * if z 0 = z 1 then (0 : ℝ) else 1)
    (fun q => 1 / 4 * if q.1 = q.2 then (0 : ℝ) else 1) fun z => rfl]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, mul_zero,
    zero_add, add_zero]
  norm_num

/-- **The exponent cannot be raised to the round number.** The bound
`P(p_k is not fixed) ≤ (m/2) (1 - 1/m)^k GS(p₀)` fails at `m = 2`, `k = 1` on the fair pair:
the left side is `1/2` and the right side is `1/4`. So the exponent `k` belongs to round `k + 1`,
as in `retrain_notFixed_le`. -/
theorem retrain_notFixed_exceeds_round_exponent :
    ((2 : ℕ) / 2 : ℝ) * (1 - 1 / ((2 : ℕ) : ℝ)) ^ 1 * giniSimpson fairPair <
      retrainExpect 2 1 notFixed fairPair := by
  rw [retrain_notFixed_fairPair.1, retrain_fairPair.1]
  norm_num

/-- **Sanity check for the hypotheses** of the fixation results. It shows they can all hold at
once with a model that is not yet fixed, so no theorem is vacuous: `m = 2 ≥ 2` draws per round, and
the fair pair is a probability vector that is not yet fixed. -/
theorem retrainFixation_hypotheses :
    2 ≤ 2 ∧ IsProbabilityVector fairPair ∧ ¬ IsPointMass fairPair := by
  refine ⟨le_refl 2, fairPair_isProbabilityVector, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i <;> norm_num [fairPair] at hi

end LeanInterp.BehaviorDynamics
