import LeanInterp.BehaviorDynamics.RefitAbsorption

/-!
# Model collapse of a discrete distribution with exact fitting

Shumailov et al., *The Curse of Recursion* (arXiv 2305.17493v3), Section 4.1, and the Nature
2024 version, section "Discrete distributions with exact approximation".

A model is a probability vector `p` on `n` states. One generation draws `M` states
independently from `p` and fits the model exactly: the new model is the vector `p̂` of empirical
frequencies. This is the retraining chain of `BehaviorDynamics/Retraining.lean` and
`BehaviorDynamics/RetrainingFixation.lean`, which already prove most of what the paper states.
This file adds the statements the repository lacks and checks each sentence of Section 4.1.

## Glossary of the imported names

The code writes `m` for the paper's sample size `M`.

* `sampleWeight p z`: the probability `∏ⱼ p(zⱼ)` of the sequence `z` of `m` independent draws.
* `sampledMessage z`: the empirical frequency vector `p̂` of the draws `z`, the refitted model.
* `retrainStep m f p`: the expected value of the observable `f` after one generation from `p`,
  `E[f(p̂)] = ∑_z P(z) f(p̂_z)`. `retrainExpect m k f p` is the same after `k` generations.
* `IsPointMass q`: some state has probability `1`. We call such a model a **delta function**,
  as the paper does, or **fixed**.
* `notFixed q` and `fixedAt i q`: the indicators of not being a delta function and of being the
  delta function at `i`. Their expected values are probabilities.
* `giniSimpson q = 1 - ∑ qᵢ²`: the Gini-Simpson index, the chance that two draws differ.
* `fairPair = (1/2, 1/2)`.

* The paper says a state of probability `q ≤ 1/M` is expected to appear fewer than once. The
  expected count is `M q` (`retrain_expected_count`). At `q = 1/M` it is exactly `1`
  (`expected_count_at_threshold`), so the strict claim fails on the boundary.
* One generation loses state `i` with probability `(1 - q)^M` (`retrainStep_lostAt`). At the
  threshold with `M = 2` the state survives with probability `3/4`
  (`threshold_state_survives`).
* A state that is lost stays lost (`retrainStep_lostAt_of_lost`).
* The paper says state `i` is eventually lost with probability `1 - q`. We prove
  `P(p_k(i) = 0) → 1 - q` (`tendsto_retrain_lostAt`).
* The paper says the only absorbing states are delta functions. A delta function is absorbing
  (`isAbsorbing_pointMass`), and no other probability vector is (`not_isAbsorbing`).
* `discrete_model_collapse` collects the paper's conclusion: the chain becomes a delta function
  with probability tending to `1`, it lands on state `i` with probability tending to `p₀(i)`, and
  it loses state `i` with probability tending to `1 - p₀(i)`.
* Informally, the exact fit is the maximum likelihood fit of a categorical law. The
  Gini-Simpson index `GS(p) = ∑ pᵢ(1 - pᵢ)` is
  the total variance of a one-hot draw, so `E[GS(p̂)] = (1 - 1/M) GS(p)` is the bias of the
  maximum likelihood variance. The rescaled index `M/(M-1) GS(p̂)` is unbiased
  (`retrain_unbiased_giniSimpson`).
-/

namespace LeanInterp.ModelCollapse

open Finset Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {n m : ℕ}

/-! ### Expected counts and the loss of one state in one generation -/

/-- **The expected count of a state** (Section 4.1): among `M` draws from `p`, state `i` appears
`M pᵢ` times on average. -/
theorem retrain_expected_count {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m) (i : Fin n) :
    retrainStep m (fun q => (m : ℝ) * q i) p = m * p i := by
  have h := retrainExpect_const_mul (m := m) 1 (m : ℝ) (fun q => q i) p
  simp only [retrainExpect, Function.iterate_one] at h
  rw [h, retrain_mean hp hm i]

/-- **The strict threshold fails on its boundary** (Section 4.1). The paper says a state with
probability `q ≤ 1/M` is expected to appear fewer than once among `M` draws. At `q = 1/M` the
expected count is exactly `1`. -/
theorem expected_count_at_threshold {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m)
    {i : Fin n} (hi : p i = 1 / m) : retrainStep m (fun q => (m : ℝ) * q i) p = 1 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [retrain_expected_count hp hm i, hi]
  field_simp

open scoped Classical in
/-- **The indicator that state `i` is lost**: `1` when the model gives state `i` probability
`0`, and `0` otherwise. Its expected value after `k` generations is the probability that state
`i` has been lost by generation `k`. -/
noncomputable def lostAt (i : Fin n) (q : Fin n → ℝ) : ℝ := if q i = 0 then 1 else 0

/-- An empirical vector gives state `i` probability `0` exactly when no draw names `i`. -/
theorem sampledMessage_eq_zero_iff (hm : 0 < m) (z : Fin m → Fin n) (i : Fin n) :
    sampledMessage z i = 0 ↔ ∀ j, z j ≠ i := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsum : (∑ j, if z j = i then (1 : ℝ) else 0) = 0 ↔ ∀ j, z j ≠ i := by
    rw [sum_eq_zero_iff_of_nonneg fun j _ => by positivity]
    simp only [mem_univ, ite_eq_right_iff, one_ne_zero, imp_false, true_implies, ne_eq]
  rw [sampledMessage, div_eq_zero_iff, or_iff_left hmR, hsum]

/-- The lost indicator of an empirical vector is the product of one indicator per draw. -/
theorem lostAt_sampledMessage (hm : 0 < m) (z : Fin m → Fin n) (i : Fin n) :
    lostAt i (sampledMessage z) = ∏ j, (if z j = i then (0 : ℝ) else 1) := by
  classical
  by_cases h : ∀ j, z j ≠ i
  · have hz : sampledMessage z i = 0 := (sampledMessage_eq_zero_iff hm z i).2 h
    rw [lostAt, ite_eq_left hz]
    exact (prod_eq_one fun j _ => ite_eq_right (h j)).symm
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hz : sampledMessage z i ≠ 0 := fun h0 => (sampledMessage_eq_zero_iff hm z i).1 h0 j hj
    rw [lostAt, ite_eq_right hz]
    rw [eq_comm]
    exact prod_eq_zero (mem_univ j) (ite_eq_left hj)

/-- **One generation loses state `i` with probability `(1 - pᵢ)^M`** (Section 4.1). Each of the
`M` independent draws misses `i` with probability `1 - pᵢ`. The formula is larger for smaller
`pᵢ`, so a rare state is more likely to be lost in one generation. -/
theorem retrainStep_lostAt {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m) (i : Fin n) :
    retrainStep m (lostAt i) p = (1 - p i) ^ m := by
  classical
  have hmiss : ∑ k, p k * (if k = i then (0 : ℝ) else 1) = 1 - p i := by
    have hsplit : ∀ k, p k * (if k = i then (0 : ℝ) else 1) =
        p k - if k = i then p k else 0 := fun k => by split_ifs <;> ring
    simp only [hsplit, sum_sub_distrib, hp, sum_ite_eq', mem_univ, ↓reduceIte]
  have hprod : ∀ z : Fin m → Fin n, sampleWeight p z * lostAt i (sampledMessage z) =
      ∏ j, (p (z j) * if z j = i then (0 : ℝ) else 1) := fun z => by
    rw [lostAt_sampledMessage hm, sampleWeight, ← prod_mul_distrib]
  simp only [retrainStep, hprod]
  rw [← Fintype.prod_sum (fun _ k => p k * if k = i then (0 : ℝ) else 1), hmiss, prod_const,
    card_univ, Fintype.card_fin]

/-- **A lost state stays lost.** If the model gives state `i` probability `0`, no draw names
`i`, so the refitted model gives it probability `0` too. -/
theorem retrainStep_lostAt_of_lost {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m)
    {i : Fin n} (hi : p i = 0) : retrainStep m (lostAt i) p = 1 := by
  rw [retrainStep_lostAt hp hm i, hi, sub_zero, one_pow]

/-- **At the threshold a state usually survives** (Section 4.1). With two states, two draws and
the fair model, state `0` has probability `1/M = 1/2`. Its expected count is `1`, and it is lost
in one generation only with probability `1/4`. The paper says such a state is in practice lost. -/
theorem threshold_state_survives :
    retrainStep 2 (fun q => (2 : ℝ) * q 0) fairPair = 1 ∧
      retrainStep 2 (lostAt 0) fairPair = 1 / 4 := by
  have hp : ∑ i, fairPair i = 1 := fairPair_isProbabilityVector.2
  have h0 : fairPair 0 = 1 / 2 := rfl
  refine ⟨?_, ?_⟩
  · have h := expected_count_at_threshold (m := 2) hp (by norm_num) (i := 0)
      (by rw [h0]; norm_num)
    exact_mod_cast h
  · rw [retrainStep_lostAt hp (by norm_num) 0, h0]
    norm_num

/-! ### Eventual loss of a state -/

/-- The expected value of a constant observable is the constant. -/
theorem retrainExpect_const (k : ℕ) (c : ℝ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m) :
    retrainExpect m k (fun _ => c) p = c := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [retrainExpect_succ]
    simp only [fun z => ih (sum_sampledMessage hm z), ← sum_mul, sum_sampleWeight hp, one_mul]

/-- On a delta function, exactly one of "state `i` is lost" and "fixed at `i`" holds. On any
probability vector the defect `1 - lost - fixed` therefore lies between `0` and the indicator of
not being a delta function. -/
theorem lostAt_fixedAt_defect {q : Fin n → ℝ} (hq : IsProbabilityVector q) (i : Fin n) :
    0 ≤ 1 - lostAt i q - fixedAt i q ∧ 1 - lostAt i q - fixedAt i q ≤ notFixed q := by
  by_cases hfix : IsPointMass q
  · obtain ⟨j, hj⟩ := hfix
    have hnf : notFixed q = 0 := notFixed_of_isPointMass ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij
      have hne : q i ≠ 0 := by rw [hj]; exact one_ne_zero
      simp [lostAt, fixedAt, hj, hnf]
    · have h0 : q i = 0 := eq_zero_of_share_eq_one hq hj hij
      simp [lostAt, fixedAt, h0, hnf]
  · have hnf : notFixed q = 1 := notFixed_of_not_isPointMass hfix
    have hne : q i ≠ 1 := fun h => hfix ⟨i, h⟩
    rw [hnf]
    unfold lostAt fixedAt
    split_ifs <;> norm_num

/-- **The probability of losing a state, at every generation**:
`|P(p_k(i) = 0) - (1 - p₀(i))| ≤ 2 P(p_k is not a point mass)`. -/
theorem abs_retrain_lostAt_sub_le (hm : 0 < m) (k : ℕ) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) (i : Fin n) :
    |retrainExpect m k (lostAt i) p - (1 - p i)| ≤ 2 * retrainExpect m k notFixed p := by
  set d : (Fin n → ℝ) → ℝ := fun q => 1 - lostAt i q - fixedAt i q
  have hd : retrainExpect m k d p =
      1 - retrainExpect m k (lostAt i) p - retrainExpect m k (fixedAt i) p := by
    have hsplit : (fun q => (1 : ℝ) + (-1 * lostAt i q + -1 * fixedAt i q)) = d := by
      funext q; simp only [d]; ring
    rw [← hsplit, retrainExpect_add, retrainExpect_add, retrainExpect_const_mul,
      retrainExpect_const_mul, retrainExpect_const k 1 hp.2 hm]
    ring
  have hlow := retrainExpect_mono hm k (f := fun _ => 0) (g := d)
    (fun q hq => (lostAt_fixedAt_defect hq i).1) hp
  have hhigh := retrainExpect_mono hm k (f := d) (g := notFixed)
    (fun q hq => (lostAt_fixedAt_defect hq i).2) hp
  rw [retrainExpect_const k 0 hp.2 hm] at hlow
  have hfix := abs_le.1 (abs_retrain_fixedAt_sub_le_notFixed hm k hp i)
  rw [abs_le]
  constructor <;> linarith [hfix.1, hfix.2]

/-- **State `i` is eventually lost with probability `1 - p₀(i)`** (Section 4.1):
`P(p_k(i) = 0) → 1 - p₀(i)` as `k → ∞`, for `M ≥ 2`. The paper states this as "the probability
of losing information is equal to `1 - q`". -/
theorem tendsto_retrain_lostAt (hm : 2 ≤ m) {p : Fin n → ℝ} (hp : IsProbabilityVector p)
    (i : Fin n) : Tendsto (fun k => retrainExpect m k (lostAt i) p) atTop (𝓝 (1 - p i)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun k => 2 * retrainExpect m k notFixed p) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_retrain_notFixed hm hp).const_mul 2
  exact squeeze_zero (fun k => norm_nonneg _)
    (fun k => abs_retrain_lostAt_sub_le (by omega) k hp i) h2

/-! ### The absorbing states are the delta functions -/

open scoped Classical in
/-- **The indicator of the model `q`**: `1` at `q` and `0` elsewhere. -/
noncomputable def stayAt (q : Fin n → ℝ) (q' : Fin n → ℝ) : ℝ := if q' = q then 1 else 0

/-- A model `q` is **absorbing** for the chain with `M` draws when one generation returns `q`
with probability `1`. -/
def IsAbsorbing (m : ℕ) (q : Fin n → ℝ) : Prop := retrainStep m (stayAt q) q = 1

/-- **A delta function is absorbing** (Section 4.1): it samples only its state, and the exact
fit returns it. -/
theorem isAbsorbing_pointMass (hm : 0 < m) (i : Fin n) :
    IsAbsorbing m (Pi.single i (1 : ℝ)) := by
  rw [IsAbsorbing, retrainStep_pointMass hm, stayAt, ite_eq_left rfl]

/-- **Only delta functions are absorbing** (Section 4.1, Appendix A.1). Let the probability
vector `q` not be a point mass and take a state `i` with `qᵢ > 0`. The constant sample on `i` has
probability `qᵢ^M > 0` and refits to the delta function at `i`, which differs from `q`. So one
generation leaves `q` with positive probability. -/
theorem not_isAbsorbing (hm : 0 < m) {q : Fin n → ℝ} (hq : IsProbabilityVector q)
    (hfix : ¬ IsPointMass q) : ¬ IsAbsorbing m q := by
  classical
  have hex : ∃ i, 0 < q i := by
    by_contra h
    push Not at h
    have hzero : ∑ i, q i = 0 := sum_eq_zero fun i _ => le_antisymm (h i) (hq.1 i)
    rw [hq.2] at hzero
    exact one_ne_zero hzero
  obtain ⟨i, hi⟩ := hex
  have hne : q i ≠ 1 := fun h => hfix ⟨i, h⟩
  set c : Fin m → Fin n := fun _ => i
  have hstay : stayAt q (sampledMessage c) = 0 := by
    rw [stayAt, ite_eq_right]
    intro h
    apply hne
    rw [← h, sampledMessage_const hm i, Pi.single_eq_same]
  have hc : 0 < sampleWeight q c := by
    simp only [sampleWeight, c]
    exact prod_pos fun _ _ => hi
  have hle : ∀ z : Fin m → Fin n,
      sampleWeight q z * stayAt q (sampledMessage z) ≤ sampleWeight q z := by
    intro z
    have h01 : stayAt q (sampledMessage z) ≤ 1 := by unfold stayAt; split_ifs <;> norm_num
    exact mul_le_of_le_one_right (sampleWeight_nonneg hq.1 z) h01
  have hlt : retrainStep m (stayAt q) q < 1 := by
    rw [retrainStep, ← sum_sampleWeight (b := m) hq.2]
    refine sum_lt_sum (fun z _ => hle z) ⟨c, mem_univ c, ?_⟩
    rw [hstay, mul_zero]
    exact hc
  exact hlt.ne

/-- **The absorbing probability vectors are exactly the delta functions.** -/
theorem isAbsorbing_iff (hm : 0 < m) {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    IsAbsorbing m q ↔ IsPointMass q := by
  refine ⟨fun h => by_contra fun hfix => not_isAbsorbing hm hq hfix h, ?_⟩
  rintro ⟨i, hi⟩
  rw [IsPointMass.eq_single hq hi]
  exact isAbsorbing_pointMass hm i

/-! ### The conclusion of Section 4.1 -/

/-- **Discrete model collapse** (Section 4.1 of Shumailov et al.). For `M ≥ 2` draws per
generation and every start `p₀`:
* the probability that the model is not a delta function tends to `0`;
* the probability that it is the delta function at `i` tends to `p₀(i)`;
* the probability that state `i` has been lost tends to `1 - p₀(i)`.

We state limits of probabilities at finite generations. We build no measure on infinite paths,
so "with probability `1`" appears as "with probability tending to `1`". A delta function never
moves (`isAbsorbing_pointMass`), and a lost state stays lost (`retrainStep_lostAt_of_lost`), so
informally each event is permanent once it occurs; we do not state monotonicity in `k` here. -/
theorem discrete_model_collapse (hm : 2 ≤ m) {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    Tendsto (fun k => retrainExpect m k notFixed p) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k => retrainExpect m k (fixedAt i) p) atTop (𝓝 (p i))) ∧
      (∀ i, Tendsto (fun k => retrainExpect m k (lostAt i) p) atTop (𝓝 (1 - p i))) :=
  ⟨tendsto_retrain_notFixed hm hp, tendsto_retrain_fixedAt hm hp,
    tendsto_retrain_lostAt hm hp⟩

/-! ### The exact fit is a maximum likelihood fit -/

/-- **The rescaled Gini-Simpson index is unbiased**: `E[M/(M-1) GS(p̂)] = GS(p)` for `M ≥ 2`.
The plain index `GS(p̂)` is the maximum likelihood estimate of the total variance
`∑ pᵢ(1 - pᵢ)` of a one-hot draw (`giniSimpson_eq_sum`), and it is biased by the factor
`1 - 1/M`, as the maximum likelihood variance of Section 4.2 is. -/
theorem retrain_unbiased_giniSimpson {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 2 ≤ m) :
    retrainStep m (fun q => (m / (m - 1) : ℝ) * giniSimpson q) p = giniSimpson p := by
  have hm0 : 0 < m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hmz : (m : ℝ) ≠ 0 := by linarith
  have h := retrainExpect_const_mul (m := m) 1 (m / (m - 1) : ℝ) giniSimpson p
  simp only [retrainExpect, Function.iterate_one] at h
  rw [h, retrain_giniSimpson hp hm0]
  field_simp

/-! ### Sanity checks -/

/-- **Sanity check**: the hypotheses of `discrete_model_collapse`, `tendsto_retrain_lostAt` and
`not_isAbsorbing` hold in a non-degenerate case: two draws and the fair model on two states,
which is not a point mass. -/
theorem discrete_hypotheses :
    IsProbabilityVector fairPair ∧ ¬ IsPointMass fairPair ∧
      ¬ IsAbsorbing 2 fairPair := by
  have hnp : ¬ IsPointMass fairPair := by
    rintro ⟨i, hi⟩
    fin_cases i <;> simp [fairPair] at hi
  exact ⟨fairPair_isProbabilityVector, hnp,
    not_isAbsorbing (by norm_num) fairPair_isProbabilityVector hnp⟩

end LeanInterp.ModelCollapse
