import LeanInterp.KLChain.IidLaw
import LeanInterp.ModelCollapse.Discrete

/-!
# Bridge: training on its own samples drifts from fresh data by the entropy per generation

Shumailov et al. (Section 4.1, formalized in `ModelCollapse`) train each generation of a model on
`m` samples of the previous generation and fit the empirical frequencies exactly. A model is a
probability vector on `n` symbols. This is the retraining chain of
`BehaviorDynamics/Retraining.lean`: `p₀` is the original model, and the model of generation
`t + 1` is the frequency vector `p̂` of the `t`-th dataset. The chain collapses: with probability
tending to `1` it reaches a **point mass**, a model that puts probability `1` on one symbol
(`ModelCollapse.discrete_model_collapse`).

We ask how fast the stream of datasets departs from fresh data. Under **recursive training** the
`t`-th dataset is `m` draws from the current model. Under **fresh data** every dataset is `m`
draws from `p₀`. In the mixing step of Section 4 this is the weight `γ = 1` on the original
data. Both streams are laws of sequences of datasets, built one dataset at a time, so the chain
rule for KL divergence (`KLChain.klDiv_seqLaw`) applies. With tensorization over the `m` draws
(`DifferentialTreatment.klDiv_iidLaw_of_absCont`), it gives

  `D(recursive ‖ fresh, T generations) = m ∑_{t < T} E[D(p_t ‖ p₀)]`.

The expected probability of each symbol stays at its value under `p₀`
(`BehaviorDynamics.retrain_share_iterate`). So the term `-∑ p_t log p₀` of `D(p_t ‖ p₀)` averages
to `-∑ p₀ log p₀ = H(p₀)`. This gives an exact form for each term:

  `E[D(p_t ‖ p₀)] = H(p₀) - E[H(p_t)]`,

where `H` is Shannon entropy in nats. Each generation's divergence from the original equals the
entropy it has lost on average. The chain reaches a point mass at a geometric rate
(`BehaviorDynamics.retrain_notFixed_le`), and a point mass has entropy `0`. So `E[H(p_t)]`
vanishes geometrically, and the divergence grows by exactly `m H(p₀)` per generation, up to an
error that does not grow with `T`. With the Gini-Simpson index `GS(p) = 1 - ∑ pᵢ²`:

  `m (T H(p₀) - (m² / 2) log n · GS(p₀)) ≤ D(T + 1 generations) ≤ m T H(p₀)`.

The more diverse the original model, the faster recursive training leaves it.

## Main declarations

* `currentModel`, `selfKernel`, `freshKernel`: the two streams of datasets as kernels. In names,
  `selfLaw` is the law `seqLaw (selfKernel p₀)` of the recursive stream and `freshLaw` the law
  of the fresh one.
* `sum_selfLaw_mul`: an average over the recursive stream is an average over the retraining chain.
* `klDiv_selfLaw_freshLaw`: the divergence is `m` times the summed expected per-generation
  divergence.
* `retrainExpect_klDiv_eq`: `E[D(p_t ‖ p₀)] = H(p₀) - E[H(p_t)]`.
* `klDiv_selfLaw_freshLaw_bounds`: the two-sided linear bound.
* `selfLaw_freshLaw_nondegenerate`: a fair coin with two samples per generation.

The full support of `p₀` is a hypothesis we add. It makes every dataset possible under fresh
data, so the divergence is finite.
-/

namespace LeanInterp.Bridges.KLChainModelCollapse

open Finset Real LeanInterp LeanInterp.KLChain LeanInterp.BehaviorDynamics
  LeanInterp.Homogenization

variable {n m : ℕ}

/-! ### The two streams of datasets -/

/-- **The model that generates dataset `t`**, given the datasets `x` of the earlier generations:
the original model `p₀` for the first dataset, and afterwards the empirical frequencies of the
last dataset (`sampledMessage`). A dataset is a sequence of `m` symbols. -/
noncomputable def currentModel (p₀ : Fin n → ℝ) : (t : ℕ) → (Fin t → Fin m → Fin n) → Fin n → ℝ
  | 0, _ => p₀
  | t + 1, x => sampledMessage (x (Fin.last t))

/-- **Recursive training as kernels**: dataset `t` is `m` independent draws from the current
model. `sampleWeight q z` is the probability of the `m` draws `z` from `q`. -/
noncomputable def selfKernel (p₀ : Fin n → ℝ) (t : ℕ) (x : Fin t → Fin m → Fin n)
    (z : Fin m → Fin n) : ℝ :=
  sampleWeight (currentModel p₀ t x) z

/-- **Fresh data as kernels**: every dataset is `m` independent draws from `p₀`, whatever came
before. -/
def freshKernel (p₀ : Fin n → ℝ) (t : ℕ) (_x : Fin t → Fin m → Fin n) (z : Fin m → Fin n) : ℝ :=
  sampleWeight p₀ z

/-- After one more dataset `z`, the current model is the frequency vector of `z`. -/
@[simp] theorem currentModel_snoc (p₀ : Fin n → ℝ) (t : ℕ) (x : Fin t → Fin m → Fin n)
    (z : Fin m → Fin n) :
    currentModel p₀ (t + 1) (Fin.snoc x z : Fin (t + 1) → Fin m → Fin n) = sampledMessage z := by
  simp only [currentModel, Fin.snoc_last]

/-- Every current model is a probability vector, when `p₀` is and each dataset has a name. -/
theorem currentModel_isProbabilityVector (hm : 0 < m) {p₀ : Fin n → ℝ}
    (hp₀ : IsProbabilityVector p₀) :
    ∀ t (x : Fin t → Fin m → Fin n), IsProbabilityVector (currentModel p₀ t x)
  | 0, _ => hp₀
  | _ + 1, _ => sampledMessage_isProbabilityVector hm _

/-- **Averages over the recursive stream are averages over the retraining chain.** For any
observable `f` of the model, the average of `f(p_t)` over the first `t` datasets drawn by
recursive training is `E[f(p_t) | p₀]`, the iterate `retrainExpect` of
`BehaviorDynamics/Retraining.lean`. The two encodings of the chain agree. -/
theorem sum_selfLaw_mul (p₀ : Fin n → ℝ) :
    ∀ (t : ℕ) (f : (Fin n → ℝ) → ℝ), ∑ x : Fin t → Fin m → Fin n,
      seqLaw (selfKernel p₀) t x * f (currentModel p₀ t x) = retrainExpect m t f p₀
  | 0, f => by simp [currentModel]
  | t + 1, f => by
    rw [sum_snoc]
    simp only [seqLaw_snoc, currentModel_snoc, selfKernel, mul_assoc, ← mul_sum]
    rw [retrainExpect_succ']
    exact sum_selfLaw_mul p₀ t (retrainStep m f)

/-! ### The chain rule across generations -/

/-- **Divergence accumulates across generations.** For a probability vector `p₀` of full support
and `m ≥ 1` samples per generation, the KL divergence between the first `T` datasets under
recursive training and under fresh data is `m ∑_{t < T} E[D(p_t ‖ p₀)]`. The chain rule splits
the divergence by generation; tensorization over the `m` draws gives the factor `m`. -/
theorem klDiv_selfLaw_freshLaw (hm : 0 < m) {p₀ : Fin n → ℝ} (hp₀ : IsProbabilityVector p₀)
    (hpos : ∀ i, 0 < p₀ i) (T : ℕ) :
    klDiv (seqLaw (selfKernel (m := m) p₀) T) (seqLaw (freshKernel p₀) T) =
      m * ∑ t ∈ range T, retrainExpect m t (fun q => klDiv q p₀) p₀ := by
  have model := currentModel_isProbabilityVector hm hp₀
  have mass : ∀ t x, ∑ z, selfKernel p₀ t x z = 1 := fun t x =>
    sum_sampleWeight (model t x).2
  have dominated : ∀ t (x : Fin t → Fin m → Fin n), AbsCont (selfKernel p₀ t x)
      (freshKernel p₀ t x) := fun _ _ =>
    absCont_of_ne_zero fun z => (prod_pos fun j _ => hpos (z j) : 0 < sampleWeight p₀ z).ne'
  have perGeneration : ∀ t (x : Fin t → Fin m → Fin n),
      klDiv (selfKernel p₀ t x) (freshKernel p₀ t x) = m * klDiv (currentModel p₀ t x) p₀ :=
    fun t x => DifferentialTreatment.klDiv_iidLaw_of_absCont (model t x).2
      (absCont_of_ne_zero fun i => (hpos i).ne') m
  rw [klDiv_seqLaw mass dominated T, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [perGeneration, mul_left_comm _ (m : ℝ), ← mul_sum]
  rw [sum_selfLaw_mul p₀ t fun q => klDiv q p₀]

/-! ### Each generation's divergence is its lost entropy -/

/-- For `p₀` of full support, `D(q ‖ p₀) = -H(q) - ∑ᵢ qᵢ log p₀ᵢ` for every vector `q`. -/
theorem klDiv_eq_neg_entropy_sub {p₀ : Fin n → ℝ} (hpos : ∀ i, 0 < p₀ i) (q : Fin n → ℝ) :
    klDiv q p₀ = -shannonEntropy q - ∑ i, q i * log (p₀ i) := by
  rw [klDiv, shannonEntropy, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (q i) 0 with hq | hq
  · simp [hq]
  · rw [log_div hq (hpos i).ne', negMulLog]
    ring

/-- The expected value after `k` rounds is linear over finite sums of observables. -/
theorem retrainExpect_sum {ι : Type*} (s : Finset ι) (k : ℕ) (g : ι → (Fin n → ℝ) → ℝ)
    (p : Fin n → ℝ) :
    retrainExpect m k (fun q => ∑ i ∈ s, g i q) p = ∑ i ∈ s, retrainExpect m k (g i) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [retrainExpect_succ, ih, mul_sum]
    exact sum_comm

/-- **The expected divergence from the original is the expected loss of entropy**:
`E[D(p_t ‖ p₀)] = H(p₀) - E[H(p_t)]`. The cross term `∑ᵢ E[p_t,ᵢ] log p₀ᵢ` equals
`∑ᵢ p₀ᵢ log p₀ᵢ` because each share is a martingale (`retrain_share_iterate`). -/
theorem retrainExpect_klDiv_eq (hm : 0 < m) (t : ℕ) {p₀ : Fin n → ℝ}
    (hp₀ : IsProbabilityVector p₀) (hpos : ∀ i, 0 < p₀ i) :
    retrainExpect m t (fun q => klDiv q p₀) p₀ =
      shannonEntropy p₀ - retrainExpect m t shannonEntropy p₀ := by
  have expand : (fun q => klDiv q p₀) =
      fun q => (-1) * shannonEntropy q + ∑ i, (-log (p₀ i)) * q i := funext fun q => by
    rw [klDiv_eq_neg_entropy_sub hpos q, sub_eq_add_neg, ← sum_neg_distrib, neg_one_mul]
    simp only [neg_mul, mul_comm (q _)]
  have entropy : shannonEntropy p₀ = ∑ i, (-log (p₀ i)) * p₀ i :=
    sum_congr rfl fun i _ => by rw [negMulLog]; ring
  rw [expand, retrainExpect_add, retrainExpect_const_mul, retrainExpect_sum]
  simp only [retrainExpect_const_mul, retrain_share_iterate hm t hp₀.2]
  rw [entropy]
  ring

/-! ### Linear growth at rate `m H(p₀)` -/

/-- A probability vector that is not a point mass has entropy at most `log n`, and a point mass
has entropy `0`: `H(q) ≤ log n · notFixed(q)`, where `notFixed q` is `0` on a point mass and `1`
elsewhere. -/
theorem shannonEntropy_le_log_mul_notFixed {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    shannonEntropy q ≤ log n * notFixed q := by
  unfold notFixed
  split_ifs with fixed
  · obtain ⟨j, hj⟩ := fixed
    rw [IsPointMass.eq_single hq hj, mul_zero, shannonEntropy]
    refine (sum_eq_zero fun i _ => ?_).le
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [Pi.single_eq_of_ne hij]
  · simpa using shannonEntropy_le_log_card hq

/-- **The expected entropy vanishes geometrically**: for `m ≥ 2`,
`E[H(p_{k+1})] ≤ log n · (m/2) (1 - 1/m)^k GS(p₀)`. -/
theorem retrainExpect_entropy_le (hm : 2 ≤ m) (k : ℕ) {p₀ : Fin n → ℝ}
    (hp₀ : IsProbabilityVector p₀) :
    retrainExpect m (k + 1) shannonEntropy p₀ ≤
      log n * ((m / 2) * (1 - 1 / m) ^ k * giniSimpson p₀) := by
  have hm0 : 0 < m := by omega
  calc retrainExpect m (k + 1) shannonEntropy p₀
      ≤ retrainExpect m (k + 1) (fun q => log n * notFixed q) p₀ :=
        retrainExpect_mono hm0 _ (fun q hq => shannonEntropy_le_log_mul_notFixed hq) hp₀
    _ = log n * retrainExpect m (k + 1) notFixed p₀ := retrainExpect_const_mul _ _ _ _
    _ ≤ log n * ((m / 2) * (1 - 1 / m) ^ k * giniSimpson p₀) :=
        mul_le_mul_of_nonneg_left (retrain_notFixed_le hm k hp₀) (log_natCast_nonneg n)

/-- The expected entropy is nonnegative. -/
theorem retrainExpect_entropy_nonneg (hm : 0 < m) (k : ℕ) {p₀ : Fin n → ℝ}
    (hp₀ : IsProbabilityVector p₀) : 0 ≤ retrainExpect m k shannonEntropy p₀ := by
  rw [← retrainExpect_const_zero (m := m) k p₀]
  exact retrainExpect_mono hm k (fun q hq => shannonEntropy_nonneg hq) hp₀

/-- `∑_{k < T} (1 - 1/m)^k ≤ m` for `m ≥ 1`. -/
theorem sum_geom_le (hm : 0 < m) (T : ℕ) : ∑ k ∈ range T, (1 - 1 / (m : ℝ)) ^ k ≤ m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ratio_nonneg : (0 : ℝ) ≤ 1 - 1 / m := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hm'
  have ratio_lt : 1 - 1 / (m : ℝ) < 1 := by
    have : (0 : ℝ) < 1 / m := by positivity
    linarith
  have bound := geom_sum_Ico_le_of_lt_one (m := 0) (n := T) ratio_nonneg ratio_lt
  rw [← range_eq_Ico, pow_zero, sub_sub_cancel, one_div_one_div] at bound
  exact bound

/-- **Recursive training leaves fresh data at `m H(p₀)` nats per generation.** For a probability
vector `p₀` of full support and `m ≥ 2` samples per generation, the KL divergence between `T + 1`
generations of recursive training and of fresh data satisfies
`m (T H(p₀) - (m² / 2) log n · GS(p₀)) ≤ D ≤ m T H(p₀)`. The first generation contributes `0`,
because both streams draw it from `p₀`. -/
theorem klDiv_selfLaw_freshLaw_bounds (hm : 2 ≤ m) {p₀ : Fin n → ℝ}
    (hp₀ : IsProbabilityVector p₀) (hpos : ∀ i, 0 < p₀ i) (T : ℕ) :
    m * (T * shannonEntropy p₀ - (m ^ 2 / 2) * log n * giniSimpson p₀) ≤
        klDiv (seqLaw (selfKernel (m := m) p₀) (T + 1)) (seqLaw (freshKernel p₀) (T + 1)) ∧
      klDiv (seqLaw (selfKernel (m := m) p₀) (T + 1)) (seqLaw (freshKernel p₀) (T + 1)) ≤
        m * (T * shannonEntropy p₀) := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have terms : ∀ t, retrainExpect m t (fun q => klDiv q p₀) p₀ =
      shannonEntropy p₀ - retrainExpect m t shannonEntropy p₀ := fun t =>
    retrainExpect_klDiv_eq hm0 t hp₀ hpos
  rw [klDiv_selfLaw_freshLaw hm0 hp₀ hpos, sum_range_succ', terms 0, retrainExpect_zero,
    sub_self, add_zero]
  simp only [terms]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have entropySum_nonneg : 0 ≤ ∑ k ∈ range T, retrainExpect m (k + 1) shannonEntropy p₀ :=
    sum_nonneg fun k _ => retrainExpect_entropy_nonneg hm0 _ hp₀
  have entropySum_le : ∑ k ∈ range T, retrainExpect m (k + 1) shannonEntropy p₀ ≤
      (m ^ 2 / 2) * log n * giniSimpson p₀ := by
    have scale : 0 ≤ log n * (m / 2) * giniSimpson p₀ :=
      mul_nonneg (mul_nonneg (log_natCast_nonneg n) (by positivity)) (giniSimpson_nonneg hp₀)
    calc ∑ k ∈ range T, retrainExpect m (k + 1) shannonEntropy p₀
        ≤ ∑ k ∈ range T, log n * (m / 2) * giniSimpson p₀ * (1 - 1 / (m : ℝ)) ^ k :=
          sum_le_sum fun k _ => (retrainExpect_entropy_le hm k hp₀).trans_eq (by ring)
      _ = log n * (m / 2) * giniSimpson p₀ * ∑ k ∈ range T, (1 - 1 / (m : ℝ)) ^ k := by
          rw [mul_sum]
      _ ≤ log n * (m / 2) * giniSimpson p₀ * m :=
          mul_le_mul_of_nonneg_left (sum_geom_le hm0 T) scale
      _ = (m ^ 2 / 2) * log n * giniSimpson p₀ := by ring
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) hmR
  · exact mul_le_mul_of_nonneg_left (by linarith) hmR

/-! ### Sanity check -/

/-- **Sanity check: the bounds hold with a positive rate and force a positive divergence.** Take
the fair coin `p₀ = (1/2, 1/2)` with `m = 2` samples per generation. It is a probability vector
of full support, its entropy is `log 2 > 0`, and its Gini-Simpson index is `1/2`. The lower bound
then gives a divergence of at least `2 log 2` after three generations. -/
theorem selfLaw_freshLaw_nondegenerate :
    IsProbabilityVector fairPair ∧ (∀ i, 0 < fairPair i) ∧ shannonEntropy fairPair = log 2 ∧
      giniSimpson fairPair = 1 / 2 ∧
      2 * log 2 ≤ klDiv (seqLaw (selfKernel (m := 2) fairPair) 3)
        (seqLaw (freshKernel fairPair) 3) := by
  have entropy : shannonEntropy fairPair = log 2 := by
    simp only [shannonEntropy, fairPair, Fin.sum_univ_two, negMulLog, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_div, log_inv]
    ring
  have gini : giniSimpson fairPair = 1 / 2 := by
    simp only [giniSimpson, fairPair, Fin.sum_univ_two]
    norm_num
  have positive : ∀ i, 0 < fairPair i := fun i => by fin_cases i <;> norm_num [fairPair]
  refine ⟨fairPair_isProbabilityVector, positive, entropy, gini, ?_⟩
  have bound := (klDiv_selfLaw_freshLaw_bounds (le_refl 2) fairPair_isProbabilityVector
    positive 2).1
  rw [entropy, gini] at bound
  norm_num at bound
  linarith

end LeanInterp.Bridges.KLChainModelCollapse
