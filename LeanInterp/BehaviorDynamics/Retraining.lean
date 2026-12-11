import LeanInterp.Homogenization.PopulationsDrift
import LeanInterp.Homogenization.PopulationsVariance
import LeanInterp.Homogenization.Binary

/-!
# Retraining on a model's own samples homogenizes at an exact rate

A model over `n` names is a probability vector `p`. One round of **retraining** draws `m`
independent names from `p` and refits the model to their empirical frequencies `p̂`. Repeating
the round gives a Markov chain `p₀, p₁, p₂, …` on probability vectors. This is the Wright-Fisher
model of population genetics, read as a model trained on its own outputs.

We measure diversity by the **Gini-Simpson index** `GS(p) = 1 - ∑ᵢ pᵢ²`, the chance that two
independent draws differ (Appendix B.9.1 of the Homogenization paper, `giniSimpson`).

* One round keeps every share on average, `E[p̂ᵢ] = pᵢ`, and has second moment
  `E[p̂ᵢ²] = pᵢ² (1 - 1/m) + pᵢ / m` (`retrain_mean`, `retrain_second_moment`).
* Hence one round multiplies the expected Gini-Simpson index by `1 - 1/m`
  (`retrain_giniSimpson`), and `k` rounds multiply it by `(1 - 1/m)^k`
  (`retrain_giniSimpson_iterate`). The expected diversity tends to `0`
  (`tendsto_retrain_giniSimpson`).
* The shares form a martingale: `E[p_{k+1} | p_k] = p_k` (`retrainStep_share`), so
  `E[p_k,ᵢ] = p₀,ᵢ` (`retrain_share_iterate`).
* Read through the Homogenization paper: under the one-hot name axes, `n E[∂²]` of the model
  decays at the rate `(1 - 1/m)^k` (`retrain_meanSqDeviance_iterate`). With two names and one
  binary axis, the expected deviance `2μ(1 - μ)` of Appendix B.3.1 decays at the same rate
  (`retrain_expectedDeviance_iterate`).

The absorption results, where the chain fixes on one name, are in `RetrainingFixation.lean`.

## How the chain is encoded

We do not build a measure on paths. One round acts on an observable `f` of the model by
`(Q f)(p) = ∑_z P(z | p) f(p̂_z)`, a finite sum over the sample sequences `z : Fin m → Fin n`
with the product weights `sampleWeight p z = ∏ⱼ p(zⱼ)` (`retrainStep`). This is the expected
value of `f` after one round. The `k`-fold iterate `Q^k f` is the expected value of `f` after `k`
rounds (`retrainExpect`). The Markov property is built into this definition: round `k + 1` is
one round followed by `k` rounds from the refitted model. An **observable** is any real function
of the model, such as `GS` or one share. The sample weights and the empirical frequencies come
from the sampled channel of Appendix B.9.4 of the Homogenization paper. There the empirical
frequency vector `sampledMessage z` is a message between agents; here it is the refitted model
`p̂_z`, the share of each name among the `m` draws of `z`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Filter Topology LeanInterp.Homogenization

variable {n m : ℕ}

/-! ### One round as a Markov operator -/

/-- **One round of retraining**, acting on an observable `f` of the model. Draw `m` names
independently from `p`, refit to their empirical frequencies `p̂_z`, and average `f(p̂_z)`
over the samples: `(Q f)(p) = ∑_z ∏ⱼ p(zⱼ) · f(p̂_z)`. This is `E[f(p₁) | p₀ = p]`. -/
noncomputable def retrainStep (m : ℕ) (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ z : Fin m → Fin n, sampleWeight p z * f (sampledMessage z)

/-- **The expected value of `f` after `k` rounds of retraining** from the model `p`:
`E[f(p_k) | p₀ = p]`. The chain is Markov, so this is the `k`-fold iterate of one round. -/
noncomputable def retrainExpect (m k : ℕ) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  (retrainStep m)^[k] f

/-- After no rounds the expected value is the value at the start. -/
@[simp] theorem retrainExpect_zero (f : (Fin n → ℝ) → ℝ) : retrainExpect m 0 f = f := rfl

/-- **The Markov property, by definition.** Round `k + 1` is one round, then `k` more rounds
from the refitted model: `E[f(p_{k+1}) | p₀ = p] = ∑_z P(z | p) E[f(p_k) | p₀ = p̂_z]`. -/
theorem retrainExpect_succ (k : ℕ) (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) :
    retrainExpect m (k + 1) f p =
      ∑ z : Fin m → Fin n, sampleWeight p z * retrainExpect m k f (sampledMessage z) := by
  rw [retrainExpect, Function.iterate_succ_apply']
  rfl

/-- **Round `k + 1` is round `k` of the one-round observable**: `Q^{k+1} f = Q^k (Q f)`. -/
theorem retrainExpect_succ' (k : ℕ) (f : (Fin n → ℝ) → ℝ) :
    retrainExpect m (k + 1) f = retrainExpect m k (retrainStep m f) :=
  Function.iterate_succ_apply _ _ _

/-! ### The empirical frequencies form a probability vector -/

/-- The empirical frequencies of a sample are nonnegative. -/
theorem sampledMessage_nonneg (z : Fin m → Fin n) (i : Fin n) : 0 ≤ sampledMessage z i := by
  unfold sampledMessage
  positivity

/-- The empirical frequencies of a nonempty sample add up to `1`: each draw names exactly one
name. -/
theorem sum_sampledMessage (hm : 0 < m) (z : Fin m → Fin n) : ∑ i, sampledMessage z i = 1 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcount : ∑ i, ∑ j, (if z j = i then (1 : ℝ) else 0) = m := by
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  simp only [sampledMessage, ← sum_div, hcount, div_self hmR]

/-- **The refitted model is a probability vector**, whatever the sample. -/
theorem sampledMessage_isProbabilityVector (hm : 0 < m) (z : Fin m → Fin n) :
    IsProbabilityVector (sampledMessage z) :=
  ⟨sampledMessage_nonneg z, sum_sampledMessage hm z⟩

/-- The sample weights of a model with nonnegative shares are nonnegative. -/
theorem sampleWeight_nonneg {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (z : Fin m → Fin n) :
    0 ≤ sampleWeight p z :=
  prod_nonneg fun j _ => hp (z j)

/-! ### Linearity and monotonicity of the expected value -/

/-- The expected value after `k` rounds is additive in the observable. -/
theorem retrainExpect_add (k : ℕ) (f g : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) :
    retrainExpect m k (fun q => f q + g q) p = retrainExpect m k f p + retrainExpect m k g p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [retrainExpect_succ, ih, mul_add, sum_add_distrib]

/-- The expected value after `k` rounds passes through a constant factor. -/
theorem retrainExpect_const_mul (k : ℕ) (c : ℝ) (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) :
    retrainExpect m k (fun q => c * f q) p = c * retrainExpect m k f p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [retrainExpect_succ, ih, mul_sum]
    exact sum_congr rfl fun z _ => by ring

/-- **Only the values on probability vectors matter.** Two observables that agree on every
probability vector have the same expected value after `k` rounds, from any start that is a
probability vector. Every refitted model is one (`sampledMessage_isProbabilityVector`). -/
theorem retrainExpect_congr (hm : 0 < m) (k : ℕ) {f g : (Fin n → ℝ) → ℝ}
    (hfg : ∀ q, IsProbabilityVector q → f q = g q) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) : retrainExpect m k f p = retrainExpect m k g p := by
  induction k generalizing p with
  | zero => exact hfg p hp
  | succ k ih =>
    simp only [retrainExpect_succ]
    exact sum_congr rfl fun z _ => by rw [ih (sampledMessage_isProbabilityVector hm z)]

/-- **Monotonicity.** If `f ≤ g` on every probability vector, the same holds for their expected
values after `k` rounds from a probability vector. The sample weights are nonnegative there. -/
theorem retrainExpect_mono (hm : 0 < m) (k : ℕ) {f g : (Fin n → ℝ) → ℝ}
    (hfg : ∀ q, IsProbabilityVector q → f q ≤ g q) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) : retrainExpect m k f p ≤ retrainExpect m k g p := by
  induction k generalizing p with
  | zero => exact hfg p hp
  | succ k ih =>
    simp only [retrainExpect_succ]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (ih (sampledMessage_isProbabilityVector hm z)) (sampleWeight_nonneg hp.1 z)

/-! ### One round -/

/-- **One round keeps every share on average**: `E[p̂ᵢ] = pᵢ`. This is the unbiasedness of the
sampled channel (`sampled_mean`). -/
theorem retrain_mean {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m) (i : Fin n) :
    retrainStep m (fun q => q i) p = p i :=
  sampled_mean hp hm i

/-- **The variance of one share**: `E[(p̂ᵢ - pᵢ)²] = pᵢ (1 - pᵢ) / m`. A share is the mean of
`m` independent indicators of name `i`, each with variance `pᵢ (1 - pᵢ)`. -/
theorem retrain_variance {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m) (i : Fin n) :
    retrainStep m (fun q => (q i - p i) ^ 2) p = p i * (1 - p i) / m := by
  -- Plan: `p̂ᵢ - pᵢ = (1/m) ∑ⱼ g(zⱼ)` with the centred indicator `g`. The draws are
  -- independent, so the mean square of the sum is `m` times that of one draw.
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set g : Fin n → ℝ := fun k => (if k = i then 1 else 0) - p i
  have hcenter : ∑ k, p k * g k = 0 := by
    simp only [g, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
      mem_univ, ↓reduceIte, ← sum_mul, hp, one_mul, sub_self]
  have hvar : ∑ k, p k * g k ^ 2 = p i * (1 - p i) := by
    have : ∀ k, p k * g k ^ 2 = (if k = i then p k * (1 - 2 * p i) else 0) + p k * p i ^ 2 :=
      fun k => by simp only [g]; split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul, hp]
    ring
  have hmsg : ∀ z : Fin m → Fin n, sampledMessage z i - p i = (∑ j, g (z j)) / m := fun z => by
    simp only [g, sampledMessage, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  simp only [retrainStep, hmsg, div_pow, mul_div_assoc', ← sum_div,
    sampleWeight_sq_sum hp g hcenter, hvar]
  field_simp

/-- **The second moment of one share**: `E[p̂ᵢ²] = pᵢ² (1 - 1/m) + pᵢ / m`. -/
theorem retrain_second_moment {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m) (i : Fin n) :
    retrainStep m (fun q => q i ^ 2) p = p i ^ 2 * (1 - 1 / m) + p i / m := by
  -- Plan: `x² = (x - pᵢ)² + (2 pᵢ x - pᵢ²)`. The first part has mean `pᵢ(1 - pᵢ)/m`
  -- (`retrain_variance`), the second has mean `pᵢ²` because `E[p̂ᵢ] = pᵢ`.
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsplit : ∀ z : Fin m → Fin n, sampleWeight p z * sampledMessage z i ^ 2 =
      sampleWeight p z * (sampledMessage z i - p i) ^ 2 +
        sampleWeight p z * (2 * p i * sampledMessage z i - p i ^ 2) := fun z => by ring
  have hlin : retrainStep m (fun q => 2 * p i * q i - p i ^ 2) p = p i ^ 2 := by
    have hmean := retrain_mean hp hm i
    have htotal := sum_sampleWeight (b := m) hp
    simp only [retrainStep] at hmean ⊢
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, htotal, one_mul]
    simp only [mul_left_comm (sampleWeight p _), ← mul_sum, hmean]
    ring
  simp only [retrainStep] at hlin ⊢
  have hvar : ∑ z : Fin m → Fin n, sampleWeight p z * (sampledMessage z i - p i) ^ 2 =
      p i * (1 - p i) / m := retrain_variance hp hm i
  rw [sum_congr rfl fun z _ => hsplit z, sum_add_distrib, hlin, hvar]
  field_simp
  ring

/-- **One round multiplies the expected Gini-Simpson index by `1 - 1/m`**:
`E[GS(p̂)] = (1 - 1/m) GS(p)`. -/
theorem retrain_giniSimpson {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m) :
    retrainStep m giniSimpson p = (1 - 1 / m) * giniSimpson p := by
  -- Plan: `GS(p̂) = 1 - ∑ᵢ p̂ᵢ²`. Take the mean term by term with `retrain_second_moment`.
  have htotal := sum_sampleWeight (b := m) hp
  have hsq : ∀ i, ∑ z : Fin m → Fin n, sampleWeight p z * sampledMessage z i ^ 2 =
      p i ^ 2 * (1 - 1 / m) + p i / m := retrain_second_moment hp hm
  have hswap : ∑ z : Fin m → Fin n, sampleWeight p z * ∑ i, sampledMessage z i ^ 2 =
      ∑ i, ∑ z : Fin m → Fin n, sampleWeight p z * sampledMessage z i ^ 2 := by
    simp only [mul_sum]
    exact sum_comm
  have hsplit : ∀ z : Fin m → Fin n, sampleWeight p z * giniSimpson (sampledMessage z) =
      sampleWeight p z - sampleWeight p z * ∑ i, sampledMessage z i ^ 2 := fun z => by
    rw [giniSimpson, mul_sub, mul_one]
  have hmoments :
      ∑ i, (p i ^ 2 * (1 - 1 / m) + p i / m) = (1 - 1 / m) * ∑ i, p i ^ 2 + 1 / m := by
    rw [sum_add_distrib, ← sum_mul, ← sum_div, hp]
    ring
  rw [retrainStep, sum_congr rfl fun z _ => hsplit z, sum_sub_distrib, htotal, hswap,
    sum_congr rfl fun i _ => hsq i, hmoments, giniSimpson]
  ring

/-! ### `k` rounds -/

/-- **`k` rounds multiply the expected Gini-Simpson index by `(1 - 1/m)^k`**:
`E[GS(p_k)] = (1 - 1/m)^k GS(p₀)`. The start only needs total mass `1`. -/
theorem retrain_giniSimpson_iterate (hm : 0 < m) (k : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    retrainExpect m k giniSimpson p = (1 - 1 / m) ^ k * giniSimpson p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [retrainExpect_succ]
    simp only [fun z => ih (sum_sampledMessage hm z)]
    simp only [mul_left_comm (sampleWeight p _), ← mul_sum]
    change (1 - 1 / m) ^ k * retrainStep m giniSimpson p = _
    rw [retrain_giniSimpson hp hm]
    ring

/-- **The expected diversity tends to `0`**: `E[GS(p_k)] → 0` as
`k → ∞`. -/
theorem tendsto_retrain_giniSimpson (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    Tendsto (fun k => retrainExpect m k giniSimpson p) atTop (𝓝 0) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hm1
  have hr1 : 1 - 1 / (m : ℝ) < 1 := by
    have : 0 < 1 / (m : ℝ) := by positivity
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (giniSimpson p)
  rw [zero_mul] at hlim
  exact hlim.congr fun k => (retrain_giniSimpson_iterate hm k hp).symm

/-! ### The shares form a martingale -/

/-- **The martingale step**: `E[p_{k+1},ᵢ | p_k] = p_k,ᵢ`. This restates `retrain_mean` with
`p` read as the current model `p_k`: one round from any model keeps each share on average. -/
theorem retrainStep_share {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m) (i : Fin n) :
    retrainStep m (fun q => q i) p = p i :=
  retrain_mean hp hm i

/-- **Every share keeps its mean for ever**: `E[p_k,ᵢ] = p₀,ᵢ`. -/
theorem retrain_share_iterate (hm : 0 < m) (k : ℕ) {p : Fin n → ℝ} (hp : ∑ i, p i = 1)
    (i : Fin n) : retrainExpect m k (fun q => q i) p = p i := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [retrainExpect_succ]
    simp only [fun z => ih (sum_sampledMessage hm z)]
    exact retrainStep_share hp hm i

/-! ### The link to the deviance of the Homogenization paper

The Homogenization paper scores each response on behavior axes. The **deviance** `∂` of a
response is the root mean square distance of its scores from the default behavior, the mean
score (Eq. 11). `E[∂]` and `E[∂²]` average it over the model's responses (Eqs. 13 and B.29). We
read a model `q` on names as a response distribution, so these become observables of the chain.
-/

/-- **The name axes**: on the set of `n` names, name `y` scores `1` on axis `y` and `0` on the
others. It is the one-hot characterization of a choice of name (Appendix B.9.1). -/
noncomputable def nameAxes (n : ℕ) : BehaviorCharacterization (Fin n) n where
  score y := Pi.single y 1
  score_mem y i := by
    by_cases h : i = y
    · subst h; simp
    · simp [h]

/-- The name axes are one-hot. -/
theorem nameAxes_isOneHot : IsOneHot (nameAxes n) := fun y => ⟨y, rfl⟩

/-- **The default behavior of a model under the name axes is the model itself.** -/
theorem defaultBehavior_nameAxes {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    defaultBehavior hp.toPMF (nameAxes n) = p := by
  funext i
  simp only [defaultBehavior, expectation_eq_sum, nameAxes, hp.toPMF_toReal]
  simp [Pi.single_apply]

/-- **`n` times the mean squared deviance of a model, as an observable of the chain.** On a
probability vector `q` it is `n E[∂²]`, the mean squared deviance of `q` under the name axes
(Eq. B.29) scaled by the number of names. Elsewhere it is `0`; the chain never visits such
points. -/
noncomputable def scaledMeanSqDeviance (q : Fin n → ℝ) : ℝ := by
  classical
  exact if hq : IsProbabilityVector q then n * meanSqDeviance hq.toPMF (nameAxes n) else 0

/-- On a probability vector, `n E[∂²]` under the name axes is the Gini-Simpson index (Eq. B.30
with `IsOneHot.meanSqDeviance_eq`). -/
theorem scaledMeanSqDeviance_eq (hn : 0 < n) {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    scaledMeanSqDeviance q = giniSimpson q := by
  rw [scaledMeanSqDeviance, dite_eq_left hq, nameAxes_isOneHot.meanSqDeviance_eq _ hn,
    defaultBehavior_nameAxes hq]

/-- **Retraining shrinks the mean squared deviance at the exact rate** (`n` names):
`E[n E[∂²](p_k)] = (1 - 1/m)^k · n E[∂²](p₀)`. The inner `E[∂²]` is the Homogenization paper's
mean squared deviance of the model `p_k`; the outer `E` is over the retraining chain. -/
theorem retrain_meanSqDeviance_iterate (hn : 0 < n) (hm : 0 < m) (k : ℕ) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) :
    retrainExpect m k scaledMeanSqDeviance p = (1 - 1 / m) ^ k * scaledMeanSqDeviance p := by
  rw [retrainExpect_congr hm k (fun q hq => scaledMeanSqDeviance_eq hn hq) hp,
    retrain_giniSimpson_iterate hm k hp.2, scaledMeanSqDeviance_eq hn hp]

/-- **The first-name axis** on two names: name `0` scores `1`, name `1` scores `0`. It is a
binary axis whose default behavior `μ` is the share of name `0`. -/
noncomputable def firstNameAxis : BehaviorCharacterization (Fin 2) 1 where
  score y _ := if y = 0 then 1 else 0
  score_mem y _ := by split_ifs <;> simp

/-- The first-name axis is binary. -/
theorem firstNameAxis_isBinary : IsBinaryAxis firstNameAxis := fun y => by
  simp only [firstNameAxis]
  split_ifs <;> simp

/-- **The expected deviance of a two-name model as an observable of the chain.** On a
probability vector `q` it is `E[∂]` of `q` under the first-name axis (Eq. 13). Elsewhere it is
`0`. -/
noncomputable def binaryExpectedDeviance (q : Fin 2 → ℝ) : ℝ := by
  classical
  exact if hq : IsProbabilityVector q then expectedDeviance hq.toPMF firstNameAxis else 0

/-- On a two-name probability vector, the expected deviance of the first-name axis is
`2μ(1 - μ)` (Appendix B.3.1, `expectedDeviance_binary`), which is the Gini-Simpson index. -/
theorem binaryExpectedDeviance_eq {q : Fin 2 → ℝ} (hq : IsProbabilityVector q) :
    binaryExpectedDeviance q = giniSimpson q := by
  have hμ : defaultBehavior hq.toPMF firstNameAxis 0 = q 0 := by
    simp [defaultBehavior, expectation_eq_sum, firstNameAxis, hq.toPMF_toReal]
  have hq1 : q 1 = 1 - q 0 := by
    have := hq.2
    rw [Fin.sum_univ_two] at this
    linarith
  rw [binaryExpectedDeviance, dite_eq_left hq,
    expectedDeviance_binary _ _ firstNameAxis_isBinary, hμ, giniSimpson, Fin.sum_univ_two, hq1]
  ring

/-- **Retraining shrinks the binary expected deviance at the exact rate** (binary
axis): `E[E[∂](p_k)] = (1 - 1/m)^k · 2μ₀(1 - μ₀)`, where `μ₀` is the start share of name `0`. -/
theorem retrain_expectedDeviance_iterate (hm : 0 < m) (k : ℕ) {p : Fin 2 → ℝ}
    (hp : IsProbabilityVector p) :
    retrainExpect m k binaryExpectedDeviance p = (1 - 1 / m) ^ k * (2 * p 0 * (1 - p 0)) := by
  have hp1 : p 1 = 1 - p 0 := by
    have := hp.2
    rw [Fin.sum_univ_two] at this
    linarith
  rw [retrainExpect_congr hm k (fun q hq => binaryExpectedDeviance_eq hq) hp,
    retrain_giniSimpson_iterate hm k hp.2, giniSimpson, Fin.sum_univ_two, hp1]
  ring

/-! ### Sanity checks -/

/-- The fair two-name model `(1/2, 1/2)`. -/
noncomputable def fairPair : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- The fair two-name model is a probability vector. -/
theorem fairPair_isProbabilityVector : IsProbabilityVector fairPair :=
  ⟨fun i => by fin_cases i <;> norm_num [fairPair], by norm_num [fairPair, Fin.sum_univ_two]⟩

/-- **Sanity check** (`m = 2`, fair pair): the start has `GS = 1/2`, and one round of two
samples gives `E[GS] = 1/4` exactly. Two draws agree with probability `1/2`, and then `GS = 0`;
otherwise `GS = 1/2`. -/
theorem retrain_fairPair :
    giniSimpson fairPair = 1 / 2 ∧ retrainExpect 2 1 giniSimpson fairPair = 1 / 4 := by
  have hGS : giniSimpson fairPair = 1 / 2 := by
    norm_num [giniSimpson, fairPair, Fin.sum_univ_two]
  refine ⟨hGS, ?_⟩
  rw [retrain_giniSimpson_iterate (by norm_num) 1 fairPair_isProbabilityVector.2, hGS]
  norm_num

/-- **Sanity check for the hypotheses** of the results above. It shows they can all hold at
once, so no theorem is vacuous: a non-degenerate start (both names
present, `GS > 0`), a sample size `m = 2 > 0` with a rate `1 - 1/m = 1/2` strictly between `0`
and `1`, and two names. -/
theorem retrain_hypotheses :
    IsProbabilityVector fairPair ∧ 0 < giniSimpson fairPair ∧ (0 : ℕ) < 2 ∧
      (0 : ℝ) < 1 - 1 / (2 : ℕ) ∧ 1 - 1 / ((2 : ℕ) : ℝ) < 1 := by
  refine ⟨fairPair_isProbabilityVector, ?_, by norm_num, by norm_num, by norm_num⟩
  rw [retrain_fairPair.1]
  norm_num

end LeanInterp.BehaviorDynamics
