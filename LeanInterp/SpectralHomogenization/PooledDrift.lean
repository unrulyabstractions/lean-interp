import LeanInterp.SpectralHomogenization.PromptChain

/-!
# The exact pooled drift law

We run the self-consuming chain over prompts of `PromptChain.lean`. Fix a behavior
characterization `B` with `r` axes. The **pooled diversity** `V̄_t` is the mean square deviance
`E[∂²]` of the pooled law `p̄_t = ∑ₓ π(x) p_t(x)`. The diversity at one prompt is `V_t(x)`.

The design's target S3(b) says that one round lowers the pooled diversity by an exact amount:

  `E[V̄_{t+1} | p_t] = V̄_t − (1/M) ∑ₓ π(x)² V_t(x)`.

The filter `S` enters only through `π S = π`. The proof reads `E[∂²]` as an average of axis
variances. Each axis variance is a linear part minus a squared mean. The linear part keeps its
mean. The squared mean gains the variance of an independent sum, one term per prompt.

Under the one-hot name axes `E[∂²]` is the Gini-Simpson index over `n`. The law then reads
`E[GS(p̄_{t+1}) | p_t] = GS(p̄_t) − (1/M) ∑ₓ π(x)² GS(p_t(x))`. With one prompt and the trivial
filter this is `retrain_giniSimpson`.

## Main declarations

* `scoreVariance`, `profileMeanSqDeviance`: `E[∂²]` of a probability vector, as a formula.
* `meanSqDeviance_eq_profile`: the formula is the library's `meanSqDeviance`.
* `profileMeanSqDeviance_nameAxes`: under the name axes it is `GS / n`.
* `wsum_profileMeanSqDeviance_le`: `E[∂²]` is concave, so within is at most pooled.
* `pooled_promptField`, `within_promptField`: the link to `PromptField`.
* `promptStep_pooledMeanSqDeviance`: the pooled drift law for every `B` (S3(b)).
* `promptStep_pooledGiniSimpson`: the one-hot corollary (S3(b)).
* `promptExpect_pooledMeanSqDeviance`: the drift summed over rounds, a budget (S3(b)).
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {X : Type*} [Fintype X] [DecidableEq X] {n M r : ℕ}

/-! ### `E[∂²]` of a probability vector -/

/-- **The variance of a score** `f` under the law `q`: `∑_y q(y) f(y)² − (∑_y q(y) f(y))²`. -/
def scoreVariance (f : Fin n → ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ y, q y * f y ^ 2 - (∑ y, q y * f y) ^ 2

/-- **The mean square deviance of a law on `n` responses**, as a formula: the average over the
`r` axes of `B` of the score variances. It equals the library's `meanSqDeviance`
(`meanSqDeviance_eq_profile`). -/
noncomputable def profileMeanSqDeviance (B : BehaviorCharacterization (Fin n) r)
    (q : Fin n → ℝ) : ℝ :=
  (∑ j, scoreVariance (fun y => B.score y j) q) / r

/-- **A weighted mean square is at least the squared weighted mean.** For weights `c ≥ 0` with
total `1`, `(∑ cᵢ aᵢ)² ≤ ∑ cᵢ aᵢ²`. The gap is `∑ cᵢ (aᵢ − ā)²`. -/
theorem sq_wsum_le {ι : Type*} [Fintype ι] (c a : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hc1 : ∑ i, c i = 1) : (∑ i, c i * a i) ^ 2 ≤ ∑ i, c i * a i ^ 2 := by
  set m := ∑ i, c i * a i with hm
  have hgap : ∑ i, c i * (a i - m) ^ 2 = ∑ i, c i * a i ^ 2 - m ^ 2 := by
    have hpt : ∀ i, c i * (a i - m) ^ 2 = c i * a i ^ 2 - 2 * m * (c i * a i) + m ^ 2 * c i :=
      fun i => by ring
    simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hc1, ← hm]
    ring
  have hnonneg : 0 ≤ ∑ i, c i * (a i - m) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  linarith

/-- A score variance under a probability vector is nonnegative. -/
theorem scoreVariance_nonneg (f : Fin n → ℝ) {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    0 ≤ scoreVariance f q :=
  sub_nonneg.2 (sq_wsum_le q f hq.1 hq.2)

/-- `E[∂²]` of a probability vector is nonnegative. -/
theorem profileMeanSqDeviance_nonneg (B : BehaviorCharacterization (Fin n) r)
    {q : Fin n → ℝ} (hq : IsProbabilityVector q) : 0 ≤ profileMeanSqDeviance B q :=
  div_nonneg (sum_nonneg fun _ _ => scoreVariance_nonneg _ hq) (Nat.cast_nonneg r)

/-- A linear statistic of a mixture is the mixture of the linear statistics. -/
theorem linear_wsum {ι : Type*} [Fintype ι] (c : ι → ℝ) (w : ι → Fin n → ℝ) (f : Fin n → ℝ) :
    ∑ y, (∑ i, c i * w i y) * f y = ∑ i, c i * ∑ y, w i y * f y := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **The formula is the library's mean square deviance** (Eq. B.29). For a law `P` on `n`
responses and at least one axis, `meanSqDeviance P B` is `profileMeanSqDeviance` of the entries
of `P`. -/
theorem meanSqDeviance_eq_profile (P : PMF (Fin n)) (B : BehaviorCharacterization (Fin n) r)
    (hr : 0 < r) : meanSqDeviance P B = profileMeanSqDeviance B fun y => (P y).toReal := by
  rw [meanSqDeviance_eq_avg_axisVariance P B hr, profileMeanSqDeviance]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [axisVariance, expectation_sq_sub]
  simp only [defaultBehavior, expectation_eq_sum, scoreVariance]
  ring

/-- **Under the name axes `E[∂²]` is `GS / n`** (Eq. B.30), for any vector of total mass `1`. -/
theorem profileMeanSqDeviance_nameAxes {q : Fin n → ℝ} (hq : ∑ i, q i = 1) :
    profileMeanSqDeviance (nameAxes n) q = giniSimpson q / n := by
  have hsq : ∀ j, ∑ y, q y * (nameAxes n).score y j ^ 2 = q j := fun j => by
    simp [nameAxes, Pi.single_apply]
  have hone : ∀ j, ∑ y, q y * (nameAxes n).score y j = q j := fun j => by
    simp [nameAxes, Pi.single_apply]
  simp only [profileMeanSqDeviance, scoreVariance, hsq, hone, sum_sub_distrib, hq, giniSimpson]

/-! ### Concavity: within is at most pooled -/

/-- **`E[∂²]` is concave.** For weights `c ≥ 0` with total `1`, the weighted average of `E[∂²]`
over the laws `w i` is at most `E[∂²]` of their mixture. With prompts as the index, this is
`within ≤ pooled`. -/
theorem wsum_profileMeanSqDeviance_le {ι : Type*} [Fintype ι]
    (B : BehaviorCharacterization (Fin n) r)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1) (w : ι → Fin n → ℝ) :
    ∑ i, c i * profileMeanSqDeviance B (w i) ≤
      profileMeanSqDeviance B fun y => ∑ i, c i * w i y := by
  have hleft : ∑ i, c i * profileMeanSqDeviance B (w i) =
      (∑ j, ∑ i, c i * scoreVariance (fun y => B.score y j) (w i)) / r := by
    simp only [profileMeanSqDeviance, mul_div_assoc', ← sum_div, mul_sum]
    rw [sum_comm]
  rw [hleft, profileMeanSqDeviance]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg r)
  simp only [scoreVariance, linear_wsum, mul_sub, sum_sub_distrib]
  have hsq := sq_wsum_le c (fun i => ∑ y, w i y * B.score y j) hc hc1
  simp only [mul_sum] at hsq ⊢
  linarith

/-! ### The link to prompt fields -/

omit [DecidableEq X] in
/-- The pooled law of the field of a prompt state has the entries `p̄ = ∑ₓ π(x) p(x)`. -/
theorem pooledLaw_promptField_toReal {π : X → ℝ} (hπ : IsProbabilityVector π)
    {p : X → Fin n → ℝ} (hp : IsPromptState p) (y : Fin n) :
    ((promptField hπ hp).pooledLaw y).toReal = pooledProfile π p y := by
  rw [PromptField.pooledLaw, promptField, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul, IsProbabilityVector.toPMF_toReal, pooledProfile]

omit [DecidableEq X] in
/-- **The pooled term of the field is `E[∂²]` of the pooled law** `p̄`. -/
theorem pooled_promptField {π : X → ℝ} (hπ : IsProbabilityVector π) {p : X → Fin n → ℝ}
    (hp : IsPromptState p) (B : BehaviorCharacterization (Fin n) r) (hr : 0 < r) :
    (promptField hπ hp).pooled B = profileMeanSqDeviance B (pooledProfile π p) := by
  rw [PromptField.pooled, meanSqDeviance_eq_profile _ B hr]
  congr 1
  funext y
  exact pooledLaw_promptField_toReal hπ hp y

omit [DecidableEq X] in
/-- **The within term of the field** is `∑ₓ π(x) E[∂²](p(x))`. -/
theorem within_promptField {π : X → ℝ} (hπ : IsProbabilityVector π) {p : X → Fin n → ℝ}
    (hp : IsPromptState p) (B : BehaviorCharacterization (Fin n) r) (hr : 0 < r) :
    (promptField hπ hp).within B = ∑ x, π x * profileMeanSqDeviance B (p x) := by
  simp only [PromptField.within, withinPromptSpread, promptField, expectation_eq_sum,
    IsProbabilityVector.toPMF_toReal]
  refine sum_congr rfl fun x _ => ?_
  rw [meanSqDeviance_eq_profile _ B hr]
  congr 2
  funext y
  exact IsProbabilityVector.toPMF_toReal (hp x) y

/-! ### S3(b): the pooled drift law -/

variable {S : Matrix X X ℝ} {π : X → ℝ} {p : X → Fin n → ℝ}

/-- **The pooled drift law for one score** `f`. One round lowers the variance of `f` under the
pooled law by `(1/M) ∑ᵤ π(u)² Var_{p(u)} f`, in expectation. -/
theorem promptStep_pooledScoreVariance (hπS : Matrix.vecMul π S = π)
    (hp : ∀ x, ∑ i, p x i = 1) (hM : 0 < M) (f : Fin n → ℝ) :
    promptStep S M (fun q => scoreVariance f (pooledProfile π q)) p =
      scoreVariance f (pooledProfile π p) -
        1 / M * ∑ u, π u ^ 2 * scoreVariance f (p u) := by
  have hstate : ∀ z : X → Fin M → Fin n,
      scoreVariance f (pooledProfile π (promptRefit S z)) =
        ∑ u, π u * ∑ y, sampledMessage (z u) y * f y ^ 2 -
          (∑ u, π u * ∑ y, sampledMessage (z u) y * f y) ^ 2 := fun z => by
    rw [pooledProfile_promptRefit hπS]
    simp only [scoreVariance, linear_wsum]
  have hlin := promptSample_sum_eval (M := M) hp fun u a => π u * ∑ y, sampledMessage a y * f y ^ 2
  have hsq := promptSample_sq_sum (M := M) hp π fun u a => ∑ y, sampledMessage a y * f y
  beta_reduce at hlin hsq
  simp only [mul_left_comm (sampleWeight _ _) (π _), ← mul_sum,
    retrain_linear_mean (hp _) hM, retrain_linear_sq (hp _) hM] at hlin hsq
  have hpt : ∀ u, π u ^ 2 * ((∑ y, p u y * f y) ^ 2 + (∑ y, p u y * f y ^ 2 -
      (∑ y, p u y * f y) ^ 2) / M - (∑ y, p u y * f y) ^ 2) =
        1 / M * (π u ^ 2 * (∑ y, p u y * f y ^ 2 - (∑ y, p u y * f y) ^ 2)) :=
    fun u => by ring
  rw [sum_congr rfl fun u _ => hpt u, ← mul_sum] at hsq
  simp only [promptStep_apply, hstate, mul_sub, sum_sub_distrib, hlin, hsq]
  simp only [scoreVariance, pooledProfile, linear_wsum, mul_sub, sum_sub_distrib]
  ring

/-- **The pooled drift law** (S3(b)). For every characterization `B`,
`E[V̄_{t+1} | p_t] = V̄_t − (1/M) ∑ₓ π(x)² V_t(x)`, where `V̄` is `E[∂²]` of the pooled law and
`V(x)` is `E[∂²]` at prompt `x`. The filter enters only through `π S = π`. Its entries need not
be nonnegative here, and no reversibility is used. -/
theorem promptStep_pooledMeanSqDeviance (hπS : Matrix.vecMul π S = π)
    (hp : ∀ x, ∑ i, p x i = 1) (hM : 0 < M) (B : BehaviorCharacterization (Fin n) r) :
    promptStep S M (fun q => profileMeanSqDeviance B (pooledProfile π q)) p =
      profileMeanSqDeviance B (pooledProfile π p) -
        1 / M * ∑ x, π x ^ 2 * profileMeanSqDeviance B (p x) := by
  have hfun : (fun q => profileMeanSqDeviance B (pooledProfile π q)) =
      (1 / r : ℝ) • ∑ j, fun q => scoreVariance (fun y => B.score y j) (pooledProfile π q) := by
    funext q
    simp only [profileMeanSqDeviance, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    ring
  rw [hfun, map_smul, map_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    promptStep_pooledScoreVariance hπS hp hM, profileMeanSqDeviance]
  rw [sum_sub_distrib, ← mul_sum, sum_comm]
  simp only [← mul_sum, mul_div_assoc', ← sum_div]
  ring

/-- **The one-hot corollary** (S3(b)): under the name axes,
`E[GS(p̄_{t+1}) | p_t] = GS(p̄_t) − (1/M) ∑ₓ π(x)² GS(p_t(x))`. With one prompt and `S = 1` this
is `retrain_giniSimpson`. -/
theorem promptStep_pooledGiniSimpson (hπS : Matrix.vecMul π S = π) (hπ1 : ∑ x, π x = 1)
    (hp : ∀ x, ∑ i, p x i = 1) (hM : 0 < M) :
    promptStep S M (fun q => giniSimpson (pooledProfile π q)) p =
      giniSimpson (pooledProfile π p) - 1 / M * ∑ x, π x ^ 2 * giniSimpson (p x) := by
  obtain ⟨x₀⟩ := nonempty_of_sum_eq_one hπ1
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos_iff_nonempty.2 (nonempty_of_sum_eq_one (hp x₀))
    exact_mod_cast this.ne'
  have hpool : ∀ q : X → Fin n → ℝ, (∀ x, ∑ i, q x i = 1) → ∑ i, pooledProfile π q i = 1 :=
    fun q hq => by
      simp only [pooledProfile]
      rw [sum_comm]
      simp only [← mul_sum, hq, mul_one, hπ1]
  have hGS : ∀ v : Fin n → ℝ, ∑ i, v i = 1 → giniSimpson v =
      n * profileMeanSqDeviance (nameAxes n) v := fun v hv => by
    rw [profileMeanSqDeviance_nameAxes hv]
    field_simp
  have hstep : promptStep S M (fun q => giniSimpson (pooledProfile π q)) p =
      promptStep S M (fun q => n * profileMeanSqDeviance (nameAxes n) (pooledProfile π q)) p := by
    simp only [promptStep_apply]
    refine sum_congr rfl fun z _ => ?_
    congr 1
    refine hGS _ ?_
    rw [pooledProfile_promptRefit hπS]
    rw [sum_comm]
    simp only [← mul_sum, sum_sampledMessage hM, mul_one, hπ1]
  have hlin : (fun q => n * profileMeanSqDeviance (nameAxes n) (pooledProfile π q)) =
      (n : ℝ) • fun q => profileMeanSqDeviance (nameAxes n) (pooledProfile π q) := rfl
  rw [hstep, hlin, map_smul, Pi.smul_apply, smul_eq_mul,
    promptStep_pooledMeanSqDeviance hπS hp hM, hGS _ (hpool p hp)]
  simp only [fun x => hGS (p x) (hp x)]
  rw [mul_sub, mul_sum, mul_sum, mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => by ring

/-! ### The budget -/

/-- **The pooled diversity after `T` rounds, as a budget** (S3(b)). Summing the drift law over
the rounds gives `E V̄_T = V̄_0 − (1/M) ∑_{t<T} E[∑ₓ π(x)² V_t(x)]`. The pooled diversity spent
by round `T` is exactly the accumulated within-prompt drift. -/
theorem promptExpect_pooledMeanSqDeviance (hS : S ∈ Matrix.rowStochastic ℝ X)
    (hπS : Matrix.vecMul π S = π) (hM : 0 < M) (B : BehaviorCharacterization (Fin n) r)
    (T : ℕ) (hp : IsPromptState p) :
    promptExpect S M T (fun q => profileMeanSqDeviance B (pooledProfile π q)) p =
      profileMeanSqDeviance B (pooledProfile π p) - 1 / M * ∑ t ∈ range T,
        promptExpect S M t (fun q => ∑ x, π x ^ 2 * profileMeanSqDeviance B (q x)) p := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [promptExpect_succ', promptExpect_congr hS hM T (g :=
      (fun q => profileMeanSqDeviance B (pooledProfile π q)) - (1 / M : ℝ) •
        fun q => ∑ x, π x ^ 2 * profileMeanSqDeviance B (q x))
      (fun q hq => promptStep_pooledMeanSqDeviance hπS (fun x => (hq x).2) hM B) hp,
      map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ih, sum_range_succ]
    ring

/-- **The pooled diversity never rises on average**: `E V̄_T ≤ V̄_0`. -/
theorem promptExpect_pooledMeanSqDeviance_le (hS : S ∈ Matrix.rowStochastic ℝ X)
    (hπS : Matrix.vecMul π S = π) (hM : 0 < M) (B : BehaviorCharacterization (Fin n) r)
    (T : ℕ) (hp : IsPromptState p) :
    promptExpect S M T (fun q => profileMeanSqDeviance B (pooledProfile π q)) p ≤
      profileMeanSqDeviance B (pooledProfile π p) := by
  rw [promptExpect_pooledMeanSqDeviance hS hπS hM B T hp]
  have hterm : ∀ t, 0 ≤ promptExpect S M t
      (fun q => ∑ x, π x ^ 2 * profileMeanSqDeviance B (q x)) p := fun t => by
    have h0 := promptExpect_mono hS hM t (f := 0)
      (g := fun q => ∑ x, π x ^ 2 * profileMeanSqDeviance B (q x))
      (fun q hq => sum_nonneg fun x _ =>
        mul_nonneg (sq_nonneg _) (profileMeanSqDeviance_nonneg B (hq x))) hp
    simpa only [map_zero, Pi.zero_apply] using h0
  have hM' : (0 : ℝ) ≤ 1 / M := by positivity
  have := mul_nonneg hM' (sum_nonneg fun t (_ : t ∈ range T) => hterm t)
  linarith

/-! ### Sanity check -/

/-- **A lazy filter on two prompts**: keep `3/4` of the law, take `1/4` from the other prompt. -/
noncomputable def lazyPairFilter : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]

/-- The lazy filter is row-stochastic. -/
theorem lazyPairFilter_rowStochastic : lazyPairFilter ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [lazyPairFilter]
  · fin_cases i <;> norm_num [lazyPairFilter, Fin.sum_univ_two]

/-- The uniform prompt weight is stationary for the lazy filter. -/
theorem lazyPairFilter_stationary : Matrix.vecMul fairPair lazyPairFilter = fairPair := by
  funext u
  fin_cases u <;> norm_num [Matrix.vecMul, dotProduct, fairPair, lazyPairFilter, Fin.sum_univ_two]

/-- **Sanity check for the drift law** (S3(b)). Two equally weighted prompts each start at the
fair coin, the filter is the lazy one, and each prompt draws `M = 2` responses. Then
`GS(p̄₀) = 1/2`. The drift term is `(1/2)(1/4 · 1/2 + 1/4 · 1/2) = 1/8`, so one round gives
`E GS(p̄₁) = 3/8`. Every hypothesis holds and the drift term is positive. -/
theorem pooledGiniSimpson_lazyPair :
    IsPromptState (fun _ : Fin 2 => fairPair) ∧
      giniSimpson (pooledProfile fairPair fun _ : Fin 2 => fairPair) = 1 / 2 ∧
      promptStep lazyPairFilter 2
        (fun q => giniSimpson (pooledProfile fairPair q)) (fun _ : Fin 2 => fairPair) = 3 / 8 := by
  have hGS : giniSimpson fairPair = 1 / 2 := retrain_fairPair.1
  have hpool : pooledProfile fairPair (fun _ : Fin 2 => fairPair) = fairPair := by
    funext i
    simp only [pooledProfile, ← sum_mul, fairPair_isProbabilityVector.2, one_mul]
  refine ⟨fun _ => fairPair_isProbabilityVector, by rw [hpool, hGS], ?_⟩
  rw [promptStep_pooledGiniSimpson lazyPairFilter_stationary fairPair_isProbabilityVector.2
    (fun _ => fairPair_isProbabilityVector.2) (by norm_num), hpool, hGS]
  norm_num [fairPair, Fin.sum_univ_two]

end LeanInterp.SpectralHomogenization
