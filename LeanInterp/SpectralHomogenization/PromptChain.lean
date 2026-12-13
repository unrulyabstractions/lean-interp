import LeanInterp.SpectralHomogenization.PromptField
import LeanInterp.BehaviorDynamics.Retraining

/-!
# The self-consuming chain over prompts

A model answers many prompts. At each prompt `x` it has a law `p(x)` on `n` responses. We call
the family `p` a **prompt state**. One round of the **self-consuming chain over prompts** does two
things.

1. At every prompt it draws `M` responses from `p(x)`, independently across prompts, and refits
   the law at `x` to their empirical frequencies `p̂(x)`.
2. It smooths the refitted laws across prompts with a row-stochastic matrix `S`:
   `p'(x) = ∑ᵤ S(x, u) p̂(u)`.

Step 1 is the retraining round of `BehaviorDynamics.Retraining`, run at every prompt at once.
Step 2 is a linear filter, such as a kernel smoother or a DeGroot channel. The chain is the
design's target S3 (`papers/proposed-changes/spectral/design_targets.json`).

## How the chain is encoded

As in `Retraining.lean`, we never build a measure on paths. One round acts on an observable `f`
of the prompt state by `(Q f)(p) = ∑_z P(z | p) f(S p̂_z)`. The sum runs over all sample tables
`z : X → Fin M → Fin n`, with the product weights `∏ₓ ∏ⱼ p(x)(z x j)`. Products across prompts
encode independence across prompts. We make `Q` a linear map on observables, so its powers `Q^k`
are the expected values after `k` rounds and are linear for free.

## Main declarations

* `promptSampleWeight`, `promptRefit`, `promptStep`, `promptExpect`: the chain.
* `promptSample_eval`, `promptSample_sum_eval`, `promptSample_eval_two`, `promptSample_sq_sum`:
  independence across prompts, read as moment identities.
* `retrain_linear_mean`, `retrain_linear_sq`: the first two moments of a linear statistic of one
  refit.
* `promptStep_mean`: `E[p_{t+1} | p_t] = S p_t` (S3(a)).
* `promptExpect_pooledProfile`, `promptExpect_stateGlobalDefault`: the pooled law and the global
  default are martingales (S3(a)).
* `promptField`, `globalDefault_promptField`: a prompt state read as a `PromptField`.
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {X : Type*} [Fintype X] [DecidableEq X] {n M : ℕ}

/-! ### The chain -/

/-- **A prompt state**: at every prompt `x`, the law `p(x)` is a probability vector on the `n`
responses. -/
def IsPromptState (p : X → Fin n → ℝ) : Prop :=
  ∀ x, IsProbabilityVector (p x)

/-- **The weight of a sample table** `z`. At each prompt `x` the row `z x` lists `M` responses.
Its weight is the chance of drawing all rows at once: the product over prompts of the retraining
weights `sampleWeight (p x) (z x)`. The product encodes independence across prompts. -/
def promptSampleWeight (p : X → Fin n → ℝ) (z : X → Fin M → Fin n) : ℝ :=
  ∏ x, sampleWeight (p x) (z x)

/-- **The refitted and smoothed state** after the sample table `z`. Each prompt `u` refits to the
empirical frequencies `sampledMessage (z u)`. Then the filter `S` mixes them:
`p'(x) = ∑ᵤ S(x, u) p̂(u)`. -/
noncomputable def promptRefit (S : Matrix X X ℝ) (z : X → Fin M → Fin n) : X → Fin n → ℝ :=
  fun x i => ∑ u, S x u * sampledMessage (z u) i

/-- **One round of the chain**, acting on an observable `f` of the prompt state:
`(Q f)(p) = ∑_z P(z | p) f(S p̂_z)`. This is `E[f(p_{t+1}) | p_t = p]`. It is linear in `f`. -/
noncomputable def promptStep (S : Matrix X X ℝ) (M : ℕ) :
    ((X → Fin n → ℝ) → ℝ) →ₗ[ℝ] ((X → Fin n → ℝ) → ℝ) where
  toFun f p := ∑ z : X → Fin M → Fin n, promptSampleWeight p z * f (promptRefit S z)
  map_add' f g := by
    funext p
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun z _ => by ring

/-- **The expected value of `f` after `k` rounds** from the state `p`: `E[f(p_k) | p₀ = p]`. The
chain is Markov, so this is the `k`th power of one round. -/
noncomputable def promptExpect (S : Matrix X X ℝ) (M k : ℕ) :
    ((X → Fin n → ℝ) → ℝ) →ₗ[ℝ] ((X → Fin n → ℝ) → ℝ) :=
  promptStep S M ^ k

/-- One round, unfolded as a sum over sample tables. -/
theorem promptStep_apply (S : Matrix X X ℝ) (f : (X → Fin n → ℝ) → ℝ) (p : X → Fin n → ℝ) :
    promptStep S M f p =
      ∑ z : X → Fin M → Fin n, promptSampleWeight p z * f (promptRefit S z) :=
  rfl

/-- After no rounds the expected value is the value at the start. -/
@[simp] theorem promptExpect_zero (S : Matrix X X ℝ) (f : (X → Fin n → ℝ) → ℝ) :
    promptExpect S M 0 f = f := by
  rw [promptExpect, pow_zero, one_apply_eq_self]

/-- **The Markov property.** Round `k + 1` is one round, then `k` more rounds from the refitted
state. -/
theorem promptExpect_succ (S : Matrix X X ℝ) (k : ℕ) (f : (X → Fin n → ℝ) → ℝ)
    (p : X → Fin n → ℝ) :
    promptExpect S M (k + 1) f p = ∑ z : X → Fin M → Fin n,
      promptSampleWeight p z * promptExpect S M k f (promptRefit S z) := by
  rw [promptExpect, pow_succ', mul_apply_eq_comp]
  rfl

/-- **Round `k + 1` is round `k` of the one-round observable**: `Q^{k+1} f = Q^k (Q f)`. -/
theorem promptExpect_succ' (S : Matrix X X ℝ) (k : ℕ) (f : (X → Fin n → ℝ) → ℝ) :
    promptExpect S M (k + 1) f = promptExpect S M k (promptStep S M f) := by
  rw [promptExpect, promptExpect, pow_succ, mul_apply_eq_comp]

/-- **Moving the outer sum of three innermost.** `∑ₐ ∑_b ∑_c f = ∑_c ∑ₐ ∑_b f`. -/
theorem sum_sum_sum_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := sum_comm

/-! ### Independence across prompts -/

section Sampling

variable {p : X → Fin n → ℝ}

/-- The weights of the sample tables add up to `1` when every row of the state does. -/
theorem sum_promptSampleWeight (hp : ∀ x, ∑ i, p x i = 1) :
    ∑ z : X → Fin M → Fin n, promptSampleWeight p z = 1 := by
  calc ∑ z : X → Fin M → Fin n, promptSampleWeight p z
      = ∏ x, ∑ a : Fin M → Fin n, sampleWeight (p x) a := (Fintype.prod_sum _).symm
    _ = 1 := prod_eq_one fun x _ => sum_sampleWeight (hp x)

omit [DecidableEq X] in
/-- The weights of the sample tables are nonnegative on a prompt state. -/
theorem promptSampleWeight_nonneg (hp : IsPromptState p) (z : X → Fin M → Fin n) :
    0 ≤ promptSampleWeight p z :=
  prod_nonneg fun x _ => sampleWeight_nonneg (hp x).1 (z x)

/-- **One prompt at a time.** A function of the row at prompt `u` has the same mean under the
product weights as under the retraining weights at `u` alone. -/
theorem promptSample_eval (hp : ∀ x, ∑ i, p x i = 1) (u : X) (g : (Fin M → Fin n) → ℝ) :
    ∑ z : X → Fin M → Fin n, promptSampleWeight p z * g (z u) =
      ∑ a, sampleWeight (p u) a * g a :=
  sum_prod_eval (fun x a => sampleWeight (p x) a) (fun x => sum_sampleWeight (hp x)) u g

/-- **A sum of one statistic per prompt** has the sum of the one-prompt means as its mean. -/
theorem promptSample_sum_eval (hp : ∀ x, ∑ i, p x i = 1) (G : X → (Fin M → Fin n) → ℝ) :
    ∑ z : X → Fin M → Fin n, promptSampleWeight p z * ∑ u, G u (z u) =
      ∑ u, ∑ a, sampleWeight (p u) a * G u a := by
  rw [sum_congr rfl fun z _ => mul_sum _ _ _, sum_comm]
  exact sum_congr rfl fun u _ => promptSample_eval hp u (G u)

/-- **Two distinct prompts are independent.** The mean of a product of a function of row `u` and
a function of row `v ≠ u` is the product of the means. -/
theorem promptSample_eval_two (hp : ∀ x, ∑ i, p x i = 1) {u v : X} (huv : u ≠ v)
    (f g : (Fin M → Fin n) → ℝ) :
    ∑ z : X → Fin M → Fin n, promptSampleWeight p z * (f (z u) * g (z v)) =
      (∑ a, sampleWeight (p u) a * f a) * ∑ a, sampleWeight (p v) a * g a :=
  sum_prod_eval_two (fun x a => sampleWeight (p x) a) (fun x => sum_sampleWeight (hp x)) huv f g

/-- **The variance of an independent sum.** For one statistic `F u` of each row, weighted by
`c u`, the mean square of the sum is the square of the mean plus the weighted variances:
`E(∑ᵤ cᵤ Fᵤ)² = (∑ᵤ cᵤ E Fᵤ)² + ∑ᵤ cᵤ² (E Fᵤ² − (E Fᵤ)²)`. -/
theorem promptSample_sq_sum (hp : ∀ x, ∑ i, p x i = 1) (c : X → ℝ)
    (F : X → (Fin M → Fin n) → ℝ) :
    ∑ z : X → Fin M → Fin n, promptSampleWeight p z * (∑ u, c u * F u (z u)) ^ 2 =
      (∑ u, c u * ∑ a, sampleWeight (p u) a * F u a) ^ 2 +
        ∑ u, c u ^ 2 * (∑ a, sampleWeight (p u) a * F u a ^ 2 -
          (∑ a, sampleWeight (p u) a * F u a) ^ 2) := by
  set m : X → ℝ := fun u => ∑ a, sampleWeight (p u) a * F u a
  set s : X → ℝ := fun u => ∑ a, sampleWeight (p u) a * F u a ^ 2
  have hpair : ∀ u v, ∑ z : X → Fin M → Fin n,
      promptSampleWeight p z * (c u * F u (z u) * (c v * F v (z v))) =
        c u * c v * (m u * m v + if u = v then s u - m u ^ 2 else 0) := fun u v => by
    have hfactor : ∀ z : X → Fin M → Fin n,
        promptSampleWeight p z * (c u * F u (z u) * (c v * F v (z v))) =
          c u * c v * (promptSampleWeight p z * (F u (z u) * F v (z v))) := fun z => by ring
    rw [sum_congr rfl fun z _ => hfactor z, ← mul_sum]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, ← sq]
      rw [promptSample_eval hp u fun a => F u a ^ 2]
      ring
    · rw [promptSample_eval_two hp huv (F u) (F v)]
      simp only [huv, ↓reduceIte, add_zero, m]
  have hexpand : ∀ z : X → Fin M → Fin n, promptSampleWeight p z * (∑ u, c u * F u (z u)) ^ 2 =
      ∑ u, ∑ v, promptSampleWeight p z * (c u * F u (z u) * (c v * F v (z v))) := fun z => by
    rw [sq, sum_mul_sum, mul_sum]
    simp only [mul_sum]
  rw [sum_congr rfl fun z _ => hexpand z, sum_comm]
  rw [sum_congr rfl fun u _ => sum_comm]
  simp only [hpair, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
    ↓reduceIte]
  rw [sq, sum_mul_sum]
  congr 1
  · exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  · exact sum_congr rfl fun u _ => by ring

end Sampling

/-! ### Linear statistics of one refit -/

section Linear

variable {q : Fin n → ℝ}

/-- A linear statistic `∑_y p̂(y) f(y)` of a refit is the sample mean of `f` over the `M` draws. -/
theorem linear_sampledMessage (a : Fin M → Fin n) (f : Fin n → ℝ) :
    ∑ y, sampledMessage a y * f y = (∑ j, f (a j)) / M := by
  simp only [sampledMessage, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

/-- **A linear statistic keeps its mean under one refit**: `E ∑_y p̂(y) f(y) = ∑_y p(y) f(y)`. -/
theorem retrain_linear_mean (hq : ∑ i, q i = 1) (hM : 0 < M) (f : Fin n → ℝ) :
    ∑ a : Fin M → Fin n, sampleWeight q a * ∑ y, sampledMessage a y * f y = ∑ y, q y * f y := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sampled_mean hq hM y, sum_mul]
  exact sum_congr rfl fun a _ => by ring

/-- **The second moment of a linear statistic of one refit**. With mean `c = ∑ p(y) f(y)`,
`E(∑_y p̂(y) f(y))² = c² + (∑_y p(y) f(y)² − c²) / M`. The sample mean of `M` independent
draws has variance `Var f / M`. -/
theorem retrain_linear_sq (hq : ∑ i, q i = 1) (hM : 0 < M) (f : Fin n → ℝ) :
    ∑ a : Fin M → Fin n, sampleWeight q a * (∑ y, sampledMessage a y * f y) ^ 2 =
      (∑ y, q y * f y) ^ 2 + (∑ y, q y * f y ^ 2 - (∑ y, q y * f y) ^ 2) / M := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set c := ∑ y, q y * f y with hc
  set g : Fin n → ℝ := fun y => f y - c
  have hcenter : ∑ y, q y * g y = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hq, one_mul, ← hc, sub_self]
  have hvar : ∑ y, q y * g y ^ 2 = ∑ y, q y * f y ^ 2 - c ^ 2 := by
    have hpt : ∀ y, q y * g y ^ 2 = q y * f y ^ 2 - 2 * c * (q y * f y) + c ^ 2 * q y :=
      fun y => by simp only [g]; ring
    simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq, ← hc]
    ring
  have hshift : ∀ a : Fin M → Fin n, ∑ j, f (a j) = ∑ j, g (a j) + M * c := fun a => by
    simp only [g, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlin : ∑ a : Fin M → Fin n, sampleWeight q a * ∑ j, g (a j) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [sampleWeight_eval hq _ g, hcenter, sum_const_zero]
  have hexp : ∀ a : Fin M → Fin n, sampleWeight q a * (∑ y, sampledMessage a y * f y) ^ 2 =
      sampleWeight q a * (∑ j, g (a j)) ^ 2 / M ^ 2 +
        2 * c / M * (sampleWeight q a * ∑ j, g (a j)) + c ^ 2 * sampleWeight q a := fun a => by
    rw [linear_sampledMessage, hshift]
    field_simp
    ring
  rw [sum_congr rfl fun a _ => hexp a, sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum,
    ← mul_sum, sampleWeight_sq_sum hq g hcenter, hlin, sum_sampleWeight hq, hvar]
  field_simp
  ring

end Linear

/-! ### The refitted state is a prompt state; monotonicity -/

variable {S : Matrix X X ℝ}

/-- **The refitted and smoothed state is a prompt state** when `S` is row-stochastic and each
prompt draws at least one response. -/
theorem promptRefit_isPromptState (hS : S ∈ Matrix.rowStochastic ℝ X) (hM : 0 < M)
    (z : X → Fin M → Fin n) : IsPromptState (promptRefit S z) := by
  intro x
  refine ⟨fun i => sum_nonneg fun u _ =>
    mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hS) (sampledMessage_nonneg _ _), ?_⟩
  simp only [promptRefit]
  rw [sum_comm]
  simp only [← mul_sum, sum_sampledMessage hM, mul_one]
  exact Matrix.sum_row_of_mem_rowStochastic hS x

/-- **Monotonicity.** If `f ≤ g` on every prompt state, the same holds for their expected values
after `k` rounds from a prompt state. -/
theorem promptExpect_mono (hS : S ∈ Matrix.rowStochastic ℝ X) (hM : 0 < M) (k : ℕ)
    {f g : (X → Fin n → ℝ) → ℝ} (hfg : ∀ q, IsPromptState q → f q ≤ g q)
    {p : X → Fin n → ℝ} (hp : IsPromptState p) :
    promptExpect S M k f p ≤ promptExpect S M k g p := by
  induction k generalizing p with
  | zero => simpa only [promptExpect_zero] using hfg p hp
  | succ k ih =>
    rw [promptExpect_succ, promptExpect_succ]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (ih (promptRefit_isPromptState hS hM z)) (promptSampleWeight_nonneg hp z)

/-- **Only the values on prompt states matter.** Two observables that agree on every prompt state
have the same expected value after `k` rounds from a prompt state. -/
theorem promptExpect_congr (hS : S ∈ Matrix.rowStochastic ℝ X) (hM : 0 < M) (k : ℕ)
    {f g : (X → Fin n → ℝ) → ℝ} (hfg : ∀ q, IsPromptState q → f q = g q)
    {p : X → Fin n → ℝ} (hp : IsPromptState p) :
    promptExpect S M k f p = promptExpect S M k g p :=
  le_antisymm (promptExpect_mono hS hM k (fun q hq => (hfg q hq).le) hp)
    (promptExpect_mono hS hM k (fun q hq => (hfg q hq).ge) hp)

/-- **A harmonic observable keeps its mean for ever.** If one round leaves `f` unchanged on every
prompt state, then so do `k` rounds. -/
theorem promptExpect_of_harmonic (hS : S ∈ Matrix.rowStochastic ℝ X) (hM : 0 < M) (k : ℕ)
    {f : (X → Fin n → ℝ) → ℝ} (hf : ∀ q, IsPromptState q → promptStep S M f q = f q)
    {p : X → Fin n → ℝ} (hp : IsPromptState p) : promptExpect S M k f p = f p := by
  induction k generalizing p with
  | zero => rw [promptExpect_zero]
  | succ k ih =>
    rw [promptExpect_succ]
    simp only [fun z => ih (promptRefit_isPromptState hS hM z)]
    exact hf p hp

/-! ### S3(a): the conditional mean and the martingales -/

/-- **The conditional mean is the filter** (S3(a)): `E[p_{t+1}(x) | p_t] = ∑ᵤ S(x, u) p_t(u)`.
Refitting keeps every law on average (`sampled_mean`), and the filter is linear. -/
theorem promptStep_mean {p : X → Fin n → ℝ} (hp : ∀ x, ∑ i, p x i = 1) (hM : 0 < M) (x : X)
    (i : Fin n) : promptStep S M (fun q => q x i) p = ∑ u, S x u * p u i := by
  simp only [promptStep_apply, promptRefit, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [promptSample_eval hp u fun a => S x u * sampledMessage a i, ← sampled_mean (hp u) hM i,
    mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- **The pooled law** `p̄ = ∑ₓ π(x) p(x)` of a prompt state under the prompt weights `π`. -/
def pooledProfile (π : X → ℝ) (q : X → Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ x, π x * q x i

omit [DecidableEq X] in
/-- The pooled law of a prompt state under a probability vector of weights is a probability
vector. -/
theorem isProbabilityVector_pooledProfile {π : X → ℝ} (hπ : IsProbabilityVector π)
    {q : X → Fin n → ℝ} (hq : IsPromptState q) : IsProbabilityVector (pooledProfile π q) := by
  refine ⟨fun i => sum_nonneg fun x _ => mul_nonneg (hπ.1 x) ((hq x).1 i), ?_⟩
  simp only [pooledProfile]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_congr rfl fun x _ => by rw [(hq x).2, mul_one]]
  exact hπ.2

omit [DecidableEq X] in
/-- **A stationary filter pools the refits directly.** If `π S = π`, the pooled law after the
round is `∑ᵤ π(u) p̂(u)`. The filter only moves mass between prompts that `π` already weighs the
same way. -/
theorem pooledProfile_promptRefit {π : X → ℝ} (hπS : Matrix.vecMul π S = π)
    (z : X → Fin M → Fin n) :
    pooledProfile π (promptRefit S z) = fun i => ∑ u, π u * sampledMessage (z u) i := by
  funext i
  simp only [pooledProfile, promptRefit, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have hu : ∑ x, π x * S x u = π u := by
    simpa only [Matrix.vecMul, dotProduct] using congrFun hπS u
  rw [← hu, sum_mul]
  exact sum_congr rfl fun x _ => by ring

/-- **The pooled law is a martingale, one round** (S3(a)): `E[p̄_{t+1} | p_t] = p̄_t`. Only
`π S = π` is used. -/
theorem promptStep_pooledProfile {π : X → ℝ} (hπS : Matrix.vecMul π S = π)
    {p : X → Fin n → ℝ} (hp : ∀ x, ∑ i, p x i = 1) (hM : 0 < M) (i : Fin n) :
    promptStep S M (fun q => pooledProfile π q i) p = pooledProfile π p i := by
  simp only [promptStep_apply, pooledProfile_promptRefit hπS, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [promptSample_eval hp u fun a => π u * sampledMessage a i, ← sampled_mean (hp u) hM i,
    mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- **The pooled law keeps its mean for ever** (S3(a), S4(b)): `E[p̄_k] = p̄₀`. -/
theorem promptExpect_pooledProfile (hS : S ∈ Matrix.rowStochastic ℝ X) (hM : 0 < M)
    {π : X → ℝ} (hπS : Matrix.vecMul π S = π) (k : ℕ) {p : X → Fin n → ℝ}
    (hp : IsPromptState p) (i : Fin n) :
    promptExpect S M k (fun q => pooledProfile π q i) p = pooledProfile π p i :=
  promptExpect_of_harmonic hS hM k
    (fun _ hq => promptStep_pooledProfile hπS (fun x => (hq x).2) hM i) hp

/-- **The global default** `⟨B⟩(p̄)` of a prompt state: the default behavior of the pooled law,
axis by axis, `∑_y p̄(y) B(y)`. -/
def stateGlobalDefault {r : ℕ} (B : BehaviorCharacterization (Fin n) r) (π : X → ℝ)
    (q : X → Fin n → ℝ) (j : Fin r) : ℝ :=
  ∑ y, pooledProfile π q y * B.score y j

/-- **The global default is a martingale** (S3(a)): `E[⟨B⟩(p̄_k)] = ⟨B⟩(p̄₀)` for every
characterization `B` and every number of rounds. -/
theorem promptExpect_stateGlobalDefault (hS : S ∈ Matrix.rowStochastic ℝ X) (hM : 0 < M)
    {π : X → ℝ} (hπS : Matrix.vecMul π S = π) {r : ℕ} (B : BehaviorCharacterization (Fin n) r)
    (k : ℕ) {p : X → Fin n → ℝ} (hp : IsPromptState p) (j : Fin r) :
    promptExpect S M k (fun q => stateGlobalDefault B π q j) p = stateGlobalDefault B π p j := by
  refine promptExpect_of_harmonic hS hM k (fun q hq => ?_) hp
  simp only [stateGlobalDefault, promptStep_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← promptStep_pooledProfile hπS (fun x => (hq x).2) hM y, promptStep_apply, sum_mul]
  exact sum_congr rfl fun z _ => by ring

/-! ### A prompt state as a prompt field -/

/-- **A prompt state read as a `PromptField`**: the prompt weight `π` and the response law
`p(x)` at each prompt, as Mathlib `PMF`s. -/
noncomputable def promptField {π : X → ℝ} (hπ : IsProbabilityVector π) {p : X → Fin n → ℝ}
    (hp : IsPromptState p) : PromptField X (Fin n) :=
  ⟨hπ.toPMF, fun x => (hp x).toPMF⟩

omit [DecidableEq X] in
/-- **The global default of the field is the state's global default.** -/
theorem globalDefault_promptField {π : X → ℝ} (hπ : IsProbabilityVector π)
    {p : X → Fin n → ℝ} (hp : IsPromptState p) {r : ℕ} (B : BehaviorCharacterization (Fin n) r) :
    (promptField hπ hp).globalDefault B = stateGlobalDefault B π p := by
  funext j
  simp only [PromptField.globalDefault, globalDefaultBehavior, defaultBehavior, promptField,
    expectation_eq_sum, IsProbabilityVector.toPMF_toReal, stateGlobalDefault, pooledProfile,
    mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

end LeanInterp.SpectralHomogenization
