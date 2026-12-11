import LeanInterp.Homogenization.PopulationsDrift
import LeanInterp.Homogenization.PopulationsVariance

/-!
# Refitting a model to its own samples, then transforming it

A model over `n` names is a probability vector `p`. One **round** draws `m` independent names
from `p`, refits to their empirical frequencies `p̂`, and then applies a **refit map** `F`. The
next model is `F(p̂)`. With `F = id` this is plain retraining on the model's own samples, the
Wright-Fisher model of population genetics. Two other refit maps matter here: mixing with the
uniform distribution (`RefitMixing.lean`) and the xeno tilt (`XenoCollapse.lean`).

We do not build a measure on paths. One round acts on an observable `f` of the model by
`(Q_F f)(p) = ∑_z P(z | p) f(F(p̂_z))`. The sum runs over the sample sequences
`z : Fin m → Fin n` with the product weights `sampleWeight p z = ∏ⱼ p(zⱼ)`. The empirical
frequencies are `sampledMessage z`, the sampled channel of Homogenization Appendix B.9.4. The
`k`-fold iterate `Q_F^k f` is the expected value of `f` after `k` rounds, because the chain is
Markov.

## Main declarations

* `refitStep`, `refitExpect`: one round, and `k` rounds, as operators on observables.
* `refitExpect_succ`: the Markov property, round `k + 1` is one draw and then `k` more rounds.
* `refitExpect_mono`, `refitExpect_nonneg`: the operators are monotone and positive on
  observables of probability vectors.
* `sampled_giniSimpson`: the refit to `m` samples multiplies the Gini-Simpson index
  `GS(p) = 1 - ∑ᵢ pᵢ²` by `1 - 1/m` on average.
-/

namespace LeanInterp.BehaviorDynamics

open Finset LeanInterp LeanInterp.Homogenization

variable {n m : ℕ}

/-! ### One round and `k` rounds -/

/-- **One round of refit-and-resample with refit map `F`**, acting on an observable `f`. Draw
`m` names independently from `p`, refit to the empirical frequencies `p̂_z`, apply `F`, and
average `f(F(p̂_z))` over the samples. This is `E[f(p₁) | p₀ = p]`. -/
noncomputable def refitStep (F : (Fin n → ℝ) → Fin n → ℝ) (m : ℕ) (f : (Fin n → ℝ) → ℝ)
    (p : Fin n → ℝ) : ℝ :=
  ∑ z : Fin m → Fin n, sampleWeight p z * f (F (sampledMessage z))

/-- **The expected value of `f` after `k` rounds** from the model `p`: `E[f(p_k) | p₀ = p]`.
The chain is Markov, so this is the `k`-fold iterate of one round. -/
noncomputable def refitExpect (F : (Fin n → ℝ) → Fin n → ℝ) (m k : ℕ)
    (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  (refitStep F m)^[k] f

/-- After no rounds the expected value is the value at the start. -/
@[simp] theorem refitExpect_zero (F : (Fin n → ℝ) → Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    refitExpect F m 0 f = f := rfl

/-- **The Markov property.** Round `k + 1` is one draw and refit, then `k` more rounds from the
refitted model: `E[f(p_{k+1}) | p₀ = p] = ∑_z P(z | p) E[f(p_k) | p₀ = F(p̂_z)]`. -/
theorem refitExpect_succ (F : (Fin n → ℝ) → Fin n → ℝ) (k : ℕ) (f : (Fin n → ℝ) → ℝ)
    (p : Fin n → ℝ) :
    refitExpect F m (k + 1) f p =
      ∑ z : Fin m → Fin n, sampleWeight p z * refitExpect F m k f (F (sampledMessage z)) := by
  rw [refitExpect, Function.iterate_succ_apply']
  rfl

/-! ### Probability vectors -/

/-- Sample weights from a nonnegative vector are nonnegative. -/
theorem sampleWeight_nonneg_of {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (z : Fin m → Fin n) :
    0 ≤ sampleWeight p z :=
  prod_nonneg fun j _ => hp (z j)

/-- **The refitted model is a probability vector**: the empirical frequencies of a nonempty
sample are nonnegative and add up to `1`. -/
theorem isProbabilityVector_sampledMessage (hm : 0 < m) (z : Fin m → Fin n) :
    IsProbabilityVector (sampledMessage z) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨fun i => ?_, ?_⟩
  · unfold sampledMessage
    exact div_nonneg (sum_nonneg fun j _ => by split_ifs <;> norm_num) (Nat.cast_nonneg m)
  · have hcount : ∀ j : Fin m, ∑ i : Fin n, (if z j = i then (1 : ℝ) else 0) = 1 := fun j => by
      simp
    simp only [sampledMessage, ← sum_div]
    rw [sum_comm]
    simp only [hcount, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hmR

/-- **The operators are monotone.** Let `F` send probability vectors to probability vectors. If
`f ≤ g` on probability vectors, then after `k` rounds the expected values keep the order. -/
theorem refitExpect_mono {F : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q)) (hm : 0 < m) (k : ℕ)
    {f g : (Fin n → ℝ) → ℝ} (hfg : ∀ q, IsProbabilityVector q → f q ≤ g q) :
    ∀ p, IsProbabilityVector p → refitExpect F m k f p ≤ refitExpect F m k g p := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro p hp
    simp only [refitExpect_succ]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (ih _ (hF _ (isProbabilityVector_sampledMessage hm z))) (sampleWeight_nonneg_of hp.1 z)

/-- **Expected values of a nonnegative observable are nonnegative.** Let `F` send probability
vectors to probability vectors, and let `f ≥ 0` on probability vectors. -/
theorem refitExpect_nonneg {F : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q)) (hm : 0 < m) (k : ℕ)
    {f : (Fin n → ℝ) → ℝ} (hf : ∀ q, IsProbabilityVector q → 0 ≤ f q) :
    ∀ p, IsProbabilityVector p → 0 ≤ refitExpect F m k f p := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro p hp
    rw [refitExpect_succ]
    exact sum_nonneg fun z _ => mul_nonneg (sampleWeight_nonneg_of hp.1 z)
      (ih _ (hF _ (isProbabilityVector_sampledMessage hm z)))

/-! ### The refit to `m` samples loses diversity at the rate `1/m` -/

/-- The Gini-Simpson index of `q`, split around a reference `p`:
`∑ qᵢ² = ∑ (qᵢ - pᵢ)² + 2 ∑ pᵢ qᵢ - ∑ pᵢ²`. -/
theorem giniSimpson_eq_around (p q : Fin n → ℝ) :
    giniSimpson q =
      1 - ∑ i, (q i - p i) ^ 2 - 2 * ∑ i, p i * q i + ∑ i, p i ^ 2 := by
  have h : ∀ i, q i ^ 2 = (q i - p i) ^ 2 + 2 * (p i * q i) - p i ^ 2 := fun i => by ring
  rw [giniSimpson, sum_congr rfl fun i _ => h i, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring

/-- **One refit multiplies the expected Gini-Simpson index by `1 - 1/m`**:
`E[GS(p̂)] = (1 - 1/m) GS(p)`. The refit is unbiased, `E[p̂] = p`, and its squared error is
`GS(p)/m` (`sampled_sqError`). The loss of diversity is that squared error. -/
theorem sampled_giniSimpson {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (hm : 0 < m) :
    ∑ z : Fin m → Fin n, sampleWeight p z * giniSimpson (sampledMessage z) =
      (1 - 1 / m) * giniSimpson p := by
  have htotal := sum_sampleWeight (b := m) hp
  have herr := sampled_sqError (b := m) hp hm
  have hcross : ∑ z : Fin m → Fin n, sampleWeight p z * ∑ i, p i * sampledMessage z i =
      ∑ i, p i ^ 2 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_left_comm (sampleWeight p _), ← mul_sum, sampled_mean hp hm i, sq]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  calc ∑ z : Fin m → Fin n, sampleWeight p z * giniSimpson (sampledMessage z)
      = ∑ z : Fin m → Fin n, (sampleWeight p z
          - sampleWeight p z * ∑ i, (sampledMessage z i - p i) ^ 2
          - 2 * (sampleWeight p z * ∑ i, p i * sampledMessage z i)
          + sampleWeight p z * ∑ i, p i ^ 2) :=
        sum_congr rfl fun z _ => by rw [giniSimpson_eq_around p]; ring
    _ = 1 - (1 - ∑ i, p i ^ 2) / m - 2 * ∑ i, p i ^ 2 + ∑ i, p i ^ 2 := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, htotal,
          herr, hcross, one_mul]
    _ = (1 - 1 / m) * giniSimpson p := by
        rw [giniSimpson]
        field_simp
        ring

end LeanInterp.BehaviorDynamics
