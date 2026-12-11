import LeanInterp.BehaviorDynamics.Retraining

/-!
# Refitting a model to its own samples, then transforming it

A model over `n` names is a probability vector `p`. One **round** draws `m` independent names
from `p`, refits to their empirical frequencies `p̂`, and then applies a **refit map** `F`. The
next model is `F(p̂)`. With `F = id` this is plain retraining on the model's own samples, the
Wright-Fisher model of `Retraining.lean` (`refitStep_id`, `refitExpect_id`). Two other refit maps
matter here: mixing with the uniform distribution (`RefitMixing.lean`) and the xeno tilt
(`XenoCollapse.lean`).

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
* `refitStep_id`, `refitExpect_id`: with the identity refit map these are `retrainStep` and
  `retrainExpect`, so the results of `Retraining.lean` apply, for instance `retrain_giniSimpson`:
  one refit multiplies the expected Gini-Simpson index by `1 - 1/m`.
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

/-- **With the identity refit map, one round is plain retraining**: `Q_id = retrainStep`. -/
theorem refitStep_id (m : ℕ) : refitStep (n := n) id m = retrainStep m := rfl

/-- **With the identity refit map, `k` rounds are plain retraining**: `Q_id^k = retrainExpect`. -/
theorem refitExpect_id (m k : ℕ) : refitExpect (n := n) id m k = retrainExpect m k := rfl

/-! ### Monotonicity and positivity -/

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
      (ih _ (hF _ (sampledMessage_isProbabilityVector hm z))) (sampleWeight_nonneg hp.1 z)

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
    exact sum_nonneg fun z _ => mul_nonneg (sampleWeight_nonneg hp.1 z)
      (ih _ (hF _ (sampledMessage_isProbabilityVector hm z)))

end LeanInterp.BehaviorDynamics
