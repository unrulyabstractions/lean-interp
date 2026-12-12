import LeanInterp.BehaviorDynamics.Refit

/-!
# Linearity of a round, and a drift bound

One round of refit-and-resample acts on observables by `(Q f)(p) = ∑_z P(z | p) f(F(p̂_z))`
(`Refit.lean`). Here `p̂_z` is the empirical frequency vector of the sample `z`, which we call the
refit of `z`. This operator is linear, so `k` rounds commute with sums and constant factors.

The main result is a **drift bound**, a discrete form of Dynkin's formula. Let a potential
`V ≥ 0` drop in expectation each round by at least `f`: `f(q) + (Q V)(q) ≤ V(q)` for every
probability vector `q`. Then the expected values of `f` over the first `K` rounds add up to at
most `V(p)`. With `f = notFixed`, the indicator of a model that is not collapsed, the left side is
the sum of the first `K` survival probabilities. Informally it bounds the expected time to
collapse by `V(p)` (`RefitSupport.lean`).

## Main declarations

* `refitStep_sum`, `refitStep_const_mul`, `refitExpect_const_mul`: linearity.
* `refitExpect_succ_eq_refitStep`: round `k + 1` is one round after `k` rounds.
* `sum_refitExpect_le_of_drift`: the drift bound.
-/

namespace LeanInterp.BehaviorDynamics

open Finset LeanInterp LeanInterp.Homogenization

variable {n m : ℕ}

/-- One round commutes with finite sums of observables. -/
theorem refitStep_sum {ι : Type*} (F : (Fin n → ℝ) → Fin n → ℝ) (m : ℕ) (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) :
    refitStep F m (fun q => ∑ k ∈ s, f k q) p = ∑ k ∈ s, refitStep F m (f k) p := by
  simp only [refitStep, mul_sum]
  exact sum_comm

/-- One round commutes with a constant factor. -/
theorem refitStep_const_mul (F : (Fin n → ℝ) → Fin n → ℝ) (m : ℕ) (c : ℝ)
    (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) :
    refitStep F m (fun q => c * f q) p = c * refitStep F m f p := by
  simp only [refitStep, mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- Round `k + 1` is one more round applied to the expectation after `k` rounds. -/
theorem refitExpect_succ_eq_refitStep (F : (Fin n → ℝ) → Fin n → ℝ) (k : ℕ)
    (f : (Fin n → ℝ) → ℝ) : refitExpect F m (k + 1) f = refitStep F m (refitExpect F m k f) :=
  Function.iterate_succ_apply' _ k f

/-- `k` rounds commute with a constant factor. -/
theorem refitExpect_const_mul (F : (Fin n → ℝ) → Fin n → ℝ) (k : ℕ) (c : ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    refitExpect F m k (fun q => c * f q) = fun q => c * refitExpect F m k f q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext p
    rw [refitExpect_succ_eq_refitStep, ih, refitStep_const_mul, refitExpect_succ_eq_refitStep]

/-- **A drift bound.** Let `m ≥ 1`, let `F` keep probability vectors, and let `V ≥ 0` be a
potential that drops by at least `f` in expectation each round:
`f(q) + E[V(next model) | q] ≤ V(q)`. Then the expected values of `f` over the first `K` rounds
add up to at most `V(p)`, for every `K` and every probability vector `p`. -/
theorem sum_refitExpect_le_of_drift {F : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q)) (hm : 0 < m)
    {f V : (Fin n → ℝ) → ℝ} (hV : ∀ q, IsProbabilityVector q → 0 ≤ V q)
    (hdrift : ∀ q, IsProbabilityVector q → f q + refitStep F m V q ≤ V q) (K : ℕ) :
    ∀ p, IsProbabilityVector p → ∑ k ∈ range K, refitExpect F m k f p ≤ V p := by
  induction K with
  | zero => intro p hp; simpa using hV p hp
  | succ K ih =>
    intro p hp
    have hsplit : ∑ k ∈ range (K + 1), refitExpect F m k f p =
        f p + refitStep F m (fun q => ∑ k ∈ range K, refitExpect F m k f q) p := by
      rw [sum_range_succ', refitStep_sum]
      simp only [refitExpect_succ_eq_refitStep, refitExpect_zero]
      ring
    have hmono : refitStep F m (fun q => ∑ k ∈ range K, refitExpect F m k f q) p ≤
        refitStep F m V p := refitExpect_mono hF hm 1 ih p hp
    linarith [hdrift p hp]

end LeanInterp.BehaviorDynamics
