import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tsallis and Shannon entropy (Sections 1 and 3.5)

The magnitude function of a language model is a sum of **`t`-logarithmic entropies**, also
called Tsallis or Havrda–Charvát entropies (Proposition 3.10). For a probability vector
`p = (p₁, …, pₙ)` and a real `t ≠ 1`,

`H_t(p) = (1 - ∑ pᵢ^t) / (t - 1)`.

As `t → 1` it tends to the **Shannon entropy** `H(p) = -∑ pᵢ ln pᵢ` (Remark 3.11).

Main declarations:

* `tsallisEntropy t q`: `H_t(q)`. At `t = 1` the formula divides by zero, and Lean's
  convention `a / 0 = 0` makes it `0`. So `(t - 1) H_t(q) = 1 - ∑ qᵢ^t` holds only for
  `t ≠ 1`; at `t = 1` both sides vanish for a probability vector.
* `shannonEntropy q`: `H(q)`, using Mathlib's `Real.negMulLog x = -x ln x`.
-/

namespace TextMagnitude

/-- **The `t`-logarithmic (Tsallis) entropy** `H_t(q) = (1 - ∑_s q(s)^t) / (t - 1)` of a
vector `q` on a finite set (Section 3.5). For `t = 1` Lean returns `0` (division by zero). -/
noncomputable def tsallisEntropy {S : Type*} [Fintype S] (t : ℝ) (q : S → ℝ) : ℝ :=
  (1 - ∑ s, q s ^ t) / (t - 1)

/-- **The Shannon entropy** `H(q) = -∑_s q(s) ln q(s)` in nats (Remark 3.11), with the usual
convention `0 ln 0 = 0`. -/
noncomputable def shannonEntropy {S : Type*} [Fintype S] (q : S → ℝ) : ℝ :=
  ∑ s, Real.negMulLog (q s)

/-- For `t ≠ 1`, `(t - 1) H_t(q) = 1 - ∑ q(s)^t`. -/
theorem sub_one_mul_tsallisEntropy {S : Type*} [Fintype S] {t : ℝ} (ht : t ≠ 1)
    (q : S → ℝ) :
    (t - 1) * tsallisEntropy t q = 1 - ∑ s, q s ^ t := by
  unfold tsallisEntropy
  field_simp [sub_ne_zero.2 ht]

end TextMagnitude
