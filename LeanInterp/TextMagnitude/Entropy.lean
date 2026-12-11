import LeanInterp.Common.Information

/-!
# Tsallis and Shannon entropy (Sections 1 and 3.5)

The magnitude function of a language model is a sum of **`t`-logarithmic entropies**, also
called Tsallis or Havrda–Charvát entropies (Proposition 3.10). For a probability vector
`p = (p₁, …, pₙ)` and a real `t ≠ 1`,

`H_t(p) = (1 - ∑ pᵢ^t) / (t - 1)`.

As `t → 1` it tends to the **Shannon entropy** `H(p) = -∑ pᵢ ln pᵢ` (Remark 3.11).

Both entropies are shared with the formalization of Rios-Sialer's *Wanderings*. They are
defined once, in `LeanInterp/Common/Information.lean`, next to KL divergence, Jensen-Shannon
divergence and total variation. The names below are aliases of the shared ones.

Main declarations:

* `tsallisEntropy t q`: `H_t(q)`. At `t = 1` the formula divides by zero, and Lean's
  convention `a / 0 = 0` makes it `0`. So `(t - 1) H_t(q) = 1 - ∑ qᵢ^t` holds only for
  `t ≠ 1`; at `t = 1` both sides vanish for a probability vector.
* `shannonEntropy q`: `H(q)`, using Mathlib's `Real.negMulLog x = -x ln x`.
* `sub_one_mul_tsallisEntropy`: `(t - 1) H_t(q) = 1 - ∑ q(s)^t` for `t ≠ 1`.
-/

namespace TextMagnitude

export LeanInterp (tsallisEntropy shannonEntropy sub_one_mul_tsallisEntropy)

end TextMagnitude
