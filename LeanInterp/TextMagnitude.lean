import LeanInterp.TextMagnitude.TextOrder
import LeanInterp.TextMagnitude.Texts
import LeanInterp.TextMagnitude.LanguageModel
import LeanInterp.TextMagnitude.Enrichment
import LeanInterp.TextMagnitude.Entropy
import LeanInterp.TextMagnitude.Magnitude
import LeanInterp.TextMagnitude.SizeFunctions
import LeanInterp.TextMagnitude.Mobius
import LeanInterp.TextMagnitude.MagnitudeFormula
import LeanInterp.TextMagnitude.MobiusPaths
import LeanInterp.TextMagnitude.PosetMagnitude
import LeanInterp.TextMagnitude.SubspaceMagnitude
import LeanInterp.TextMagnitude.FinalRemarks
import LeanInterp.TextMagnitude.WorkedExample
import LeanInterp.TextMagnitude.Generation
import LeanInterp.TextMagnitude.GenerationKernel
import LeanInterp.TextMagnitude.Counting
import LeanInterp.TextMagnitude.TsallisBounds
import LeanInterp.TextMagnitude.EntropyLimit
import LeanInterp.TextMagnitude.ModelExamples
import LeanInterp.TextMagnitude.MagnitudeEntropy
import LeanInterp.TextMagnitude.MagnitudeBounds
import LeanInterp.TextMagnitude.Homology

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# The magnitude of categories of texts (Bradley and Vigneaux, arXiv:2501.06662)

This is the root of the formalization. Each module covers part of the paper. See
`LeanInterp/TextMagnitude/STATUS.md` for the paper-to-Lean table.

Section 2, enriched categories from a language model:

* `TextOrder`: tokens, texts and the prefix poset `L≤N` (Section 2.1).
* `Texts`: the tree structure of `L≤N`, terminal texts, `T(x)`, `L_x` and `L_x^(1)`.
* `LanguageModel`: language models, `π(y | x)` (Definition 2.8), terminating states
  (Definition 2.7).
* `Enrichment`: enriched categories over commutative monoidal preorders (Definitions 2.11 and
  2.14), the `[0, 1]`-category `L` (Proposition 2.16) and the `[0, ∞]`-category `M` (Section
  2.17).
* `Generation`: Definition 2.8 as a product (Equation 1), Definition 2.7 unpacked, and
  Proposition 2.9: `π(- | x)` is a probability mass function on `T(x)`.
* `Counting`: the number of texts, of terminal and non-terminal texts and of each layer
  `L^(i)`, and the closed forms of Example 3.4.
* `ModelExamples`: deterministic, Markov and `n`-gram language models (Examples 2.3, 2.4 and
  2.5) and the completely random model, each with a concrete instance on two tokens.

Section 3, magnitude:

* `Entropy`: Tsallis and Shannon entropy.
* `TsallisBounds`: `H_t ≥ 0`, `H_t` of a point mass and of the uniform distribution, and the
  uniform distribution as the maximum (Introduction).
* `EntropyLimit`: `H_t → H` as `t → 1`, and `H(q) = -Z'(1)` for the partition function
  `Z(t) = ∑ q(s)^t` (Remark 3.11).
* `Magnitude`: size functions, zeta matrices and magnitude (Definition 3.1), and the magnitude
  function `Mag(tM)` of a language model.
* `SizeFunctions`: the size functions `e^{-tx}` on `[0, ∞]`, and a wild one that refutes the
  claim that there are no others (Section 3.1).
* `Mobius`: the Möbius function of the poset `L` (Example 3.3) and the inverse of `ζ_t`
  (Proposition 3.6, Corollaries 3.8 and 3.9).
* `MagnitudeFormula`: the magnitude function as a sum of Tsallis entropies (Proposition 3.10,
  Equation 10, Remark 3.11).
* `MobiusPaths`: the inverse of `ζ_t` as an alternating sum over chains (Proposition 3.6,
  Equations 8 and 9), Philip Hall's theorem for `L`, and Corollary 3.8 by the paper's route.
* `PosetMagnitude`: posets as categories enriched over truth values, agreement of `μ_L` with
  Mathlib's Möbius function (Section 3.2), and `Mag(L) = 1` (Example 3.4).
* `SubspaceMagnitude`: the magnitude function of the texts that extend a prompt (Remark 3.12).
* `MagnitudeEntropy`: the partition function `Z̃(t)`, Equation 12 (`f'(1)` is a sum of Shannon
  entropies), and the Gibbs state and its mean energy (Remark 3.11).
* `MagnitudeBounds`: the Introduction's bounds `#T(⊥) ≤ Mag(tM) ≤ (1 - n^(1-t)) K + #T(⊥)` for
  `t > 1`, strict monotonicity in one prompt, and the limits `t → ∞` and `t → 0`.
* `Homology`: magnitude homology (Section 3.13). The complex, `∂ ∘ ∂ = 0`, the groups
  `H_{0,ℓ}` and `H_{1,ℓ}` with explicit bases (Remark 3.15, items 1 and 2), and the vanishing of
  `H_{k,ℓ}` for `k ≥ 2`, which the paper conjectures, and the magnitude function as a weighted
  sum of Euler characteristics (Proposition 3.14, Equation 14).

Section 4, final remarks:

* `FinalRemarks`: perplexity as a zeta value, and diversity on terminating states as Shannon
  entropy.

Examples:

* `WorkedExample`: a biased coin that may stop, on two tokens with cutoff `N = 3`.
-/
