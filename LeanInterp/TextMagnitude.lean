import LeanInterp.TextMagnitude.Texts
import LeanInterp.TextMagnitude.LanguageModel
import LeanInterp.TextMagnitude.Enrichment
import LeanInterp.TextMagnitude.Entropy
import LeanInterp.TextMagnitude.Magnitude

-- The root file only gathers imports, so it has no copyright header.
set_option linter.style.header false

/-!
# The magnitude of categories of texts (Bradley and Vigneaux, arXiv:2501.06662)

This is the root of the formalization. Each module covers part of the paper. See
`LeanInterp/TextMagnitude/STATUS.md` for the paper-to-Lean table.

Section 2, enriched categories from a language model:

* `Texts`: tokens, texts and the prefix poset `L≤N` (Section 2.1).
* `LanguageModel`: language models, `π(y | x)` (Definition 2.8), terminating states
  (Definition 2.7).
* `Enrichment`: enriched categories over commutative monoidal preorders (Definitions 2.11 and
  2.14), the `[0, 1]`-category `L` (Proposition 2.16) and the `[0, ∞]`-category `M` (Section
  2.17).

Section 3, magnitude:

* `Entropy`: Tsallis and Shannon entropy.
* `Magnitude`: size functions, zeta matrices and magnitude (Definition 3.1), and the magnitude
  function `Mag(tM)` of a language model.
-/
