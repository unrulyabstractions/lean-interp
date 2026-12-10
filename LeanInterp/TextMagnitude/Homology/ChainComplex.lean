import LeanInterp.TextMagnitude.Homology.Complex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The magnitude complex as a Mathlib chain complex (Section 3.13)

Mathlib has a general theory of chain complexes. This file packages the magnitude complex at a
fixed length `ℓ` as an object of that theory: a `ChainComplex (ModuleCat ℤ) ℕ`, whose object
in degree `k` is `MC_{k,ℓ}` and whose differential `k + 1 → k` is `∂_{k+1}`. The only input is
`∂ ∘ ∂ = 0`.

We do not compare Mathlib's `homology` of this complex with `LanguageModel.Homology`; the
results of this folder are stated for the latter.

Main declaration:

* `LanguageModel.magnitudeComplex`.
-/

namespace TextMagnitude

open CategoryTheory
open scoped NNReal

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A)

/-- **The magnitude complex at length `ℓ`** (Section 3.13) as a chain complex of abelian
groups indexed by `ℕ`. In degree `k` it is `MC_{k,ℓ}`, and the differential from degree
`k + 1` to degree `k` is `∂_{k+1}`. -/
noncomputable def magnitudeComplex (N : ℕ) (ℓ : ℝ≥0) : ChainComplex (ModuleCat.{_} ℤ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (p.Chains N k ℓ))
    (fun k => ModuleCat.ofHom (p.boundary N k ℓ))
    (fun k => by
      rw [← ModuleCat.ofHom_comp, p.boundary_comp_boundary]
      rfl)

/-- The object of the magnitude complex in degree `k` is the chain group `MC_{k,ℓ}`. -/
theorem magnitudeComplex_X (N k : ℕ) (ℓ : ℝ≥0) :
    (p.magnitudeComplex N ℓ).X k = ModuleCat.of ℤ (p.Chains N k ℓ) := rfl

/-- The differential of the magnitude complex from degree `k + 1` to `k` is `∂_{k+1}`. -/
theorem magnitudeComplex_d (N k : ℕ) (ℓ : ℝ≥0) :
    (p.magnitudeComplex N ℓ).d (k + 1) k = ModuleCat.ofHom (p.boundary N k ℓ) := by
  simp [magnitudeComplex]

end LanguageModel

end TextMagnitude
