import LeanInterp.EnrichedLanguage.SyntaxCategory
import LeanInterp.EnrichedLanguage.Metric
import LeanInterp.TextMagnitude.Magnitude
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bridge: Bradley, Terilla and Vlassopoulos and Bradley and Vigneaux

The syntax category `L` of *An enriched category theory of language* (Definition 4) is the
category of texts of *The magnitude of categories of texts enriched by language models*
(Proposition 2.16). This file states what that means.

* **Same category.** The syntax category is `p.unitIntervalCategory`, with no new definition
  (`syntaxCategory_eq`). Its metric `M` of Section 5 is the metric `d(x, y) = -ln π(y | x)` of
  Bradley and Vigneaux (`categoryMetric_syntaxCategory`, `lawvereCategory_eq_map`).
* **Magnitude is an invariant of `L`.** The magnitude function depends only on the syntax
  category: two models with the same `L` have the same `Mag(tM)`
  (`magnitudeFunction_eq_of_syntaxCategory_eq`).
* **Magnitude survives the Yoneda embedding.** The representable copresheaves, with the hom of
  the semantic category, have the transposed zeta matrix. A matrix and its transpose have the
  same sum of inverse entries, so the magnitude of the representables of `L̂` is `Mag(tM)`
  (`magnitude_representables`).
* **Where the two papers differ.** See `EnrichedLanguage/SyntaxCategory.lean` and
  `SubtextOrder.lean`: the order (substring against prefix, equal on texts), the end symbol and
  cutoff (only in Bradley and Vigneaux), and Equation 8 (true on chains only).
-/

noncomputable section

open scoped unitInterval ENNReal
open TextMagnitude EnrichedLanguage

namespace Bridges.EnrichedLanguageMagnitude

variable {A : Type*} [Fintype A] {N : ℕ} (p : LanguageModel A)

/-- **The two papers have the same category of texts.** The syntax category is the
`[0, 1]`-category of Proposition 2.16, hom for hom. -/
theorem syntaxCategory_eq : p.syntaxCategory (N := N) = p.unitIntervalCategory := rfl

/-- **The metric `M` of Section 5 is Bradley and Vigneaux's text metric** `d(x, y) = -ln π(y | x)`
(Section 2.17). -/
theorem categoryMetric_syntaxCategory :
    categoryMetric (p.syntaxCategory (N := N)) = p.toLawvereMetric := rfl

/-- **The `[0, ∞]`-category of Bradley and Vigneaux is the `-ln` image of the syntax
category.** -/
theorem lawvereCategory_eq_map :
    p.lawvereCategory (N := N) = p.syntaxCategory.map negLogHom negLogHom_monotone := rfl

/-- **Magnitude is an invariant of the syntax category.** If two models give the same `L`, they
give the same magnitude function. -/
theorem magnitudeFunction_eq_of_syntaxCategory_eq [DecidableEq A] (q : LanguageModel A)
    (h : p.syntaxCategory (N := N) = q.syntaxCategory (N := N)) (t : ℝ) :
    p.magnitudeFunction (N := N) t = q.magnitudeFunction (N := N) t := by
  have hl : p.lawvereCategory (N := N) = q.lawvereCategory (N := N) := by
    rw [lawvereCategory_eq_map, lawvereCategory_eq_map]
    exact congrArg (fun C => C.map negLogHom negLogHom_monotone) h
  unfold LanguageModel.magnitudeFunction
  rw [hl]

/-- **The Yoneda embedding transposes the zeta matrix.** The matrix of `e^{-t · (-ln Ĉ(h^x, h^y))}`
is the transpose of `ζ_t`, because `Ĉ(h^x, h^y) = L(y, x)` (Corollary 1). -/
theorem zeta_representables (t : ℝ) (x y : Text A N) :
    expScaled t (nl (funHom (representable p.syntaxCategory x) (representable p.syntaxCategory y)))
      = p.zeta t y x := by
  rw [yoneda_hom]
  rfl

/-- **Magnitude survives the Yoneda embedding.** The sum of the entries of the inverse of the
matrix `(x, y) ↦ e^{-t · (-ln Ĉ(h^x, h^y))}` is `Mag(tM)`. -/
theorem magnitude_representables [DecidableEq A] (t : ℝ) :
    ∑ x, ∑ y, Ring.inverse (Matrix.of fun x y : Text A N =>
      expScaled t (nl (funHom (representable p.syntaxCategory x)
        (representable p.syntaxCategory y)))) x y = p.magnitudeFunction (N := N) t := by
  have hT : (Matrix.of fun x y : Text A N =>
      expScaled t (nl (funHom (representable p.syntaxCategory x)
        (representable p.syntaxCategory y)))) = (p.zeta t).transpose :=
    Matrix.ext fun x y => zeta_representables p t x y
  have hinv : Ring.inverse (p.zeta (N := N) t).transpose =
      (Ring.inverse (p.zeta (N := N) t)).transpose := by
    rw [← Matrix.nonsing_inv_eq_ringInverse, ← Matrix.nonsing_inv_eq_ringInverse,
      Matrix.transpose_nonsing_inv]
  rw [hT, hinv, p.magnitudeFunction_eq]
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

end Bridges.EnrichedLanguageMagnitude
