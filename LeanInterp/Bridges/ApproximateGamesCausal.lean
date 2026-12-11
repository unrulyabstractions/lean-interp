import LeanInterp.ApproximateGames.Metric
import LeanInterp.CausalAbstraction.Approximate

/-!
# Bridge: error budgets in approximate games and approximate causal abstraction

Ghani, *A Category Theoretic Approach to Compositional Approximation in Game Theory*
(arXiv 2509.20932) and Geiger et al., *Causal Abstraction* (arXiv 2301.04709), Definition 41.

**The shared question.** Both papers grade an approximation by one number and ask how that number
behaves when two approximations are chained.

* In games, `T_ε (T_δ G) ⊆ T_{ε + δ} G` (`SelFun.approx_approx_le`). Errors add, because the
  sup metric obeys the triangle inequality.
* In causal abstraction, a high-level model `M'` approximates `M` with score `η` (Equation 6).
  If `M''` approximates `M'` with score `η'`, how well does `M''` approximate `M`?

Geiger et al. state no composition result. The score is an expectation of a similarity, and a
similarity need not compose. For the exact-match similarity it does: the loss `1 − score` is the
probability that the translated solution is wrong, and a union bound adds the two losses. We prove
this as `approximationScore_comp_ge`, which is the causal counterpart of `approx_approx_le`.

**What the two results share, and what they do not.** Both say that a graded error is subadditive
along a chain. The games result is about a sup metric on utility functions. The causal result is
about the probability of a mismatch under a distribution on interventions. We prove no common
statement of the two: the first is a containment of sets of equilibria, the second an inequality
between expectations. The first needs no distribution, and the second needs one.

The theorem has no hypotheses beyond finiteness of the set of interventions. We therefore give no
separate non-degenerate instance of the hypotheses.
-/

namespace Bridges.ApproximateGamesCausal

open LeanInterp CausalAbstraction

universe u v u' v' u'' v''

variable {V : Type u} {Val : V → Type v} {V' : Type u'} {Val' : V' → Type v'}
  {V'' : Type u''} {Val'' : V'' → Type v''}
  [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)] [∀ X, Nonempty (Val'' X)]

/-- Composition of partial translations: translate by `τ₁`, then by `τ₂` when `τ₁` is defined. -/
def composeTranslation (τ₁ : TotalSetting Val → Option (TotalSetting Val'))
    (τ₂ : TotalSetting Val' → Option (TotalSetting Val'')) :
    TotalSetting Val → Option (TotalSetting Val'') :=
  fun v => (τ₁ v).bind τ₂

omit [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)] [∀ X, Nonempty (Val'' X)] in
/-- Pointwise, the exact match of a composite is at least the two matches added, minus one. If
both pieces match, the composite matches. -/
theorem exactMatch_comp_ge (τ₁ : TotalSetting Val → Option (TotalSetting Val'))
    (τ₂ : TotalSetting Val' → Option (TotalSetting Val''))
    (v : TotalSetting Val) (w : TotalSetting Val') (u : TotalSetting Val'') :
    exactMatch (τ₁ v) w + exactMatch (τ₂ w) u - 1 ≤ exactMatch (composeTranslation τ₁ τ₂ v) u := by
  unfold exactMatch composeTranslation
  by_cases h₁ : τ₁ v = some w
  · by_cases h₂ : τ₂ w = some u
    · simp [h₁, h₂]
    · simp only [h₁, h₂, ite_true, ite_false, Option.bind_some]
      norm_num
  · simp only [h₁, ite_false]
    split_ifs <;> norm_num

/-- **Errors add along a chain of approximate abstractions.** Let `M'` approximate `M` with
exact-match score `a` along `τ₁`, and `M''` approximate `M'` with score `b` along `τ₂`, where the
second step reads the interventions that the first step produced. Then `M''` approximates `M`
along the composite translation with score at least `a + b − 1`. In terms of losses
`1 − score`, the losses add. This is the causal counterpart of
`ApproximateGames.SelFun.approx_approx_le`. -/
theorem approximationScore_comp_ge {ι : Type*} [Finite ι] (P : PMF ι)
    (τ₁ : TotalSetting Val → Option (TotalSetting Val'))
    (τ₂ : TotalSetting Val' → Option (TotalSetting Val''))
    (M : CausalModel Val) (M' : CausalModel Val') (M'' : CausalModel Val'')
    (realize : ι → Interventional Val) (mid : ι → Interventional Val')
    (target : ι → Interventional Val'') :
    approximationScore expectation P exactMatch τ₁ M M' realize mid +
        approximationScore expectation P exactMatch τ₂ M' M'' mid target - 1 ≤
      approximationScore expectation P exactMatch (composeTranslation τ₁ τ₂) M M''
        realize target := by
  have := Fintype.ofFinite ι
  unfold approximationScore
  simp only [expectation_eq_sum]
  have hP : ∑ i, (P i).toReal = 1 := by
    have := expectation_const P 1
    rw [expectation_eq_sum] at this
    simpa using this
  have : ∑ i, (P i).toReal *
      (exactMatch (τ₁ (M.intervene (realize i)).solve) (M'.intervene (mid i)).solve +
        exactMatch (τ₂ (M'.intervene (mid i)).solve) (M''.intervene (target i)).solve - 1) ≤
      ∑ i, (P i).toReal * exactMatch (composeTranslation τ₁ τ₂ (M.intervene (realize i)).solve)
        (M''.intervene (target i)).solve :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (exactMatch_comp_ge τ₁ τ₂ _ _ _) ENNReal.toReal_nonneg
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_one, hP] at this
  linarith

end Bridges.ApproximateGamesCausal
