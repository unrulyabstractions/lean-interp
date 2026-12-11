import LeanInterp.Bridges.TextMagnitudeWanderings
import LeanInterp.EnrichedLanguage.Metric
import LeanInterp.EnrichedLanguage.Limits
import LeanInterp.EnrichedLanguage.SyntaxCategory

/-!
# Bridge: *Wanderings* Section 6 and the semantic category of Bradley, Terilla and Vlassopoulos

*Wanderings* measures how far apart two explanations are with the **semantic distance**
(Section 6): the log-ratio distance between the copresheaves `π(- | x)` and `π(- | y)`. Bradley,
Terilla and Vlassopoulos define a hom `Ĉ(f, g) = inf_c [f c, g c]` between any two copresheaves
(Lemma 2). This file proves they are the same thing, seen through `-ln`:

> the semantic distance from `f` to `g` is `-ln Ĉ(f, g)`.

* **Representables.** The distance from `π(- | x)` to `π(- | y)` is `-ln Ĉ(h^x, h^y)`, which is
  `d(y, x)` (`semanticDistance_representable`). This restates
  `Bridges.TextMagnitudeWanderings.semanticDistance_copresheaf` as the enriched hom.
* **Every function.** The identity `semanticDistance(f, g) = -ln Ĉ(f, g)` holds for all
  `[0, 1]`-valued functions, so it holds for the non-representable copresheaves of the paper: the
  weighted products, coproducts and implications (`semanticDistance_eq_nl_funHom`).
* **Consequences.** The distance is `0` exactly when `f ≤ g` pointwise, so conjunction `f × g` is
  at distance `0` from each conjunct (`semanticDistance_product_left`), and each disjunct is at
  distance `0` from the weighted disjunction with weights `1`
  (`semanticDistance_coproduct_right`).
-/

noncomputable section

open scoped unitInterval ENNReal
open TextMagnitude EnrichedLanguage CategoryTheory
open Bridges.TextMagnitudeWanderings (toContinuationModel)

namespace Bridges.EnrichedLanguageWanderings

variable {A : Type*} [Fintype A] {N : ℕ}

/-- **Wanderings' semantic distance is `-ln` of the hom of the semantic category.** For any two
`[0, 1]`-valued functions on strings, the log-ratio distance of Section 6 is `-ln Ĉ(f, g)`. -/
theorem semanticDistance_eq_nl_funHom {Str : Type*} (f g : Str → I) :
    Wanderings.semanticDistance.dist (Codiscrete.mk f) (Codiscrete.mk g) =
      nl (funHom f g) :=
  (nl_funHom f g).symm

/-- A copresheaf of the syntax category, as a function on texts. -/
theorem semanticDistance_copresheaf_eq {Str : Type*} {C : VCategory I Str} (f g : Copresheaf C) :
    Wanderings.semanticDistance.dist (Codiscrete.mk f.toFun) (Codiscrete.mk g.toFun) =
      nl ((semanticCategory C).hom f g) :=
  semanticDistance_eq_nl_funHom f.toFun g.toFun

/-- **The copresheaf `π(- | x)` of *Wanderings* is the representable `h^x` of the paper.** -/
theorem copresheaf_eq_representable (p : LanguageModel A) (x : Text A N) :
    (toContinuationModel p).copresheaf x =
      (representable p.syntaxCategory x).toFun :=
  rfl

/-- **Representables.** The semantic distance between the meanings of `x` and `y` is
`-ln Ĉ(h^x, h^y)`. -/
theorem semanticDistance_representable (p : LanguageModel A) (x y : Text A N) :
    Wanderings.semanticDistance.dist
        (Codiscrete.mk ((toContinuationModel p).copresheaf x))
        (Codiscrete.mk ((toContinuationModel p).copresheaf y)) =
      nl ((semanticCategory p.syntaxCategory).hom (representable p.syntaxCategory x)
        (representable p.syntaxCategory y)) :=
  semanticDistance_copresheaf_eq (representable p.syntaxCategory x)
    (representable p.syntaxCategory y)

/-- **Representables, with the answer.** That value is `d(y, x)`: the enriched Yoneda lemma
(Corollary 1) gives the same result as `semanticDistance_copresheaf`. -/
theorem semanticDistance_representable_eq_dist (p : LanguageModel A) (x y : Text A N) :
    nl ((semanticCategory p.syntaxCategory).hom (representable p.syntaxCategory x)
        (representable p.syntaxCategory y)) = p.dist y x := by
  rw [yoneda_fullyFaithful]
  rfl

/-- **The distance is zero exactly when `f ≤ g` pointwise.** The meaning `f` is then
"contained in" `g`. -/
theorem semanticDistance_eq_zero_iff {Str : Type*} (f g : Str → I) :
    Wanderings.semanticDistance.dist (Codiscrete.mk f) (Codiscrete.mk g) = 0 ↔ f ≤ g := by
  rw [semanticDistance_eq_nl_funHom, ← nl_one, ← funHom_eq_one_iff]
  exact ⟨fun h => le_antisymm (unitInterval.le_one _) (nl_le_nl_iff.1 h.le),
    fun h => by rw [h]⟩

/-- **A conjunction is at distance zero from each conjunct** (non-representable copresheaves). -/
theorem semanticDistance_product_left {Str : Type*} {C : VCategory I Str} (f g : Copresheaf C) :
    Wanderings.semanticDistance.dist (Codiscrete.mk (product f g).toFun)
      (Codiscrete.mk f.toFun) = 0 :=
  (semanticDistance_eq_zero_iff _ _).2 fun c => product_le_left f g c

/-- **A disjunction (weights `1`) is at distance zero from the side it absorbs**: `g` is at
distance `0` from `1 ⊔ ...`, because `max {f c, g c} ≥ g c`. -/
theorem semanticDistance_coproduct_right {Str : Type*} {C : VCategory I Str} (f g : Copresheaf C) :
    Wanderings.semanticDistance.dist (Codiscrete.mk g.toFun)
      (Codiscrete.mk (weightedCoproduct 1 f 1 g).toFun) = 0 :=
  (semanticDistance_eq_zero_iff _ _).2 fun c => by
    change g c ≤ weightedCoproduct 1 f 1 g c
    rw [weightedCoproduct_apply, one_mul, one_mul]
    exact le_max_right _ _

/-- **Sanity check.** For the uniform model on `Bool` with cutoff `2`, the semantic distance
from `h^{⊥ true}` to `h^⊥` is `ln 3`: positive and finite. So the bridge concerns genuinely
different meanings, not the zero distance of equal ones. -/
example : Wanderings.semanticDistance.dist
      (Codiscrete.mk ((toContinuationModel (LanguageModel.uniform Bool)).copresheaf
        Bridges.TextMagnitudeWanderings.rootTrue))
      (Codiscrete.mk ((toContinuationModel (LanguageModel.uniform Bool)).copresheaf
        Bridges.TextMagnitudeWanderings.rootTwo)) = ENNReal.ofReal (Real.log 3) := by
  rw [Bridges.TextMagnitudeWanderings.semanticDistance_copresheaf]
  exact Bridges.TextMagnitudeWanderings.uniform_dist_root_rootTrue

end Bridges.EnrichedLanguageWanderings
