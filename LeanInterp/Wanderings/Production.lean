import LeanInterp.Wanderings.Observational
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Topology.UnitInterval

/-!
# The production model as an explanation (Section 6, Equation 6.1)

"The LLM model itself can be thought of as an explanation, one with perfect faithfulness."
The paper writes `𝔼_prod = (Arch_θ, Seqs, L̂_sem)`. Its inputs are the valid strings of
Equation 3.2. Its observations are all `[0, 1]`-valued functions on strings. The mechanism
sends a prompt `x` to its copresheaf `h_x`, which holds the probability `π(y | x)` of every
continuation `y` (Equations 3.7 and 4.1).

**A modelling choice that matters.** A gap `φ : 𝘐𝕐 ∘ 𝕐_t ⇒ 𝕐_p` is a natural transformation,
so it needs an arrow from each transported target observation to the matching proxy
observation. If the observation category were discrete (a bare set, as in Equation 7.1),
such arrows exist only between equal observations, and every gap would have size zero.
We therefore make observation categories *codiscrete*: exactly one arrow between any two
objects (Mathlib's `Codiscrete`). Then every comparison exists, and its size is measured by
the Lawvere metric, as Section 6 intends.

Main declarations:

* `TokenString`, `Seqs`: valid strings of Equation 3.2.
* `ContinuationModel`: a language model, through its continuation probabilities `π(y | x)`.
* `productionExplanation`, `productionExplanation_idealPrediction`: Equation 6.1.
* `negLog`, `semanticDistance`: the log-ratio distance on observations.
* `compareModels`, `compareModels_residual`: any two models over the same strings are
  related by an interpretation whose observational residual is the largest log-ratio gap.
-/

noncomputable section

namespace Wanderings

open CategoryTheory Functor
open scoped ENNReal unitInterval

/-! ### Valid strings (Equation 3.2) -/

/-- A string of core tokens after the start token `t_sos`, with a flag saying whether it ends
with the end token `t_eos` (Section 3). -/
structure TokenString (Token : Type*) where
  /-- The core tokens, after `t_sos`. -/
  tokens : List Token
  /-- Whether the string is finished, that is, ends with `t_eos`. -/
  finished : Bool

/-- **Valid strings** `Seqs` (Equation 3.2), for a context window `N_cutoff`. A finished text
has fewer than `N_cutoff - 1` core tokens; an unfinished one has at most `N_cutoff - 1`. -/
def Seqs (Token : Type*) (cutoff : ℕ) : Type _ :=
  {s : TokenString Token //
    if s.finished then s.tokens.length < cutoff - 1 else s.tokens.length ≤ cutoff - 1}

/-! ### Language models and the production explanation (Equation 6.1) -/

/-- **A language model, seen through its continuation probabilities** (Equations 3.7 and
4.1). `prob x y` is `π(y | x)`, the probability that `y` extends `x` (zero when `y` does not
extend `x`). We keep the architecture abstract: the paper's `Arch_θ` matters only through
these numbers. -/
structure ContinuationModel (Str : Type*) where
  /-- `π(y | x) ∈ [0, 1]`. -/
  prob : Str → Str → I

variable {Str : Type*}

/-- The semantic observation of a prompt: its copresheaf `h_x = π(- | x)` (Equation 4.1). -/
def ContinuationModel.copresheaf (M : ContinuationModel Str) (x : Str) : Str → I := M.prob x

/-- The production mechanism: send each prompt `x` to its copresheaf `h_x`. Inputs form a
discrete category; observations form the codiscrete category on all `[0, 1]`-valued
functions on strings. -/
def productionMechanism (M : ContinuationModel Str) : Discrete Str ⥤ Codiscrete (Str → I) :=
  Discrete.functor fun x => Codiscrete.mk (M.copresheaf x)

/-- **The production explanation** `𝔼_prod` (Equation 6.1). The index category covers every
prompt, the evaluation is the identity, and the observation is the mechanism itself. -/
def productionExplanation (M : ContinuationModel Str) :
    Explanation (Discrete Str) (Discrete Str) (Codiscrete (Str → I)) (Codiscrete (Str → I)) :=
  Explanation.ofMechanism (𝟭 _) (productionMechanism M)

/-- **"One with perfect faithfulness"** (Section 6). The production explanation observes
exactly what it predicts: it satisfies Ideal Prediction (Equation 5.3). -/
theorem productionExplanation_idealPrediction (M : ContinuationModel Str) :
    (productionExplanation M).IdealPrediction :=
  Explanation.ofMechanism_idealPrediction _ _

/-! ### Comparing two models -/

/-- `-log p` with values in `[0, ∞]`, and `-log 0 = ∞`: the shared `LeanInterp.negLog`, restricted
to probabilities in `[0, 1]`. -/
abbrev negLog (p : I) : ℝ≥0∞ := LeanInterp.negLog p

/-- **The log-ratio distance on semantic observations** (Section 6, Observational
Faithfulness). Pull the log-ratio distance back along `h ↦ -log ∘ h`. The distance from `h`
to `h'` is the largest log-ratio `log (h z / h' z)` over strings `z`. -/
def semanticDistance : LawvereMetric (Codiscrete (Str → I)) :=
  logRatioDistance.comap fun h z => negLog (h.as z)

/-- **Every two models over the same strings are related by an interpretation** (Section 6).
"The observations of two models are objects of one category." The transport is the
identity and the unique comparison of the codiscrete category is the mechanism gap. -/
def compareModels (target proxy : ContinuationModel Str) :
    BasicInterpretation (productionMechanism target) (productionMechanism proxy) where
  observationTransport := 𝟭 _
  mechanismGap := Codiscrete.natTrans

/-- The observational residual of `compareModels` is the largest log-ratio gap between the
two models' copresheaves, over all prompts. -/
theorem compareModels_residual (target proxy : ContinuationModel Str) :
    (compareModels target proxy).observationalResidual semanticDistance (𝟭 _) =
      ⨆ x : Discrete Str, semanticDistance.dist (Codiscrete.mk (target.copresheaf x.as))
        (Codiscrete.mk (proxy.copresheaf x.as)) := rfl

end Wanderings
