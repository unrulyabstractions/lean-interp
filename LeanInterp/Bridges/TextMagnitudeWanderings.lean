import LeanInterp.TextMagnitude.MagnitudeEntropy
import LeanInterp.Wanderings.CircuitTracing
import LeanInterp.Wanderings.Production

/-!
# Bridge: Bradley–Vigneaux's language model in Rios-Sialer's *Wanderings*

Bradley and Vigneaux (*The magnitude of categories of texts enriched by language models*)
start from an autoregressive language model. It gives each prompt a next-symbol distribution
`p(- | x)` on `A ∪ {†}`. From it they build the probabilities `π(y | x)` of growing a text `x`
into `y`, and the asymmetric distance `d(x, y) = -ln π(y | x)` on texts (Section 2.17).

Rios-Sialer (*Wanderings*) studies explanations of a language model. Section 6 measures the
size of a gap with a Lawvere metric. Section 7 (Equation 7.1) takes as observations "the set of
all next-token distributions", and Equation 7.4 reads each one through its most likely token.

This file connects the two.

* **Next-symbol distributions are the observations of Section 7.** A Bradley–Vigneaux model is
  the same thing as a mechanism from prompts to Equation 7.1's distributions
  (`languageModelEquiv`). The one difference is the alphabet. *Wanderings* adds a start symbol
  `t_sos` to `A_ext`, which a model never predicts (`addStartSymbol`,
  `startPointMass_not_mem_range`).
* **The text metric is a Lawvere metric in the sense of Section 6.** Gap sizes can be measured
  in it (`gapSize_textMetric_eq_zero_iff`). Unlike total variation and the Jensen-Shannon
  distance, it is not symmetric, so it is no extended metric
  (`textMetric_not_isSymmetric`). It is skeletal, so its symmetrization is one
  (`textEMetricSpace`).
* **The semantic distance of Section 6 is the text metric, reversed.** On a model's own
  prompts, the log-ratio distance between the copresheaves `π(- | x)` and `π(- | y)` is exactly
  `d(y, x)` (`semanticDistance_copresheaf`). This is the enriched Yoneda lemma.
* **Top-1 is nearest-neighbour search in the text metric.** The argmax token of Equation 7.4 is
  the one-step continuation closest to the prompt (`isArgmax_nearest`, `isNearest_iff`). Top-1
  cannot tell apart two models that the text metric separates (`top1_cannot_separate`).
* **Magnitude measures distance from uniform in KL.** The slope of the magnitude function at
  `t = 1` is `∑_x (ln (#A + 1) - D(p_x ‖ u))` (`hasDerivAt_magnitudeFunction_one_klDiv`). So it
  is largest exactly for the completely random model (`deriv_magnitudeFunction_one_eq_max_iff`).
* **Jensen-Shannon is a limit of Tsallis gaps.** The Tsallis entropy of the midpoint minus the
  mean Tsallis entropy tends to `JS(p, q)` as `t → 1` (`tendsto_tsallisGap_jsDivergence`).
-/

noncomputable section

namespace Bridges.TextMagnitudeWanderings

open CategoryTheory Filter Topology Finset
open scoped ENNReal

open TextMagnitude (LanguageModel Text)
open Wanderings.CircuitTracing (NextTokenDistribution IsArgmax)

variable {A : Type*} [Fintype A]

/-! ### Next-symbol distributions are the observations of Section 7 -/

/-- **The next-symbol distribution of a prompt, as an observation of *Wanderings* Section 7.**
Bradley and Vigneaux's `p(- | ⊥a)` on `A ∪ {†}` is a point of Equation 7.1's simplex
`𝒴 = {y : A_ext → [0, 1] | Σ_z y(z) = 1}`, with `† = t_eos` written `none`. -/
def nextTokenDistribution (p : LanguageModel A) (prompt : List A) :
    NextTokenDistribution (Option A) :=
  ⟨p.next prompt, p.next_nonneg prompt, p.sum_next prompt⟩

/-- **A language model is a mechanism into Equation 7.1's observations.** Bradley and
Vigneaux's models on `A` are exactly the maps from prompts to next-token distributions on
`A ∪ {†}`. -/
def languageModelEquiv :
    LanguageModel A ≃ (List A → NextTokenDistribution (Option A)) where
  toFun := nextTokenDistribution
  invFun m :=
    { next := fun prompt => (m prompt).val
      next_nonneg := fun prompt => (m prompt).property.1
      sum_next := fun prompt => (m prompt).property.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The target explanation of Section 7 for a Bradley–Vigneaux model** (Equations 7.1 and
7.3): every prompt is a case, and the mechanism observes `y = p(- | x)`. -/
def targetExplanation (p : LanguageModel A) :=
  Wanderings.CircuitTracing.mechanismExplanation (nextTokenDistribution p)

/-- The observation at a prompt is the one-step probability of the text metric: the weight of
the symbol `c` after an unfinished text `x` is `π(xc | x)`. -/
theorem nextTokenDistribution_apply (p : LanguageModel A) {N : ℕ} (x : Text A N)
    (c : Option A) (hx : x.finished = false) (hlen : x.length < N) :
    (nextTokenDistribution p x.body).val c = p.prob (x.extend c hx hlen) x :=
  (p.prob_extend x c hx hlen).symm

/-- Equation 7.1's simplex is the shared notion of a probability vector,
`LeanInterp.IsProbabilityVector`. -/
theorem mem_nextTokenDistribution_iff {Token : Type*} [Fintype Token] (y : Token → ℝ) :
    LeanInterp.IsProbabilityVector y ↔ (∀ z, 0 ≤ y z) ∧ ∑ z, y z = 1 :=
  Iff.rfl

/-! ### The start symbol: where the two alphabets differ

*Wanderings* (Section 3) writes `A_ext = A_core ∪ {t_sos, t_eos}`. Bradley and Vigneaux's next
symbol ranges over `A ∪ {†}`, with no start symbol, because `⊥` only begins a text. We model
`A_ext` as `Option (Option A)`: `none` is `t_sos`, `some none` is `t_eos = †`, and
`some (some a)` is the token `a`. -/

/-- The extended alphabet `A_ext = A ∪ {t_eos} ∪ {t_sos}` of *Wanderings*. -/
abbrev ExtendedAlphabet (A : Type*) := Option (Option A)

/-- Put a next-symbol distribution on `A_ext` by giving the start symbol probability `0`. -/
def addStartSymbol (y : NextTokenDistribution (Option A)) :
    NextTokenDistribution (ExtendedAlphabet A) :=
  ⟨fun z => z.elim 0 y.val, fun z => by cases z <;> simp [y.property.1], by
    rw [Fintype.sum_option]
    simpa using y.property.2⟩

/-- Adding the start symbol loses nothing: different distributions stay different. -/
theorem addStartSymbol_injective :
    Function.Injective (addStartSymbol : NextTokenDistribution (Option A) → _) := by
  intro y y' h
  apply Subtype.ext
  funext c
  exact congrFun (congrArg Subtype.val h) (some c)

/-- The distribution that surely emits the start symbol `t_sos`. It is in Equation 7.1's
simplex over `A_ext`. -/
def startPointMass : NextTokenDistribution (ExtendedAlphabet A) :=
  ⟨fun z => if z = none then 1 else 0, fun z => by dsimp only; split_ifs <;> norm_num, by
    rw [Fintype.sum_option]
    simp⟩

/-- **The two observation sets differ.** No Bradley–Vigneaux distribution, moved to `A_ext`,
is the point mass on `t_sos`. So Equation 7.1's simplex over `A_ext` is strictly larger than
the set of next-symbol distributions a model can produce. -/
theorem startPointMass_not_mem_range (y : NextTokenDistribution (Option A)) :
    addStartSymbol y ≠ startPointMass := fun h => by
  have atStart := congrFun (congrArg Subtype.val h) none
  simp [addStartSymbol, startPointMass] at atStart

/-! ### The text metric is a Lawvere metric of Section 6 -/

section TextMetric

variable (p : LanguageModel A) {N : ℕ}

/-- **The text metric as a distance on observations** (Section 6). Texts form a codiscrete
category of observations, as in `Wanderings.Production`, and `d(x, y) = -ln π(y | x)` measures
them. -/
def textObservationMetric : Wanderings.LawvereMetric (Codiscrete (Text A N)) :=
  p.toLawvereMetric.comap Codiscrete.as

/-- **A gap measured in the text metric is zero exactly when every proxy text is a sure
continuation of the matching target text**: `π(G i | F i) = 1` for every case `i`. -/
theorem gapSize_textMetric_eq_zero_iff {Index : Type*} [Category Index]
    (F G : Index ⥤ Codiscrete (Text A N)) :
    (textObservationMetric p).gapSize F G = 0 ↔
      ∀ i, p.prob (G.obj i).as (F.obj i).as = 1 := by
  change (⨆ i, p.dist (F.obj i).as (G.obj i).as) = 0 ↔ _
  rw [ENNReal.iSup_eq_zero]
  exact forall_congr' fun i => p.dist_eq_zero_iff _ _

/-- **The symmetrized text metric is an extended metric** on texts (Mathlib's
`EMetricSpace`): `max (d(x, y), d(y, x))`. It is finite only between a text and its sure-enough
extensions. -/
abbrev textEMetricSpace : EMetricSpace (Text A N) :=
  (p.toLawvereMetric (N := N)).symmetrize.toEMetricSpace
    (LeanInterp.LawvereMetric.symmetrize_isSymmetric _)
    (LeanInterp.LawvereMetric.symmetrize_isSeparated p.toLawvereMetric_isSkeletal)

end TextMetric

/-! ### A concrete model: the completely random model on `Bool` with cutoff `2` -/

/-- The root text `⊥` with cutoff `2`. -/
def rootTwo {A : Type*} : Text A 2 := Text.root (by norm_num)

/-- The root text is unfinished. -/
theorem rootTwo_finished {A : Type*} : (rootTwo : Text A 2).finished = false := rfl

/-- The root text has length `1`, below the cutoff `2`. -/
theorem rootTwo_length {A : Type*} : (rootTwo : Text A 2).length < 2 := by
  rw [rootTwo, Text.root_length]
  norm_num

/-- The text `⊥ true`, one token after the root. -/
def rootTrue : Text Bool 2 := rootTwo.extend (some true) rootTwo_finished rootTwo_length

/-- Under the completely random model on `Bool`, `d(⊥, ⊥ true) = ln 3`. -/
theorem uniform_dist_root_rootTrue :
    (LanguageModel.uniform Bool).dist rootTwo rootTrue = ENNReal.ofReal (Real.log 3) := by
  have hprob : (LanguageModel.uniform Bool).prob rootTrue rootTwo = 1 / 3 := by
    rw [rootTrue, LanguageModel.prob_extend, LanguageModel.uniform_next, Fintype.card_bool]
    norm_num
  rw [LanguageModel.dist, hprob, LeanInterp.negLog_of_pos (by norm_num), one_div, Real.log_inv,
    neg_neg]

/-- Under the completely random model, `⊥` is infinitely far from `⊥ true`'s point of view:
`d(⊥ true, ⊥) = ∞`, because `⊥ true` does not extend to `⊥`. -/
theorem uniform_dist_rootTrue_root :
    (LanguageModel.uniform Bool).dist rootTrue rootTwo = ⊤ := by
  apply LanguageModel.dist_eq_top_of_not_le
  intro h
  have lengths := Text.length_le_length h
  have rootLength : (rootTwo : Text Bool 2).length = 1 := rfl
  have trueLength : rootTrue.length = 2 := rfl
  omega

/-- **The text metric is not symmetric**, so it is not an extended pseudometric. Total
variation and the Jensen-Shannon distance of *Wanderings* Section 6 are symmetric; the text
metric of Bradley and Vigneaux genuinely needs Lawvere's asymmetric notion. Here the random
model on `Bool` has `d(⊥, ⊥ true) = ln 3` but `d(⊥ true, ⊥) = ∞`. -/
theorem textMetric_not_isSymmetric :
    ¬ ((LanguageModel.uniform Bool).toLawvereMetric (N := 2)).IsSymmetric := fun h => by
  have swapped := h rootTwo rootTrue
  change (LanguageModel.uniform Bool).dist rootTwo rootTrue =
    (LanguageModel.uniform Bool).dist rootTrue rootTwo at swapped
  rw [uniform_dist_root_rootTrue, uniform_dist_rootTrue_root] at swapped
  exact ENNReal.ofReal_ne_top swapped

/-- No extended pseudometric on texts has the text metric as its distance. -/
theorem textMetric_not_ofEMetric :
    ¬ ∃ m : PseudoEMetricSpace (Text Bool 2),
      @LeanInterp.LawvereMetric.ofEMetric _ m = (LanguageModel.uniform Bool).toLawvereMetric := by
  rintro ⟨m, hm⟩
  apply textMetric_not_isSymmetric
  rw [← hm]
  exact @LeanInterp.LawvereMetric.ofEMetric_isSymmetric _ m

/-- **Sanity check for `gapSize_textMetric_eq_zero_iff`.** With the random model, the gap from
the constant functor at `⊥` to the constant functor at `⊥ true` has size `ln 3`: positive and
finite, so the theorem's condition fails in a non-trivial way. -/
theorem gapSize_root_rootTrue :
    (textObservationMetric (LanguageModel.uniform Bool) (N := 2)).gapSize
        ((Functor.const (Discrete Unit)).obj (Codiscrete.mk rootTwo))
        ((Functor.const (Discrete Unit)).obj (Codiscrete.mk rootTrue)) =
      ENNReal.ofReal (Real.log 3) := by
  change (⨆ _ : Discrete Unit, (LanguageModel.uniform Bool).dist rootTwo rootTrue) = _
  rw [ciSup_const, uniform_dist_root_rootTrue]

/-! ### The semantic distance of Section 6 is the text metric, reversed -/

section Semantic

variable (p : LanguageModel A) {N : ℕ}

/-- **A Bradley–Vigneaux model as a *Wanderings* continuation model** (Equations 3.7 and 4.1):
the probability that `y` extends `x` is `π(y | x)`. -/
def toContinuationModel : Wanderings.ContinuationModel (Text A N) :=
  ⟨fun x y => p.probUnit y x⟩

/-- `-log` of the copresheaf `h_x = π(- | x)` is the text metric `d(x, -)`. -/
theorem negLog_copresheaf (x z : Text A N) :
    Wanderings.negLog ((toContinuationModel p).copresheaf x z) = p.dist x z := rfl

/-- **The semantic distance of *Wanderings* is the text metric, reversed.** On the model's own
prompts, the log-ratio distance from the copresheaf `π(- | x)` to the copresheaf `π(- | y)`
is exactly `d(y, x) = -ln π(x | y)`. This is the enriched Yoneda lemma
(`LeanInterp.LawvereMetric.logRatioDistance_yoneda`): the copresheaves remember every distance of
Bradley and Vigneaux's category `M`, with arrows reversed. -/
theorem semanticDistance_copresheaf (x y : Text A N) :
    Wanderings.semanticDistance.dist
        (Codiscrete.mk ((toContinuationModel p).copresheaf x))
        (Codiscrete.mk ((toContinuationModel p).copresheaf y)) =
      p.dist y x :=
  p.toLawvereMetric.logRatioDistance_yoneda x y

/-- **Comparing two Bradley–Vigneaux models in *Wanderings*.** The observational residual of
`Wanderings.compareModels` between two models on the same texts is the largest excess of the
proxy's text distance over the target's: `sup_x sup_z (d_q(x, z) - d_p(x, z))`. -/
theorem compareModels_residual_textMetric (q : LanguageModel A) :
    (Wanderings.compareModels (toContinuationModel p (N := N))
        (toContinuationModel q)).observationalResidual Wanderings.semanticDistance (𝟭 _) =
      ⨆ x : Discrete (Text A N), ⨆ z, (q.dist x.as z - p.dist x.as z) := rfl

end Semantic

/-! ### Top-1 is nearest-neighbour search in the text metric -/

section TopOne

variable (p : LanguageModel A) {N : ℕ}

/-- The text distance to a one-step continuation is the surprisal of its symbol:
`d(x, xc) = -ln p(c | x)`. -/
theorem dist_extend (x : Text A N) (c : Option A) (hx : x.finished = false)
    (hlen : x.length < N) :
    p.dist x (x.extend c hx hlen) = LeanInterp.negLog (p.next x.body c) := by
  rw [LanguageModel.dist, p.prob_extend x c hx hlen]

/-- **A one-step continuation is nearest in the text metric exactly when its symbol is most
likely.** For an unfinished text `x` below the cutoff and a symbol `c⋆`, the continuation `xc⋆`
is at least as close to `x` as every `xc` if and only if `p(c | x) ≤ p(c⋆ | x)` for every
`c`. -/
theorem isNearest_iff (x : Text A N) (hx : x.finished = false) (hlen : x.length < N)
    (best : Option A) :
    (∀ c, p.dist x (x.extend best hx hlen) ≤ p.dist x (x.extend c hx hlen)) ↔
      ∀ c, p.next x.body c ≤ p.next x.body best := by
  simp only [dist_extend]
  refine forall_congr' fun c => ⟨fun h => ?_, fun h => LeanInterp.negLog_le_negLog
    (p.next_nonneg _ _) h⟩
  exact LeanInterp.le_of_negLog_le_negLog (p.next_nonneg _ _) (p.next_le_one _ _)
    (p.next_nonneg _ _) (p.next_le_one _ _) h

/-- **Equation 7.4 for a Bradley–Vigneaux model: the top-1 token is the nearest continuation.**
For any argmax map `g` and any unfinished text `x` below the cutoff, appending the top-1 symbol
`g(p(- | x))` gives the one-step continuation closest to `x` in the text metric. -/
theorem isArgmax_nearest {g : NextTokenDistribution (Option A) → Option A} (hg : IsArgmax g)
    (x : Text A N) (hx : x.finished = false) (hlen : x.length < N) (c : Option A) :
    p.dist x (x.extend (g (nextTokenDistribution p x.body)) hx hlen) ≤
      p.dist x (x.extend c hx hlen) :=
  (isNearest_iff p x hx hlen _).2 (hg (nextTokenDistribution p x.body)) c

end TopOne

/-- **Sanity check for `isArgmax_nearest`.** Its hypotheses hold in a non-degenerate case: an
argmax map exists, and the root `⊥` of the random model on `Bool` with cutoff `2` is unfinished
and below the cutoff. -/
example : (∃ g : NextTokenDistribution (Option Bool) → Option Bool, IsArgmax g) ∧
    (rootTwo : Text Bool 2).finished = false ∧ (rootTwo : Text Bool 2).length < 2 :=
  ⟨Wanderings.CircuitTracing.exists_argmax, rootTwo_finished, rootTwo_length⟩

/-- A model on one token that ends the text with probability `stop` and otherwise emits the
token. -/
def stopModel (stop : ℝ) (h0 : 0 ≤ stop) (h1 : stop ≤ 1) : LanguageModel Unit where
  next _ c := if c = none then stop else 1 - stop
  next_nonneg _ c := by split_ifs <;> linarith
  sum_next _ := by simp [Fintype.sum_option]

/-- The model that stops with probability `0.6`. -/
def sixtyModel : LanguageModel Unit := stopModel 0.6 (by norm_num) (by norm_num)

/-- The model that stops with probability `0.7`. -/
def seventyModel : LanguageModel Unit := stopModel 0.7 (by norm_num) (by norm_num)

/-- Every argmax map picks the end symbol `†` for a model that stops with probability above
one half. -/
theorem argmax_stopModel {g : NextTokenDistribution (Option Unit) → Option Unit}
    (hg : IsArgmax g) {stop : ℝ} (h0 : 0 ≤ stop) (h1 : stop ≤ 1) (half : 1 / 2 < stop)
    (prompt : List Unit) :
    g (nextTokenDistribution (stopModel stop h0 h1) prompt) = none := by
  have best := hg (nextTokenDistribution (stopModel stop h0 h1) prompt) none
  rcases hcase : g (nextTokenDistribution (stopModel stop h0 h1) prompt) with _ | u
  · rfl
  · rw [hcase] at best
    simp only [nextTokenDistribution, stopModel, ↓reduceIte, reduceCtorEq] at best
    linarith

/-- **Top-1 cannot separate two models that the text metric separates** (Section 7, after
Equation 7.5, for Bradley–Vigneaux models). The models that stop with probability `0.6` and
`0.7` are different. Every argmax map gives them the same top-1 prediction on every prompt, so
they have the same top-1 view. Yet their text metrics differ: `d(⊥, ⊥†)` is `-ln 0.6` for one
and `-ln 0.7` for the other. -/
theorem top1_cannot_separate {g : NextTokenDistribution (Option Unit) → Option Unit}
    (hg : IsArgmax g) :
    sixtyModel ≠ seventyModel ∧
      Wanderings.CircuitTracing.top1View g (nextTokenDistribution sixtyModel) =
        Wanderings.CircuitTracing.top1View g (nextTokenDistribution seventyModel) ∧
      sixtyModel.dist rootTwo (rootTwo.extend none rootTwo_finished rootTwo_length) ≠
        seventyModel.dist rootTwo (rootTwo.extend none rootTwo_finished rootTwo_length) := by
  have sameTop : g ∘ nextTokenDistribution sixtyModel = g ∘ nextTokenDistribution seventyModel :=
    funext fun prompt => (argmax_stopModel hg _ _ (by norm_num) prompt).trans
      (argmax_stopModel hg _ _ (by norm_num) prompt).symm
  refine ⟨fun h => ?_, (Wanderings.CircuitTracing.sameTop1_iff g _ _).1 sameTop, ?_⟩
  · have := congrArg (fun m : LanguageModel Unit => m.next [] none) h
    norm_num [sixtyModel, seventyModel, stopModel] at this
  · rw [dist_extend, dist_extend]
    simp only [sixtyModel, seventyModel, stopModel, ↓reduceIte]
    rw [LeanInterp.negLog_of_pos (by norm_num), LeanInterp.negLog_of_pos (by norm_num)]
    intro h
    have logs := (ENNReal.ofReal_eq_ofReal_iff
      (neg_nonneg.2 (Real.log_nonpos (by norm_num) (by norm_num)))
      (neg_nonneg.2 (Real.log_nonpos (by norm_num) (by norm_num)))).1 h
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 0.6) (by norm_num : (0.6 : ℝ) < 0.7)
    linarith

/-! ### Magnitude, entropy and KL divergence -/

section Magnitude

variable (p : LanguageModel A) {N : ℕ}

/-- The next-symbol distribution of any prompt is a probability vector. -/
theorem next_isProbabilityVector (prompt : List A) :
    LeanInterp.IsProbabilityVector (p.next prompt) :=
  ⟨p.next_nonneg prompt, p.sum_next prompt⟩

/-- Gibbs' inequality for each next-symbol distribution against the uniform one. -/
theorem klDiv_next_uniform_nonneg (prompt : List A) :
    0 ≤ LeanInterp.klDiv (p.next prompt) (LeanInterp.uniformVector (Option A)) :=
  LeanInterp.klDiv_nonneg (p.next_nonneg prompt) LeanInterp.uniformVector_pos
    ((p.sum_next prompt).trans LeanInterp.uniformVector_isProbabilityVector.2.symm)

variable [DecidableEq A]

/-- **The slope of magnitude at `t = 1` measures distance from uniform in KL.** Bradley and
Vigneaux's Equation 12 gives `f'(1) = ∑_x H(p_x)` over non-terminal texts `x`. Each entropy is
`ln (#A + 1) - D(p_x ‖ u)`, with `u` uniform on `A ∪ {†}` (`LeanInterp.klDiv_uniform`). -/
theorem hasDerivAt_magnitudeFunction_one_klDiv :
    HasDerivAt (p.magnitudeFunction (N := N))
      (∑ x ∈ (Text.nonterminal : Finset (Text A N)),
        (Real.log (Fintype.card (Option A)) -
          LeanInterp.klDiv (p.next x.body) (LeanInterp.uniformVector (Option A)))) 1 := by
  have entropy : ∀ x : Text A N, TextMagnitude.shannonEntropy (p.next x.body) =
      Real.log (Fintype.card (Option A)) -
        LeanInterp.klDiv (p.next x.body) (LeanInterp.uniformVector (Option A)) := fun x => by
    rw [LeanInterp.klDiv_uniform (next_isProbabilityVector p x.body)]
    ring
  exact (p.hasDerivAt_magnitudeFunction_one (N := N)).congr_deriv
    (sum_congr rfl fun x _ => entropy x)

/-- **The slope of magnitude at `t = 1` is at most `#(ob M \ T(⊥)) · ln (#A + 1)`.** -/
theorem deriv_magnitudeFunction_one_le :
    deriv (p.magnitudeFunction (N := N)) 1 ≤
      (Text.nonterminal : Finset (Text A N)).card * Real.log (Fintype.card (Option A)) := by
  rw [(hasDerivAt_magnitudeFunction_one_klDiv p).deriv, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => sub_le_self _ (klDiv_next_uniform_nonneg p x.body)

/-- **The bound is reached exactly by uniform next-symbol distributions.** The slope of
magnitude at `t = 1` equals `#(ob M \ T(⊥)) · ln (#A + 1)` if and only if every non-terminal
text has the uniform next-symbol distribution. -/
theorem deriv_magnitudeFunction_one_eq_max_iff :
    deriv (p.magnitudeFunction (N := N)) 1 =
        (Text.nonterminal : Finset (Text A N)).card * Real.log (Fintype.card (Option A)) ↔
      ∀ x ∈ (Text.nonterminal : Finset (Text A N)),
        p.next x.body = LeanInterp.uniformVector (Option A) := by
  rw [(hasDerivAt_magnitudeFunction_one_klDiv p).deriv, sum_sub_distrib, sum_const,
    nsmul_eq_mul, sub_eq_self, sum_eq_zero_iff_of_nonneg fun x _ =>
      klDiv_next_uniform_nonneg p x.body]
  refine forall₂_congr fun x _ => LeanInterp.klDiv_eq_zero_iff (p.next_nonneg _)
    LeanInterp.uniformVector_pos
    ((p.sum_next _).trans LeanInterp.uniformVector_isProbabilityVector.2.symm)

end Magnitude

/-- **Sanity check for `deriv_magnitudeFunction_one_eq_max_iff`.** The completely random model
reaches the bound: all its next-symbol distributions are uniform. -/
example {N : ℕ} :
    deriv ((LanguageModel.uniform Bool).magnitudeFunction (N := N)) 1 =
      (Text.nonterminal : Finset (Text Bool N)).card *
        Real.log (Fintype.card (Option Bool)) :=
  (deriv_magnitudeFunction_one_eq_max_iff _).2 fun _ _ => by
    funext c
    simp only [LanguageModel.uniform_next, LeanInterp.uniformVector, Fintype.card_option,
      Fintype.card_bool, Nat.cast_ofNat]
    norm_num

/-! ### Jensen-Shannon as a limit of Tsallis gaps -/

/-- **The Jensen-Shannon divergence is a limit of Tsallis entropy gaps.** For probability
vectors `p` and `q` with midpoint `m`, the gap `H_t(m) - (H_t(p) + H_t(q)) / 2` tends to
`JS(p, q)` as `t → 1`. This joins Bradley and Vigneaux's Tsallis entropies (Remark 3.11) to the
Jensen-Shannon distance of *Wanderings* Section 6. -/
theorem tendsto_tsallisGap_jsDivergence {S : Type*} [Fintype S] {p q : S → ℝ}
    (hp : LeanInterp.IsProbabilityVector p) (hq : LeanInterp.IsProbabilityVector q) :
    Tendsto (fun t => LeanInterp.tsallisEntropy t (fun s => (p s + q s) / 2) -
        (LeanInterp.tsallisEntropy t p + LeanInterp.tsallisEntropy t q) / 2) (𝓝[≠] 1)
      (𝓝 (LeanInterp.jsDivergence p q)) := by
  have hm : LeanInterp.IsProbabilityVector (fun s => (p s + q s) / 2) := by
    refine ⟨fun s => by linarith [hp.1 s, hq.1 s], ?_⟩
    rw [← sum_div, sum_add_distrib, hp.2, hq.2]
    norm_num
  have limit := (TextMagnitude.tendsto_tsallisEntropy_one hm.1 hm.2).sub
    (((TextMagnitude.tendsto_tsallisEntropy_one hp.1 hp.2).add
      (TextMagnitude.tendsto_tsallisEntropy_one hq.1 hq.2)).div_const 2)
  rwa [← LeanInterp.jsDivergence_eq_shannonEntropy] at limit

/-- **Sanity check for `tendsto_tsallisGap_jsDivergence`.** Its hypotheses hold for the
distinct probability vectors `(1/4, 3/4)` and `(1/2, 1/2)`, whose divergence is positive. -/
example : Tendsto (fun t => LeanInterp.tsallisEntropy t (fun s => ((![1/4, 3/4] : Fin 2 → ℝ) s +
        (![1/2, 1/2] : Fin 2 → ℝ) s) / 2) -
      (LeanInterp.tsallisEntropy t ![1/4, 3/4] + LeanInterp.tsallisEntropy t ![1/2, 1/2]) / 2)
    (𝓝[≠] 1) (𝓝 (LeanInterp.jsDivergence ![1/4, 3/4] ![1/2, 1/2])) :=
  tendsto_tsallisGap_jsDivergence
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

end Bridges.TextMagnitudeWanderings

end
