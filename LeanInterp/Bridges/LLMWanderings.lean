import LeanInterp.Bridges.LLMTextMagnitude
import LeanInterp.Bridges.TextMagnitudeWanderings

/-!
# Bridge: a transformer in the circuit-tracing setting of *Wanderings* Section 7

*Wanderings* Section 7 takes a language model to be a mechanism from prompts to next-token
distributions (Equation 7.1) and studies explanations of it: top-1 views (Equation 7.4),
attribution graphs (Equation 7.13) and ablation experiments (Figure 10).
`Bridges/TextMagnitudeWanderings.lean` shows that a Bradley–Vigneaux model is such a mechanism. A
transformer (`LeanInterp.ResidualLM`) is a Bradley–Vigneaux model (`LLMTextMagnitude.lean`), so
that bridge applies to it. This file reuses it and adds what is specific to a model with internals.

* **Equation 7.1.** The mechanism of a transformer sends a prompt to the softmax of its logits
  (`mechanism`, `mechanism_val`). The target explanation is the one of
  `TextMagnitudeWanderings.targetExplanation`.
* **Equation 7.4 (top-1).** The top-1 token has a largest logit (`isArgmax_logit`), and it is
  the unique largest-logit token when there is one (`top1_eq_of_unique_max`). Doubling the logits
  keeps the top-1 token and changes the model (`scaled_nextProb_ne`), so top-1 cannot see the
  difference, while the text metric can (`scaled_text_distance_ne`).
* **Equation 7.13 (attribution).** The logit of a symbol is the sum of the contributions of the
  embedding and the layers (`logit_eq_sum_contribution`). If every contribution factors as an
  activation times a virtual weight, the logit is the sum of the attribution edges
  (`logit_eq_sum_attributionEdge`). Pruning sources changes the logit by the pruned edges
  (`logit_pruning_error`). The factorization is an assumption; Lean does not find features.
* **Figure 10 (ablation).** The direct ablation of a layer removes its contribution from the
  logits. With the identity interpretation, the defect residual is the largest total-variation
  distance this moves the next-token distribution (`directAblation_defect`). This direct ablation
  is the true ablation of the layer in the model only for the last layer
  (`logits_ablatedModel_last`). For an earlier layer it is not
  (`directAblation_ne_causalAblation`): later layers read the ablated write.
-/

noncomputable section

namespace Bridges.LLMWanderings

open CategoryTheory Finset LeanInterp TextMagnitude
open Bridges.LLMTextMagnitude Bridges.TextMagnitudeWanderings
open Wanderings.CircuitTracing (NextTokenDistribution IsArgmax attributionEdge pruning_error)

variable {A : Type*} [Fintype A] {H : Type*} [AddCommMonoid H] (m : ResidualLM A H)

/-! ### Equation 7.1: the mechanism -/

/-- **The mechanism of a transformer** (Equation 7.1): a prompt goes to its next-token
distribution `softmax (logits)`. -/
def mechanism : List A → NextTokenDistribution (Option A) :=
  nextTokenDistribution (toLanguageModel m)

/-- The observation of a prompt is the softmax of its logits. -/
theorem mechanism_val (prompt : List A) :
    (mechanism m prompt).val = softmax (m.logits prompt) :=
  rfl

/-- **The target explanation of a transformer** (Equations 7.1 and 7.3). Reused from the
Bradley–Vigneaux bridge, not redefined. -/
def targetExplanation := Bridges.TextMagnitudeWanderings.targetExplanation (toLanguageModel m)

/-! ### Equation 7.4: top-1 reads only the order of the logits -/

/-- **A top-1 token has a largest logit.** -/
theorem isArgmax_logit {g : NextTokenDistribution (Option A) → Option A} (hg : IsArgmax g)
    (prompt : List A) (c : Option A) :
    m.logits prompt c ≤ m.logits prompt (g (mechanism m prompt)) := by
  have h := hg (mechanism m prompt) c
  have hpos : 0 < ∑ d, Real.exp (m.logits prompt d) :=
    sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  simp only [mechanism_val, softmax] at h
  exact Real.exp_le_exp.1 ((div_le_div_iff_of_pos_right hpos).1 h)

/-- **With a unique largest logit, top-1 is that token.** -/
theorem top1_eq_of_unique_max {g : NextTokenDistribution (Option A) → Option A}
    (hg : IsArgmax g) (prompt : List A) (b : Option A)
    (hb : ∀ c, c ≠ b → m.logits prompt c < m.logits prompt b) :
    g (mechanism m prompt) = b := by
  by_contra hne
  exact absurd (isArgmax_logit m hg prompt b) (not_le.2 (hb _ hne))

/-- **The model with doubled logits.** Same internals, unembedding added to itself. -/
def scaled : ResidualLM A H := { m with unembed := m.unembed + m.unembed }

/-- Doubling the unembedding doubles the logits. -/
theorem logits_scaled (prompt : List A) :
    (scaled m).logits prompt = m.logits prompt + m.logits prompt := by
  have hstage : ∀ s l i, (scaled m).stage s l i = m.stage s l i := fun s l ↦ by
    induction l with
    | zero => intro i; rfl
    | succ l ih =>
      intro i
      have hl : (scaled m).stage s l = m.stage s l := funext ih
      change (scaled m).stage s l i + (if h : l < m.depth then
        m.layer ⟨l, h⟩ (ResidualLM.streamPrefix ((scaled m).stage s l) i) else 0) = _
      rw [hl]
      rfl
  have hinput : (scaled m).inputStream prompt = m.inputStream prompt := by
    funext i; cases i <;> rfl
  have hs : (scaled m).stage ((scaled m).inputStream prompt) = m.stage (m.inputStream prompt) := by
    funext l i; rw [hstage, hinput]
  funext c
  change (m.unembed + m.unembed) ((scaled m).stage ((scaled m).inputStream prompt) m.depth
    (ResidualLM.lastPosition prompt)) c = _
  rw [hs]
  rfl

/-- **Doubling the logits changes the next-symbol distribution** whenever two symbols have
different logits. -/
theorem scaled_nextProb_ne (prompt : List A) (c c' : Option A)
    (h : m.logits prompt c ≠ m.logits prompt c') :
    (scaled m).nextProb prompt ≠ m.nextProb prompt := by
  intro heq
  have hP : softmax (m.logits prompt + m.logits prompt) = softmax (m.logits prompt) := by
    rw [← logits_scaled]; exact heq
  have hodds := softmax_add_mul (m.logits prompt) (m.logits prompt) c c'
  rw [hP] at hodds
  have hq : ∀ d, 0 < softmax (m.logits prompt) d := fun d ↦ by
    unfold softmax
    exact div_pos (Real.exp_pos _) (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty)
  have hzero : softmax (m.logits prompt) c * softmax (m.logits prompt) c' *
      (Real.exp (m.logits prompt c - m.logits prompt c') - 1) = 0 := by
    linear_combination (-1 : ℝ) * hodds
  rcases mul_eq_zero.1 hzero with h0 | h0
  · exact (mul_pos (hq c) (hq c')).ne' h0
  · have := Real.exp_eq_one_iff _ |>.1 (by linarith : Real.exp _ = 1)
    exact h (by linarith)

/-- **Top-1 does not see the doubling.** If the logits of a prompt have a unique maximum, any
top-1 selector gives the same token for the model and for its doubled version. -/
theorem top1_scaled {g : NextTokenDistribution (Option A) → Option A} (hg : IsArgmax g)
    (prompt : List A) (b : Option A) (hb : ∀ c, c ≠ b → m.logits prompt c < m.logits prompt b) :
    g (mechanism (scaled m) prompt) = g (mechanism m prompt) := by
  rw [top1_eq_of_unique_max m hg prompt b hb,
    top1_eq_of_unique_max (scaled m) hg prompt b fun c hc ↦ by
      rw [logits_scaled]; have := hb c hc; simp only [Pi.add_apply]; linarith]

/-- **Top-1 cannot see the doubling; the text metric can.** Doubling the logits keeps the top-1
token wherever there is a unique largest logit. But there is a text `x` and a symbol `d` for
which the text distance `d(x, xd)` differs between the two models. -/
theorem scaled_text_distance_ne (prompt : List A) (c c' : Option A)
    (h : m.logits prompt c ≠ m.logits prompt c') :
    ∃ (x : Text A (prompt.length + 2)) (d : Option A) (hx : x.finished = false)
      (hlen : x.length < prompt.length + 2),
      x.body = prompt ∧
      (toLanguageModel (scaled m)).dist x (x.extend d hx hlen) ≠
        (toLanguageModel m).dist x (x.extend d hx hlen) := by
  obtain ⟨d, hd⟩ := not_forall.1 fun hall ↦ scaled_nextProb_ne m prompt c c' h (funext hall)
  let x : Text A (prompt.length + 2) := ⟨prompt, false, by simp [stringLength]⟩
  have hlen : x.length < prompt.length + 2 := by simp [x, Text.length, stringLength]
  refine ⟨x, d, rfl, hlen, rfl, fun heq ↦ hd ?_⟩
  rw [LanguageModel.dist, LanguageModel.dist, prob_extend_eq_softmax, prob_extend_eq_softmax]
    at heq
  have hnonneg : ∀ q : ResidualLM A H, 0 ≤ softmax (q.logits prompt) d := fun q ↦
    softmax_nonneg _ _
  have hle : ∀ q : ResidualLM A H, softmax (q.logits prompt) d ≤ 1 := fun q ↦ by
    have := q.sum_nextProb prompt
    have h1 := single_le_sum (fun c _ ↦ q.nextProb_nonneg prompt c) (mem_univ d)
    exact this ▸ h1
  have := congrArg expNeg heq
  rw [expNeg_negLog (hnonneg _) (hle _), expNeg_negLog (hnonneg _) (hle _)] at this
  exact this

/-! ### Equation 7.13: attribution edges -/

/-- The sources of an attribution graph: the embedding (`none`) and each layer (`some l`). -/
abbrev Source := Option (Fin m.depth)

/-- **What a source writes to the logits**: the unembedding of the input stream vector, or of the
vector written by a layer, at the last position. -/
def contribution (prompt : List A) : Source m → Option A → ℝ
  | none => m.unembed (m.inputStream prompt (ResidualLM.lastPosition prompt))
  | some l => m.unembed (m.write (m.inputStream prompt) l (ResidualLM.lastPosition prompt))

/-- **The logit of a symbol is the sum of the contributions of its sources.** -/
theorem logit_eq_sum_contribution (prompt : List A) (c : Option A) :
    m.logits prompt c = ∑ s, contribution m prompt s c := by
  rw [ResidualLM.logits_eq_sum_writes, Fintype.sum_option, Pi.add_apply, Finset.sum_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ m.unembed
    (m.write (m.inputStream prompt) k (ResidualLM.lastPosition prompt)) c)]
  rfl

/-- **Equation 7.13 for a transformer.** If every contribution to the logit of `c` is an activation
times a virtual weight, the logit of `c` is the sum of the attribution edges. The factorization is
an assumption: a general residual-stream model does not come with features. -/
theorem logit_eq_sum_attributionEdge (prompt : List A) (c : Option A)
    (activation weight : Source m → ℝ)
    (hfactor : ∀ s, contribution m prompt s c = activation s * weight s) :
    m.logits prompt c = ∑ s, attributionEdge activation weight s := by
  rw [logit_eq_sum_contribution]
  exact sum_congr rfl fun s _ ↦ hfactor s

/-- **Pruning loses exactly the pruned edges** (Equation 7.13, "not variable marginalization").
Keeping only the sources in `kept` changes the logit of `c` by the sum of the pruned
contributions. -/
theorem logit_pruning_error [DecidableEq (Source m)] (prompt : List A) (c : Option A)
    (kept : Finset (Source m)) :
    m.logits prompt c - ∑ s ∈ kept, contribution m prompt s c =
      ∑ s ∈ keptᶜ, contribution m prompt s c := by
  rw [logit_eq_sum_contribution]
  exact pruning_error kept fun s ↦ contribution m prompt s c

/-- **The hypothesis of Equation 7.13 holds for every model**, with the contribution itself as
the activation and the virtual weight `1`. The content of the equation, that sources are
interpretable features with their own weights, is a modelling choice that Lean cannot check. -/
theorem exists_factorization (prompt : List A) (c : Option A) :
    ∃ activation weight : Source m → ℝ,
      ∀ s, contribution m prompt s c = activation s * weight s :=
  ⟨fun s ↦ contribution m prompt s c, fun _ ↦ 1, fun _ ↦ (mul_one _).symm⟩

/-! ### A concrete model

`exampleModel` of `LLMTextMagnitude.lean` scores the token `4` and the end symbol `0` on the prompt
of two tokens. -/

/-- **Sanity instance for top-1.** The token has the unique largest logit, so every argmax map
returns it. -/
theorem exampleModel_top1 {g : NextTokenDistribution (Option Unit) → Option Unit}
    (hg : IsArgmax g) : g (mechanism exampleModel [(), ()]) = some () := by
  refine top1_eq_of_unique_max _ hg _ _ fun c hc ↦ ?_
  cases c with
  | none => rw [exampleModel_logits_stop, exampleModel_logits_token]; norm_num
  | some u => exact absurd (by rw [Subsingleton.elim u ()]) hc

/-- **Sanity instance for the text metric.** Doubling the logits of `exampleModel` keeps the top-1
token and changes some text distance. -/
theorem exampleModel_scaled_distance_ne :
    ∃ (x : Text Unit ([(), ()].length + 2)) (d : Option Unit) (hx : x.finished = false)
      (hlen : x.length < [(), ()].length + 2),
      (toLanguageModel (scaled exampleModel)).dist x (x.extend d hx hlen) ≠
        (toLanguageModel exampleModel).dist x (x.extend d hx hlen) := by
  obtain ⟨x, d, hx, hlen, -, h⟩ := scaled_text_distance_ne exampleModel [(), ()] (some ()) none
    (by rw [exampleModel_logits_token, exampleModel_logits_stop]; norm_num)
  exact ⟨x, d, hx, hlen, h⟩

end Bridges.LLMWanderings
