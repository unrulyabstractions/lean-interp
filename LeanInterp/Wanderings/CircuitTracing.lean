import LeanInterp.Wanderings.Composition
import LeanInterp.Wanderings.Interventional
import LeanInterp.Wanderings.Locality
import LeanInterp.Wanderings.Lossiness
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Interpreting circuit tracing (Section 7; Equations 7.1 to 7.15, Figures 9 to 12)

Section 7 reads Anthropic's circuit tracing work in the language of Sections 5 and 6. A
target language model is related to several proxies: a global replacement model built from
cross-layer transcoders (CLTs), a local replacement model exact on one prompt, a local
attribution graph, and a global-weights model. Each is an explanation; the constructions
between them are interpretations.

We formalize the parts of Section 7 that make precise claims.

* **The setting** (Equations 7.1 to 7.3). Prompts, next-token distributions, and the five
  explanations. The local ones restrict to one prompt with `ι : 1 → ℐ`.
* **Implicit interpretations** (Equations 7.4, 7.5, Figure 9). Comparing by top-1 accuracy
  views every distribution through `argmax`. This view merges distinct distributions, so
  top-1 comparisons identify mechanisms only up to its kernel.
* **Mechanistic structure** (Equation 7.8). The CLT's computational graph is not isomorphic
  to the target's, because a CLT feature writes to every later layer.
* **Building the local replacement** (Equations 7.9 to 7.11). The first step is a hard
  intervention. The error adjustment makes the local model exact on its prompt.
* **The attribution graph** (Equation 7.13). Edges are activation times virtual weight. They
  add up to the target's input. Super-nodes keep the totals. Pruning loses exactly the
  pruned edges.
* **Experiments** (Figures 10 and 12). With the identity interpretation and no proxy edit,
  the defect residual is exactly the size of the ablation's effect. A zero-size perturbation
  has zero defect.

The empirical claims of Section 7 (orderings of KL divergence and top-1 error across
dictionaries, the reported correlations) are about data and are out of scope.
-/

noncomputable section

namespace Wanderings

namespace CircuitTracing

open CategoryTheory Functor
open scoped ENNReal

/-! ### The setting (Equations 7.1 to 7.3) -/

/-- **Next-token distributions** `𝒴 = {y : A_ext → [0, 1] | Σ_z y(z) = 1}` (Equation 7.1): the
standard simplex over the token alphabet. -/
abbrev NextTokenDistribution (Token : Type*) [Fintype Token] : Type _ :=
  {y : Token → ℝ // (∀ z, 0 ≤ y z) ∧ ∑ z, y z = 1}

variable {Prompt Token : Type*} [Fintype Token]

/-- **The explanation of a language mechanism** (Equations 7.1 and 7.3). Every prompt is a
case; the evaluation is the identity; the mechanism sends a prompt `x` to its next-token
distribution `p(- | x)`. Observations form a codiscrete category, so that any two
observations can be compared (see `Production`). -/
def mechanismExplanation (mechanism : Prompt → NextTokenDistribution Token) :
    Explanation (Discrete Prompt) (Discrete Prompt) (Codiscrete (NextTokenDistribution Token))
      (Codiscrete (NextTokenDistribution Token)) :=
  Explanation.ofMechanism (𝟭 _) (Codiscrete.functor (mechanism ∘ Discrete.as))

/-- **The circuit tracing setting** (Section 7, "We will have more explanations than models").
Four mechanisms on the same prompts and the same distributions, and the one prompt that the
local constructions are built around. -/
structure Setting (Prompt Token : Type*) [Fintype Token] where
  /-- `𝕄_t`, the full mechanism of the target language model. -/
  target : Prompt → NextTokenDistribution Token
  /-- `𝕄_glob`, the global replacement model (MLPs replaced by a CLT). -/
  globalReplacement : Prompt → NextTokenDistribution Token
  /-- `𝕄_Local`, the local replacement model (Equation 7.11). -/
  localReplacement : Prompt → NextTokenDistribution Token
  /-- `𝕄_w`, the global-weights model. -/
  globalWeights : Prompt → NextTokenDistribution Token
  /-- `x_local`, the prompt of the local constructions. -/
  localPrompt : Prompt

namespace Setting

variable (S : Setting Prompt Token)

/-- `𝔼_t = (𝕄_t, 𝒳, 𝒴)`. -/
def targetExplanation := mechanismExplanation S.target

/-- `𝔼_glob = (𝕄_glob, 𝒳, 𝒴)`: same evaluation and observation domains as `𝔼_t`. -/
def globalExplanation := mechanismExplanation S.globalReplacement

/-- `𝔼_w = (𝕄_w, 𝒳, 𝒴)`. -/
def globalWeightsExplanation := mechanismExplanation S.globalWeights

/-- **The local replacement explanation** `𝔼_local = (m_local, x_local, y_local)` (Equations 7.2
and 7.3): the local replacement model restricted along `ι : 1 → ℐ` to the single prompt
`x_local`. -/
def localExplanation :=
  (mechanismExplanation S.localReplacement).restrict (pointAt (Discrete.mk S.localPrompt))

/-- The local explanation evaluates exactly the prompt `x_local`: `x_local = 𝕏 ∘ ι`. -/
theorem localExplanation_evaluation (u : Discrete PUnit.{1}) :
    S.localExplanation.evaluation.obj u = Discrete.mk S.localPrompt := rfl

end Setting

/-! ### Implicit interpretations: the top-1 view (Equations 7.4, 7.5, Figure 9) -/

/-- `g` picks a most likely token: `g(y) ∈ argmax_z y(z)` (Equation 7.4). -/
def IsArgmax (g : NextTokenDistribution Token → Token) : Prop :=
  ∀ (y : NextTokenDistribution Token) (z : Token), y.val z ≤ y.val (g y)

/-- An argmax map exists whenever the alphabet is non-empty. -/
theorem exists_argmax [Nonempty Token] : ∃ g : NextTokenDistribution Token → Token, IsArgmax g :=
  ⟨fun y => Classical.choose (Finset.exists_max_image Finset.univ y.val Finset.univ_nonempty),
    fun y z => (Classical.choose_spec
      (Finset.exists_max_image Finset.univ y.val Finset.univ_nonempty)).2 z (Finset.mem_univ z)⟩

/-- **The top-1 view of a mechanism** `𝘲 ∘ 𝕄` (Equation 7.5): the mechanism read through the
quotient by `ker(𝘨)`, which "merges the distributions that share a top token". -/
def top1View (g : NextTokenDistribution Token → Token)
    (mechanism : Prompt → NextTokenDistribution Token) : Prompt → Quotient (collapse g) :=
  lossyMechanism g mechanism

/-- **Top-1 identifies mechanisms only up to `ker(𝘨)`** (Section 7, after Equation 7.5). Two
mechanisms have the same top-1 predictions on every prompt exactly when their top-1 views
agree. Any finer difference is invisible to top-1 accuracy. -/
theorem sameTop1_iff (g : NextTokenDistribution Token → Token)
    (m m' : Prompt → NextTokenDistribution Token) :
    g ∘ m = g ∘ m' ↔ top1View g m = top1View g m' :=
  transport_comp_eq_iff g m m'

/-- Two distributions on two tokens that share their top token `0`: `(0.6, 0.4)` and
`(0.7, 0.3)`. -/
def sixtyForty : NextTokenDistribution (Fin 2) :=
  ⟨![0.6, 0.4], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- The second distribution, `(0.7, 0.3)`. -/
def seventyThirty : NextTokenDistribution (Fin 2) :=
  ⟨![0.7, 0.3], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- **"A non-injective map with very coarse partitions"** (Equation 7.4). Every argmax map on
two tokens merges the distinct distributions `(0.6, 0.4)` and `(0.7, 0.3)`, since both
have top token `0`. So the top-1 view is lossy. -/
theorem argmax_not_injective (g : NextTokenDistribution (Fin 2) → Fin 2) (hg : IsArgmax g) :
    sixtyForty ≠ seventyThirty ∧ g sixtyForty = g seventyThirty := by
  have top : ∀ y : NextTokenDistribution (Fin 2), y.val 1 < y.val 0 → g y = 0 := by
    intro y hy
    by_contra h
    have h1 : g y = 1 := by omega
    have := hg y 0
    rw [h1] at this
    linarith
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg (fun y : NextTokenDistribution (Fin 2) => y.val 0) h
    simp only [sixtyForty, seventyThirty, Matrix.cons_val_zero] at this
    norm_num at this
  · rw [top sixtyForty (by simp only [sixtyForty, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; norm_num),
      top seventyThirty (by simp only [seventyThirty, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; norm_num)]

/-- **Figure 9.** "The coarser a metric `𝘨` is, the less identifiable our explanations will
be." Any view that factors through the top-1 view (such as a coarser bucketing of tokens)
cannot separate mechanisms that top-1 accuracy cannot separate. -/
theorem coarser_view_identifies_less {Bucket : Type*} (g : NextTokenDistribution Token → Token)
    (bucket : Token → Bucket) (m m' : Prompt → NextTokenDistribution Token)
    (sameTop1 : g ∘ m = g ∘ m') : (bucket ∘ g) ∘ m = (bucket ∘ g) ∘ m' :=
  coarser_indistinguishable g bucket m m' sameTop1

/-- **The feature view** (Equation 7.6). Comparing feature maps instead of tokens uses an
observation `𝕐_ℱ` into a feature space `ℱ`. The paper asks whether `ℱ → 𝒴` is injective:
only then does the feature view lose nothing. We record the question as a property. -/
def FeatureViewIsLossless {Feature : Type*}
    (featureToObservation : Feature → NextTokenDistribution Token) : Prop :=
  Function.Injective featureToObservation

/-! ### Mechanistic structure: the CLT graph is not the target graph (Equation 7.8) -/

/-- A vertex of a toy computational graph with `L` layers: a *writer* at a layer (an MLP in
the target, a CLT feature in the replacement) or an *MLP output slot* at a layer. -/
abbrev LayerVertex (L : ℕ) := Fin L ⊕ Fin L

/-- **Direct writes in the target** (Section 7, after Equation 7.8). The MLP at layer `ℓ`
writes directly only to its own output slot. It reaches later layers only through the
residual stream, which this toy graph leaves out. -/
def targetWrites (L : ℕ) : LayerVertex L → LayerVertex L → Prop
  | .inl ℓ, .inr ℓ' => ℓ = ℓ'
  | _, _ => False

/-- **Direct writes in a cross-layer transcoder.** "Each CLT feature writes directly to the MLP
outputs of its own layer and of every later layer." -/
def cltWrites (L : ℕ) : LayerVertex L → LayerVertex L → Prop
  | .inl ℓ, .inr ℓ' => ℓ ≤ ℓ'
  | _, _ => False

/-- In the target, every vertex writes to at most one slot. -/
private theorem targetWrites_unique {L : ℕ} {v a b : LayerVertex L}
    (ha : targetWrites L v a) (hb : targetWrites L v b) : a = b := by
  rcases v with ℓ | ℓ <;> rcases a with a | a <;> rcases b with b | b <;>
    simp_all [targetWrites]

/-- **"`𝕄_glob` has a computational graph that is not graph-isomorphic to `𝕄_t`"** (Section 7,
after Equation 7.8). With at least two layers, no relabelling of vertices turns the CLT's
direct-write graph into the target's. The reason: the first CLT feature writes to two
different slots, while every target vertex writes to at most one. -/
theorem clt_not_isomorphic_to_target {L : ℕ} (hL : 2 ≤ L) :
    ¬ ∃ e : LayerVertex L ≃ LayerVertex L,
      ∀ a b, cltWrites L a b ↔ targetWrites L (e a) (e b) := by
  rintro ⟨e, he⟩
  let first : Fin L := ⟨0, by omega⟩
  let second : Fin L := ⟨1, by omega⟩
  have h₀ : targetWrites L (e (.inl first)) (e (.inr first)) :=
    (he _ _).1 (show first ≤ first from le_rfl)
  have h₁ : targetWrites L (e (.inl first)) (e (.inr second)) :=
    (he _ _).1 (show first ≤ second from Fin.mk_le_mk.2 (by omega))
  have := e.injective (targetWrites_unique h₀ h₁)
  simp [first, second] at this

/-! ### Building the local replacement (Equations 7.9 to 7.11) -/

/-- **A hard intervention** (Equation 7.10): replace one component `k` of a state by a constant
`c`. Viewed from `𝕄_glob`, the first step of building the local replacement does this with
the attention patterns and normalization denominators of the target run on `x_local`. -/
def hardIntervention {Component : Type*} [DecidableEq Component] {Value : Component → Type*}
    (k : Component) (c : Value k) (w : ∀ j, Value j) : ∀ j, Value j :=
  Function.update w k c

/-- A hard intervention is idempotent: freezing the same value twice is freezing it once. -/
theorem hardIntervention_idempotent {Component : Type*} [DecidableEq Component]
    {Value : Component → Type*} (k : Component) (c : Value k) (w : ∀ j, Value j) :
    hardIntervention k c (hardIntervention k c w) = hardIntervention k c w := by
  simp [hardIntervention]

/-- After a hard intervention, the frozen component holds the constant, whatever the input. -/
@[simp] theorem hardIntervention_apply_self {Component : Type*} [DecidableEq Component]
    {Value : Component → Type*} (k : Component) (c : Value k) (w : ∀ j, Value j) :
    hardIntervention k c w k = c := by
  simp [hardIntervention]

/-- **The error adjustment** (Equation 7.11). Add to the edited model's output the error it
makes on `x_local`. Outputs live in an additive group (for example logits or residual
activations). -/
def errorAdjusted {Output : Type*} [AddCommGroup Output] (target edited : Prompt → Output)
    (localPrompt : Prompt) (x : Prompt) : Output :=
  edited x + (target localPrompt - edited localPrompt)

/-- **"Exact-on-prompt `x_local`"** (Equation 7.11). After the error adjustment, the local
replacement agrees with the target on the local prompt. -/
theorem errorAdjusted_exact {Output : Type*} [AddCommGroup Output]
    (target edited : Prompt → Output) (localPrompt : Prompt) :
    errorAdjusted target edited localPrompt localPrompt = target localPrompt := by
  simp [errorAdjusted]

/-- The error adjustment shifts the edited model by the same amount everywhere. So away from
`x_local` it is exact only where the edited model already had the same error. -/
theorem errorAdjusted_eq_target_iff {Output : Type*} [AddCommGroup Output]
    (target edited : Prompt → Output) (localPrompt x : Prompt) :
    errorAdjusted target edited localPrompt x = target x ↔
      target x - edited x = target localPrompt - edited localPrompt := by
  unfold errorAdjusted
  constructor <;> intro h
  · rw [← h]; abel
  · rw [← h]; abel

/-! ### The local attribution graph (Equation 7.13) -/

variable {Source : Type*} [Fintype Source]

/-- **An attribution edge** (Equation 7.13): "the activation of the source feature times a
virtual weight". -/
def attributionEdge (activation : Source → ℝ) (virtualWeight : Source → ℝ) (s : Source) : ℝ :=
  activation s * virtualWeight s

/-- **Edges add up to a linear input.** In the local replacement, attention and
normalizations are frozen, so we model a target node's input as the linear form
`Σ_s a_s · w_s` in the source activations. The attribution edges into the node then add up to
that input. The statement holds by definition. The content is the modelling assumption of
linearity, which is why the step from `m_local` to `m_att` "presents no obvious issues for
mechanistic faithfulness". -/
theorem sum_attributionEdge (activation virtualWeight : Source → ℝ) :
    ∑ s, attributionEdge activation virtualWeight s = ∑ s, activation s * virtualWeight s := rfl

/-- **Super-nodes** (Equation 7.13, "a form of value merge"). Merging sources into groups
along any map `group` and summing the edges inside each group keeps the total. -/
theorem superNodes_preserve_total {Group : Type*} [Fintype Group] [DecidableEq Group]
    (group : Source → Group) (edge : Source → ℝ) :
    ∑ G, ∑ s ∈ Finset.univ.filter (fun s => group s = G), edge s = ∑ s, edge s := by
  rw [Finset.sum_fiberwise]

/-- **Pruning** (Equation 7.13, "not variable marginalization"). Keeping only the sources in
`kept` changes the total by exactly the sum of the pruned edges. -/
theorem pruning_error [DecidableEq Source] (kept : Finset Source) (edge : Source → ℝ) :
    ∑ s, edge s - ∑ s ∈ kept, edge s = ∑ s ∈ keptᶜ, edge s := by
  rw [← Finset.sum_add_sum_compl kept edge]
  ring

/-! ### Experiments as diagrams (Figures 10 to 12) -/

variable {Index : Type*} [Category Index] {Input : Type*} [Category Input]
  {State : Type*} [Category State]

/-- **Figure 10 and footnote 49.** To estimate influence, the target world is ablated
(`𝕁_ablate`) and the proxy world is not (`𝕁_¬ablate = id`). If the study interpretation is
the identity, the defect residual is exactly the largest distance an ablation moves a
reached state: `r_δ = sup_i d(𝕁_ablate(w_i), w_i)`. So the defect "encodes the magnitude of
effect of the ablated feature". -/
theorem ablation_defect_eq (d : LawvereMetric State) (evaluation : Index ⥤ Input)
    (state : Input ⥤ State) (ablate : State ⥤ State) :
    defectResidual d evaluation state (𝟭 State) (𝟭 State) ⟨ablate, 𝟭 State⟩ =
      ⨆ i, d.dist (ablate.obj (state.obj (evaluation.obj i))) (state.obj (evaluation.obj i)) :=
  rfl

/-- **Figure 12.** "`𝕁_t = 𝕁_p = 𝕁_perturb` because intervention is the same operation and we
get exact agreement under zero-size perturbations." A zero-size perturbation (the identity
edit in both worlds) has zero defect, for any state alignment. -/
theorem zeroPerturbation_defect (d : LawvereMetric State) (evaluation : Index ⥤ Input)
    (state : Input ⥤ State) (alignment : State ⥤ State) :
    defectResidual d evaluation state alignment alignment ⟨𝟭 State, 𝟭 State⟩ = 0 :=
  d.gapSize_self _

end CircuitTracing

end Wanderings
