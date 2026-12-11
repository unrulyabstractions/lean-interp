import LeanInterp.Bridges.ProbabilisticModels
import LeanInterp.Bridges.LLMTextMagnitude

/-!
# Bridge: the internals of a transformer abstract to its token-level model (Lorenz and Tull)

Lorenz and Tull (*Causal and Compositional Abstraction*, Sections 3 and 4) describe a model by
its components and the queries asked of it, read in a Markov category such as `DStoch`. An
**abstraction** relates a detailed model to a coarser one by a map `τ` on values that commutes
with the answers to queries (Definitions 15 and 16).

`Bridges/ProbabilisticModels.lean` makes a Bradley–Vigneaux language model a Lorenz–Tull model
whose components are the generation steps. This file builds the detailed model: a transformer
whose components are the embedding, the layers and the readout.

* **The internal model** (`internalModel`). Its types are the prompt, the residual stream after
  each layer and the next symbol. Its components are `embed`, `layer l` and `readout`. The
  embedding and the layers are deterministic channels. The readout draws the next symbol from the
  softmax of the logits, so it is the only random component.
* **The query.** "Predict the next symbol from the prompt" is the abstract query `next`. Its
  diagram runs the embedding, every layer and the readout in turn (`forwardPath`).
* **The token-level model** (`tokenModel`). One query, `next`, answered by the next-token channel
  of the Bradley–Vigneaux model.
* **The theorem** (`forward_eq_nextKernel`). The forward pass, as a composite of channels, is
  the next-token channel of `toLanguageModel m`. So the internal model is a downward abstraction
  (`downwardAbstraction`, Definition 15) and an upward abstraction (`upwardAbstraction`,
  Definition 16) of the token-level model, with `τ` the identity on prompts and symbols.

The abstraction is lossy in a way that these definitions do not see. It keeps the answers to
queries about prompts and next symbols, and says nothing about the stream. Patching or steering
the stream is not a query of the token-level model. Two internal models with the same logits
abstract to the same token-level model (`LLMTextMagnitude.toLanguageModel_eq_of_logits_eq`).
-/

noncomputable section

namespace Bridges.LLMLorenzTull

open CategoryTheory CompositionalAbstraction LeanInterp TextMagnitude Bridges.LLMTextMagnitude

universe u

variable {A H : Type u} [Fintype A] [AddCommMonoid H] (m : ResidualLM A H)

/-! ### The internal model -/

/-- **The types of the internal model**: the prompt, the stream after `l` layers, and the output. -/
inductive Stage : Type
  /-- The prompt. -/
  | prompt
  /-- The residual stream after `l` layers, with the prompt length. -/
  | stream (l : ℕ)
  /-- The next symbol. -/
  | output

/-- **The components of the internal model** for a model with `depth` layers. -/
inductive Step (depth : ℕ) : Stage → Stage → Type
  /-- The embedding: the prompt becomes the stream at layer `0`. -/
  | embed : Step depth .prompt (.stream 0)
  /-- Layer `l`: the stream after `l` layers becomes the stream after `l + 1` layers. -/
  | layer (l : ℕ) (h : l < depth) : Step depth (.stream l) (.stream (l + 1))
  /-- The readout: the last stream gives the next symbol. -/
  | readout : Step depth (.stream depth) .output

/-- The signature of the internal components. -/
def stepSignature (depth : ℕ) : QuerySignature.{0, 0} := ⟨Stage, Step depth⟩

/-- **The objects of the internal model.** A stream is the prompt length and a vector at each
position. -/
def stageObj : Stage → DStoch.{u}
  | .prompt => DStoch.of (List A)
  | .stream _ => DStoch.of (ℕ × (ℕ → H))
  | .output => DStoch.of (Option A)

/-- **Softmax as a distribution** on the next symbol. -/
def softmaxPMF (score : Option A → ℝ) : PMF (Option A) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (softmax score c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ softmax_nonneg score c, sum_softmax,
      ENNReal.ofReal_one])

/-- **The channels of the internal components.** The embedding and the layers are functions. The
readout samples from the softmax of the unembedded last vector. -/
def stepKernel : ∀ {X Y : Stage}, Step m.depth X Y →
    (stageObj (A := A) (H := H) X ⟶ stageObj (A := A) (H := H) Y)
  | _, _, .embed => DStoch.ofFun fun a : List A ↦ (a.length, m.inputStream a)
  | _, _, .layer l h => DStoch.ofFun fun s : ℕ × (ℕ → H) ↦
      (s.1, fun i ↦ s.2 i + m.layer ⟨l, h⟩ (ResidualLM.streamPrefix s.2 i))
  | _, _, .readout =>
    DStoch.ofKernel fun s : ℕ × (ℕ → H) ↦ softmaxPMF (m.unembed (s.2 s.1))

/-- The internal components as a model of queries. -/
def internalSteps : QueryModel (stepSignature m.depth) DStoch.{u} where
  obj := stageObj
  sem := stepKernel m

/-- The path of layers from the prompt to the stream after `k ≤ depth` layers. -/
def toStream : (k : ℕ) → k ≤ m.depth →
    Quiver.Path (V := (stepSignature m.depth).Vertices) Stage.prompt (Stage.stream k)
  | 0, _ => Quiver.Path.nil.cons (Step.embed : Step m.depth _ _)
  | k + 1, hk => (toStream k (by omega)).cons (Step.layer k (by omega) : Step m.depth _ _)

/-- **The forward pass as a diagram**: embedding, every layer, readout. -/
def forwardPath : Quiver.Path (V := (stepSignature m.depth).Vertices) Stage.prompt Stage.output :=
  (toStream m m.depth le_rfl).cons (Step.readout : Step m.depth _ _)

/-- The queries of the token-level model: from the prompt to the next symbol. -/
inductive TokenQuery : Bool → Bool → Type
  /-- Predict the next symbol from the prompt. -/
  | next : TokenQuery false true

/-- The signature of the token-level model: the types are the prompt (`false`) and the next symbol
(`true`). -/
def tokenSignature : QuerySignature.{0, 0} := ⟨Bool, TokenQuery⟩

/-- **The internal model** as a compositional model with the abstract query `next`, whose diagram
is the forward pass. -/
def internalModel : AbstractQueryModel.{0, 0, 0, 0} DStoch.{u} where
  Struct := (stepSignature m.depth).Free
  interp := (internalSteps m).functor
  Q := tokenSignature
  abs :=
    { obj := fun b : Bool ↦ cond b Stage.output Stage.prompt
      map := fun {X Y} q ↦ match X, Y, q with
        | _, _, .next => forwardPath m }

/-- **The token-level model**: one query, answered by the next-token channel of the
Bradley–Vigneaux model. -/
def tokenModel : QueryModel tokenSignature DStoch.{u} where
  obj := fun b : Bool ↦ cond b (DStoch.of (Option A)) (DStoch.of (List A))
  sem := fun {X Y} q ↦ match X, Y, q with
    | _, _, .next => (toLanguageModel m).nextKernel

/-! ### The forward pass is the next-token channel -/

/-- **The first `k` layers as a channel.** Running the embedding and the first `k` layers sends a
prompt to its length and the residual stream after `k` layers. -/
theorem toStream_map (k : ℕ) (hk : k ≤ m.depth) :
    (internalSteps m).functor.map (X := Stage.prompt) (Y := Stage.stream k) (toStream m k hk) =
      DStoch.ofFun fun a : List A ↦ (a.length, m.stage (m.inputStream a) k) := by
  induction k with
  | zero =>
    change 𝟙 _ ≫ stepKernel m (Step.embed : Step m.depth _ _) = _
    rw [Category.id_comp]
    rfl
  | succ k ih =>
    have hkd : k < m.depth := by omega
    change (internalSteps m).functor.map (toStream m k (by omega)) ≫
      stepKernel m (Step.layer k hkd : Step m.depth _ _) = _
    rw [ih (by omega)]
    refine (DStoch.ofFun_comp _ _).trans (congrArg DStoch.ofFun (funext fun a ↦ ?_))
    simp [Function.comp, ResidualLM.stage, hkd]
    rfl

/-- **The forward pass is the next-token channel.** The composite of the embedding, every layer
and the readout, as a channel from prompts to next symbols, is the channel of the
Bradley–Vigneaux model of the transformer. -/
theorem forward_eq_nextKernel :
    (internalSteps m).functor.map (X := Stage.prompt) (Y := Stage.output) (forwardPath m) =
      (toLanguageModel m).nextKernel := by
  change (internalSteps m).functor.map (toStream m m.depth le_rfl) ≫
    stepKernel m (Step.readout : Step m.depth _ _) = _
  rw [toStream_map]
  ext1 a
  refine (PMF.pure_bind _ _).trans (PMF.ext fun c ↦ ?_)
  rfl

/-! ### Both models answer `next` alike -/

/-- The answer of the internal model to the query `next` is the forward pass. -/
theorem sem_next_internal :
    (internalModel m).toQueryModel.sem (X := false) (Y := true) TokenQuery.next =
      (internalSteps m).functor.map (X := Stage.prompt) (Y := Stage.output) (forwardPath m) :=
  rfl

/-- The answer of the token-level model to the query `next` is the next-token channel. -/
theorem sem_next_token :
    (tokenModel m).sem (X := false) (Y := true) TokenQuery.next =
      (toLanguageModel m).nextKernel :=
  rfl

/-- **The two models answer `next` in the same way.** -/
theorem sem_next_eq :
    (internalModel m).toQueryModel.sem (X := false) (Y := true) TokenQuery.next =
      (tokenModel m).sem (X := false) (Y := true) TokenQuery.next := by
  rw [sem_next_internal, sem_next_token]
  exact forward_eq_nextKernel m

/-! ### The abstractions -/

/-- **The type alignment**: the identity on prompts and on next symbols. -/
def alignment : TypeAlignment (internalModel m).toQueryModel.obj (tokenModel m).obj where
  typeMap := id
  tau := fun
    | false => DStoch.ofFun id
    | true => DStoch.ofFun id
  tau_epi := fun
    | false => (DStoch.epi_ofFun_iff id).2 Function.surjective_id
    | true => (DStoch.epi_ofFun_iff id).2 Function.surjective_id
  tau_deterministic := fun
    | false => DStoch.deterministic_ofFun id
    | true => DStoch.deterministic_ofFun id

/-- **The forward pass is consistent with the next-token channel** (Equation 15). -/
theorem alignment_consistent :
    (alignment m).Consistent (X := false) (Y := true)
      ((internalModel m).toQueryModel.sem (X := false) (Y := true) TokenQuery.next)
      ((tokenModel m).sem (X := false) (Y := true) TokenQuery.next) := by
  unfold TypeAlignment.Consistent
  change _ ≫ DStoch.ofFun id = DStoch.ofFun id ≫ _
  rw [sem_next_eq]
  erw [DStoch.ofFun_id, DStoch.ofFun_id, Category.comp_id, Category.id_comp]

/-- **The internal model abstracts to the token-level model** (Definition 15). The query "next
symbol" goes down to the forward pass. -/
def downwardAbstraction : DownwardAbstraction (internalModel m).toQueryModel (tokenModel m) where
  toTypeAlignment := alignment m
  queryMap := fun q ↦ q
  consistent := fun {X Y} q ↦ match X, Y, q with
    | _, _, .next => alignment_consistent m

/-- **The same abstraction, upward** (Definition 16): the one forward-pass query of the internal
model is sent to the one query of the token-level model. -/
def upwardAbstraction : UpwardAbstraction (internalModel m).toQueryModel (tokenModel m) where
  toTypeAlignment := alignment m
  omega := fun q ↦ some q
  omega_surjective := fun q ↦ ⟨q, rfl⟩
  consistent := fun {X Y} qL qH h ↦ match X, Y, qL, qH, h with
    | _, _, .next, .next, _ => alignment_consistent m

end Bridges.LLMLorenzTull
