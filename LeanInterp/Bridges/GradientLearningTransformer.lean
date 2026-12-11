import Mathlib.Data.Fintype.Basic
import LeanInterp.Common.LanguageModel
import LeanInterp.GradientLearning.ParaFn

/-!
# Bridge: the transformer is a composite of parametrised layers

`Common.LanguageModel` defines a residual-stream language model `ResidualLM`. Each layer reads the
stream and adds a vector to it. In `Para`, the category of parametrised functions of Fong,
Spivak and Tuyéras, each layer is a morphism whose parameters are the layer's weights. The
forward pass is the composite of these morphisms.

We expose the weights. A `ParametrisedLM` has one weight `θ l` for each layer `l`, and
`ParametrisedLM.withWeights θ` is the residual-stream model with those weights.

* `ParametrisedLM.blockFn l`: layer `l` as a parametrised function on streams, `s ↦ s + write`.
* `ParametrisedLM.chainFn k`: the composite of the first `k` blocks in `ParaFn`.
* `ParametrisedLM.stage_eq_chainFn`: the residual stream after `k` layers is the composite
  of the first `k` blocks, evaluated at the weights. This is the claim that the forward pass is the
  composite.

What this bridge does not prove: that the blocks are smooth maps between Euclidean spaces.
Attention and normalization live on streams of vectors, and we do not build them as smooth
`ParaMap`s. When they are, `ParaMap.learner_comp` says that gradient descent on the whole model
is backpropagation through the blocks. That is an instance of the paper's theorem, not a
statement we prove here.
-/

namespace LeanInterp

open GradientLearning

/-- **A residual-stream model with its weights exposed.** The layer `l` computes its write from
its weight `θ` and the stream prefix. -/
structure ParametrisedLM (A : Type*) [Fintype A] (H : Type*) [AddCommMonoid H] where
  /-- The number of layers. -/
  depth : ℕ
  /-- The type of the weights of one layer. -/
  Weight : Type
  /-- The vector written at position `0`. -/
  bos : H
  /-- The vector written for a prompt token. -/
  embed : A → H
  /-- Layer `l` with weight `θ` as a mechanism: the stream prefix goes to the written vector. -/
  layer : Fin depth → Weight → List H → H
  /-- The unembedding. -/
  unembed : H →+ (Option A → ℝ)

namespace ParametrisedLM

variable {A : Type*} [Fintype A] {H : Type} [AddCommMonoid H] (P : ParametrisedLM A H)

/-- **The model with weights `θ`**: layer `l` uses the weight `θ l`. -/
def withWeights (θ : ℕ → P.Weight) : ResidualLM A H where
  depth := P.depth
  bos := P.bos
  embed := P.embed
  layer l := P.layer l (θ l)
  unembed := P.unembed

/-- **Layer `l` as a parametrised function** on streams. Its parameter is the weight of the
layer. It adds the layer's write to the stream at every position. Layers past the depth do
nothing. -/
def blockFn (l : ℕ) : ParaFn (ℕ → H) (ℕ → H) where
  Param := P.Weight
  map θ s i := s i + if h : l < P.depth then
    P.layer ⟨l, h⟩ θ (ResidualLM.streamPrefix s i) else 0

/-- **The composite of the first `k` layers** in `ParaFn`. -/
def chainFn : ℕ → ParaFn (ℕ → H) (ℕ → H)
  | 0 => ParaFn.id _
  | k + 1 => (chainFn k).comp (P.blockFn k)

/-- The parameters of `chainFn k` given by the weights `θ`. -/
def chainParam (θ : ℕ → P.Weight) : (k : ℕ) → (P.chainFn k).Param
  | 0 => PUnit.unit
  | k + 1 => (chainParam θ k, θ k)

/-- **The forward pass is the composite of the layers.** The residual stream after `k` layers
is the composite `chainFn k` of the first `k` parametrised layers, evaluated at the weights. -/
theorem stage_eq_chainFn (θ : ℕ → P.Weight) (s : ℕ → H) (k : ℕ) :
    (P.withWeights θ).stage s k = (P.chainFn k).map (P.chainParam θ k) s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    change (P.withWeights θ).stage s k i + _ = _
    rw [ih]
    rfl

end ParametrisedLM

end LeanInterp
