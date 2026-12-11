import Mathlib

/-!
# A transformer language model with internal computation

Mechanistic interpretability reads a transformer as a **residual stream**. Every token position
carries a vector. The input layer writes the embedding of the token into it. Each layer reads the
stream at the positions up to and including the current one, computes an update, and adds the
update to the stream at the current position. At the end, an additive **unembedding** turns the
stream at the last position into one score (a logit) per next symbol, and a softmax turns the
scores into a probability distribution.

This file defines the smallest abstract object with that shape. It does not fix the layer
computation (attention, MLP, normalization), so every transformer is an instance.

* `softmax`: scores to a probability vector.
* `ResidualLM A H`: embedding, `depth` layers, unembedding. `A` is the token alphabet and `H` is
  the type of residual-stream vectors, an additive monoid. The next symbol ranges over
  `Option A`, where `none` is the end symbol `†` of Bradley and Vigneaux.
* `ResidualLM.stage`: the whole residual stream (one vector per position) after `l` layers.
* `ResidualLM.stage_congr`: the stream at position `i` reads only positions `≤ i`. This is
  causal masking.
* `ResidualLM.logits`, `ResidualLM.nextProb`: the readout. `nextProb_nonneg` and
  `sum_nextProb` say each prompt gets a probability distribution on `Option A`.
* `ResidualLM.logits_eq_sum_writes`: the logits are the unembedding of the embedding plus the
  unembedding of every layer's write. This is the decomposition behind attribution graphs.

The file imports only Mathlib. The bridges `Bridges/LLM*.lean` relate this object to
Bradley and Vigneaux's language model, to Geiger et al.'s causal models, to the
explanations of *Wanderings*, to Lorenz and Tull's models and to Zhu et al.'s interventions.
-/

namespace LeanInterp

open Finset

/-- **Softmax.** It turns a vector of scores into a probability vector: it exponentiates each
score and divides by the total. -/
noncomputable def softmax {S : Type*} [Fintype S] (score : S → ℝ) (c : S) : ℝ :=
  Real.exp (score c) / ∑ c', Real.exp (score c')

/-- Softmax is nonnegative. -/
theorem softmax_nonneg {S : Type*} [Fintype S] (score : S → ℝ) (c : S) :
    0 ≤ softmax score c :=
  div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Softmax is a probability vector: its entries sum to one. -/
theorem sum_softmax {S : Type*} [Fintype S] [Nonempty S] (score : S → ℝ) :
    ∑ c, softmax score c = 1 := by
  have hpos : 0 < ∑ c', Real.exp (score c') := sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  unfold softmax
  rw [← sum_div, div_self hpos.ne']

/-- **Adding scores multiplies odds.** Adding `u` to the scores multiplies the odds of `c` over
`c'` by `exp (u c - u c')`. The normalizing constants cancel. -/
theorem softmax_add_mul {S : Type*} [Fintype S] (score shift : S → ℝ) (c c' : S) :
    softmax (score + shift) c * softmax score c' =
      softmax (score + shift) c' * softmax score c * Real.exp (shift c - shift c') := by
  have : Nonempty S := ⟨c⟩
  unfold softmax
  simp only [Pi.add_apply, Real.exp_add, Real.exp_sub]
  have hs : 0 < ∑ d, Real.exp (score d) := sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  have hs' : 0 < ∑ d, Real.exp (score d + shift d) :=
    sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  simp only [Real.exp_add] at hs'
  field_simp

/-- **A residual-stream language model.** Position `0` holds the start symbol `⊥`. Position
`i + 1` holds the `i`-th prompt token. A layer maps the prefix of the stream, from position
`0` up to the current position, to the vector it writes at the current position. -/
structure ResidualLM (A : Type*) [Fintype A] (H : Type*) [AddCommMonoid H] where
  /-- The number of layers. -/
  depth : ℕ
  /-- The vector the input layer writes at position `0`, for the start symbol `⊥`. -/
  bos : H
  /-- The vector the input layer writes for a prompt token. -/
  embed : A → H
  /-- Layer `l` as a mechanism. Given the stream at its input, from position `0` to the current
  position, it returns the vector it adds at the current position. -/
  layer : Fin depth → List H → H
  /-- The unembedding: an additive map from a stream vector to one score per next symbol. -/
  unembed : H →+ (Option A → ℝ)

namespace ResidualLM

variable {A : Type*} [Fintype A] {H : Type*} [AddCommMonoid H] (m : ResidualLM A H)

/-! ### The residual stream -/

/-- The stream a prompt gives to the first layer, one vector per position. The start symbol
sits at position `0`, the prompt tokens follow, and positions past the prompt hold `0`.
Causal masking (`stage_congr`) means no layer ever reads those later positions. -/
def inputStream (prompt : List A) : ℕ → H
  | 0 => m.bos
  | i + 1 => (prompt[i]?).elim 0 m.embed

/-- The prefix of a stream from position `0` to position `i`. It is all that a layer reads at
position `i`. -/
def streamPrefix (s : ℕ → H) (i : ℕ) : List H := (List.range (i + 1)).map s

/-- **The residual stream after `l` layers.** Stage `0` is the input stream. Stage `l + 1` adds
the write of layer `l` to stage `l`, position by position. Layers past `depth` do nothing. -/
def stage (s : ℕ → H) : ℕ → ℕ → H
  | 0 => s
  | l + 1 => fun i ↦
    stage s l i + if h : l < m.depth then m.layer ⟨l, h⟩ (streamPrefix (stage s l) i) else 0

/-- What layer `l` writes at position `i` into the stream `s`: the update that `stage`
adds. -/
def write (s : ℕ → H) (l i : ℕ) : H :=
  if h : l < m.depth then m.layer ⟨l, h⟩ (streamPrefix (m.stage s l) i) else 0

/-- Each layer adds its write to the residual stream: `stage (l + 1) = stage l + write l`. -/
theorem stage_succ (s : ℕ → H) (l i : ℕ) :
    m.stage s (l + 1) i = m.stage s l i + m.write s l i := rfl

/-- **Causal masking.** The stream at position `i` after any number of layers depends only on
the input at positions `≤ i`. -/
theorem stage_congr {s t : ℕ → H} {i : ℕ} (h : ∀ j ≤ i, s j = t j) (l : ℕ) :
    m.stage s l i = m.stage t l i := by
  induction l generalizing i with
  | zero => exact h i le_rfl
  | succ l ih =>
    have hprefix : streamPrefix (m.stage s l) i = streamPrefix (m.stage t l) i := by
      refine List.map_congr_left fun j hj ↦ ih fun k hk ↦ h k ?_
      have := List.mem_range.1 hj
      omega
    simp only [stage, ih h, hprefix]

/-! ### The readout -/

/-- The position of the last prompt token, where the next symbol is read. -/
def lastPosition (prompt : List A) : ℕ := prompt.length

/-- **The logits of a prompt**: the unembedding of the final stream at the last position. -/
def logits (prompt : List A) : Option A → ℝ :=
  m.unembed (m.stage (m.inputStream prompt) m.depth (lastPosition prompt))

/-- **The next-symbol distribution of a prompt**: the softmax of the logits. -/
noncomputable def nextProb (prompt : List A) : Option A → ℝ := softmax (m.logits prompt)

/-- Every next-symbol probability is nonnegative. -/
theorem nextProb_nonneg (prompt : List A) (c : Option A) : 0 ≤ m.nextProb prompt c :=
  softmax_nonneg _ _

/-- For every prompt, the next-symbol probabilities sum to one. -/
theorem sum_nextProb (prompt : List A) : ∑ c, m.nextProb prompt c = 1 :=
  sum_softmax _

/-! ### Attribution: the logits are a sum of writes -/

/-- After `l` layers, the stream is the input plus the writes of layers `0, …, l - 1`. -/
theorem stage_eq_sum_writes (s : ℕ → H) (l i : ℕ) :
    m.stage s l i = s i + ∑ k ∈ range l, m.write s k i := by
  induction l with
  | zero => simp [stage]
  | succ l ih => rw [stage_succ, ih, sum_range_succ, add_assoc]

/-- **The logits are a sum of contributions.** The logits of a prompt are the unembedding of
the input vector plus the unembedding of the write of each layer. Each term is the direct
contribution of one layer; the terms are not independent, since later layers read earlier writes. -/
theorem logits_eq_sum_writes (prompt : List A) :
    m.logits prompt =
      m.unembed (m.inputStream prompt (lastPosition prompt)) +
        ∑ k ∈ range m.depth,
          m.unembed (m.write (m.inputStream prompt) k (lastPosition prompt)) := by
  unfold logits
  rw [stage_eq_sum_writes, map_add, map_sum]

end ResidualLM

end LeanInterp
