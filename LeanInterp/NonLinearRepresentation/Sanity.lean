import LeanInterp.NonLinearRepresentation.Theorem1

/-!
# A non-degenerate instance of Theorem 1

We check that the hypotheses of `theorem1` can all hold at once, with two inputs, two nodes in two
layers, and two classes.

* **The algorithm** (`copyAlg`) reads a bit `x`. Node `false` copies `x`, node `true` copies node
  `false`, and the output copies node `true`. It computes the identity.
* **The network** (`copyNet`) has two hidden layers of width two. It embeds `x` as `(±1, 0)`, the
  middle layer map is the identity, and the head scores class `true` by the first neuron and class
  `false` by its negative.
* **`argmax`** (`boolArgmax`) picks `true` when its score is larger.

Every hypothesis holds: countable inputs, injectivity on inputs, strict output-surjectivity,
matchable orderings (node `false` in layer 1, node `true` in layer 2, neuron 1 unused in both),
the network solves the task, continuity, finitely many classes, and bounded node values. So
`theorem1` applies (`copy_isInputRestrictedDistributedAbstraction`).
-/

namespace NonLinearRepresentation.Sanity

open Cardinal

/-- The algorithm: node `false` copies the input, node `true` copies node `false`, and the output
copies node `true`. -/
def copyAlg : Algorithm Bool Bool Bool (fun _ ↦ Bool) where
  prec a b := a = false ∧ b = true
  wf := ⟨fun b ↦ by
    have h0 : Acc (fun a b : Bool ↦ a = false ∧ b = true) false :=
      ⟨_, fun a h ↦ absurd h.2 (by decide)⟩
    cases b with
    | false => exact h0
    | true => exact ⟨_, fun a h ↦ h.1 ▸ h0⟩⟩
  mech η x rec := if h : η = true then rec false ⟨rfl, h⟩ else x
  out _ s := s true

/-- The algorithm computes the identity. -/
theorem copyAlg_computes : copyAlg.Computes id := by
  intro x
  change copyAlg.out x (copyAlg.runNodes x AlgIntervention.none) = x
  have hf : copyAlg.runNodes x AlgIntervention.none false = x :=
    copyAlg.runNodes_of_none rfl
  have ht : copyAlg.runNodes x AlgIntervention.none true = x :=
    (copyAlg.runNodes_of_none rfl).trans hf
  exact ht

/-- The embedding of an input bit: `(1, 0)` for `true` and `(-1, 0)` for `false`. -/
def copyEmbed (x : Bool) : Fin 2 → ℝ := fun i ↦ if i = 0 then (if x then 1 else -1) else 0

/-- The head: class `true` scores the first neuron, class `false` its negative. -/
def copyHead (h : Fin 2 → ℝ) : Bool → ℝ := fun b ↦ if b then h 0 else -h 0

/-- The network: two hidden layers of width two, the identity between them, and `copyHead`. -/
abbrev copyNet : Network Bool Bool where
  L := 2
  one_le_L := by decide
  width _ := 2
  embed := copyEmbed
  step _ h := h
  head := copyHead

/-- `argmax` on two classes: `true` when its score is larger. -/
noncomputable def boolArgmax (p : Bool → ℝ) : Bool := decide (p false < p true)

/-- `boolArgmax` returns the strict maximiser. -/
theorem boolArgmax_isArgmax : IsArgmax boolArgmax := by
  intro p y hy
  cases y with
  | true => exact decide_eq_true (hy false (by decide))
  | false => exact decide_eq_false (not_lt.2 (hy true (by decide)).le)

/-- In both hidden layers, the activation of an input is its embedding. -/
theorem copyNet_hidden (x : Bool) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ copyNet.L) :
    copyNet.hidden x ℓ = copyEmbed x := by
  obtain rfl | rfl : ℓ = 1 ∨ ℓ = 2 := by
    have : copyNet.L = 2 := rfl
    omega
  · rfl
  · rfl

/-- From both hidden layers, the rest of the network is the head. -/
theorem copyNet_rest {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ copyNet.L) (h : Fin 2 → ℝ) :
    copyNet.rest ℓ h = copyHead h := by
  obtain rfl | rfl : ℓ = 1 ∨ ℓ = 2 := by
    have : copyNet.L = 2 := rfl
    omega
  · rw [copyNet.rest_step (by decide)]
    exact copyNet.rest_L h
  · exact copyNet.rest_L h

/-- The scores of the embedding of `x`: `1` for class `x` and `-1` for the other class. -/
theorem copyHead_embed (x b : Bool) :
    copyHead (copyEmbed x) b = if b = x then 1 else -1 := by
  cases x <;> cases b <;> simp [copyHead, copyEmbed]

/-- Assumption 2 holds: the two inputs have different activations in both layers. -/
theorem copyNet_inputInjective : InputInjective copyNet := by
  intro ℓ h1 hL x x' h
  simp only [copyNet_hidden _ h1 hL] at h
  have h0 := congrFun h 0
  cases x <;> cases x' <;> first | rfl | norm_num [copyEmbed] at h0

/-- Assumption 3 holds: from both layers, the embedding of `y` is classified strictly as `y`. -/
theorem copyNet_strictOutputSurjective : StrictOutputSurjective copyNet := by
  intro ℓ h1 hL y
  refine ⟨copyEmbed y, fun y' hy' ↦ ?_⟩
  rw [copyNet_rest h1 hL, copyHead_embed, copyHead_embed]
  norm_num [hy']

/-- Assumption 5 holds: the network predicts its input bit. -/
theorem copyNet_solvesTask : SolvesTask copyNet boolArgmax id := by
  intro x
  apply boolArgmax_isArgmax
  intro y' hy'
  change copyNet.rest 1 (copyEmbed x) y' < copyNet.rest 1 (copyEmbed x) x
  have hy : y' ≠ x := hy'
  rw [copyNet_rest le_rfl (by decide), copyHead_embed, copyHead_embed]
  norm_num [hy]

/-- Assumption 4 holds: node `false` sits in neuron 0 of layer 1, node `true` in neuron 0 of
layer 2, and neuron 1 of each layer is unused. -/
def copyMatch : MatchableOrdering copyAlg copyNet where
  slot b := if b then ⟨2, 0⟩ else ⟨1, 0⟩
  slot_injective a b h := by
    cases a <;> cases b <;> simp_all
  slot_layer b := by
    cases b <;> exact ⟨by decide, by decide⟩
  respects a b h := by
    obtain ⟨rfl, rfl⟩ := h
    decide
  unused ℓ _ _ := ⟨1, fun b h ↦ by
    have := congrArg (fun v : copyNet.Latent ↦ (v.snd : ℕ)) h
    cases b <;> simp at this⟩

/-- Both layer maps are continuous. -/
theorem copyNet_continuous : LayersContinuous copyNet := by
  refine ⟨fun _ _ _ ↦ continuous_id, continuous_pi fun b ↦ ?_⟩
  cases b with
  | true => exact continuous_apply 0
  | false => exact (continuous_apply 0).neg

/-- Node values are bits: one value at least and at most continuum many. -/
theorem copy_valueBound : ValueBound (fun _ : Bool ↦ Bool) :=
  fun _ ↦ ⟨inferInstance, Cardinal.mk_le_aleph0.trans aleph0_le_continuum⟩

/-- **Theorem 1 applies to the copy instance**: every hypothesis holds, so the copy algorithm is an
input-restricted distributed abstraction of the copy network. -/
theorem copy_isInputRestrictedDistributedAbstraction :
    IsInputRestrictedDistributedAbstraction copyAlg copyNet boolArgmax :=
  theorem1 boolArgmax_isArgmax copyNet_inputInjective copyNet_strictOutputSurjective copyMatch
    copyNet_solvesTask copyAlg_computes copyNet_continuous copy_valueBound

end NonLinearRepresentation.Sanity
