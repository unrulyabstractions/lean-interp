import LeanInterp.NonLinearRepresentation.Algorithm

/-!
# Neural networks and distributed interventions (Sutter et al., Sections 2.2 and 3.2)

A **deep neural network** (Section 2.2, Equation 3) is a sequence of layer maps. Layer `0` is the
input `x : X`. Layers `1, …, L` are hidden layers of real neurons, `ℝ^{|ψ_ℓ|}`. Layer `L + 1` is
the output: a score for every class `y : Y`. The map `f^0` embeds the input, `f^ℓ` maps layer `ℓ`
to layer `ℓ + 1`, and `f^L` (the **head**) maps the last hidden layer to the output.

We index layers by natural numbers, as the paper does, so the hidden layers are `1, …, L`. A
network carries a width `width ℓ` and a layer map `step ℓ` for every natural number `ℓ`; only the
widths of layers `1, …, L` and the maps `step ℓ` with `1 ≤ ℓ < L` matter. The paper's outputs are
probability vectors in the simplex `Δ^{|Y|-1}`. We allow any real scores `Y → ℝ`: the theorems
read the output only through `argmax`, so every result covers the probabilistic case.

A **distributed intervention** (Section 3.2) first maps each hidden layer through a bijection
`ϕ_ℓ` (the **alignment map**), then overwrites some **latent variables**, then maps back with
`ϕ_ℓ⁻¹`. A **partition** of the latent variables assigns each latent variable to at most one inner
node of the algorithm. The latent variables of node `η` form its **block** `ψ^ϕ_η`, and the
unassigned ones form `ψ^ϕ_⊥`. The output node `η_y` always owns the whole output layer
(the restriction at the end of Section 3). An intervention on the network fixes the block of some
nodes to given values, and possibly the whole output.

## Main declarations

* `Network`, `Network.Hid`, `Network.rest`: the network of Equation (3) and `f^{ℓ:}` of
  Equation (17).
* `Network.Latent`, `IsPartition`, `BVal`, `NetIntervention`: latent variables, partitions,
  blocks and interventions on blocks.
* `Network.pre`, `Network.post`, `Network.outp`, `Network.run`: the forward pass under a
  distributed intervention, `f_N^{ψ_int}(x, I_N)`.
* `Network.blockVal`: the value of a block in a network state, `h_{ψ^ϕ_η}`.
-/

namespace NonLinearRepresentation

variable {X Y Node : Type} {Val : Node → Type}

/-- A **deep neural network** (Section 2.2, Equation 3) with inputs `X`, classes `Y` and hidden
layers `1, …, L`. -/
structure Network (X Y : Type) where
  /-- The number `L` of hidden layers. The paper's networks have at least one. -/
  L : ℕ
  /-- The network has at least one hidden layer. -/
  one_le_L : 1 ≤ L
  /-- The number of neurons `|ψ_ℓ|` of hidden layer `ℓ` (only `1 ≤ ℓ ≤ L` matters). -/
  width : ℕ → ℕ
  /-- The input layer map `f^0 : X → ℝ^{|ψ_1|}`. -/
  embed : X → (Fin (width 1) → ℝ)
  /-- The hidden layer map `f^ℓ : ℝ^{|ψ_ℓ|} → ℝ^{|ψ_{ℓ+1}|}` (only `1 ≤ ℓ < L` matters). -/
  step : (ℓ : ℕ) → (Fin (width ℓ) → ℝ) → (Fin (width (ℓ + 1)) → ℝ)
  /-- The output map `f^L : ℝ^{|ψ_L|} → ℝ^Y`, the scores of the classes. -/
  head : (Fin (width L) → ℝ) → (Y → ℝ)

/-- The activations `h_{ψ_ℓ}` of hidden layer `ℓ` of `N`: one real number per neuron. -/
abbrev Network.Hid (N : Network X Y) (ℓ : ℕ) := Fin (N.width ℓ) → ℝ

/-- A **latent variable** of `N`: a pair of a layer `ℓ` and a coordinate of that layer. After
applying the alignment map, these are the variables `ψ^ϕ` that interventions overwrite. -/
abbrev Network.Latent (N : Network X Y) := Σ ℓ : ℕ, Fin (N.width ℓ)

namespace Network

variable (N : Network X Y)

/-- Run the network from hidden layer `ℓ` onwards, in `k` more steps (helper for `rest`). -/
def restAux : (k : ℕ) → (ℓ : ℕ) → N.Hid ℓ → (Y → ℝ)
  | 0, ℓ => fun h ↦ if hℓ : ℓ = N.L then N.head (hℓ ▸ h) else 0
  | k + 1, ℓ => fun h ↦ restAux k (ℓ + 1) (N.step ℓ h)

/-- **`f^{ℓ:}` (Equation 17).** Run the network from hidden layer `ℓ` to the output, with no
interventions. It is `f^L ∘ ⋯ ∘ f^ℓ`. -/
def rest (ℓ : ℕ) : N.Hid ℓ → (Y → ℝ) := N.restAux (N.L - ℓ) ℓ

/-- From the last hidden layer, the rest of the network is the head. -/
theorem rest_L (h : N.Hid N.L) : N.rest N.L h = N.head h := by
  simp [rest, restAux]

/-- From an earlier hidden layer, the rest of the network applies one layer map and continues. -/
theorem rest_step {ℓ : ℕ} (hℓ : ℓ < N.L) (h : N.Hid ℓ) :
    N.rest ℓ h = N.rest (ℓ + 1) (N.step ℓ h) := by
  obtain ⟨k, hk⟩ : ∃ k, N.L - ℓ = k + 1 := ⟨N.L - ℓ - 1, by omega⟩
  have hk' : N.L - (ℓ + 1) = k := by omega
  rw [rest, hk, restAux, rest, hk']

/-- The output of the network on input `x`, without interventions: `p_N(· | x)`. -/
def outputScores (x : X) : Y → ℝ := N.rest 1 (N.embed x)

end Network

/-! ## Partitions of the latent variables -/

/-- A **partition** of the latent variables (Section 3.2): every latent variable of a hidden layer
belongs to the block of at most one inner node (`blockOf v = some η`) or to the unused block
`ψ^ϕ_⊥` (`blockOf v = none`). Latent variables outside the hidden layers `1, …, L` belong to no
node, and every node has a nonempty block. -/
structure IsPartition (N : Network X Y) (blockOf : N.Latent → Option Node) : Prop where
  /-- Only latent variables of hidden layers `1, …, L` belong to a node. -/
  inner_layers : ∀ v η, blockOf v = some η → 1 ≤ v.1 ∧ v.1 ≤ N.L
  /-- Every block `ψ^ϕ_η` is nonempty. -/
  nonempty : ∀ η, ∃ v, blockOf v = some η

/-- The value of block `o` of a network: for an inner node `η`, a real number on each latent
variable of its block; for the output node, the scores of the output layer. -/
abbrev BVal {N : Network X Y} (blockOf : N.Latent → Option Node) : Option Node → Type
  | none => Y → ℝ
  | some η => {v : N.Latent // blockOf v = some η} → ℝ

/-- A **distributed intervention** `h_{ψ^ϕ} ← c_{ψ^ϕ}` on the network: it fixes the blocks of some
nodes to given values. `I (some η) = some c` overwrites the block of `η` with `c`, and
`I none = some p` overwrites the output layer with `p`. -/
abbrev NetIntervention {N : Network X Y} (blockOf : N.Latent → Option Node) :=
  (o : Option Node) → Option (BVal blockOf o)

/-- A state of the network: the activations of every hidden layer and the output scores. This is
the space `H` on which abstraction maps act. Layers outside `1, …, L` are never read. -/
abbrev Network.NetState (N : Network X Y) := ((ℓ : ℕ) → N.Hid ℓ) × (Y → ℝ)

namespace Network

variable (N : Network X Y) (phi : (ℓ : ℕ) → N.Hid ℓ ≃ N.Hid ℓ)
  (blockOf : N.Latent → Option Node)

/-- Overwrite the latent variables of layer `ℓ` that belong to an intervened block. -/
def patch (I : NetIntervention blockOf) (ℓ : ℕ) (z : N.Hid ℓ) : N.Hid ℓ := fun i ↦
  match h : blockOf ⟨ℓ, i⟩ with
  | none => z i
  | some η =>
    match I (some η) with
    | none => z i
    | some c => c ⟨⟨ℓ, i⟩, h⟩

/-- A latent variable in an intervened block takes the intervened value. -/
theorem patch_of_some {I : NetIntervention blockOf} {ℓ : ℕ} {z : N.Hid ℓ} {i : Fin (N.width ℓ)}
    {η : Node} (h : blockOf ⟨ℓ, i⟩ = some η) {c : BVal blockOf (some η)}
    (hc : I (some η) = some c) : N.patch blockOf I ℓ z i = c ⟨⟨ℓ, i⟩, h⟩ := by
  unfold patch
  split
  · simp_all
  · rename_i η' h'
    obtain rfl : η' = η := by simp_all
    simp [hc]

/-- A latent variable that is unused, or whose block is not intervened, keeps its value. -/
theorem patch_of_none {I : NetIntervention blockOf} {ℓ : ℕ} {z : N.Hid ℓ} {i : Fin (N.width ℓ)}
    (h : ∀ η, blockOf ⟨ℓ, i⟩ = some η → I (some η) = none) : N.patch blockOf I ℓ z i = z i := by
  unfold patch
  split
  · rfl
  · rename_i η' h'
    simp [h η' h']

/-- Apply the distributed intervention at layer `ℓ`: map to latent variables with `ϕ_ℓ`, overwrite
the intervened blocks, and map back with `ϕ_ℓ⁻¹`. -/
def interv (I : NetIntervention blockOf) (ℓ : ℕ) (h : N.Hid ℓ) : N.Hid ℓ :=
  (phi ℓ).symm (N.patch blockOf I ℓ (phi ℓ h))

/-- The **pre-intervention** activations of layer `ℓ` on input `x` under intervention `I`: the
layer computed from the (intervened) previous layer, before the intervention on layer `ℓ`. -/
def pre (I : NetIntervention blockOf) (x : X) : (ℓ : ℕ) → N.Hid ℓ
  | 0 => 0
  | 1 => N.embed x
  | ℓ + 2 => N.step (ℓ + 1) (N.interv phi blockOf I (ℓ + 1) (pre I x (ℓ + 1)))

/-- The **post-intervention** activations of layer `ℓ`: `f_N^{ψ_ℓ}(x, I_N)`. -/
def post (I : NetIntervention blockOf) (x : X) (ℓ : ℕ) : N.Hid ℓ :=
  N.interv phi blockOf I ℓ (N.pre phi blockOf I x ℓ)

/-- The first hidden layer is the embedding of the input. -/
theorem pre_one (I : NetIntervention blockOf) (x : X) : N.pre phi blockOf I x 1 = N.embed x := rfl

/-- Each later hidden layer applies the layer map to the intervened previous layer. -/
theorem pre_succ (I : NetIntervention blockOf) (x : X) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    N.pre phi blockOf I x (ℓ + 1) = N.step ℓ (N.post phi blockOf I x ℓ) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rfl

/-- The output scores under intervention `I`: the intervened output if `I` fixes it, and otherwise
the head applied to the intervened last hidden layer. -/
def outp (I : NetIntervention blockOf) (x : X) : Y → ℝ :=
  (I none).getD (N.head (N.post phi blockOf I x N.L))

/-- **`f_N^{ψ_int}(x, I_N)`**: the full state of the network on input `x` under the distributed
intervention `I`: every hidden layer after intervention, and the output. -/
def run (I : NetIntervention blockOf) (x : X) : N.NetState :=
  (N.post phi blockOf I x, N.outp phi blockOf I x)

/-- The latent variable `v` of a network state: coordinate `v.2` of `ϕ_{v.1}` applied to layer
`v.1`. -/
def latent (s : N.NetState) (v : N.Latent) : ℝ := phi v.1 (s.1 v.1) v.2

/-- The value of block `o` in a network state: `h_{ψ^ϕ_η}` for an inner node, and the output scores
for the output node. -/
def blockVal (s : N.NetState) : (o : Option Node) → BVal blockOf o
  | none => s.2
  | some _ => fun v ↦ N.latent phi s v.val

/-- With no intervention at layer `ℓ`, the post-intervention layer equals the pre-intervention
layer. -/
theorem interv_none {ℓ : ℕ} (h : N.Hid ℓ) : N.interv phi blockOf (fun _ ↦ none) ℓ h = h := by
  have : N.patch blockOf (fun _ ↦ none) ℓ (phi ℓ h) = phi ℓ h := by
    funext i
    exact N.patch_of_none blockOf fun _ _ ↦ rfl
  simp [interv, this]

end Network

end NonLinearRepresentation
