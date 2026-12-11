import LeanInterp.NonLinearRepresentation.Network
import LeanInterp.NonLinearRepresentation.InputRestricted

/-!
# Notions of causal abstraction (Sutter et al., Section 3 and Appendix F.2)

An **abstraction map** `τ` translates the hidden states of a network into states of an
algorithm. The **latent variables** of a network are its hidden neurons (`Network.Latent`), and the
**inner nodes** of an algorithm are its nodes other than the output.

A **distributed abstraction map** (Section 3.2) is built from three pieces. The first is an
alignment map `ϕ`: a bijection `ϕ_ℓ` on every hidden layer. The second is a partition of the latent
variables into a block `ψ^ϕ_η` per inner node and an unused block `ψ^ϕ_⊥`. The third is a map `τ_η`
per inner node that reads the node's value off its block. The output node reads the output scores
with `argmax` (the restriction at the end of Section 3). A **constructive** abstraction map is the
special case `ϕ = id`.

Every definition takes `argmax : (Y → ℝ) → Y` as a parameter. It stands for any rule that turns
scores into a class; `IsArgmax` in `Assumptions.lean` says it returns the strict maximiser.

**Equation (4)** turns a network intervention `I_N` into an algorithm intervention: `ω_τ(I_N) = I_A`
when the algorithm states that satisfy `I_A` are exactly the images under `τ` of the network states
that satisfy `I_N`. We encode `ω_τ` as this relation, `OmegaRel`.

**Definition 1** (from Beckers and Halpern, 2019) says that `A` is a `τ`-abstraction of `N` for a
set `𝓘_A` of algorithm interventions when `τ` is surjective, `ω_τ` maps the network interventions
`𝓘_N` onto `𝓘_A`, and Equation (6) holds: running the network under `I_N` and reading the state
with `τ` gives the run of the algorithm under `ω_τ(I_N)`. Here the input map `τ_{η_x}` is the
identity (Section 3). Definitions 2, 6 and 7 choose the map and the intervention sets.

**Interventions act on whole blocks.** A network intervention (`NetIntervention`) fixes some node
blocks `ψ^ϕ_η` as a whole, and possibly the output. It never fixes the unused block `ψ^ϕ_⊥` or part
of a block. Alternative Definition 1 of the paper (Appendix F.2) allows an intervention on any
subset `ψ^ϕ` of the latent variables `ψ^ϕ_int`, including `ψ^ϕ_⊥`. We call our Definition 7 the
**block-only** reading of Alternative Definition 1. The paper's proof of Theorem 1 never
intervenes on `ψ^ϕ_⊥` (its Lemma 2).

## Main declarations

* `DistributedMap`, `DistributedMap.tau`: distributed abstraction maps (Section 3.2).
* `DistributedMap.OmegaRel`: the intervention map `ω_τ` of Equation (4).
* `DistributedMap.IsTauAbstractionOn`: Definition 1 and Alternative Definition 1 (block-only), for
  given intervention sets.
* `IsDistributedAbstraction`, `IsConstructiveAbstraction`: Definitions 6 and 2.
* `IsInputRestrictedDistributedAbstraction`: Definition 7 (Alternative Definition 1, block-only).
* `IsInputRestrictedVAbstraction`, `IsInputRestrictedLinearAbstraction`: Section 3.2.

`DistributedMap.isInputRestrictedTauAbstraction_of_correspond` in `InterventionMap.lean` reduces
Definition 7 to Equation (6) on input-restricted interventions. Theorem 1 is proved through it.
-/

namespace NonLinearRepresentation

variable {X Y Node : Type} {Val : Node → Type}

/-- A **distributed abstraction map** (Section 3.2) for a network `N` and inner nodes `Node`: an
alignment map `ϕ`, a partition of the latent variables, and a node map `τ_η` per inner node. -/
structure DistributedMap (N : Network X Y) (Val : Node → Type) where
  /-- The alignment map: a bijection `ϕ_ℓ` on each hidden layer. -/
  phi : (ℓ : ℕ) → N.Hid ℓ ≃ N.Hid ℓ
  /-- The partition: the node that owns each latent variable, or `none` for `ψ^ϕ_⊥`. -/
  blockOf : N.Latent → Option Node
  /-- The blocks form a partition with nonempty node blocks. -/
  isPartition : IsPartition N blockOf
  /-- The node map `τ_η`: the value of node `η` read off its block. -/
  tauNode : (η : Node) → BVal blockOf (some η) → Val η

namespace DistributedMap

variable {N : Network X Y} (τ : DistributedMap N Val) (argmax : (Y → ℝ) → Y)

/-- The run of the network under a distributed intervention, with the alignment map of `τ`. -/
def netRun (I : NetIntervention τ.blockOf) (x : X) : N.NetState := N.run τ.phi τ.blockOf I x

/-- The value of block `o` in a network state, read through the alignment map of `τ`. -/
def blockVal (s : N.NetState) (o : Option Node) : BVal τ.blockOf o :=
  N.blockVal τ.phi τ.blockOf s o

/-- **The abstraction map `τ : H → N`.** Read each inner node off its block with `τ_η`, and the
output node off the output layer with `argmax`. -/
def tau (s : N.NetState) : AlgState Y Val
  | none => argmax s.2
  | some η => τ.tauNode η (τ.blockVal s (some η))

/-- A network state satisfies a network intervention: every intervened block holds its value. -/
def NetSat (I : NetIntervention τ.blockOf) (s : N.NetState) : Prop :=
  ∀ o c, I o = some c → τ.blockVal s o = c

/-- An algorithm state satisfies an algorithm intervention: every intervened node holds its value.
These states form the set `N_{v_η = c_η}` of Section 3. -/
def AlgSat (J : AlgIntervention Y Val) (n : AlgState Y Val) : Prop := ∀ o c, J o = some c → n o = c

/-- **The intervention map `ω_τ` (Equation 4)**, as a relation: `ω_τ(I) = J` when the algorithm
states that satisfy `J` are exactly the images under `τ` of the network states that satisfy `I`. -/
def OmegaRel (I : NetIntervention τ.blockOf) (J : AlgIntervention Y Val) : Prop :=
  {n | AlgSat J n} = τ.tau argmax '' {s | τ.NetSat I s}

/-- The network interventions of Equation (5): those that `ω_τ` maps into a given set `𝓘_A`. -/
def derivedNet (IA : Set (AlgIntervention Y Val)) : Set (NetIntervention τ.blockOf) :=
  {I | ∃ J ∈ IA, τ.OmegaRel argmax I J}

/-- **Definition 1 (τ-abstraction)**, for a set `IA` of algorithm interventions and a set `IN` of
network interventions. `τ` is surjective, `ω_τ` maps `IN` onto `IA`, and Equation (6) holds: on
every input, the network under `I` read through `τ` is the algorithm under `ω_τ(I)`. The input map
`τ_{η_x}` is the identity (Section 3), so both runs use the same input. -/
structure IsTauAbstractionOn (A : Algorithm X Y Node Val) (IA : Set (AlgIntervention Y Val))
    (IN : Set (NetIntervention τ.blockOf)) : Prop where
  /-- `τ` is surjective: every algorithm state is needed. -/
  surjective : Function.Surjective (τ.tau argmax)
  /-- `ω_τ` is defined on every network intervention and lands in `IA`. -/
  maps : ∀ I ∈ IN, ∃ J ∈ IA, τ.OmegaRel argmax I J
  /-- Every algorithm intervention of `IA` is `ω_τ` of some network intervention, so that
  `𝓘_A = ω_τ(𝓘_N)`. -/
  onto : ∀ J ∈ IA, ∃ I ∈ IN, τ.OmegaRel argmax I J
  /-- **Equation (6)**: the network and the algorithm agree under corresponding interventions. -/
  correspond : ∀ x, ∀ I ∈ IN, ∀ J, τ.OmegaRel argmax I J →
    τ.tau argmax (τ.netRun I x) = A.state x J

/-- The set of input-restricted algorithm interventions (Section 3.2). The intervention that fixes
nothing is in it, and so is every intervention whose fixed values are values of that node on some
input under an intervention already in the set (`InputRestricted`). -/
def algInputRestricted (A : Algorithm X Y Node Val) : Set (AlgIntervention Y Val) :=
  {J | InputRestricted A.state J}

/-- The set of input-restricted network interventions (Section 3.2). The intervention that fixes
nothing is in it, and so is every intervention whose fixed block values are values of that block on
some input under an intervention already in the set (`InputRestricted`). -/
def netInputRestricted : Set (NetIntervention τ.blockOf) :=
  {I | InputRestricted (fun x I ↦ τ.blockVal (τ.netRun I x)) I}

end DistributedMap

/-- **Definition 1 as printed**: `A` is a `τ`-abstraction of `N` for the algorithm interventions
`IA`, with the network interventions derived by Equation (5). -/
def IsTauAbstraction (A : Algorithm X Y Node Val) {N : Network X Y} (τ : DistributedMap N Val)
    (argmax : (Y → ℝ) → Y) (IA : Set (AlgIntervention Y Val)) : Prop :=
  τ.IsTauAbstractionOn argmax A IA (τ.derivedNet argmax IA)

/-- A **strong** `τ`-abstraction (Section 3): a `τ`-abstraction for every algorithm intervention. -/
def IsStrongTauAbstraction (A : Algorithm X Y Node Val) {N : Network X Y}
    (τ : DistributedMap N Val) (argmax : (Y → ℝ) → Y) : Prop :=
  IsTauAbstraction A τ argmax Set.univ

/-- **Definition 6 (distributed abstraction).** Some distributed abstraction map makes `A` a strong
`τ`-abstraction of `N`. -/
def IsDistributedAbstraction (A : Algorithm X Y Node Val) (N : Network X Y)
    (argmax : (Y → ℝ) → Y) : Prop :=
  ∃ τ : DistributedMap N Val, IsStrongTauAbstraction A τ argmax

/-- **Definition 2 (constructive abstraction).** Some constructive abstraction map, a distributed
one whose alignment map is the identity, makes `A` a strong `τ`-abstraction of `N`. -/
def IsConstructiveAbstraction (A : Algorithm X Y Node Val) (N : Network X Y)
    (argmax : (Y → ℝ) → Y) : Prop :=
  ∃ τ : DistributedMap N Val, (∀ ℓ, τ.phi ℓ = Equiv.refl _) ∧ IsStrongTauAbstraction A τ argmax

/-- **Input-restricted `τ`-abstraction** (Section 3.2, Alternative Definition 1): Definition 1
with both intervention sets restricted to the input-restricted interventions. Network interventions
fix only whole node blocks and possibly the output, never `ψ^ϕ_⊥` or part of a block. -/
def IsInputRestrictedTauAbstraction (A : Algorithm X Y Node Val) {N : Network X Y}
    (τ : DistributedMap N Val) (argmax : (Y → ℝ) → Y) : Prop :=
  τ.IsTauAbstractionOn argmax A (DistributedMap.algInputRestricted A) τ.netInputRestricted

/-- **Definition 7 (input-restricted distributed abstraction)**, in the block-only form of
Alternative Definition 1: some distributed abstraction map makes `A` an input-restricted
`τ`-abstraction of `N`. This is the notion behind distributed alignment search.

Network interventions fix only whole node blocks `ψ^ϕ_η` and possibly the output. Alternative
Definition 1 as printed allows an intervention on any subset `ψ^ϕ` of the latent variables
`ψ^ϕ_int`, including the unused block `ψ^ϕ_⊥` and parts of node blocks. We do not formalize that
reading. Theorem 1 under it is open. -/
def IsInputRestrictedDistributedAbstraction (A : Algorithm X Y Node Val) (N : Network X Y)
    (argmax : (Y → ℝ) → Y) : Prop :=
  ∃ τ : DistributedMap N Val, IsInputRestrictedTauAbstraction A τ argmax

/-- **Input-restricted `V`-abstraction** (Section 3.2): an input-restricted distributed abstraction
whose alignment map on every hidden layer lies in the family `V ℓ`. -/
def IsInputRestrictedVAbstraction (A : Algorithm X Y Node Val) (N : Network X Y)
    (argmax : (Y → ℝ) → Y) (V : (ℓ : ℕ) → Set (N.Hid ℓ ≃ N.Hid ℓ)) : Prop :=
  ∃ τ : DistributedMap N Val, (∀ ℓ, 1 ≤ ℓ → ℓ ≤ N.L → τ.phi ℓ ∈ V ℓ) ∧
    IsInputRestrictedTauAbstraction A τ argmax

/-- **Input-restricted linear abstraction** (Section 3.2): the alignment maps are invertible linear
maps, as in distributed alignment search with rotations. -/
def IsInputRestrictedLinearAbstraction (A : Algorithm X Y Node Val) (N : Network X Y)
    (argmax : (Y → ℝ) → Y) : Prop :=
  IsInputRestrictedVAbstraction A N argmax fun ℓ ↦
    Set.range fun e : N.Hid ℓ ≃ₗ[ℝ] N.Hid ℓ ↦ e.toEquiv

/-- A constructive abstraction is a distributed abstraction (Figure 6, vertical arrow). -/
theorem IsConstructiveAbstraction.isDistributedAbstraction {A : Algorithm X Y Node Val}
    {N : Network X Y} {argmax : (Y → ℝ) → Y} (h : IsConstructiveAbstraction A N argmax) :
    IsDistributedAbstraction A N argmax :=
  let ⟨τ, _, hτ⟩ := h; ⟨τ, hτ⟩

/-- An input-restricted `V`-abstraction is an input-restricted distributed abstraction. -/
theorem IsInputRestrictedVAbstraction.isInputRestrictedDistributedAbstraction
    {A : Algorithm X Y Node Val} {N : Network X Y} {argmax : (Y → ℝ) → Y}
    {V : (ℓ : ℕ) → Set (N.Hid ℓ ≃ N.Hid ℓ)} (h : IsInputRestrictedVAbstraction A N argmax V) :
    IsInputRestrictedDistributedAbstraction A N argmax :=
  let ⟨τ, _, hτ⟩ := h; ⟨τ, hτ⟩

end NonLinearRepresentation
