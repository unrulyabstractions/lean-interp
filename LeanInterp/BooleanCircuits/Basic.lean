import LeanInterp.Identifiability.Perceptron

/-!
# Boolean MLPs on two bits, their subcircuits, and the orthant criterion

A **subcircuit** is the part of a network that a mask keeps. This folder asks when exactly one
subcircuit of a tiny Boolean network computes a given gate. The setting follows the toy study
behind the LessWrong sequence "Which Circuit is it?".

* An **input** is a pair of bits `x = (x₀, x₁)`. In Lean we write `x 0` for `x₀`, and `![a, b]`
  for the input with `x₀ = a` and `x₁ = b`. A **gate** maps inputs to a bit. There are sixteen
  gates.
* A network with one hidden layer of width `w` computes the **logit**
  `L(x) = c + ∑ᵢ uᵢ σ(aᵢ₀ x₀ + aᵢ₁ x₁ + bᵢ)` for an activation `σ : ℝ → ℝ`.
* The **output bit** is `1` exactly when the logit is positive. This is the toy study's
  `logits_to_binary`, which returns `y > 0`. A logit equal to `0` gives the bit `0`.
* A **node mask** `M` keeps the hidden neurons in `M`. Removing a neuron removes its edges and
  keeps the biases of the other neurons and of the output, as in the toy study's
  `separate_subcircuit`. So the masked logit is `L_M(x) = c + ∑_{i ∈ M} vᵢ(x)`, where
  `vᵢ(x) = uᵢ σ(aᵢ · x + bᵢ)` is the **contribution** of neuron `i`. This is **zero ablation**:
  a removed neuron's value is replaced by `0`. Mean and resample ablation are other choices, which
  we do not study.
* A mask is **perfect** for a gate `g` when its output bit equals `g` on all four inputs. A network
  is **node identifiable** for `g` when exactly one node mask is perfect. For a perfect network
  this says that the whole network is the only perfect mask, which is the opposite of a sparse
  circuit. The headline notion of a unique explanation is weaker: a unique minimal perfect mask up
  to logit equivalence (`OneLayerNet.UniqueMinimalPerfectUpToEquiv`).

The first result is the orthant criterion. A mask is perfect exactly when the vector of masked
logits lies in the **orthant** of `g`: positive where `g` is `1`, and at most `0` where `g` is
`0`. This orthant is half open, because of the strict threshold. The open orthant is too small:
`zeroLogitNet` is perfect for XOR and has a logit equal to `0`.

## Main declarations

* `Input`, `Gate`, `xorGate`, `xnorGate`, `outputBit`, `heaviside`.
* `OneLayerNet`, `OneLayerNet.logit`, `OneLayerNet.Perfect`.
* `OneLayerNet.NodeIdentifiable`, `OneLayerNet.MinimalPerfect`,
  `OneLayerNet.UniqueMinimalPerfect`, `OneLayerNet.LogitEquivalent`,
  `OneLayerNet.UniqueMinimalPerfectUpToEquiv`.
* `InOrthant`, `OneLayerNet.perfect_iff_inOrthant`: the orthant criterion.
* `zeroLogitNet_perfect`, `zeroLogitNet_not_inOpenOrthant`: the open orthant is too small.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## Inputs, gates and the output bit -/

/-- An **input**: two bits, `x 0` and `x 1`. -/
abbrev Input := Fin 2 → Bool

/-- A **gate**: a map from inputs to a bit. There are sixteen of them. -/
abbrev Gate := Input → Bool

/-- The real value of a bit: `1` for `true` and `0` for `false`. -/
def bitValue (b : Bool) : ℝ := if b then 1 else 0

/-- The bit `true` has value `1`. -/
@[simp] theorem bitValue_true : bitValue true = 1 := rfl

/-- The bit `false` has value `0`. -/
@[simp] theorem bitValue_false : bitValue false = 0 := rfl

/-- The **XOR** gate: `1` when the two bits differ. -/
def xorGate : Gate := fun x ↦ xor (x 0) (x 1)

/-- The **XNOR** gate: `1` when the two bits agree. -/
def xnorGate : Gate := fun x ↦ !xor (x 0) (x 1)

/-- A gate is **XOR-like** when it is XOR or XNOR. `Threshold.lean` proves that these are the two
gates that no gate of the form `x ↦ [a₀ x₀ + a₁ x₁ + b > 0]` computes. -/
def IsXorLike (g : Gate) : Prop := g = xorGate ∨ g = xnorGate

/-- A gate is **constant** when it gives the same bit on every input. -/
def IsConstantGate (g : Gate) : Prop := ∀ x y, g x = g y

/-- Every input is one of the four pairs of bits `![a, b]` (the input with `x 0 = a` and
`x 1 = b`). We use this to check a statement about all inputs by checking four cases. -/
theorem Input.forall_iff {P : Input → Prop} :
    (∀ x, P x) ↔ P ![false, false] ∧ P ![false, true] ∧ P ![true, false] ∧ P ![true, true] := by
  refine ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨h00, h01, h10, h11⟩ x ↦ ?_⟩
  have hx : x = ![x 0, x 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hx]
  cases x 0 <;> cases x 1 <;> assumption

/-- The **output bit** of a logit: `1` exactly when the logit is positive. This is the toy
study's `logits_to_binary` (`y > 0`). -/
noncomputable def outputBit (z : ℝ) : Bool := decide (0 < z)

/-- The output bit is `1` exactly when the logit is positive. -/
@[simp] theorem outputBit_eq_true_iff {z : ℝ} : outputBit z = true ↔ 0 < z := by
  simp [outputBit]

/-- The output bit is `0` exactly when the logit is at most `0`. -/
@[simp] theorem outputBit_eq_false_iff {z : ℝ} : outputBit z = false ↔ z ≤ 0 := by
  simp [outputBit]

/-- A larger logit never gives a smaller output bit. -/
theorem outputBit_monotone : Monotone outputBit := by
  intro z z' h
  refine Bool.le_iff_imp.2 fun hz ↦ ?_
  rw [outputBit_eq_true_iff] at hz ⊢
  exact lt_of_lt_of_le hz h

/-- The **Heaviside step**: `1` on positive numbers and `0` elsewhere. Later files use it as an
activation. -/
noncomputable def heaviside (z : ℝ) : ℝ := if 0 < z then 1 else 0

/-- The Heaviside step is monotone. -/
theorem heaviside_monotone : Monotone heaviside := by
  intro z z' h
  unfold heaviside
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · norm_num
  · exact le_rfl

/-- The ReLU is monotone. -/
theorem relu_monotone : Monotone relu := fun _ _ h ↦ max_le_max h le_rfl

/-! ## Networks with one hidden layer -/

/-- A **network with one hidden layer** of width `w`, two inputs and one output logit. Hidden
neuron `i` computes `σ(aᵢ₀ x₀ + aᵢ₁ x₁ + bᵢ)`, and the logit adds the output bias `c` to the
weighted hidden values. We pass the activation `σ` as a separate argument. -/
structure OneLayerNet (w : ℕ) where
  /-- `inWeight i j` is the weight `aᵢⱼ` from input `j` to hidden neuron `i`. -/
  inWeight : Fin w → Fin 2 → ℝ
  /-- `inBias i` is the bias `bᵢ` of hidden neuron `i`. -/
  inBias : Fin w → ℝ
  /-- `outWeight i` is the weight `uᵢ` from hidden neuron `i` to the output. -/
  outWeight : Fin w → ℝ
  /-- `outBias` is the output bias `c`. -/
  outBias : ℝ

namespace OneLayerNet

variable {w : ℕ} (σ : ℝ → ℝ) (N : OneLayerNet w)

/-- The **pre-activation** `aᵢ₀ x₀ + aᵢ₁ x₁ + bᵢ` of hidden neuron `i` on input `x`. -/
def preact (i : Fin w) (x : Input) : ℝ :=
  N.inBias i + ∑ j, N.inWeight i j * bitValue (x j)

/-- The **contribution** `vᵢ(x) = uᵢ σ(aᵢ · x + bᵢ)` of hidden neuron `i` to the logit. -/
def contribution (i : Fin w) (x : Input) : ℝ := N.outWeight i * σ (N.preact i x)

/-- The **masked logit** `L_M(x) = c + ∑_{i ∈ M} vᵢ(x)`: the logit when only the hidden neurons
of `M` are kept. The output bias stays. -/
def logit (M : Finset (Fin w)) (x : Input) : ℝ := N.outBias + ∑ i ∈ M, N.contribution σ i x

/-- A node mask `M` is **perfect** for the gate `g` when its output bit equals `g` on all four
inputs. -/
def Perfect (M : Finset (Fin w)) (g : Gate) : Prop := ∀ x, outputBit (N.logit σ M x) = g x

/-- The network is **node identifiable** for `g` when exactly one node mask is perfect. This does
not assume that the full network computes `g`. When it does, node identifiability means that no
other mask is perfect (`nodeIdentifiable_iff_of_perfect_univ`): the whole network is the only
perfect subcircuit under zero ablation. A copy of a neuron or a neuron with no effect then breaks
identifiability. `UniqueMinimalPerfectUpToEquiv` is the weaker notion of a unique explanation. -/
def NodeIdentifiable (g : Gate) : Prop := ∃! M, N.Perfect σ M g

/-- A node mask is **minimal perfect** when it is perfect and no strictly smaller mask is. -/
def MinimalPerfect (M : Finset (Fin w)) (g : Gate) : Prop :=
  N.Perfect σ M g ∧ ∀ M' ⊂ M, ¬ N.Perfect σ M' g

/-- Exactly one node mask is minimal perfect. This is weaker than node identifiability
(`NodeIdentifiable.uniqueMinimalPerfect`). -/
def UniqueMinimalPerfect (g : Gate) : Prop := ∃! M, N.MinimalPerfect σ M g

/-- Two node masks are **logit equivalent** when they have the same masked logit on all four
inputs. Under zero ablation they then compute the same function on the domain, so they are the
same explanation of the network's behavior. -/
def LogitEquivalent (M M' : Finset (Fin w)) : Prop := ∀ x, N.logit σ M x = N.logit σ M' x

/-- **A unique minimal perfect mask up to functional equivalence.** Some node mask is minimal
perfect, and any two minimal perfect masks are logit equivalent. This is the notion of a unique
explanation that we take as the headline: it does not count two copies of one neuron as two
explanations (`dupNet_uniqueMinimalPerfectUpToEquiv` in `WidthThree.lean`). -/
def UniqueMinimalPerfectUpToEquiv (g : Gate) : Prop :=
  (∃ M, N.MinimalPerfect σ M g) ∧
    ∀ M M', N.MinimalPerfect σ M g → N.MinimalPerfect σ M' g → N.LogitEquivalent σ M M'

/-- The pre-activation written out for the two inputs. -/
theorem preact_eq (i : Fin w) (x : Input) :
    N.preact i x = N.inBias i + N.inWeight i 0 * bitValue (x 0) +
      N.inWeight i 1 * bitValue (x 1) := by
  simp only [preact, Fin.sum_univ_two]
  ring

/-- The empty mask gives the constant logit `c`. -/
@[simp] theorem logit_empty (x : Input) : N.logit σ ∅ x = N.outBias := by
  simp [logit]

/-- A one-neuron mask gives the logit `c + vᵢ(x)`. -/
@[simp] theorem logit_singleton (i : Fin w) (x : Input) :
    N.logit σ {i} x = N.outBias + N.contribution σ i x := by
  simp [logit]

/-- A non-constant gate has no perfect empty mask: the empty mask outputs a constant. -/
theorem not_perfect_empty {g : Gate} (hg : ¬ IsConstantGate g) : ¬ N.Perfect σ ∅ g := by
  intro h
  exact hg fun x y ↦ by rw [← h x, ← h y, logit_empty, logit_empty]

/-- When the full mask is perfect, the network is node identifiable exactly when no other mask is
perfect. -/
theorem nodeIdentifiable_iff_of_perfect_univ {g : Gate} (h : N.Perfect σ Finset.univ g) :
    N.NodeIdentifiable σ g ↔ ∀ M, N.Perfect σ M g → M = Finset.univ := by
  constructor
  · rintro ⟨M₀, -, huniq⟩ M hM
    rw [huniq M hM, huniq _ h]
  · exact fun hall ↦ ⟨Finset.univ, h, hall⟩

/-- When every perfect mask is the full mask and the full mask is perfect, the full mask is also
the unique minimal perfect mask. -/
theorem uniqueMinimalPerfect_of_forall {g : Gate} (h : N.Perfect σ Finset.univ g)
    (hall : ∀ M, N.Perfect σ M g → M = Finset.univ) : N.UniqueMinimalPerfect σ g := by
  refine ⟨Finset.univ, ⟨h, fun M' hM' hp ↦ ?_⟩, fun M hM ↦ hall M hM.1⟩
  exact (ne_of_lt hM') (hall M' hp)

/-- **Node identifiability implies the weaker notion.** If exactly one mask is perfect, it is also
the only minimal perfect mask. -/
theorem NodeIdentifiable.uniqueMinimalPerfect {g : Gate} (h : N.NodeIdentifiable σ g) :
    N.UniqueMinimalPerfect σ g := by
  obtain ⟨M₀, hM₀, huniq⟩ := h
  refine ⟨M₀, ⟨hM₀, fun M' hM' hp ↦ ne_of_lt hM' (huniq M' hp)⟩, fun M hM ↦ huniq M hM.1⟩

/-- **A unique minimal perfect mask is unique up to equivalence.** -/
theorem UniqueMinimalPerfect.upToEquiv {g : Gate} (h : N.UniqueMinimalPerfect σ g) :
    N.UniqueMinimalPerfectUpToEquiv σ g := by
  obtain ⟨M₀, hM₀, huniq⟩ := h
  refine ⟨⟨M₀, hM₀⟩, fun M M' hM hM' x ↦ ?_⟩
  rw [huniq M hM, huniq M' hM']

end OneLayerNet

/-! ## The orthant criterion -/

/-- A vector `v`, indexed by the four inputs, lies in the **orthant of `g`** when it is positive
where `g` is `1` and at most `0` where `g` is `0`. This orthant is half open. -/
def InOrthant (g : Gate) (v : Input → ℝ) : Prop :=
  ∀ x, (g x = true → 0 < v x) ∧ (g x = false → v x ≤ 0)

/-- The **open orthant of `g`**: positive where `g` is `1` and negative where `g` is `0`. -/
def InOpenOrthant (g : Gate) (v : Input → ℝ) : Prop :=
  ∀ x, (g x = true → 0 < v x) ∧ (g x = false → v x < 0)

/-- The open orthant lies inside the half-open orthant. -/
theorem InOpenOrthant.inOrthant {g : Gate} {v : Input → ℝ} (h : InOpenOrthant g v) :
    InOrthant g v :=
  fun x ↦ ⟨(h x).1, fun hx ↦ ((h x).2 hx).le⟩

/-- **The orthant criterion.** This restates `Perfect` geometrically. A node mask `M` is perfect
for `g` exactly when the vector of
masked logits `c + ∑_{i ∈ M} vᵢ` lies in the orthant of `g`. So the perfect masks are the
subsets whose contribution vectors, summed with the constant vector `c`, land in one fixed
half-open orthant of `ℝ⁴`. -/
theorem OneLayerNet.perfect_iff_inOrthant {w : ℕ} (σ : ℝ → ℝ) (N : OneLayerNet w)
    (M : Finset (Fin w)) (g : Gate) :
    N.Perfect σ M g ↔ InOrthant g (fun x ↦ N.outBias + ∑ i ∈ M, N.contribution σ i x) := by
  refine forall_congr' fun x ↦ ?_
  cases g x <;> simp [OneLayerNet.logit]

/-! ## The open orthant is too small -/

/-- A ReLU network of width two whose full logit is `|x₀ - x₁|`: hidden neurons
`relu(x₀ - x₁)` and `relu(x₁ - x₀)`, output weights `1`, output bias `0`. We name it for its zero
logit on `(0, 0)` and `(1, 1)`. -/
noncomputable def zeroLogitNet : OneLayerNet 2 where
  inWeight := ![![1, -1], ![-1, 1]]
  inBias := ![0, 0]
  outWeight := ![1, 1]
  outBias := 0

/-- `zeroLogitNet` computes XOR with the ReLU. -/
theorem zeroLogitNet_perfect : zeroLogitNet.Perfect relu Finset.univ xorGate := by
  unfold OneLayerNet.Perfect
  rw [Input.forall_iff]
  norm_num [OneLayerNet.logit, OneLayerNet.contribution, OneLayerNet.preact_eq, zeroLogitNet,
    xorGate, relu, outputBit]

/-- **The open orthant is too small.** The logit vector of `zeroLogitNet` is `0` on the input
`(0, 0)`, so it is not in the open orthant of XOR, although the full mask is perfect. -/
theorem zeroLogitNet_not_inOpenOrthant :
    ¬ InOpenOrthant xorGate
      (fun x ↦ zeroLogitNet.outBias + ∑ i, zeroLogitNet.contribution relu i x) := by
  intro h
  have h00 := (h ![false, false]).2 (by simp [xorGate])
  norm_num [OneLayerNet.contribution, OneLayerNet.preact_eq, zeroLogitNet, relu] at h00

end BooleanCircuits
