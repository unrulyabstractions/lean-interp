import LeanInterp.BooleanCircuits.Flip

/-!
# Networks on `n` bits and the parity gate

The rest of this folder works with two input bits. Here we allow `n` input bits, so that we can
study the **parity gate** `x ↦ x₀ ⊕ x₁ ⊕ ⋯ ⊕ xₙ₋₁`, where `⊕` is XOR. Parity is `1` exactly when
an odd number of bits are `1`. For `n = 2` it is XOR. The inputs form the Boolean cube `{0, 1}ⁿ`,
which gives the names `CubeInput` and `CubeNet`. Bits and neurons are numbered from `0`.

A network computes a real number, the **logit**, from its input through one hidden layer with an
**activation** `σ : ℝ → ℝ`. A **node mask** `M` is a set of hidden neurons to keep. We follow the
toy study behind the sequence "Which Circuit is it?" (see `Basic.lean`): a mask keeps every bias,
and the output bit is `1` exactly when the logit is positive. A hidden neuron is **symmetric**
when all its input weights are equal. It then reads only the bit count `|x|`.

* A `CubeNet n w` is a network with `n` inputs and one hidden layer of width `w`.
* A `OneLayerNet w` is the same thing as a `CubeNet 2 w` (`OneLayerNet.toCubeNet`,
  `CubeNet.toOneLayerNet`). Masked logits, perfect masks and node identifiability agree by
  definition. So every result of this file for `n = 2` is a result about `OneLayerNet`.
* Setting all bits after the first two to `0` turns every perfect parity mask into a perfect XOR
  mask (`CubeNet.perfect_firstTwo`). So no mask with fewer than two neurons computes parity
  of `n ≥ 2` bits, for any monotone activation (`CubeNet.two_le_card_of_perfect`).
* A perfect mask is itself a network of width `|M|` (`CubeNet.perfect_subnet`). So a
  perfect network of least width has exactly one perfect node mask
  (`CubeNet.nodeIdentifiable_of_isLeast`). This generalizes
  `OneLayerNet.nodeIdentifiable_of_width_eq` to every gate on `n` bits and every activation.

## Main declarations

* `CubeInput`, `CubeGate`, `bitCount`, `parityGate`, `parityGate_two`.
* `CubeNet`, `CubeNet.logit`, `CubeNet.Perfect`, `CubeNet.NodeIdentifiable`.
* `OneLayerNet.toCubeNet`, `OneLayerNet.perfect_toCubeNet_iff`.
* `CubeNet.two_le_card_of_perfect`: two neurons are necessary.
* `cubeWidths`, `CubeNet.nodeIdentifiable_of_le_card`, `CubeNet.nodeIdentifiable_of_isLeast`.
-/

namespace BooleanCircuits

/-! ## Inputs and the parity gate -/

/-- An **input of `n` bits**. In Lean `x j` is bit `j`. -/
abbrev CubeInput (n : ℕ) := Fin n → Bool

/-- A **gate on `n` bits**: a map from inputs of `n` bits to a bit. -/
abbrev CubeGate (n : ℕ) := CubeInput n → Bool

/-- The **bit count** `|x|`: the number of bits of `x` equal to `1`. -/
def bitCount {n : ℕ} (x : CubeInput n) : ℕ := ∑ j, (x j).toNat

/-- The **parity gate** on `n` bits: `1` exactly when the bit count is odd. -/
def parityGate (n : ℕ) : CubeGate n := fun x ↦ decide (bitCount x % 2 = 1)

/-- The parity gate is `1` exactly when the bit count is odd. -/
theorem parityGate_eq_true_iff {n : ℕ} (x : CubeInput n) :
    parityGate n x = true ↔ bitCount x % 2 = 1 := by
  simp [parityGate]

/-- The real value of a bit is its value as a natural number. -/
theorem bitValue_eq_toNat (b : Bool) : bitValue b = (b.toNat : ℝ) := by
  cases b <;> simp

/-- An input of `n` bits has at most `n` bits on. -/
theorem bitCount_le {n : ℕ} (x : CubeInput n) : bitCount x ≤ n := by
  calc bitCount x ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum fun j _ ↦ Bool.toNat_le (x j)
    _ = n := by simp

/-- **Parity of two bits is XOR.** -/
theorem parityGate_two : parityGate 2 = xorGate := by
  funext x
  have hx : x = ![x 0, x 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hx]
  cases x 0 <;> cases x 1 <;> decide

/-! ## Networks on `n` bits -/

/-- A **network with `n` inputs and one hidden layer** of width `w`. Hidden neuron `i` computes
`σ(aᵢ · x + bᵢ)`, and the logit adds the output bias `c` to the weighted hidden values. The fields
are those of `OneLayerNet`, with `n` inputs in place of two. -/
structure CubeNet (n w : ℕ) where
  /-- `inWeight i j` is the weight `aᵢⱼ` from input `j` to hidden neuron `i`. -/
  inWeight : Fin w → Fin n → ℝ
  /-- `inBias i` is the bias `bᵢ` of hidden neuron `i`. -/
  inBias : Fin w → ℝ
  /-- `outWeight i` is the weight `uᵢ` from hidden neuron `i` to the output. -/
  outWeight : Fin w → ℝ
  /-- `outBias` is the output bias `c`. -/
  outBias : ℝ

namespace CubeNet

variable {n w : ℕ} (σ : ℝ → ℝ) (N : CubeNet n w)

/-- The **pre-activation** `aᵢ · x + bᵢ` of hidden neuron `i` on input `x`. -/
def preact (i : Fin w) (x : CubeInput n) : ℝ :=
  N.inBias i + ∑ j, N.inWeight i j * bitValue (x j)

/-- The **contribution** `vᵢ(x) = uᵢ σ(aᵢ · x + bᵢ)` of hidden neuron `i` to the logit. -/
def contribution (i : Fin w) (x : CubeInput n) : ℝ := N.outWeight i * σ (N.preact i x)

/-- The **masked logit** `L_M(x) = c + ∑_{i ∈ M} vᵢ(x)`. The output bias stays. -/
def logit (M : Finset (Fin w)) (x : CubeInput n) : ℝ :=
  N.outBias + ∑ i ∈ M, N.contribution σ i x

/-- A node mask `M` is **perfect** for the gate `g` when its output bit equals `g` on all `2ⁿ`
inputs. -/
def Perfect (M : Finset (Fin w)) (g : CubeGate n) : Prop :=
  ∀ x, outputBit (N.logit σ M x) = g x

/-- The network is **node identifiable** for `g` when exactly one node mask is perfect. -/
def NodeIdentifiable (g : CubeGate n) : Prop := ∃! M, N.Perfect σ M g

/-- A node mask is **minimal perfect** when it is perfect and no strictly smaller mask is. -/
def MinimalPerfect (M : Finset (Fin w)) (g : CubeGate n) : Prop :=
  N.Perfect σ M g ∧ ∀ M' ⊂ M, ¬ N.Perfect σ M' g

/-- Exactly one node mask is minimal perfect. -/
def UniqueMinimalPerfect (g : CubeGate n) : Prop := ∃! M, N.MinimalPerfect σ M g

/-- A symmetric neuron, whose input weights all equal `a`, reads only the bit count: its
pre-activation is `bᵢ + a |x|`. -/
theorem preact_of_forall_eq {i : Fin w} {a : ℝ} (h : ∀ j, N.inWeight i j = a)
    (x : CubeInput n) : N.preact i x = N.inBias i + a * bitCount x := by
  simp only [preact, h, ← Finset.mul_sum, bitCount, Nat.cast_sum, bitValue_eq_toNat]

end CubeNet

/-! ## Two-input networks are networks on two bits -/

namespace OneLayerNet

variable {w : ℕ} (σ : ℝ → ℝ) (N : OneLayerNet w)

/-- A `OneLayerNet` read as a network on two bits. The fields are copied. -/
def toCubeNet : CubeNet 2 w := ⟨N.inWeight, N.inBias, N.outWeight, N.outBias⟩

/-- The masked logits agree. -/
@[simp] theorem logit_toCubeNet (M : Finset (Fin w)) (x : Input) :
    N.toCubeNet.logit σ M x = N.logit σ M x := rfl

/-- **Bridge for perfect masks.** A mask is perfect for `g` in `N` exactly when it is perfect in
`N` read as a network on two bits. -/
theorem perfect_toCubeNet_iff (M : Finset (Fin w)) (g : Gate) :
    N.toCubeNet.Perfect σ M g ↔ N.Perfect σ M g := Iff.rfl

/-- **Bridge for node identifiability.** -/
theorem nodeIdentifiable_toCubeNet_iff (g : Gate) :
    N.toCubeNet.NodeIdentifiable σ g ↔ N.NodeIdentifiable σ g := Iff.rfl

end OneLayerNet

/-- A network on two bits read as a `OneLayerNet`. This inverts `OneLayerNet.toCubeNet`. -/
def CubeNet.toOneLayerNet {w : ℕ} (N : CubeNet 2 w) : OneLayerNet w :=
  ⟨N.inWeight, N.inBias, N.outWeight, N.outBias⟩

/-- Reading a network on two bits as a `OneLayerNet` and back gives the same network. -/
@[simp] theorem CubeNet.toOneLayerNet_toCubeNet {w : ℕ} (N : CubeNet 2 w) :
    N.toOneLayerNet.toCubeNet = N := rfl

/-- Reading a `OneLayerNet` as a network on two bits and back gives the same network. -/
@[simp] theorem OneLayerNet.toCubeNet_toOneLayerNet {w : ℕ} (N : OneLayerNet w) :
    N.toCubeNet.toOneLayerNet = N := rfl

/-! ## Two neurons are necessary -/

/-- The input of `2 + m` bits whose first two bits are `y` and whose other bits are `0`. -/
def padInput {m : ℕ} (y : Input) : CubeInput (2 + m) := Fin.append y fun _ ↦ false

/-- Padding with zeros keeps the bit count. -/
theorem bitCount_padInput {m : ℕ} (y : Input) : bitCount (padInput (m := m) y) = bitCount y := by
  simp [bitCount, padInput, Fin.sum_univ_add]

/-- Parity of a padded input is XOR of its first two bits. -/
theorem parityGate_padInput {m : ℕ} (y : Input) :
    parityGate (2 + m) (padInput y) = xorGate y := by
  rw [parityGate, bitCount_padInput, ← parityGate_two]
  rfl

namespace CubeNet

variable {m w : ℕ} (σ : ℝ → ℝ) (N : CubeNet (2 + m) w)

/-- The two-input network that keeps only the weights from the first two inputs. On padded inputs
it has the same logits as `N` (`logit_padInput`). -/
def firstTwo : OneLayerNet w :=
  ⟨fun i j ↦ N.inWeight i (Fin.castAdd m j), N.inBias, N.outWeight, N.outBias⟩

/-- On a padded input, the pre-activations of `N` and of `N.firstTwo` agree. -/
theorem preact_padInput (i : Fin w) (y : Input) :
    N.preact i (padInput y) = N.firstTwo.preact i y := by
  simp [preact, OneLayerNet.preact, Fin.sum_univ_add, padInput, firstTwo]

/-- On a padded input, the masked logits of `N` and of `N.firstTwo` agree. -/
theorem logit_padInput (M : Finset (Fin w)) (y : Input) :
    N.logit σ M (padInput y) = N.firstTwo.logit σ M y := by
  simp only [logit, contribution, preact_padInput, OneLayerNet.logit, OneLayerNet.contribution]
  rfl

/-- **A parity mask restricts to an XOR mask.** If `M` computes parity of `2 + m` bits, then `M`
computes XOR in `N.firstTwo`. -/
theorem perfect_firstTwo {M : Finset (Fin w)} (h : N.Perfect σ M (parityGate (2 + m))) :
    N.firstTwo.Perfect σ M xorGate := by
  intro y
  rw [← logit_padInput, h, parityGate_padInput]

end CubeNet

/-- **Two neurons are necessary.** For a monotone activation and `n ≥ 2`, every perfect mask for
parity of `n` bits has at least two neurons. A mask with at most one neuron restricts to an XOR
mask with at most one neuron, and those never exist (`OneLayerNet.not_perfect_of_card_le_one`). -/
theorem CubeNet.two_le_card_of_perfect {n w : ℕ} {σ : ℝ → ℝ} (hσ : Monotone σ) (hn : 2 ≤ n)
    (N : CubeNet n w) {M : Finset (Fin w)} (h : N.Perfect σ M (parityGate n)) : 2 ≤ M.card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  by_contra hlt
  exact N.firstTwo.not_perfect_of_card_le_one hσ (by omega) (Or.inl rfl)
    (N.perfect_firstTwo σ h)

/-! ## Least width forces node identifiability -/

/-- The widths at which some network with activation `σ` computes the gate `g` on `n` bits with
all its neurons. -/
def cubeWidths (σ : ℝ → ℝ) {n : ℕ} (g : CubeGate n) : Set ℕ :=
  {w | ∃ N : CubeNet n w, N.Perfect σ Finset.univ g}

namespace CubeNet

variable {n w : ℕ} (σ : ℝ → ℝ) (N : CubeNet n w)

/-- The network of width `|M|` made of the neurons of `M`. We number them with
`Finset.equivFin`. -/
noncomputable def subnet (M : Finset (Fin w)) : CubeNet n M.card where
  inWeight k := N.inWeight (M.equivFin.symm k)
  inBias k := N.inBias (M.equivFin.symm k)
  outWeight k := N.outWeight (M.equivFin.symm k)
  outBias := N.outBias

/-- The full logit of `N.subnet M` is the masked logit of `M`. -/
theorem logit_subnet (M : Finset (Fin w)) (x : CubeInput n) :
    (N.subnet M).logit σ Finset.univ x = N.logit σ M x := by
  simp only [logit, contribution, preact, subnet]
  congr 1
  rw [← Finset.sum_coe_sort M]
  exact Equiv.sum_comp M.equivFin.symm (fun i ↦ N.contribution σ i x)

/-- **A perfect mask is a perfect network.** If `M` is perfect for `g`, the network `N.subnet M` of
width `|M|` computes `g` with all its neurons. -/
theorem perfect_subnet {M : Finset (Fin w)} {g : CubeGate n} (h : N.Perfect σ M g) :
    (N.subnet M).Perfect σ Finset.univ g := by
  intro x
  rw [logit_subnet, h]

/-- If `w₀` is a lower bound on the widths of perfect networks, then every perfect mask has at
least `w₀` neurons. -/
theorem le_card_of_mem_lowerBounds {g : CubeGate n} {w₀ : ℕ}
    (hw : w₀ ∈ lowerBounds (cubeWidths σ g)) {M : Finset (Fin w)} (h : N.Perfect σ M g) :
    w₀ ≤ M.card :=
  hw ⟨_, N.perfect_subnet σ h⟩

/-- **Width at the lower bound forces node identifiability.** Suppose every perfect mask of `N`
has at least `w` neurons, where `w` is the width of `N`. If the full mask is perfect, it is the
only perfect mask and the only minimal perfect mask. -/
theorem nodeIdentifiable_of_le_card {g : CubeGate n} (hcard : ∀ M, N.Perfect σ M g → w ≤ M.card)
    (h : N.Perfect σ Finset.univ g) : N.NodeIdentifiable σ g ∧ N.UniqueMinimalPerfect σ g := by
  have hall : ∀ M, N.Perfect σ M g → M = Finset.univ := fun M hM ↦
    Finset.eq_univ_of_card M (le_antisymm (Finset.card_le_univ M) (by simpa using hcard M hM))
  refine ⟨⟨Finset.univ, h, hall⟩, ⟨Finset.univ, ⟨h, fun M' hM' hp ↦ ?_⟩, fun M hM ↦ hall M hM.1⟩⟩
  exact ne_of_lt hM' (hall M' hp)

/-- **Least width forces node identifiability.** For any activation and any gate `g` on `n` bits,
a perfect network whose width is the least width of a perfect network is node identifiable, and
its full mask is the unique minimal perfect mask. This generalizes
`OneLayerNet.nodeIdentifiable_of_width_eq` from two bits to `n` bits. -/
theorem nodeIdentifiable_of_isLeast {g : CubeGate n} (hw : IsLeast (cubeWidths σ g) w)
    (h : N.Perfect σ Finset.univ g) : N.NodeIdentifiable σ g ∧ N.UniqueMinimalPerfect σ g :=
  N.nodeIdentifiable_of_le_card σ (fun _ hM ↦ N.le_card_of_mem_lowerBounds σ hw.2 hM) h

end CubeNet

end BooleanCircuits
