import LeanInterp.BooleanCircuits.TwoLayer

/-!
# The toy study's 48 node patterns

The toy study trains `2 → 3 → 3 → 1` networks on XOR and enumerates node masks in
`src/circuit/enumeration.py` (`enumerate_node_patterns`). A pattern gives each hidden layer a
3-bit mask `m`, where bit `i` of `m` says whether neuron `i` is kept. Each layer keeps at least
one neuron, so `m` runs over `1, …, 7`. The patterns come in the order of
`itertools.product(range(1, 8), range(1, 8))`, with the full pattern `(7, 7)` left out. So
pattern number `k`, counted from `0`, has

  `m₁ = k / 7 + 1`,  `m₂ = k % 7 + 1`,

and there are `7 · 7 - 1 = 48` patterns, numbered `0` to `47`.

The shape theorem of `TwoLayer.lean` rules out the shape `(1, 1)` for XOR, for every monotone
activation and every weights. Exactly nine patterns have this shape: `0, 1, 3, 7, 8, 10, 21, 22,
24` (`toy_shape_one_one`). The other 39 are allowed (`toy_allowed_card`). Every pattern keeps a
neuron in each layer, so the theorem's other two conditions hold for all 48. The toy study
reports perfect XOR patterns `#34`, `#43`, `#44` and `#47`. They have shapes `(2, 3)`, `(3, 1)`,
`(3, 2)` and `(3, 2)`, all allowed (`toy_reported_masks`, `toy_reported_allowed`).

## Main declarations

* `toyLayerMasks`, `toyNodeMask`, `toyShape`: the pattern numbering of the toy study.
* `toy_shape_one_one`, `toy_allowed_card`, `toy_layers_nonempty`.
* `toy_reported_masks`, `toy_reported_allowed`.
* `toy_not_perfect_of_shape_one_one`: the nine ruled-out patterns are never perfect for XOR.
-/

namespace BooleanCircuits

/-- The two layer bitmasks `(m₁, m₂)` of the toy study's node pattern number `k`. -/
def toyLayerMasks (k : Fin 48) : ℕ × ℕ := ((k : ℕ) / 7 + 1, (k : ℕ) % 7 + 1)

/-- The neurons of a 3-neuron layer kept by the bitmask `m`: neuron `i` is kept when bit `i` of `m`
is `1`. -/
def bitsOf (m : ℕ) : Finset (Fin 3) := Finset.univ.filter fun i ↦ m.testBit i

/-- The node mask `(M₁, M₂)` of the toy study's pattern number `k`. -/
def toyNodeMask (k : Fin 48) : Finset (Fin 3) × Finset (Fin 3) :=
  (bitsOf (toyLayerMasks k).1, bitsOf (toyLayerMasks k).2)

/-- The shape `(n₁, n₂)` of the toy study's pattern number `k`. -/
def toyShape (k : Fin 48) : ℕ × ℕ := ((toyNodeMask k).1.card, (toyNodeMask k).2.card)

/-- **The nine patterns of shape `(1, 1)`** are `0, 1, 3, 7, 8, 10, 21, 22, 24`. -/
theorem toy_shape_one_one :
    Finset.univ.filter (fun k : Fin 48 ↦ toyShape k = (1, 1)) =
      {0, 1, 3, 7, 8, 10, 21, 22, 24} := by
  decide

/-- The other 39 patterns have an allowed shape. -/
theorem toy_allowed_card :
    (Finset.univ.filter (fun k : Fin 48 ↦ toyShape k ≠ (1, 1))).card = 39 := by
  decide

/-- Every pattern keeps at least one neuron in each layer. -/
theorem toy_layers_nonempty : ∀ k : Fin 48, 1 ≤ (toyShape k).1 ∧ 1 ≤ (toyShape k).2 := by
  decide

/-- The reported perfect XOR patterns as node masks: `#34` keeps neurons `0, 2` of the first
layer and all of the second, `#43` all of the first and neuron `1` of the second, `#44` all and
`0, 1`, `#47` all and `1, 2`. -/
theorem toy_reported_masks :
    toyNodeMask 34 = ({0, 2}, Finset.univ) ∧ toyNodeMask 43 = (Finset.univ, {1}) ∧
      toyNodeMask 44 = (Finset.univ, {0, 1}) ∧ toyNodeMask 47 = (Finset.univ, {1, 2}) := by
  decide

/-- The reported perfect patterns have the allowed shapes `(2, 3)`, `(3, 1)`, `(3, 2)`,
`(3, 2)`. -/
theorem toy_reported_allowed :
    toyShape 34 = (2, 3) ∧ toyShape 43 = (3, 1) ∧ toyShape 44 = (3, 2) ∧
      toyShape 47 = (3, 2) := by
  decide

/-- **The nine ruled-out patterns are never perfect for XOR or XNOR**, in any `2 → 3 → 3 → 1`
network with a monotone activation. -/
theorem toy_not_perfect_of_shape_one_one {σ : ℝ → ℝ} (hσ : Monotone σ) (N : TwoLayerNet 3 3)
    {g : Gate} (hg : IsXorLike g) {k : Fin 48} (hk : toyShape k = (1, 1)) :
    ¬ N.Perfect σ (toyNodeMask k).1 (toyNodeMask k).2 g := by
  simp only [toyShape, Prod.mk.injEq] at hk
  exact TwoLayerNet.not_perfect_of_card_le_one hσ hg hk.1.le hk.2.le

/-- **Sanity check: the hypotheses hold.** Pattern `0` has shape `(1, 1)`, and the ReLU is
monotone. -/
theorem toy_not_perfect_example (N : TwoLayerNet 3 3) :
    ¬ N.Perfect Identifiability.relu (toyNodeMask 0).1 (toyNodeMask 0).2 xorGate :=
  toy_not_perfect_of_shape_one_one relu_monotone N (Or.inl rfl) (by decide)

end BooleanCircuits
