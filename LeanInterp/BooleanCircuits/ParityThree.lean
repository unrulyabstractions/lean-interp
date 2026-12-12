import LeanInterp.BooleanCircuits.ParityChain
import LeanInterp.BooleanCircuits.HeavisideXor

/-!
# Three Heaviside neurons are necessary for parity of three bits

The chain bound of `ParityChain.lean` needs sign-consistent neurons. For three bits we remove that
hypothesis: no mask of two Heaviside neurons computes parity of three bits, whatever the weights
(`CubeNet.three_le_card_of_perfect_heaviside`). So the least Heaviside width for parity of three
bits is `3` (`heaviside_parity_isLeast_three`). This is the case `n = 3` of the open statement
`HeavisideParityWidth`.

**The idea.** Each face of the cube `{0, 1}³` is a square with two odd corners `o₁, o₂` and two
even corners `e₁, e₂`, and `o₁ + o₂ = e₁ + e₂`. An affine function `ℓ` then has
`ℓ(o₁) + ℓ(o₂) = ℓ(e₁) + ℓ(e₂)`. So the threshold gate `[ℓ > 0]` is never `1` on both corners of
one diagonal and `0` on both corners of the other (`midFace_outputBit`). The output of a
two-neuron mask is a threshold gate of the two hidden bits, and it obeys the same rule on the square
`{0, 1}²`. We then check all truth tables (`parity_three_tables`).

## Main declarations

* `midFace`, `midFace_outputBit`: threshold gates respect the diagonals of a square.
* `parity_three_tables`: the truth-table statement.
* `CubeNet.three_le_card_of_perfect_heaviside`, `heaviside_parity_isLeast_three`.
-/

namespace BooleanCircuits

/-! ## Threshold gates respect the diagonals of a square -/

/-- A gate respects the square with diagonals `{o₁, o₂}` and `{e₁, e₂}` when it is never `1` on one
diagonal and `0` on the other. The arguments are the gate's four values. -/
def midFace (o₁ o₂ e₁ e₂ : Bool) : Bool :=
  !(o₁ && o₂ && !e₁ && !e₂) && !(e₁ && e₂ && !o₁ && !o₂)

/-- **Threshold gates respect squares.** If `p + q = r + s`, the output bits of `p, q, r, s` are
not `1, 1, 0, 0` and not `0, 0, 1, 1`. -/
theorem midFace_outputBit {p q r s : ℝ} (h : p + q = r + s) :
    midFace (outputBit p) (outputBit q) (outputBit r) (outputBit s) = true := by
  simp only [midFace, outputBit]
  by_cases hp : 0 < p <;> by_cases hq : 0 < q <;> by_cases hr : 0 < r <;> by_cases hs : 0 < s <;>
    simp [hp, hq, hr, hs] <;> linarith

/-- A gate on three bits respects all six faces of the cube. The arguments are its values at
`000, 001, …, 111`, where `xyz` is the input with `x₀ = x`, `x₁ = y`, `x₂ = z`. -/
def midCube (q000 q001 q010 q011 q100 q101 q110 q111 : Bool) : Bool :=
  midFace q100 q010 q000 q110 && midFace q100 q001 q000 q101 && midFace q010 q001 q000 q011 &&
    midFace q100 q111 q110 q101 && midFace q010 q111 q110 q011 && midFace q001 q111 q101 q011

/-- The gate on two bits with truth table `t₀₀, t₀₁, t₁₀, t₁₁`. -/
def table (t₀₀ t₀₁ t₁₀ t₁₁ : Bool) (α β : Bool) : Bool :=
  if α then (if β then t₁₁ else t₁₀) else (if β then t₀₁ else t₀₀)

-- The `Decidable` instance of this nested statement is large, so instance search needs room.
set_option synthInstance.maxHeartbeats 1000000 in
-- The same instance also exceeds the default size limit of instance search.
set_option synthInstance.maxSize 100000 in
/-- **The truth-table statement.** Let `f` be a gate on two bits that respects the square, and let
`a`, `b` be gates on three bits that respect every face of the cube. Then `f(a(x), b(x))` is not
parity. The hypotheses come in the order that lets `decide` prune early. -/
theorem parity_three_tables :
    ∀ t₀₀ t₀₁ t₁₀ t₁₁ : Bool, midFace t₀₁ t₁₀ t₀₀ t₁₁ = true →
    ∀ a000 b000 : Bool, table t₀₀ t₀₁ t₁₀ t₁₁ a000 b000 = false →
    ∀ a001 b001 : Bool, table t₀₀ t₀₁ t₁₀ t₁₁ a001 b001 = true →
    ∀ a010 b010 : Bool, table t₀₀ t₀₁ t₁₀ t₁₁ a010 b010 = true →
    ∀ a100 b100 : Bool, table t₀₀ t₀₁ t₁₀ t₁₁ a100 b100 = true →
    ∀ a011 b011 : Bool, table t₀₀ t₀₁ t₁₀ t₁₁ a011 b011 = false →
    ∀ a101 b101 : Bool, table t₀₀ t₀₁ t₁₀ t₁₁ a101 b101 = false →
    ∀ a110 b110 : Bool, table t₀₀ t₀₁ t₁₀ t₁₁ a110 b110 = false →
    ∀ a111 b111 : Bool, table t₀₀ t₀₁ t₁₀ t₁₁ a111 b111 = true →
    midCube a000 a001 a010 a011 a100 a101 a110 a111 = true →
    midCube b000 b001 b010 b011 b100 b101 b110 b111 = true → False := by
  decide

/-! ## From networks to truth tables -/

/-- The input `![x, y, z]` of three bits. -/
abbrev pt3 (x y z : Bool) : CubeInput 3 := ![x, y, z]

/-- The pre-activation of a neuron on three bits, written out. -/
theorem CubeNet.preact_pt3 {w : ℕ} (N : CubeNet 3 w) (i : Fin w) (x y z : Bool) :
    N.preact i (pt3 x y z) = N.inBias i + N.inWeight i 0 * bitValue x +
      N.inWeight i 1 * bitValue y + N.inWeight i 2 * bitValue z := by
  simp only [CubeNet.preact, Fin.sum_univ_three]
  simp
  ring

/-- A Heaviside neuron on three bits respects every face of the cube. -/
theorem CubeNet.midCube_hidden {w : ℕ} (N : CubeNet 3 w) (i : Fin w) :
    let a := fun x ↦ outputBit (N.preact i x)
    midCube (a (pt3 false false false)) (a (pt3 false false true)) (a (pt3 false true false))
      (a (pt3 false true true)) (a (pt3 true false false)) (a (pt3 true false true))
      (a (pt3 true true false)) (a (pt3 true true true)) = true := by
  simp only [midCube, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> refine midFace_outputBit ?_ <;>
    simp only [N.preact_pt3, bitValue_true, bitValue_false] <;> ring

/-- Parity on the eight inputs of three bits. -/
theorem parityGate_three_values :
    parityGate 3 (pt3 false false false) = false ∧ parityGate 3 (pt3 false false true) = true ∧
    parityGate 3 (pt3 false true false) = true ∧ parityGate 3 (pt3 true false false) = true ∧
    parityGate 3 (pt3 false true true) = false ∧ parityGate 3 (pt3 true false true) = false ∧
    parityGate 3 (pt3 true true false) = false ∧ parityGate 3 (pt3 true true true) = true := by
  simp [parityGate, bitCount, Fin.sum_univ_three]

/-- **Three Heaviside neurons are necessary for parity of three bits**, for all weights. A mask
with at most one neuron fails by `CubeNet.two_le_card_of_perfect`. A mask `{i, j}` computes
`f(a(x), b(x))` for the threshold gates `a`, `b` of its neurons and the threshold gate `f` of its
output, and `parity_three_tables` rules this out. -/
theorem CubeNet.three_le_card_of_perfect_heaviside {w : ℕ} (N : CubeNet 3 w)
    {M : Finset (Fin w)} (h : N.Perfect heaviside M (parityGate 3)) : 3 ≤ M.card := by
  by_contra hlt
  have h2 := N.two_le_card_of_perfect heaviside_monotone (by norm_num) h
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 (by omega : M.card = 2)
  -- The output gate `f` of the two hidden bits.
  let f : Bool → Bool → Bool := fun α β ↦
    outputBit (N.outBias + N.outWeight i * bitValue α + N.outWeight j * bitValue β)
  have hf : ∀ x, parityGate 3 x =
      table (f false false) (f false true) (f true false) (f true true)
        (outputBit (N.preact i x)) (outputBit (N.preact j x)) := by
    intro x
    rw [← h x]
    simp only [CubeNet.logit, CubeNet.contribution, Finset.sum_pair hij, heaviside_eq_bitValue]
    cases outputBit (N.preact i x) <;> cases outputBit (N.preact j x) <;>
      simp only [table, f, ← add_assoc] <;> rfl
  have hmidf : midFace (f false true) (f true false) (f false false) (f true true) = true :=
    midFace_outputBit (by simp only [bitValue_true, bitValue_false]; ring)
  obtain ⟨p000, p001, p010, p100, p011, p101, p110, p111⟩ := parityGate_three_values
  exact parity_three_tables _ _ _ _ hmidf
    _ _ ((hf _).symm.trans p000) _ _ ((hf _).symm.trans p001) _ _ ((hf _).symm.trans p010)
    _ _ ((hf _).symm.trans p100) _ _ ((hf _).symm.trans p011) _ _ ((hf _).symm.trans p101)
    _ _ ((hf _).symm.trans p110) _ _ ((hf _).symm.trans p111)
    (N.midCube_hidden i) (N.midCube_hidden j)

/-- **The least Heaviside width for parity of three bits is `3`.** The staircase gives the upper
bound. This proves the case `n = 3` of `HeavisideParityWidth`. -/
theorem heaviside_parity_isLeast_three : IsLeast (cubeWidths heaviside (parityGate 3)) 3 :=
  ⟨⟨_, stairNet_perfect 3⟩, by
    rintro w ⟨N, hN⟩
    simpa using N.three_le_card_of_perfect_heaviside hN⟩

end BooleanCircuits
