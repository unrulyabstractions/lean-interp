import LeanInterp.BooleanCircuits.ParityReluSquares

/-!
# Lower bounds pass to more bits, and what is left open

Set the bits after the first `k` to `0`. A network that computes parity of `n` bits then computes
parity of `k` bits with the same neurons (`CubeNet.perfect_firstBits`). So every lower bound on the
width for `k` bits holds for all `n ≥ k` (`mem_lowerBounds_parity_of_le`). With the three-bit
results this gives:

| activation | lower bound | from | least width known in Lean |
|---|---|---|---|
| ReLU | `3` for every `n ≥ 3` | `CubeNet.three_le_card_of_perfect_relu` | `n ≤ 4` |
| Heaviside | `3` for every `n ≥ 3` | `CubeNet.three_le_card_of_perfect_heaviside` | `n ≤ 3` |

For the ReLU, three neurons suffice for four bits (`reluShortNet`), so the least ReLU width for
parity of four bits is `3` (`relu_parity_isLeast_four`). We also settle `n = 0` and `n = 1`. What
remains of the two open statements is then the large `n` part:
`ReluParityWidth` comes down to `n ≥ 5` (`reluParityWidth_iff`) and `HeavisideParityWidth` to
`n ≥ 4` (`heavisideParityWidth_iff`).

## Main declarations

* `padZeros`, `CubeNet.firstBits`, `CubeNet.perfect_firstBits`, `cubeWidths_parity_subset`.
* `three_mem_lowerBounds_relu`, `three_mem_lowerBounds_heaviside`, `relu_parity_isLeast_four`.
* `parity_isLeast_zero`, `relu_parity_isLeast_one`, `heaviside_parity_isLeast_one`.
* `reluParityWidth_iff`, `heavisideParityWidth_iff`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## Restricting to the first bits -/

/-- The input of `k + m` bits whose first `k` bits are `y` and whose other bits are `0`. -/
def padZeros {k m : ℕ} (y : CubeInput k) : CubeInput (k + m) := Fin.append y fun _ ↦ false

/-- Padding with zeros keeps the bit count. -/
theorem bitCount_padZeros {k m : ℕ} (y : CubeInput k) :
    bitCount (padZeros (m := m) y) = bitCount y := by
  simp [bitCount, padZeros, Fin.sum_univ_add]

/-- Padding with zeros keeps the parity. -/
theorem parityGate_padZeros {k m : ℕ} (y : CubeInput k) :
    parityGate (k + m) (padZeros y) = parityGate k y := by
  simp only [parityGate, bitCount_padZeros]

namespace CubeNet

variable {k m w : ℕ} (σ : ℝ → ℝ) (N : CubeNet (k + m) w)

/-- The network on `k` bits that keeps only the weights from the first `k` inputs. On padded
inputs it has the same logits as `N` (`logit_padZeros`). -/
def firstBits : CubeNet k w :=
  ⟨fun i j ↦ N.inWeight i (Fin.castAdd m j), N.inBias, N.outWeight, N.outBias⟩

/-- On a padded input, the pre-activations of `N` and of `N.firstBits` agree. -/
theorem preact_padZeros (i : Fin w) (y : CubeInput k) :
    N.preact i (padZeros y) = N.firstBits.preact i y := by
  simp [preact, Fin.sum_univ_add, padZeros, firstBits]

/-- On a padded input, the masked logits of `N` and of `N.firstBits` agree. -/
theorem logit_padZeros (M : Finset (Fin w)) (y : CubeInput k) :
    N.logit σ M (padZeros y) = N.firstBits.logit σ M y := by
  simp only [logit, contribution, preact_padZeros]
  rfl

/-- **A parity mask restricts to the first bits.** If `M` computes parity of `k + m` bits in `N`,
then `M` computes parity of `k` bits in `N.firstBits`. -/
theorem perfect_firstBits {M : Finset (Fin w)} (h : N.Perfect σ M (parityGate (k + m))) :
    N.firstBits.Perfect σ M (parityGate k) := by
  intro y
  rw [← logit_padZeros, h, parityGate_padZeros]

end CubeNet

/-- **Parity of more bits needs at least as many neurons.** Every width that computes parity of
`n` bits also computes parity of `k ≤ n` bits, for every activation. -/
theorem cubeWidths_parity_subset (σ : ℝ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    cubeWidths σ (parityGate n) ⊆ cubeWidths σ (parityGate k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rintro w ⟨N, hN⟩
  exact ⟨N.firstBits, N.perfect_firstBits σ hN⟩

/-- A lower bound on the width for parity of `k` bits holds for parity of every `n ≥ k` bits. -/
theorem mem_lowerBounds_parity_of_le {σ : ℝ → ℝ} {k n w₀ : ℕ} (hkn : k ≤ n)
    (hw : w₀ ∈ lowerBounds (cubeWidths σ (parityGate k))) :
    w₀ ∈ lowerBounds (cubeWidths σ (parityGate n)) :=
  fun _ hw' ↦ hw (cubeWidths_parity_subset σ hkn hw')

/-! ## Three neurons from three bits on -/

/-- **Three ReLU neurons are necessary for parity of `n ≥ 3` bits.** -/
theorem three_mem_lowerBounds_relu {n : ℕ} (hn : 3 ≤ n) :
    3 ∈ lowerBounds (cubeWidths relu (parityGate n)) :=
  mem_lowerBounds_parity_of_le hn relu_parity_isLeast_three.2

/-- **Three Heaviside neurons are necessary for parity of `n ≥ 3` bits.** -/
theorem three_mem_lowerBounds_heaviside {n : ℕ} (hn : 3 ≤ n) :
    3 ∈ lowerBounds (cubeWidths heaviside (parityGate n)) :=
  mem_lowerBounds_parity_of_le hn heaviside_parity_isLeast_three.2

/-- **The least ReLU width for parity of four bits is `3`.** The network `reluShortNet 0` has three
neurons. This proves the case `n = 4` of `ReluParityWidth`. -/
theorem relu_parity_isLeast_four : IsLeast (cubeWidths relu (parityGate 4)) 3 :=
  ⟨⟨_, reluShortNet_perfect 0⟩, three_mem_lowerBounds_relu (by norm_num)⟩

/-! ## Zero and one bit -/

/-- **No neurons are needed for parity of zero bits**, which is the constant `0`. -/
theorem parity_isLeast_zero (σ : ℝ → ℝ) : IsLeast (cubeWidths σ (parityGate 0)) 0 := by
  refine ⟨⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, 0⟩, fun x ↦ ?_⟩,
    fun _ _ ↦ Nat.zero_le _⟩
  simp [CubeNet.logit, parityGate, bitCount, outputBit]

/-- **One neuron is necessary for parity of `n ≥ 1` bits**, for every activation. Without neurons
the logit is the output bias, but parity differs on the inputs with no bit and with one bit on. -/
theorem one_mem_lowerBounds_parity (σ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 ∈ lowerBounds (cubeWidths σ (parityGate n)) := by
  rintro w ⟨N, hN⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · refine absurd ?_ (parityGate_chainInput_succ (n := n) (t := 0) hn)
    rw [← hN, ← hN]
    simp [CubeNet.logit]
  · exact hw

/-- **The least ReLU width for parity of one bit is `1`.** -/
theorem relu_parity_isLeast_one : IsLeast (cubeWidths relu (parityGate 1)) 1 :=
  ⟨⟨_, reluStairNet_perfect 1⟩, one_mem_lowerBounds_parity relu le_rfl⟩

/-- **The least Heaviside width for parity of one bit is `1`.** -/
theorem heaviside_parity_isLeast_one : IsLeast (cubeWidths heaviside (parityGate 1)) 1 :=
  ⟨⟨_, stairNet_perfect 1⟩, one_mem_lowerBounds_parity heaviside le_rfl⟩

/-! ## What is left of the open statements -/

/-- **`ReluParityWidth` comes down to `n ≥ 5`.** The cases `n ≤ 4` are proved: `n = 0, 1` here,
`n = 2` in `parityGate_two_isLeast`, `n = 3` in `relu_parity_isLeast_three` and `n = 4` in
`relu_parity_isLeast_four`. -/
theorem reluParityWidth_iff :
    ReluParityWidth ↔ ∀ n, 5 ≤ n → IsLeast (cubeWidths relu (parityGate n)) (n - 1) := by
  refine ⟨fun h n hn ↦ by simpa [show ¬ n ≤ 3 by omega] using h n, fun h n ↦ ?_⟩
  match n with
  | 0 => exact parity_isLeast_zero relu
  | 1 => exact relu_parity_isLeast_one
  | 2 => exact parityGate_two_isLeast.1
  | 3 => exact relu_parity_isLeast_three
  | 4 => exact relu_parity_isLeast_four
  | n + 5 => simpa using h (n + 5) (by omega)

/-- **`HeavisideParityWidth` comes down to `n ≥ 4`.** The cases `n ≤ 3` are proved: `n = 0, 1`
here, `n = 2` in `parityGate_two_isLeast` and `n = 3` in `heaviside_parity_isLeast_three`. -/
theorem heavisideParityWidth_iff :
    HeavisideParityWidth ↔ ∀ n, 4 ≤ n → IsLeast (cubeWidths heaviside (parityGate n)) n := by
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  match n with
  | 0 => exact parity_isLeast_zero heaviside
  | 1 => exact heaviside_parity_isLeast_one
  | 2 => exact parityGate_two_isLeast.2
  | 3 => exact heaviside_parity_isLeast_three
  | n + 4 => exact h (n + 4) (by omega)

end BooleanCircuits
