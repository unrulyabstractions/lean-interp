import LeanInterp.BooleanCircuits.ParityReluThree

/-!
# Squares of the cube, and the ReLU bound for three bits

This file finishes the proof that two ReLU neurons never compute parity of three bits. The plan is
in the module docstring of `ParityReluThree.lean`. Here we carry out steps 1 to 3 and assemble the
result.

* `pairLogit_square₁₂` and its two siblings write the second difference of the logit on a face of
  the cube as a sum of two ReLU second differences.
* `neg_of_squares`: if a sum of two weighted ReLU second differences is negative on one face and
  positive on a parallel face, the two neurons have opposite signs on that pair of directions.
* `pairLogit_not_alternates_opposite`: opposite sign patterns are impossible.
* `pairLogit_not_alternates`: no logit of two ReLU neurons alternates on the cube.
* `CubeNet.three_le_card_of_perfect_relu`, `relu_parity_isLeast_three`: the network statements.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## Second differences on the faces of the cube -/

/-- On the faces in directions `1` and `2`, the second difference of the logit is the weighted sum
of the second differences of the two neurons. -/
theorem pairLogit_square₁₂ (c u v : ℝ) (μ ν : Neuron3) (x : Bool) :
    pairLogit c u v μ ν x false false + pairLogit c u v μ ν x true true -
        pairLogit c u v μ ν x true false - pairLogit c u v μ ν x false true =
      u * reluSquare (μ.pre x false false) μ.a₁ μ.a₂ +
        v * reluSquare (ν.pre x false false) ν.a₁ ν.a₂ := by
  simp only [pairLogit, reluSquare, Neuron3.pre_true_mid, Neuron3.pre_true_right]
  ring_nf

/-- On the faces in directions `0` and `2`, the same holds. -/
theorem pairLogit_square₀₂ (c u v : ℝ) (μ ν : Neuron3) (y : Bool) :
    pairLogit c u v μ ν false y false + pairLogit c u v μ ν true y true -
        pairLogit c u v μ ν true y false - pairLogit c u v μ ν false y true =
      u * reluSquare (μ.pre false y false) μ.a₀ μ.a₂ +
        v * reluSquare (ν.pre false y false) ν.a₀ ν.a₂ := by
  simp only [pairLogit, reluSquare, Neuron3.pre_true_left, Neuron3.pre_true_right]
  ring_nf

/-- On the faces in directions `0` and `1`, the same holds. -/
theorem pairLogit_square₀₁ (c u v : ℝ) (μ ν : Neuron3) (z : Bool) :
    pairLogit c u v μ ν false false z + pairLogit c u v μ ν true true z -
        pairLogit c u v μ ν true false z - pairLogit c u v μ ν false true z =
      u * reluSquare (μ.pre false false z) μ.a₀ μ.a₁ +
        v * reluSquare (ν.pre false false z) ν.a₀ ν.a₁ := by
  simp only [pairLogit, reluSquare, Neuron3.pre_true_left, Neuron3.pre_true_mid]
  ring_nf

/-- **Opposite signs on a pair of directions.** Suppose the weighted second differences
`u s(z) + v s'(w)` of two ReLU neurons are negative on one face and positive on a parallel face.
Each neuron's term has the sign of `u α β` (resp. `v α' β'`) on both faces. So these two numbers
have strictly opposite signs. -/
theorem neg_of_squares {u v α β α' β' z₁ z₂ w₁ w₂ : ℝ}
    (h₁ : u * reluSquare z₁ α β + v * reluSquare w₁ α' β' < 0)
    (h₂ : 0 < u * reluSquare z₂ α β + v * reluSquare w₂ α' β') :
    (u * (α * β)) * (v * (α' * β')) < 0 := by
  by_contra hc
  rcases mul_nonneg_iff.1 (not_lt.1 hc) with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · linarith [mul_reluSquare_nonneg (z := z₁) hX, mul_reluSquare_nonneg (z := w₁) hY]
  · have hX' : 0 ≤ -u * (α * β) := by linarith
    have hY' : 0 ≤ -v * (α' * β') := by linarith
    linarith [mul_reluSquare_nonneg (z := z₂) hX', mul_reluSquare_nonneg (z := w₂) hY']

/-! ## Opposite sign patterns are impossible -/

/-- **Opposite signs on input `0`.** If `μ.a₀ ν.a₀ < 0` and `u v < 0`, both neurons push the logit
the same way along direction `0`. But it must go up along `000 → 100` and down along
`010 → 110`. -/
theorem pairLogit_not_alternates_opposite {c u v : ℝ} {μ ν : Neuron3} (huv : u * v < 0)
    (hτ : μ.a₀ * ν.a₀ < 0) (h : Alternates (pairLogit c u v μ ν)) : False := by
  have hprod : 0 < (u * μ.a₀) * (v * ν.a₀) := by
    have e : (u * μ.a₀) * (v * ν.a₀) = (u * v) * (μ.a₀ * ν.a₀) := by ring
    rw [e]
    exact mul_pos_of_neg_of_neg huv hτ
  have e₁ := h.1 false false
  have e₂ := h.1 true false
  simp only [Step, Bool.xor_false, Bool.false_eq_true, ite_false, ite_true, pairLogit,
    Neuron3.pre_true_left] at e₁ e₂
  rcases le_or_gt 0 (u * μ.a₀) with hX | hX
  · -- Both neurons push up along direction `0`, so `010 → 110` cannot go down.
    have hY : 0 ≤ v * ν.a₀ := (pos_of_mul_pos_right hprod hX).le
    linarith [mul_reluStep_nonneg (z := μ.pre false true false) hX,
      mul_reluStep_nonneg (z := ν.pre false true false) hY]
  · -- Both neurons push down along direction `0`, so `000 → 100` cannot go up.
    have hY : v * ν.a₀ < 0 := neg_of_mul_pos_right hprod hX.le
    have hX' : 0 ≤ -u * μ.a₀ := by linarith
    have hY' : 0 ≤ -v * ν.a₀ := by linarith
    linarith [mul_reluStep_nonneg (z := μ.pre false false false) hX',
      mul_reluStep_nonneg (z := ν.pre false false false) hY']

/-! ## No logit of two ReLU neurons alternates -/

/-- **Two ReLU neurons never alternate on the cube.** This is the real-arithmetic heart of the
bound. The faces give opposite signs on every pair of directions (`neg_of_squares`). Multiplying
the three pairs forces `u v < 0`, and then equal or opposite sign patterns of the input weights.
Both are impossible (`pairLogit_not_alternates_same`, `pairLogit_not_alternates_opposite`). -/
theorem pairLogit_not_alternates (c u v : ℝ) (μ ν : Neuron3) :
    ¬ Alternates (pairLogit c u v μ ν) := by
  intro h
  obtain ⟨h0, h1, h2⟩ := h
  -- The edges that bound the second differences on the six faces.
  have f₁ := h2 false false
  have f₂ := h2 false true
  have f₃ := h2 true false
  have f₄ := h2 true true
  have g₁ := h1 false false
  have g₂ := h1 true false
  have g₃ := h1 false true
  have g₄ := h1 true true
  simp only [Step, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true] at f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄
  -- Step 1: opposite signs on each pair of directions.
  have P₁₂ := neg_of_squares
    (by rw [← pairLogit_square₁₂ c u v μ ν false]; linarith)
    (by rw [← pairLogit_square₁₂ c u v μ ν true]; linarith)
  have P₀₂ := neg_of_squares
    (by rw [← pairLogit_square₀₂ c u v μ ν false]; linarith)
    (by rw [← pairLogit_square₀₂ c u v μ ν true]; linarith)
  have P₀₁ := neg_of_squares
    (by rw [← pairLogit_square₀₁ c u v μ ν false]; linarith)
    (by rw [← pairLogit_square₀₁ c u v μ ν true]; linarith)
  -- Step 2: the output weights have opposite signs.
  have huv : u * v < 0 := by
    by_contra hc
    have e : (u * (μ.a₀ * μ.a₁) * (v * (ν.a₀ * ν.a₁))) * (u * (μ.a₀ * μ.a₂) * (v * (ν.a₀ * ν.a₂))) *
        (u * (μ.a₁ * μ.a₂) * (v * (ν.a₁ * ν.a₂))) =
        (u * v) ^ 3 * (μ.a₀ * μ.a₁ * μ.a₂ * ν.a₀ * ν.a₁ * ν.a₂) ^ 2 := by ring
    have hneg := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg P₀₁ P₀₂) P₁₂
    rw [e] at hneg
    exact absurd hneg (not_lt.2 (mul_nonneg (pow_nonneg (not_lt.1 hc) 3) (sq_nonneg _)))
  -- So on every pair of directions the products `μ.aⱼ ν.aⱼ` have the same sign.
  have pair : ∀ {a b a' b' : ℝ}, u * (a * b) * (v * (a' * b')) < 0 → 0 < (a * a') * (b * b') := by
    intro a b a' b' hP
    have e : u * (a * b) * (v * (a' * b')) = (u * v) * ((a * a') * (b * b')) := by ring
    rw [e] at hP
    exact pos_of_mul_neg_right hP huv.le
  have s₀₁ := pair P₀₁
  have s₀₂ := pair P₀₂
  have hne : μ.a₀ * ν.a₀ ≠ 0 := by
    intro e
    rw [e, zero_mul] at s₀₁
    exact lt_irrefl 0 s₀₁
  rcases lt_or_gt_of_ne hne with hτ | hτ
  · -- Step 3: opposite patterns.
    exact pairLogit_not_alternates_opposite huv hτ ⟨h0, h1, h2⟩
  · -- Step 4: equal patterns.
    exact pairLogit_not_alternates_same huv
      ⟨hτ, pos_of_mul_pos_right s₀₁ hτ.le, pos_of_mul_pos_right s₀₂ hτ.le⟩ ⟨h0, h1, h2⟩

/-! ## The network statements -/

/-- Neuron `i` of a network on three bits, read as a `Neuron3`. -/
def CubeNet.neuron3 {w : ℕ} (N : CubeNet 3 w) (i : Fin w) : Neuron3 :=
  ⟨N.inBias i, N.inWeight i 0, N.inWeight i 1, N.inWeight i 2⟩

/-- The masked logit of a two-neuron mask is a `pairLogit`. -/
theorem CubeNet.logit_pair_pt3 {w : ℕ} (N : CubeNet 3 w) {i j : Fin w} (hij : i ≠ j)
    (x y z : Bool) :
    N.logit relu {i, j} (pt3 x y z) =
      pairLogit N.outBias (N.outWeight i) (N.outWeight j) (N.neuron3 i) (N.neuron3 j) x y z := by
  simp only [CubeNet.logit, Finset.sum_pair hij, CubeNet.contribution, N.preact_pt3, pairLogit,
    Neuron3.pre, CubeNet.neuron3]
  ring

/-- Parity of three bits is `x ⊕ y ⊕ z`. -/
theorem parityGate_pt3 (x y z : Bool) : parityGate 3 (pt3 x y z) = xor x (xor y z) := by
  cases x <;> cases y <;> cases z <;> simp [parityGate, bitCount, Fin.sum_univ_three]

/-- **Three ReLU neurons are necessary for parity of three bits**, for all weights. A mask with at
most one neuron fails by `CubeNet.two_le_card_of_perfect`. The logit of a two-neuron mask would
alternate on the cube, and `pairLogit_not_alternates` rules this out. -/
theorem CubeNet.three_le_card_of_perfect_relu {w : ℕ} (N : CubeNet 3 w) {M : Finset (Fin w)}
    (h : N.Perfect relu M (parityGate 3)) : 3 ≤ M.card := by
  by_contra hlt
  have h2 := N.two_le_card_of_perfect relu_monotone (by norm_num) h
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 (by omega : M.card = 2)
  refine pairLogit_not_alternates N.outBias (N.outWeight i) (N.outWeight j) (N.neuron3 i)
    (N.neuron3 j) (alternates_of_outputBit fun x y z ↦ ?_)
  rw [← N.logit_pair_pt3 hij, h, parityGate_pt3]

/-- **The least ReLU width for parity of three bits is `3`.** The ReLU staircase gives the upper
bound. This proves the case `n = 3` of `ReluParityWidth`. -/
theorem relu_parity_isLeast_three : IsLeast (cubeWidths relu (parityGate 3)) 3 :=
  ⟨⟨_, reluStairNet_perfect 3⟩, by
    rintro w ⟨N, hN⟩
    simpa using N.three_le_card_of_perfect_relu hN⟩

end BooleanCircuits
