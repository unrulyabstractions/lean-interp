import LeanInterp.BooleanCircuits.ParityThree

/-!
# Three ReLU neurons are necessary for parity of three bits

Two neurons are necessary for parity with any monotone activation (`ParityBasic.lean`). For the
ReLU `relu z = max z 0` we show that two are not enough for three bits, whatever the weights
(`CubeNet.three_le_card_of_perfect_relu`). The ReLU staircase has three neurons, so the least ReLU
width for parity of three bits is `3` (`relu_parity_isLeast_three`).

**The idea.** Write the logit of a two-neuron mask as `F = c + u relu(p) + v relu(q)`, with `p` and
`q` affine. Parity flips along every edge of the cube. So `F` goes up along an edge that starts at
an even input and goes down along an edge that starts at an odd input (`Alternates`).

1. *Squares.* Take two parallel faces of the cube, one with an even corner `000` and one with an
   odd corner. The alternation makes the **second difference** `F(00) + F(11) - F(01) - F(10)` of
   `F` negative on the first face and positive on the second. The ReLU is convex, so the second
   difference of `relu(p)` on a face has the sign of the product of the two weights of `p` on that
   face, on both faces (`mul_reluSquare_nonneg`). So the two neurons must contribute with opposite
   signs on every pair of directions (`neg_of_squares`).
2. *Signs.* Multiplying over the three pairs of directions forces `u v < 0`. It then forces the
   input weights of the two neurons to agree in sign on every bit or to disagree on every bit, with
   no weight `0`.
3. *Opposite patterns are impossible.* If the signs disagree on every bit, both neurons push `F`
   the same way along direction `0`. But `F` must go up along one edge in that direction and down
   along another.
4. *Equal patterns are impossible.* Flipping input bits (`Alternates.flip₀`) we may take all weights
   positive. Then `F = c + U relu(p) - V relu(q)` with `U, V > 0`, and four edges near the corner
   `100` give a contradiction (`alternates_core`).

This file holds the setting and step 4. `ParityReluSquares.lean` holds steps 1 to 3 and the
network statements.

## Main declarations

* `Neuron3`, `pairLogit`, `Alternates`: two ReLU neurons on three bits, and the edge rule.
* `reluSquare`, `mul_reluSquare_nonneg`, `mul_reluStep_nonneg`: signs of ReLU differences.
* `alternates_core`, `pairLogit_not_alternates_same`: equal sign patterns are impossible.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## Facts about the ReLU -/

/-- The ReLU is the identity on nonnegative numbers. -/
theorem relu_of_nonneg {z : ℝ} (h : 0 ≤ z) : relu z = z := max_eq_left h

/-- The ReLU is `0` on nonpositive numbers. -/
theorem relu_of_nonpos {z : ℝ} (h : z ≤ 0) : relu z = 0 := max_eq_right h

/-- A step of size `d ≥ 0` raises the ReLU by at most `d`. -/
theorem relu_add_sub_le {z d : ℝ} (hd : 0 ≤ d) : relu (z + d) - relu z ≤ d := by
  simp only [relu, max_def]
  split_ifs <;> linarith

/-- A step of size `d ≥ 0` never lowers the ReLU. -/
theorem relu_le_add {z d : ℝ} (hd : 0 ≤ d) : relu z ≤ relu (z + d) :=
  relu_monotone (by linarith)

/-- The **second difference** of the ReLU on a square: `relu z + relu(z + α + β)` minus
`relu(z + α) + relu(z + β)`. Here `α` and `β` are the steps along the two sides. -/
noncomputable def reluSquare (z α β : ℝ) : ℝ :=
  relu z + relu (z + α + β) - relu (z + α) - relu (z + β)

/-- **Convexity on a square.** When the two steps have the same sign, the second difference of the
ReLU is nonnegative. -/
theorem reluSquare_nonneg {z α β : ℝ} (h : 0 ≤ α * β) : 0 ≤ reluSquare z α β := by
  rcases mul_nonneg_iff.1 h with ⟨hα, hβ⟩ | ⟨hα, hβ⟩ <;>
  · simp only [reluSquare, relu, max_def]
    split_ifs <;> linarith

/-- When the two steps have opposite signs, the second difference of the ReLU is nonpositive. -/
theorem reluSquare_nonpos {z α β : ℝ} (h : α * β ≤ 0) : reluSquare z α β ≤ 0 := by
  rcases mul_nonpos_iff.1 h with ⟨hα, hβ⟩ | ⟨hα, hβ⟩ <;>
  · simp only [reluSquare, relu, max_def]
    split_ifs <;> linarith

/-- **The sign of a weighted second difference.** If `u α β ≥ 0`, then `u` times the second
difference of the ReLU is `≥ 0`. -/
theorem mul_reluSquare_nonneg {u z α β : ℝ} (h : 0 ≤ u * (α * β)) :
    0 ≤ u * reluSquare z α β := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · exact mul_nonneg_of_nonpos_of_nonpos hu.le (reluSquare_nonpos (by nlinarith))
  · simp
  · exact mul_nonneg hu.le (reluSquare_nonneg (by nlinarith))

/-- **The sign of a weighted step.** If `u α ≥ 0`, then `u` times the change of the ReLU over a
step `α` is `≥ 0`. -/
theorem mul_reluStep_nonneg {u z α : ℝ} (h : 0 ≤ u * α) : 0 ≤ u * (relu (z + α) - relu z) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · refine mul_nonneg_of_nonpos_of_nonpos hu.le ?_
    have hα : α ≤ 0 := by nlinarith
    linarith [relu_monotone (show z + α ≤ z by linarith)]
  · simp
  · have hα : 0 ≤ α := by nlinarith
    exact mul_nonneg hu.le (by linarith [relu_le_add (z := z) hα])

/-! ## Two ReLU neurons on three bits -/

/-- A neuron on three bits: its bias `b` and its input weights `a₀, a₁, a₂`. -/
structure Neuron3 where
  /-- The bias. -/
  b : ℝ
  /-- The weight of input bit `0`. -/
  a₀ : ℝ
  /-- The weight of input bit `1`. -/
  a₁ : ℝ
  /-- The weight of input bit `2`. -/
  a₂ : ℝ

namespace Neuron3

/-- The pre-activation `b + a₀ x + a₁ y + a₂ z` on the input `xyz`. -/
def pre (ν : Neuron3) (x y z : Bool) : ℝ :=
  ν.b + ν.a₀ * bitValue x + ν.a₁ * bitValue y + ν.a₂ * bitValue z

/-- Turning bit `0` on adds `a₀` to the pre-activation. -/
theorem pre_true_left (ν : Neuron3) (y z : Bool) : ν.pre true y z = ν.pre false y z + ν.a₀ := by
  simp only [pre, bitValue_true, bitValue_false]
  ring

/-- Turning bit `1` on adds `a₁` to the pre-activation. -/
theorem pre_true_mid (ν : Neuron3) (x z : Bool) : ν.pre x true z = ν.pre x false z + ν.a₁ := by
  simp only [pre, bitValue_true, bitValue_false]
  ring

/-- Turning bit `2` on adds `a₂` to the pre-activation. -/
theorem pre_true_right (ν : Neuron3) (x y : Bool) : ν.pre x y true = ν.pre x y false + ν.a₂ := by
  simp only [pre, bitValue_true, bitValue_false]
  ring

/-- The neuron that reads bit `0` flipped: `ν.flip₀` on `xyz` equals `ν` on `x̄yz`. -/
def flip₀ (ν : Neuron3) : Neuron3 := ⟨ν.b + ν.a₀, -ν.a₀, ν.a₁, ν.a₂⟩

/-- The neuron that reads bit `1` flipped. -/
def flip₁ (ν : Neuron3) : Neuron3 := ⟨ν.b + ν.a₁, ν.a₀, -ν.a₁, ν.a₂⟩

/-- The neuron that reads bit `2` flipped. -/
def flip₂ (ν : Neuron3) : Neuron3 := ⟨ν.b + ν.a₂, ν.a₀, ν.a₁, -ν.a₂⟩

/-- `ν.flip₀` reads bit `0` flipped. -/
theorem pre_flip₀ (ν : Neuron3) (x y z : Bool) : ν.flip₀.pre x y z = ν.pre (!x) y z := by
  cases x <;> simp only [pre, flip₀, Bool.not_true, Bool.not_false, bitValue_true,
    bitValue_false] <;> ring

/-- `ν.flip₁` reads bit `1` flipped. -/
theorem pre_flip₁ (ν : Neuron3) (x y z : Bool) : ν.flip₁.pre x y z = ν.pre x (!y) z := by
  cases y <;> simp only [pre, flip₁, Bool.not_true, Bool.not_false, bitValue_true,
    bitValue_false] <;> ring

/-- `ν.flip₂` reads bit `2` flipped. -/
theorem pre_flip₂ (ν : Neuron3) (x y z : Bool) : ν.flip₂.pre x y z = ν.pre x y (!z) := by
  cases z <;> simp only [pre, flip₂, Bool.not_true, Bool.not_false, bitValue_true,
    bitValue_false] <;> ring

end Neuron3

/-- The logit `c + u relu(μ(xyz)) + v relu(ν(xyz))` of two ReLU neurons `μ`, `ν` with output
weights `u`, `v` and output bias `c`. -/
noncomputable def pairLogit (c u v : ℝ) (μ ν : Neuron3) (x y z : Bool) : ℝ :=
  c + u * relu (μ.pre x y z) + v * relu (ν.pre x y z)

/-- Flipping bit `0` and negating the output weights and the bias negates the logit. -/
theorem pairLogit_flip₀ (c u v : ℝ) (μ ν : Neuron3) (x y z : Bool) :
    pairLogit (-c) (-u) (-v) μ.flip₀ ν.flip₀ x y z = -pairLogit c u v μ ν (!x) y z := by
  simp only [pairLogit, Neuron3.pre_flip₀]
  ring

/-- Flipping bit `1` and negating the output weights and the bias negates the logit. -/
theorem pairLogit_flip₁ (c u v : ℝ) (μ ν : Neuron3) (x y z : Bool) :
    pairLogit (-c) (-u) (-v) μ.flip₁ ν.flip₁ x y z = -pairLogit c u v μ ν x (!y) z := by
  simp only [pairLogit, Neuron3.pre_flip₁]
  ring

/-- Flipping bit `2` and negating the output weights and the bias negates the logit. -/
theorem pairLogit_flip₂ (c u v : ℝ) (μ ν : Neuron3) (x y z : Bool) :
    pairLogit (-c) (-u) (-v) μ.flip₂ ν.flip₂ x y z = -pairLogit c u v μ ν x y (!z) := by
  simp only [pairLogit, Neuron3.pre_flip₂]
  ring

/-! ## The edge rule -/

/-- The value goes the right way along an edge, from `lo` (bit off) to `hi` (bit on). It goes up
when the lower end has even parity (`odd = false`) and down when it has odd parity. -/
def Step (odd : Bool) (lo hi : ℝ) : Prop := if odd then hi < lo else lo < hi

/-- Negating both ends of a step and its parity keeps the rule. -/
theorem Step.neg {p : Bool} {a b : ℝ} (h : Step p a b) : Step (!p) (-a) (-b) := by
  cases p <;> simp only [Step, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
    ite_true] at h ⊢ <;> linarith

/-- Reversing a step and negating both ends keeps the rule. -/
theorem Step.swap_neg {p : Bool} {a b : ℝ} (h : Step p a b) : Step p (-b) (-a) := by
  cases p <;> simp only [Step, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> linarith

/-- A function on the cube `{0, 1}³` **alternates** when it follows `Step` along all twelve edges.
The parity of the lower end of an edge in direction `0` is `y ⊕ z`, and so on. -/
def Alternates (F : Bool → Bool → Bool → ℝ) : Prop :=
  (∀ y z, Step (xor y z) (F false y z) (F true y z)) ∧
    (∀ x z, Step (xor x z) (F x false z) (F x true z)) ∧
    ∀ x y, Step (xor x y) (F x y false) (F x y true)

/-- **A parity logit alternates.** If the output bit of `F` is parity, then `F` is positive at odd
inputs and at most `0` at even inputs, so it follows the edge rule. -/
theorem alternates_of_outputBit {F : Bool → Bool → Bool → ℝ}
    (h : ∀ x y z, outputBit (F x y z) = xor x (xor y z)) : Alternates F := by
  refine ⟨fun y z ↦ ?_, fun x z ↦ ?_, fun x y ↦ ?_⟩
  · have h0 := h false y z
    have h1 := h true y z
    cases y <;> cases z <;> simp [Step] at h0 h1 ⊢ <;> linarith
  · have h0 := h x false z
    have h1 := h x true z
    cases x <;> cases z <;> simp [Step] at h0 h1 ⊢ <;> linarith
  · have h0 := h x y false
    have h1 := h x y true
    cases x <;> cases y <;> simp [Step] at h0 h1 ⊢ <;> linarith

/-- Flipping bit `0` and negating keeps the edge rule. -/
theorem Alternates.flip₀ {F : Bool → Bool → Bool → ℝ} (h : Alternates F) :
    Alternates fun x y z ↦ -F (!x) y z := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨fun y z ↦ (h0 y z).swap_neg, fun x z ↦ ?_, fun x y ↦ ?_⟩
  · simpa using (h1 (!x) z).neg
  · simpa using (h2 (!x) y).neg

/-- Flipping bit `1` and negating keeps the edge rule. -/
theorem Alternates.flip₁ {F : Bool → Bool → Bool → ℝ} (h : Alternates F) :
    Alternates fun x y z ↦ -F x (!y) z := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨fun y z ↦ ?_, fun x z ↦ (h1 x z).swap_neg, fun x y ↦ ?_⟩
  · simpa using (h0 (!y) z).neg
  · simpa using (h2 x (!y)).neg

/-- Flipping bit `2` and negating keeps the edge rule. -/
theorem Alternates.flip₂ {F : Bool → Bool → Bool → ℝ} (h : Alternates F) :
    Alternates fun x y z ↦ -F x y (!z) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨fun y z ↦ ?_, fun x z ↦ ?_, fun x y ↦ (h2 x y).swap_neg⟩
  · simpa using (h0 y (!z)).neg
  · simpa using (h1 x (!z)).neg

/-! ## Equal sign patterns are impossible -/

/-- **The core case.** Let `μ` and `ν` have nonnegative input weights, and let `U, V > 0`. Then
`c + U relu(μ) - V relu(ν)` does not alternate. We use four edges near the corner `100`. The edge
`100 → 101` forces `ν(101) > 0`, and then the edge `101 → 111` forces `U μ.a₁ > V ν.a₁`. The edge
`100 → 110` then forces `μ(100) < 0`, and the edge `000 → 100` fails. -/
theorem alternates_core {c U V : ℝ} {μ ν : Neuron3} (hU : 0 < U) (hV : 0 < V)
    (hμ₀ : 0 ≤ μ.a₀) (hμ₁ : 0 ≤ μ.a₁) (hμ₂ : 0 ≤ μ.a₂) (hν₀ : 0 ≤ ν.a₀) (hν₁ : 0 ≤ ν.a₁)
    (h : Alternates fun x y z ↦ c + U * relu (μ.pre x y z) - V * relu (ν.pre x y z)) : False := by
  obtain ⟨h0, h1, h2⟩ := h
  -- The four edges: `000 → 100` goes up, `100 → 110` and `100 → 101` go down, `101 → 111` up.
  have e₁ := h0 false false
  have e₂ := h1 true false
  have e₃ := h2 true false
  have e₄ := h1 true true
  simp only [Step, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ite_false,
    ite_true] at e₁ e₂ e₃ e₄
  rw [ν.pre_true_left] at e₁
  rw [μ.pre_true_mid, ν.pre_true_mid] at e₂ e₄
  rw [μ.pre_true_right, ν.pre_true_right] at e₃ e₄
  -- Name the pre-activations at `100`.
  set p := μ.pre true false false
  set q := ν.pre true false false
  -- The edge `100 → 101` forces `ν(101) > 0`.
  have hμ3 := mul_le_mul_of_nonneg_left (relu_le_add (z := p) hμ₂) hU.le
  have hq : 0 < q + ν.a₂ := by
    by_contra hneg
    have h0' : relu (q + ν.a₂) = 0 := relu_of_nonpos (not_lt.1 hneg)
    have := mul_nonneg hV.le (show 0 ≤ relu q from le_max_right _ _)
    rw [h0'] at e₃
    linarith
  -- The edge `101 → 111` forces `U μ.a₁ > V ν.a₁`.
  have hstep := mul_le_mul_of_nonneg_left (relu_add_sub_le (z := p + μ.a₂) hμ₁) hU.le
  rw [relu_of_nonneg hq.le, relu_of_nonneg (by linarith : 0 ≤ q + ν.a₂ + ν.a₁)] at e₄
  have hbig : V * ν.a₁ < U * μ.a₁ := by nlinarith
  -- So `μ(100) < 0`: otherwise the edge `100 → 110` would go up.
  have hp : p < 0 := by
    by_contra hnn
    have hp0 : 0 ≤ p := not_lt.1 hnn
    rw [relu_of_nonneg hp0, relu_of_nonneg (by linarith : 0 ≤ p + μ.a₁)] at e₂
    have := mul_le_mul_of_nonneg_left (relu_add_sub_le (z := q) hν₁) hV.le
    nlinarith
  -- Then `μ` is off at `000` and `100`, and the edge `000 → 100` cannot go up.
  have hp' : μ.pre false false false = p - μ.a₀ := by simp only [p, μ.pre_true_left]; ring
  rw [relu_of_nonpos hp.le, hp', relu_of_nonpos (by linarith)] at e₁
  have := mul_le_mul_of_nonneg_left (relu_le_add (z := ν.pre false false false) hν₀) hV.le
  linarith

/-- **Equal sign patterns, all weights positive.** If both neurons have positive input weights and
the output weights have opposite signs, the logit does not alternate. The neuron with the positive
output weight plays `μ` in `alternates_core`. -/
theorem pairLogit_not_alternates_pos {c u v : ℝ} {μ ν : Neuron3} (huv : u * v < 0)
    (hμ₀ : 0 < μ.a₀) (hμ₁ : 0 < μ.a₁) (hμ₂ : 0 < μ.a₂) (hν₀ : 0 < ν.a₀) (hν₁ : 0 < ν.a₁)
    (hν₂ : 0 < ν.a₂) (h : Alternates (pairLogit c u v μ ν)) : False := by
  rcases lt_or_gt_of_ne (show u ≠ 0 by rintro rfl; simp at huv) with hu | hu
  · have hv : 0 < v := by nlinarith
    have e : pairLogit c u v μ ν =
        fun x y z ↦ c + v * relu (ν.pre x y z) - -u * relu (μ.pre x y z) := by
      funext x y z
      simp only [pairLogit]
      ring
    rw [e] at h
    exact alternates_core hv (neg_pos.2 hu) hν₀.le hν₁.le hν₂.le hμ₀.le hμ₁.le h
  · have hv : v < 0 := by nlinarith
    have e : pairLogit c u v μ ν =
        fun x y z ↦ c + u * relu (μ.pre x y z) - -v * relu (ν.pre x y z) := by
      funext x y z
      simp only [pairLogit]
      ring
    rw [e] at h
    exact alternates_core hu (neg_pos.2 hv) hμ₀.le hμ₁.le hμ₂.le hν₀.le hν₁.le h

/-- The weights of `μ` and `ν` on each input have the same sign: `μ.aⱼ ν.aⱼ > 0`. So no weight is
`0`. -/
def SameSigns (μ ν : Neuron3) : Prop := 0 < μ.a₀ * ν.a₀ ∧ 0 < μ.a₁ * ν.a₁ ∧ 0 < μ.a₂ * ν.a₂

/-- **Equal sign patterns.** If the two neurons have the same sign pattern on the inputs, with no
weight `0`, and the output weights have opposite signs, the logit does not alternate. We flip the
input bits where `μ` has a negative weight. Each flip negates the logit and keeps the edge rule
(`Alternates.flip₀`), so we land in `pairLogit_not_alternates_pos`. -/
theorem pairLogit_not_alternates_same {c u v : ℝ} {μ ν : Neuron3} (huv : u * v < 0)
    (hs : SameSigns μ ν) (h : Alternates (pairLogit c u v μ ν)) : False := by
  -- Make `μ.a₂` positive.
  have step₂ : ∀ {c u v : ℝ} {μ ν : Neuron3}, u * v < 0 → SameSigns μ ν → 0 < μ.a₀ →
      0 < μ.a₁ → Alternates (pairLogit c u v μ ν) → False := by
    intro c u v μ ν huv ⟨s₀, s₁, s₂⟩ hμ₀ hμ₁ h
    rcases lt_or_gt_of_ne (show μ.a₂ ≠ 0 by rintro e; simp [e] at s₂) with hμ₂ | hμ₂
    · have hν₂ : ν.a₂ < 0 := neg_of_mul_pos_right s₂ hμ₂.le
      refine pairLogit_not_alternates_pos (c := -c) (u := -u) (v := -v) (μ := μ.flip₂)
        (ν := ν.flip₂) (by simpa only [neg_mul_neg] using huv) hμ₀ hμ₁ (neg_pos.2 hμ₂)
        (pos_of_mul_pos_right s₀ hμ₀.le) (pos_of_mul_pos_right s₁ hμ₁.le) (neg_pos.2 hν₂) ?_
      have e : pairLogit (-c) (-u) (-v) μ.flip₂ ν.flip₂ =
          fun x y z ↦ -pairLogit c u v μ ν x y (!z) := by
        funext x y z
        exact pairLogit_flip₂ _ _ _ _ _ _ _ _
      rw [e]
      exact h.flip₂
    · exact pairLogit_not_alternates_pos huv hμ₀ hμ₁ hμ₂ (pos_of_mul_pos_right s₀ hμ₀.le)
        (pos_of_mul_pos_right s₁ hμ₁.le) (pos_of_mul_pos_right s₂ hμ₂.le) h
  -- Make `μ.a₁` positive.
  have step₁ : ∀ {c u v : ℝ} {μ ν : Neuron3}, u * v < 0 → SameSigns μ ν → 0 < μ.a₀ →
      Alternates (pairLogit c u v μ ν) → False := by
    intro c u v μ ν huv hs hμ₀ h
    obtain ⟨s₀, s₁, s₂⟩ := hs
    rcases lt_or_gt_of_ne (show μ.a₁ ≠ 0 by rintro e; simp [e] at s₁) with hμ₁ | hμ₁
    · refine step₂ (c := -c) (u := -u) (v := -v) (μ := μ.flip₁) (ν := ν.flip₁)
        (by simpa only [neg_mul_neg] using huv)
        ⟨s₀, by simpa [Neuron3.flip₁] using s₁, s₂⟩ hμ₀ (neg_pos.2 hμ₁) ?_
      have e : pairLogit (-c) (-u) (-v) μ.flip₁ ν.flip₁ =
          fun x y z ↦ -pairLogit c u v μ ν x (!y) z := by
        funext x y z
        exact pairLogit_flip₁ _ _ _ _ _ _ _ _
      rw [e]
      exact h.flip₁
    · exact step₂ huv ⟨s₀, s₁, s₂⟩ hμ₀ hμ₁ h
  -- Make `μ.a₀` positive.
  obtain ⟨s₀, s₁, s₂⟩ := hs
  rcases lt_or_gt_of_ne (show μ.a₀ ≠ 0 by rintro e; simp [e] at s₀) with hμ₀ | hμ₀
  · refine step₁ (c := -c) (u := -u) (v := -v) (μ := μ.flip₀) (ν := ν.flip₀)
      (by simpa only [neg_mul_neg] using huv)
      ⟨by simpa [Neuron3.flip₀] using s₀, s₁, s₂⟩ (neg_pos.2 hμ₀) ?_
    have e : pairLogit (-c) (-u) (-v) μ.flip₀ ν.flip₀ =
        fun x y z ↦ -pairLogit c u v μ ν (!x) y z := by
      funext x y z
      exact pairLogit_flip₀ _ _ _ _ _ _ _ _
    rw [e]
    exact h.flip₀
  · exact step₁ huv ⟨s₀, s₁, s₂⟩ hμ₀ h

end BooleanCircuits
