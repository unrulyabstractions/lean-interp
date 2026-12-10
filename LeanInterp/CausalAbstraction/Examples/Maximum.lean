import Mathlib

/-!
# Example 4: decomposing an abstraction of a maximum network (Geiger et al., Section 2.3.3)

A small ReLU network computes the maximum of two positive numbers `x₁, x₂`. Its hidden layer is
`Y₁ = ReLU(x₁ - x₂)`, `Y₂ = ReLU(x₂ - x₁)`, `Y₃ = ReLU(x₁ + x₂)` and its output is
`Z = (Y₁ + Y₂ + Y₃) / 2`. The paper simplifies it in three steps (Proposition 40):
marginalize `Y₃`, merge `Y₁, Y₂` into one variable `Y*`, then merge the values of `Y*` into the
bit `1[x₁ ≥ x₂]`.

We check the equations that each step relies on. The network computes the maximum
(`network_output`). After marginalizing `Y₃`, the new output mechanism
`(y₁ + y₂ + x₁ + x₂) / 2` still computes it (`marginalized_output`). After the value merge, the
output mechanism `y* · x₁ + (1 - y*) · x₂` with `y* = 1[x₁ ≥ x₂]` computes it too
(`valueMerged_output`). The value-merge map `δ(y₁, y₂) = 1[y₁ ≥ 0]` stated in the paper is always
`1` on the hidden values, because `y₁ = ReLU(x₁ - x₂) ≥ 0`. The map that recovers `1[x₁ ≥ x₂]` is
`1[y₂ = 0]` (`valueMerge_reads_order`), so we record this as a small erratum.

The models and alignments of the example are built in three further files.
* `MaximumModels.lean`: the network `M`, the marginalized model `M₁` and the merged model `M₂`.
* `MaximumAbstraction.lean`: `M₁` abstracts `M`, and `M₂` abstracts `M₁` (Definition 33).
* `MaximumValueMerge.lean`: the value merge step. It agrees with `M₂` on inputs, but no value
  merge into a bit is a constructive abstraction of `M₂`.
-/

namespace CausalAbstraction.Examples.Example4

/-- The rectified linear unit. -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

/-- The output of the network on the inputs `x₁, x₂`. -/
noncomputable def networkOutput (x₁ x₂ : ℝ) : ℝ :=
  (relu (x₁ - x₂) + relu (x₂ - x₁) + relu (x₁ + x₂)) / 2

/-- **The network computes the maximum** of two positive numbers. -/
theorem network_output {x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 < x₂) :
    networkOutput x₁ x₂ = max x₁ x₂ := by
  unfold networkOutput relu
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ x₁ + x₂)]
  rcases le_total x₁ x₂ with h | h
  · rw [max_eq_right (by linarith : x₁ - x₂ ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ x₂ - x₁),
      max_eq_right h]
    ring
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ x₁ - x₂), max_eq_right (by linarith : x₂ - x₁ ≤ 0),
      max_eq_left h]
    ring

/-- **After marginalizing `Y₃`**, the output mechanism `(y₁ + y₂ + x₁ + x₂) / 2` still computes the
maximum. -/
theorem marginalized_output {x₁ x₂ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 < x₂) :
    (relu (x₁ - x₂) + relu (x₂ - x₁) + x₁ + x₂) / 2 = max x₁ x₂ := by
  rw [← network_output h₁ h₂, networkOutput, relu, relu, relu,
    max_eq_left (by linarith : (0 : ℝ) ≤ x₁ + x₂)]
  ring

open Classical in
/-- The merged bit `y* = 1[x₁ ≥ x₂]`. -/
noncomputable def order (x₁ x₂ : ℝ) : ℝ := if x₂ ≤ x₁ then 1 else 0

/-- **After the value merge**, the output mechanism `y* · x₁ + (1 - y*) · x₂` computes the
maximum. -/
theorem valueMerged_output (x₁ x₂ : ℝ) :
    order x₁ x₂ * x₁ + (1 - order x₁ x₂) * x₂ = max x₁ x₂ := by
  unfold order
  split_ifs with h
  · rw [max_eq_left h]; ring
  · rw [max_eq_right (le_of_not_ge h)]; ring

/-- **The paper's value-merge map is constant.** Its `δ(y₁, y₂) = 1[y₁ ≥ 0]` is `1` on every value
that `Y*` takes, since `y₁ = ReLU(x₁ - x₂) ≥ 0`. -/
theorem paper_delta_constant (x₁ x₂ : ℝ) : 0 ≤ relu (x₁ - x₂) := le_max_right _ _

/-- **A value-merge map that works.** The order bit is `1[y₂ = 0]`, read off
`y₂ = ReLU(x₂ - x₁)`. -/
theorem valueMerge_reads_order (x₁ x₂ : ℝ) :
    relu (x₂ - x₁) = 0 ↔ x₂ ≤ x₁ := by
  unfold relu
  constructor
  · intro h
    have := le_max_left (x₂ - x₁) 0
    linarith
  · intro h
    exact max_eq_right (by linarith)

end CausalAbstraction.Examples.Example4
