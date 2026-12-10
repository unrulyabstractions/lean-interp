import LeanInterp.CausalAbstraction.BijectiveTranslation
import LeanInterp.CausalAbstraction.Recursive

/-!
# Example 3: a rotated conjunction (Geiger et al., Section 2.3.1)

Example 3 shows a bijective translation (Definition 28) that rotates a vector of variables. The
model `M` computes the conjunction of two bits.
* The inputs `X₁, X₂` take values in `{0, 1}` and default to `0`.
* The hidden pair `(Y₁, Y₂)` is the input row vector `(x₁, x₂)` times the rotation matrix
  `[[cos θ, −sin θ], [sin θ, cos θ]]`, with `θ = 20°`.
* The output is `Z = 1[(sin θ + cos θ) y₁ + (cos θ − sin θ) y₂ = 2]`. This un-rotates the hidden
  pair and adds its entries, so `Z = X₁ ∧ X₂`.

The translation `τ` rotates `(Y₁, Y₂)` back by `−θ` and leaves `X₁, X₂, Z` alone. The paper states
the mechanisms of the translated model `τ(M)`: `Y₁ = x₁`, `Y₂ = x₂` and `Z = 1[y₁ + y₂ = 2]`.

We check every number of the example for an arbitrary angle `θ`, using only
`sin² θ + cos² θ = 1`. The translated model has exactly the printed mechanisms
(`translate_eq_paperTranslated`), and both models output `X₁ ∧ X₂` on every input
(`rotated_output`, `translated_output`). We code the binary values `{0, 1}` as `Bool`, read as the
reals `0` and `1` where the mechanisms do arithmetic.

## Main declarations

* `rotatedModel`: the model `M` of Example 3.
* `unrotate`: the bijection `τ`.
* `paperTranslated`: the mechanisms that the paper gives for `τ(M)`.
* `translate_eq_paperTranslated`, `example3`: the translated model is the printed one.
* `rotated_output`, `translated_output`: both models compute `X₁ ∧ X₂`.
-/

namespace CausalAbstraction.Examples.Example3

/-- The variables of Example 3. -/
inductive RVar
  | x1 | x2 | y1 | y2 | z
  deriving DecidableEq

open RVar

/-- Inputs and output are bits; the hidden variables are reals. -/
abbrev RVal : RVar → Type
  | x1 | x2 | z => Bool
  | y1 | y2 => ℝ

/-- Read a bit as the real number `0` or `1`. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

variable (θ : ℝ)

/-- **The model `M` of Example 3.** Inputs default to `0`. The hidden pair is the row vector
`(x₁, x₂)` times the rotation matrix of angle `θ`, and `Z` tests whether the un-rotated sum is
`2`. -/
noncomputable def rotatedModel : CausalModel RVal :=
  ⟨fun
    | x1 | x2 => fun _ ↦ false
    | y1 => fun v ↦ bit (v x1) * Real.cos θ + bit (v x2) * Real.sin θ
    | y2 => fun v ↦ -bit (v x1) * Real.sin θ + bit (v x2) * Real.cos θ
    | z => fun v ↦
      decide ((Real.sin θ + Real.cos θ) * v y1 + (Real.cos θ - Real.sin θ) * v y2 = 2)⟩

/-- Rotate the hidden pair of a total setting by the angle `φ` (row-vector convention): the new
pair is `(y₁ cos φ + y₂ sin φ, −y₁ sin φ + y₂ cos φ)`. Inputs and output are unchanged. -/
noncomputable def rotateHidden (φ : ℝ) (v : TotalSetting RVal) : TotalSetting RVal
  | x1 => v x1
  | x2 => v x2
  | y1 => v y1 * Real.cos φ + v y2 * Real.sin φ
  | y2 => -v y1 * Real.sin φ + v y2 * Real.cos φ
  | z => v z

/-- Rotating by `φ` and then by `−φ` gives back the setting. -/
theorem rotateHidden_neg_rotateHidden (φ : ℝ) (v : TotalSetting RVal) :
    rotateHidden (-φ) (rotateHidden φ v) = v := by
  funext X
  cases X
  · rfl
  · rfl
  · change (v y1 * Real.cos φ + v y2 * Real.sin φ) * Real.cos (-φ) +
      (-v y1 * Real.sin φ + v y2 * Real.cos φ) * Real.sin (-φ) = v y1
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination v y1 * Real.sin_sq_add_cos_sq φ
  · change -(v y1 * Real.cos φ + v y2 * Real.sin φ) * Real.sin (-φ) +
      (-v y1 * Real.sin φ + v y2 * Real.cos φ) * Real.cos (-φ) = v y2
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination v y2 * Real.sin_sq_add_cos_sq φ
  · rfl

/-- **The translation `τ` of Example 3**: rotate the hidden pair by `−θ`. Its inverse rotates by
`θ`. -/
noncomputable def unrotate : TotalSetting RVal ≃ TotalSetting RVal where
  toFun := rotateHidden (-θ)
  invFun := rotateHidden θ
  left_inv v := by
    have h := rotateHidden_neg_rotateHidden (-θ) v
    rwa [neg_neg] at h
  right_inv := rotateHidden_neg_rotateHidden θ

/-- **The translated model as printed in Example 3**: `Y₁ = x₁`, `Y₂ = x₂` (the identity matrix)
and `Z = 1[y₁ + y₂ = 2]`. -/
noncomputable def paperTranslated : CausalModel RVal :=
  ⟨fun
    | x1 | x2 => fun _ ↦ false
    | y1 => fun v ↦ bit (v x1)
    | y2 => fun v ↦ bit (v x2)
    | z => fun v ↦ decide (v y1 + v y2 = 2)⟩

/-- **Example 3.** For every angle `θ`, the bijective translation `τ(M)` of the rotated model has
exactly the mechanisms printed in the paper. -/
theorem translate_eq_paperTranslated :
    (rotatedModel θ).translate (unrotate θ) = paperTranslated := by
  ext X v
  cases X
  · rfl
  · rfl
  · change (bit (v x1) * Real.cos θ + bit (v x2) * Real.sin θ) * Real.cos (-θ) +
      (-bit (v x1) * Real.sin θ + bit (v x2) * Real.cos θ) * Real.sin (-θ) = bit (v x1)
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination bit (v x1) * Real.sin_sq_add_cos_sq θ
  · change -(bit (v x1) * Real.cos θ + bit (v x2) * Real.sin θ) * Real.sin (-θ) +
      (-bit (v x1) * Real.sin θ + bit (v x2) * Real.cos θ) * Real.cos (-θ) = bit (v x2)
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination bit (v x2) * Real.sin_sq_add_cos_sq θ
  · change decide ((Real.sin θ + Real.cos θ) *
        (v y1 * Real.cos θ + v y2 * Real.sin θ) +
      (Real.cos θ - Real.sin θ) * (-v y1 * Real.sin θ + v y2 * Real.cos θ) = 2) =
      decide (v y1 + v y2 = 2)
    congr 2
    linear_combination (v y1 + v y2) * Real.sin_sq_add_cos_sq θ

/-- **Example 3 with the paper's angle** `θ = 20° = π / 9`. -/
theorem example3 :
    (rotatedModel (Real.pi / 9)).translate (unrotate (Real.pi / 9)) = paperTranslated :=
  translate_eq_paperTranslated _

/-! ## Both models compute the conjunction -/

/-- The input intervention `X₁ := a`, `X₂ := b`. -/
def inputs (a b : Bool) : PartialSetting RVal
  | x1 => some a
  | x2 => some b
  | _ => none

/-- Two bits sum to `2` exactly when both are `1`. -/
theorem decide_bit_add_bit (a b : Bool) : decide (bit a + bit b = 2) = (a && b) := by
  cases a <;> cases b <;> norm_num [bit]

/-- In the rotated model, un-rotating the hidden pair and adding gives `x₁ + x₂`. -/
theorem unrotated_sum (a b : ℝ) :
    (Real.sin θ + Real.cos θ) * (a * Real.cos θ + b * Real.sin θ) +
      (Real.cos θ - Real.sin θ) * (-a * Real.sin θ + b * Real.cos θ) = a + b := by
  linear_combination (a + b) * Real.sin_sq_add_cos_sq θ

/-- **`Z = X₁ ∧ X₂` in the rotated model.** Every solution of `M` under the input intervention
`X₁ := a`, `X₂ := b` has `Z = a ∧ b`. -/
theorem rotated_output (a b : Bool) {v : TotalSetting RVal}
    (hv : v ∈ ((rotatedModel θ).intervene (hard (inputs a b))).solutions) :
    v z = (a && b) := by
  rw [mem_solutions_hard] at hv
  obtain ⟨hagree, heq⟩ := hv
  have ha : v x1 = a := hagree x1 a rfl
  have hb : v x2 = b := hagree x2 b rfl
  rw [heq z rfl]
  change decide ((Real.sin θ + Real.cos θ) * v y1 + (Real.cos θ - Real.sin θ) * v y2 = 2) = _
  rw [heq y1 rfl, heq y2 rfl]
  change decide ((Real.sin θ + Real.cos θ) *
      (bit (v x1) * Real.cos θ + bit (v x2) * Real.sin θ) +
    (Real.cos θ - Real.sin θ) * (-bit (v x1) * Real.sin θ + bit (v x2) * Real.cos θ) = 2) = _
  rw [unrotated_sum, ha, hb, decide_bit_add_bit]

/-- **`Z = X₁ ∧ X₂` in the translated model**, read off its printed mechanisms. -/
theorem translated_output (a b : Bool) {v : TotalSetting RVal}
    (hv : v ∈ (((rotatedModel θ).translate (unrotate θ)).intervene
      (hard (inputs a b))).solutions) :
    v z = (a && b) := by
  rw [translate_eq_paperTranslated, mem_solutions_hard] at hv
  obtain ⟨hagree, heq⟩ := hv
  rw [heq z rfl]
  change decide (v y1 + v y2 = 2) = _
  rw [heq y1 rfl, heq y2 rfl]
  change decide (bit (v x1) + bit (v x2) = 2) = _
  rw [hagree x1 a rfl, hagree x2 b rfl, decide_bit_add_bit]

/-- The forward run of the rotated model on the inputs `a, b`. -/
noncomputable def rotatedRun (a b : Bool) : TotalSetting RVal
  | x1 => a
  | x2 => b
  | y1 => bit a * Real.cos θ + bit b * Real.sin θ
  | y2 => -bit a * Real.sin θ + bit b * Real.cos θ
  | z => a && b

/-- The hypothesis of `rotated_output` is satisfiable: the forward run solves the rotated model
under every input intervention. -/
theorem rotatedRun_mem (a b : Bool) :
    rotatedRun θ a b ∈ ((rotatedModel θ).intervene (hard (inputs a b))).solutions := by
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩
  · cases X <;> cases hX <;> rfl
  · cases X
    · cases hX
    · cases hX
    · rfl
    · rfl
    · change (a && b) = decide ((Real.sin θ + Real.cos θ) *
          (bit a * Real.cos θ + bit b * Real.sin θ) +
        (Real.cos θ - Real.sin θ) * (-bit a * Real.sin θ + bit b * Real.cos θ) = 2)
      rw [unrotated_sum, decide_bit_add_bit]

/-- The hypothesis of `translated_output` is satisfiable: the run `(a, b, a, b, a ∧ b)` solves
the translated model under every input intervention. -/
theorem translatedRun_mem (a b : Bool) :
    (fun X ↦ match X with
      | x1 => a | x2 => b | y1 => bit a | y2 => bit b | z => (a && b) : TotalSetting RVal) ∈
      (((rotatedModel θ).translate (unrotate θ)).intervene (hard (inputs a b))).solutions := by
  rw [translate_eq_paperTranslated, mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩
  · cases X <;> cases hX <;> rfl
  · cases X
    · cases hX
    · cases hX
    · rfl
    · rfl
    · exact (decide_bit_add_bit a b).symm

end CausalAbstraction.Examples.Example3
