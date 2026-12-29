import Mathlib

/-!
# Distributions on a finite sample space

Section 4.1 of the paper tests a null hypothesis about how the audit data is distributed. We
work on a finite sample space `Ω`. A distribution is a nonnegative weight on each outcome,
summing to one. The data is a map `f : Ω → Y` into some space `Y` of data sets.

A finite group `Γ` of relabellings acts on `Y`. The null hypothesis of a randomization test says
that relabelling the data does not change its law. We state this as: every expectation is the
same before and after relabelling.

## Main declarations

* `FinDist`: a probability distribution on a finite type.
* `FinDist.expect`, `FinDist.probOf`: expectation and probability of an event.
* `InvariantFor`: one expectation is unchanged by every relabelling.
* `LawInvariant`: the law of the data is unchanged by every relabelling (the null hypothesis).
* `FinDist.uniform`, `lawInvariant_uniform_orbit`: data built by a uniformly random relabelling
  of a fixed data set always satisfies the null. This is the sanity instance.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-- A **probability distribution on a finite sample space** `Ω`: a nonnegative weight on each
outcome, with total weight one. -/
structure FinDist (Ω : Type*) [Fintype Ω] where
  /-- The probability of each outcome. -/
  prob : Ω → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ ω, 0 ≤ prob ω
  /-- Probabilities sum to one. -/
  sum_eq_one : ∑ ω, prob ω = 1

namespace FinDist

variable {Ω : Type*} [Fintype Ω]

/-- The **expected value** of a real quantity `h` under `P`: the sum `∑ P(ω) h(ω)`. -/
def expect (P : FinDist Ω) (h : Ω → ℝ) : ℝ := ∑ ω, P.prob ω * h ω

/-- The **probability of an event** `E` under `P`: the expectation of its indicator. -/
def probOf (P : FinDist Ω) (E : Ω → Prop) [DecidablePred E] : ℝ :=
  P.expect fun ω => if E ω then 1 else 0

/-- Expectation is monotone: a pointwise smaller quantity has a smaller expectation. -/
theorem expect_mono (P : FinDist Ω) {h₁ h₂ : Ω → ℝ} (h : ∀ ω, h₁ ω ≤ h₂ ω) :
    P.expect h₁ ≤ P.expect h₂ :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

/-- The expectation of a constant is that constant. -/
theorem expect_const (P : FinDist Ω) (a : ℝ) : P.expect (fun _ => a) = a := by
  simp only [expect, ← sum_mul, P.sum_eq_one, one_mul]

/-- A quantity bounded by `a` everywhere has expectation at most `a`. -/
theorem expect_le_of_le (P : FinDist Ω) {h : Ω → ℝ} {a : ℝ} (hle : ∀ ω, h ω ≤ a) :
    P.expect h ≤ a :=
  (P.expect_mono hle).trans_eq (P.expect_const a)

/-- If `h` is at most `a` on every outcome that can occur, then so is its expectation. -/
theorem expect_le_of_possible (P : FinDist Ω) {h : Ω → ℝ} {a : ℝ}
    (hle : ∀ ω, 0 < P.prob ω → h ω ≤ a) : P.expect h ≤ a := by
  refine (sum_le_sum fun ω _ => ?_).trans_eq (P.expect_const a)
  rcases (P.nonneg ω).eq_or_lt with never | possible
  · rw [← never, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hle ω possible) possible.le

/-- A sample space that carries a distribution has an element. -/
theorem nonempty (P : FinDist Ω) : Nonempty Ω := by
  by_contra none
  rw [not_nonempty_iff] at none
  simpa using P.sum_eq_one

/-- Expectation commutes with a finite sum of quantities. -/
theorem expect_sum (P : FinDist Ω) {ι : Type*} (s : Finset ι) (h : ι → Ω → ℝ) :
    P.expect (fun ω => ∑ k ∈ s, h k ω) = ∑ k ∈ s, P.expect (h k) := by
  simp only [expect, mul_sum]
  exact sum_comm

/-- Expectation commutes with multiplication by a constant. -/
theorem expect_const_mul (P : FinDist Ω) (c : ℝ) (h : Ω → ℝ) :
    P.expect (fun ω => c * h ω) = c * P.expect h := by
  simp only [expect, mul_sum]
  exact sum_congr rfl fun ω _ => by ring

/-- The expectation of a sum of two quantities is the sum of their expectations. -/
theorem expect_add (P : FinDist Ω) (h₁ h₂ : Ω → ℝ) :
    P.expect (fun ω => h₁ ω + h₂ ω) = P.expect h₁ + P.expect h₂ := by
  simp only [expect, mul_add, sum_add_distrib]

/-- A larger event has a larger probability. -/
theorem probOf_mono (P : FinDist Ω) {E F : Ω → Prop} [DecidablePred E] [DecidablePred F]
    (hEF : ∀ ω, E ω → F ω) : P.probOf E ≤ P.probOf F := by
  refine P.expect_mono fun ω => ?_
  by_cases hF : F ω
  · simp only [hF, ↓reduceIte]
    split_ifs <;> norm_num
  · have hE : ¬ E ω := fun h => hF (hEF ω h)
    simp only [hE, hF, ↓reduceIte, le_refl]

/-- The **point mass** at one outcome: that outcome has probability one. -/
def pointMass [DecidableEq Ω] (ω₀ : Ω) : FinDist Ω where
  prob ω := if ω = ω₀ then 1 else 0
  nonneg ω := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Under a point mass the expectation is the value at that point. -/
theorem expect_pointMass [DecidableEq Ω] (ω₀ : Ω) (h : Ω → ℝ) :
    (pointMass ω₀).expect h = h ω₀ := by
  simp [expect, pointMass]

/-- The **uniform distribution** on a nonempty finite type. -/
noncomputable def uniform [Nonempty Ω] : FinDist Ω where
  prob _ := 1 / Fintype.card Ω
  nonneg _ := by positivity
  sum_eq_one := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- Under the uniform distribution the expectation is the plain average. -/
theorem expect_uniform [Nonempty Ω] (h : Ω → ℝ) :
    (uniform : FinDist Ω).expect h = (∑ ω, h ω) / Fintype.card Ω := by
  simp only [expect, uniform, sum_div]
  exact sum_congr rfl fun ω _ => by ring

end FinDist

section Invariance

variable (Γ : Type*) [Group Γ] {Y : Type*} [MulAction Γ Y]
variable {Ω : Type*} [Fintype Ω]

/-- The expectation of `h` evaluated on the data `f` does not change when the data is relabelled
by any `γ ∈ Γ`. This is the one consequence of the null hypothesis that each validity proof
needs. -/
def InvariantFor (P : FinDist Ω) (f : Ω → Y) (h : Y → ℝ) : Prop :=
  ∀ γ : Γ, P.expect (fun ω => h (γ • f ω)) = P.expect (fun ω => h (f ω))

/-- **The null hypothesis of a randomization test**: the law of the data `f` is unchanged by
every relabelling `γ ∈ Γ`. On a finite sample space this says every expectation is unchanged.
In Section 4.1 the relabellings shuffle candidate labels within each instruction, and the
paper's `H0` says these labels are exchangeable. -/
def LawInvariant (P : FinDist Ω) (f : Ω → Y) : Prop :=
  ∀ h : Y → ℝ, InvariantFor Γ P f h

/-- **Sanity instance for `LawInvariant`.** Draw a relabelling uniformly at random and apply it
to a fixed data set `y₀`. Whatever `y₀` is, even one with a strong group effect, the resulting
data satisfies the null: random assignment of labels makes them exchangeable. -/
theorem lawInvariant_uniform_orbit [Fintype Γ] (y₀ : Y) :
    LawInvariant Γ (FinDist.uniform : FinDist Γ) (fun ω => ω • y₀) := by
  intro h γ
  simp only [FinDist.expect_uniform, smul_smul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun _ => rfl

end Invariance

end LeanInterp.DifferentialTreatmentTest
