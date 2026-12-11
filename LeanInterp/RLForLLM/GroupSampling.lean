import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Expectation over a group of independent samples

GRPO draws a **group** of `G` responses `y₀, …, y_{G-1}` independently from the policy `π`. We
model the group as a function `ys : Fin G → Y`. Its probability is the product `∏ₖ π(ys k)`.
The **group expectation** of a function `f` of the whole group is the weighted sum
`∑_{ys} (∏ₖ π(ys k)) f(ys)`.

Independence gives two rules, proved here with Mathlib's `Finset.prod_univ_sum`.

* A function of one coordinate has the ordinary expectation: `E[F(yᵢ)] = ∑_y π(y) F(y)`.
* A product of functions of two different coordinates factors: `E[F(yᵢ) H(yⱼ)] = E[F] E[H]` for
  `i ≠ j`.

Main declarations:

* `groupExpectation`.
* `groupExpectation_coord`, `groupExpectation_pair`.
* `groupExpectation_add`, `groupExpectation_const_mul`, `groupExpectation_sum`: linearity.
-/

open Finset

namespace LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y] {G : ℕ}

/-- **Expectation over a group of `G` independent samples from `π`.** The group `ys` has weight
`∏ₖ π(ys k)`. -/
def groupExpectation (π : Y → ℝ) (f : (Fin G → Y) → ℝ) : ℝ :=
  ∑ ys : Fin G → Y, (∏ k, π (ys k)) * f ys

/-- The expectation of a product over coordinates factors coordinate by coordinate. This is
independence. -/
theorem groupExpectation_prod (π : Y → ℝ) (c : Fin G → Y → ℝ) :
    groupExpectation π (fun ys => ∏ k, c k (ys k)) = ∏ k, ∑ y, π y * c k y := by
  unfold groupExpectation
  have : ∀ ys : Fin G → Y, (∏ k, π (ys k)) * ∏ k, c k (ys k) = ∏ k, π (ys k) * c k (ys k) :=
    fun ys => (prod_mul_distrib).symm
  simp only [this]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => (univ : Finset Y))
    (fun k y => π y * c k y)]

variable {π : Y → ℝ}

/-- **One coordinate has the ordinary expectation**: `E[F(yᵢ)] = ∑_y π(y) F(y)`, when `π`
has total mass `1`. -/
theorem groupExpectation_coord (hπ : ∑ y, π y = 1) (i : Fin G) (F : Y → ℝ) :
    groupExpectation π (fun ys => F (ys i)) = ∑ y, π y * F y := by
  have prod_eq : ∀ ys : Fin G → Y,
      F (ys i) = ∏ k, (if k = i then F (ys k) else 1) := fun ys => by simp
  have := groupExpectation_prod (G := G) π (fun k y => if k = i then F y else 1)
  simp only [← prod_eq] at this
  rw [this, prod_eq_single i]
  · simp
  · intro k _ hk
    simp [hk, hπ]
  · simp

/-- **Two different coordinates are independent**: for `i ≠ j`,
`E[F(yᵢ) H(yⱼ)] = (∑_y π(y) F(y)) (∑_y π(y) H(y))`, when `π` has total mass `1`. -/
theorem groupExpectation_pair (hπ : ∑ y, π y = 1) {i j : Fin G} (hij : i ≠ j) (F H : Y → ℝ) :
    groupExpectation π (fun ys => F (ys i) * H (ys j))
      = (∑ y, π y * F y) * ∑ y, π y * H y := by
  let c : Fin G → Y → ℝ := fun k y => if k = i then F y else if k = j then H y else 1
  have prod_eq : ∀ ys : Fin G → Y, F (ys i) * H (ys j) = ∏ k, c k (ys k) := fun ys => by
    rw [prod_eq_mul i j hij]
    · simp [c, hij.symm]
    · intro k _ hk
      simp [c, hk.1, hk.2]
    · simp
    · simp
  have := groupExpectation_prod (G := G) π c
  simp only [← prod_eq] at this
  rw [this, prod_eq_mul i j hij]
  · simp [c, hij.symm]
  · intro k _ hk
    simp [c, hk.1, hk.2, hπ]
  · simp
  · simp

/-- The group expectation is additive. -/
theorem groupExpectation_add (f g : (Fin G → Y) → ℝ) :
    groupExpectation π (fun ys => f ys + g ys)
      = groupExpectation π f + groupExpectation π g := by
  simp only [groupExpectation, mul_add, sum_add_distrib]

/-- Constants factor out of the group expectation. -/
theorem groupExpectation_const_mul (a : ℝ) (f : (Fin G → Y) → ℝ) :
    groupExpectation π (fun ys => a * f ys) = a * groupExpectation π f := by
  simp only [groupExpectation, mul_sum]
  exact sum_congr rfl fun ys _ => mul_left_comm _ _ _

/-- The group expectation commutes with finite sums. -/
theorem groupExpectation_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin G → Y) → ℝ) :
    groupExpectation π (fun ys => ∑ i ∈ s, f i ys) = ∑ i ∈ s, groupExpectation π (f i) := by
  simp only [groupExpectation, mul_sum]
  exact sum_comm

end LeanInterp.RLForLLM
