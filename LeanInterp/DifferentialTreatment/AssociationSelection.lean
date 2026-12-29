import LeanInterp.DifferentialTreatment.UniformDiscoverySampling
import LeanInterp.DifferentialTreatment.Selection
import LeanInterp.DifferentialTreatmentTest.Randomization

/-!
# Reporting the smallest of several p-values

An auditor can compute one p-value for each of `k` association measures and report the smallest. A
p-value is **valid** when it is at most `t` with probability at most `t`, for every level `t`
(`IsValidPValue`).

* **Upper bound.** If all `k` p-values are valid, the smallest is at most `t` with probability at
  most `k t` (`prob_smallest_le`). The p-values may depend on each other in any way.
* **The level is exceeded.** `k` independent p-values that each take the value `α` with probability
  `α`, and `1` otherwise, are valid (`flagPValue_isValid`). The smallest is at most `α` with
  probability `1 - (1 - α)^k` (`prob_smallest_flagPValue`). For `k = 2` this is `2 α - α²`, which is
  above `α` (`smallest_of_two_exceeds`).
* **A repair.** Make the smallest p-value the statistic of one more shuffle test: recompute it on
  every shuffle, and compare. That test is valid when the shuffles leave the law of the data
  unchanged (`smallest_as_statistic_valid`). For association measures the data are the counts of
  both models, so this is the full null of `AssociationValidity.lean`. The registered null is a
  statement about the excess alone, and it does not make the p-values of the other measures valid
  (`registeredNull_not_sufficient` in `AssociationNullFamily.lean`).

The upper bound is the union bound (Bonferroni). The repair is the single-step minP adjustment of
Westfall and Young 1993.

## Main declarations

* `IsValidPValue`, `prob_smallest_le`.
* `flagDist`, `flagPValue`, `flagPValue_isValid`, `prob_smallest_flagPValue`,
  `smallest_of_two_exceeds`.
* `smallest_as_statistic_valid`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (FinDist LawInvariant exactPValue)

/-- `p` is a **valid p-value** under the law `P`: for every level `t ≥ 0`, it is at most `t` with
probability at most `t`. -/
def IsValidPValue {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (p : Ω → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → P.probOf (fun ω => p ω ≤ t) ≤ t

variable {Ω : Type*} [Fintype Ω] {k : ℕ}

/-- **The smallest of `k` valid p-values is at most `t` with probability at most `k t`.** The choice
of the measure may depend on the data, and the p-values may depend on each other. -/
theorem prob_smallest_le [NeZero k] {P : FinDist Ω} {p : Fin k → Ω → ℝ}
    (valid : ∀ j, IsValidPValue P (p j)) {t : ℝ} (nonneg : 0 ≤ t) :
    P.probOf (fun ω => univ.inf' univ_nonempty (fun j => p j ω) ≤ t) ≤ k * t := by
  have cover : ∀ ω, univ.inf' univ_nonempty (fun j => p j ω) ≤ t → ∃ j ∈ univ, p j ω ≤ t :=
    fun ω small => (inf'_le_iff _).1 small
  calc P.probOf (fun ω => univ.inf' univ_nonempty (fun j => p j ω) ≤ t)
      ≤ ∑ j, P.probOf fun ω => p j ω ≤ t :=
        UniformDiscovery.probOf_le_sum P.nonneg univ (fun j ω => p j ω ≤ t) cover
    _ ≤ ∑ _j : Fin k, t := sum_le_sum fun j _ => valid j t nonneg
    _ = k * t := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Independent p-values -/

variable {α : ℝ}

/-- The law of `k` independent flags, each raised with probability `α`, as a distribution on a
finite sample space. It is `flagLaw`. -/
def flagDist (h0 : 0 ≤ α) (h1 : α ≤ 1) (k : ℕ) : FinDist (Fin k → Bool) where
  prob := flagLaw α k
  nonneg := (iidLaw_isProbabilityVector (coin_isProbabilityVector h0 h1) k).1
  sum_eq_one := (iidLaw_isProbabilityVector (coin_isProbabilityVector h0 h1) k).2

/-- The **p-value of flag `j`**: `α` when the flag is raised and `1` otherwise. The flags are
independent, so these p-values are too. -/
noncomputable def flagPValue (α : ℝ) (j : Fin k) (ω : Fin k → Bool) : ℝ := if ω j then α else 1

/-- **Each flag p-value is valid.** -/
theorem flagPValue_isValid (h0 : 0 ≤ α) (h1 : α ≤ 1) (j : Fin k) :
    IsValidPValue (flagDist h0 h1 k) (flagPValue α j) := by
  intro t nonneg
  rcases le_or_gt 1 t with high | below
  · exact ((flagDist h0 h1 k).expect_le_of_le fun ω => by split_ifs <;> norm_num).trans high
  rcases le_or_gt α t with middle | low
  · have event : ∀ ω : Fin k → Bool, flagPValue α j ω ≤ t ↔ ω j = true := fun ω => by
      cases hω : ω j <;> simp [flagPValue, hω, middle, below]
    simp only [FinDist.probOf, event]
    exact (prob_flag_axis j).trans_le middle
  · have never : ∀ ω : Fin k → Bool, ¬ flagPValue α j ω ≤ t := fun ω => by
      cases hω : ω j <;> simp [flagPValue, hω, low, below]
    simp only [FinDist.probOf, never, ite_false]
    exact ((flagDist h0 h1 k).expect_const 0).trans_le nonneg

/-- **The smallest of `k` independent flag p-values** is at most `α` with probability
`1 - (1 - α)^k`. -/
theorem prob_smallest_flagPValue [NeZero k] (h0 : 0 ≤ α) (h1 : α < 1) :
    (flagDist h0 h1.le k).probOf
      (fun ω => univ.inf' univ_nonempty (fun j => flagPValue α j ω) ≤ α) = 1 - (1 - α) ^ k := by
  have event : ∀ ω : Fin k → Bool,
      univ.inf' univ_nonempty (fun j => flagPValue α j ω) ≤ α ↔ ∃ j, ω j = true := fun ω => by
    rw [inf'_le_iff]
    refine exists_congr fun j => ?_
    cases hω : ω j <;> simp [flagPValue, hω, h1]
  simp only [FinDist.probOf, event]
  exact prob_some_flag k

/-- **Counterexample: two valid p-values, the smaller of which is not valid.** With two independent
flag p-values, the smaller is at most `α` with probability `2 α - α²`, which is above `α`. It stays
below the bound `2 α`. -/
theorem smallest_of_two_exceeds (h0 : 0 < α) (h1 : α < 1) :
    (∀ j : Fin 2, IsValidPValue (flagDist h0.le h1.le 2) (flagPValue α j)) ∧
      (flagDist h0.le h1.le 2).probOf
        (fun ω => univ.inf' univ_nonempty (fun j => flagPValue α j ω) ≤ α) = 2 * α - α ^ 2 ∧
      α < 2 * α - α ^ 2 := by
  refine ⟨flagPValue_isValid h0.le h1.le, ?_, ?_⟩
  · rw [prob_smallest_flagPValue h0.le h1]
    ring
  · have gain := familywise_gt h0 h1 le_rfl
    linarith [show (1 - α) ^ 2 = 1 - 2 * α + α ^ 2 by ring]

/-! ### The smallest p-value as a statistic -/

/-- **The repair.** Take `k` statistics of the data and the shuffle p-value of each. Use the
smallest of these p-values as the statistic of a shuffle test, where a smaller value counts as more
extreme. The p-value of that test is valid whenever the shuffles leave the law of the data
unchanged. Here the data are everything that the `k` statistics read. For the association measures
these are the counts of both models, so the hypothesis is the full null. The order dual `ᵒᵈ` turns
"smaller" into "larger". -/
theorem smallest_as_statistic_valid {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
    [NeZero k] {P : FinDist Ω} {data : Ω → Y} (null : LawInvariant Γ P data)
    {β : Type*} [LinearOrder β] (T : Fin k → Y → β) :
    IsValidPValue P fun ω => exactPValue Γ
      (fun y => OrderDual.toDual (univ.inf' univ_nonempty fun j => exactPValue Γ (T j) y))
      (data ω) := fun _ nonneg =>
  DifferentialTreatmentTest.exact_valid_of_lawInvariant Γ P data null _ nonneg

end LeanInterp.DifferentialTreatment
