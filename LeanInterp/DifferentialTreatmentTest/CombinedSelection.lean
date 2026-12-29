import LeanInterp.DifferentialTreatmentTest.CombinedUnadjusted

/-!
# Choosing the combination after a comparison on the same audits

Two tests can be combined in several ways: either one alone, both on the same group (the draft's
combined rule, its Eq. 7), both on the same group and behavior, and others. Suppose the combination
is chosen after a comparison on the same audits that are then reported. This file says what such a
choice does to the false alarm rate.

There are `k` candidate combinations. A rule `choose` reads the data and picks one of them. It may
read the results of every audit, and it may use any criterion. We look at one of the audits and
bound the chance that its chosen p-value is at most `a`. One outcome `ω` holds the data of all
audits. So `p i ω` is the p-value of combination `i` in the audit that we look at.

* **At most `k a`** (`prob_selected_le`), when each of the `k` p-values is valid. This is the union
  bound.
* **Above `a` in general** (`selected_exceeds`). Take `k` independent p-values, each at most `a`
  with probability exactly `a`. The choice of the smallest gives the chance `1 - (1 - a)^k`.
* **At most `2 a` when no candidate p-value is below both tests** (`prob_selected_le_two_mul`).
  Suppose both tests are valid, and every candidate p-value is at least the smaller of their two
  p-values. Then the number `k` does not matter. Each test alone, Eq. 7 and its version for one
  behavior meet this condition. If the choice is between the two tests, the chance can be `2 a - a²`
  (`smallest_of_two_exceeds` in `AssociationSelection.lean`).
* **At most `a` when no candidate p-value is below a valid one** (`selected_isValid_of_le`). For
  instance, compare only the test with a reference and Eq. 7. The p-value of Eq. 7 is never below
  that of the test with a reference (`max_smallest_le_combined`).

Suppose only the null of the test with a reference holds. Then the p-value of the test on the target
alone need not be valid. So the bound `k a` does not apply when that test is a candidate. The bound
`2 a` does not apply either, because it needs both tests to be valid. In `sharedBias_example` (in
`CombinedAuditExamples.lean`) its p-value is `2/2^m`, for `m` instructions. So it rejects with
probability one as soon as `2/2^m ≤ a`.

**Two repairs.**

* Choose the combination on some audits and report it on **others** (`selected_separate_isValid`).
  The level is then `a`.
* Use the smallest candidate p-value as the statistic of one more shuffle test
  (`selected_recalibrated_isValid`). This needs a stronger null: shuffling must keep the joint law
  of all data that the candidates read. For candidates that are shuffle p-values of single
  statistics this is `smallest_as_statistic_valid` in `AssociationSelection.lean`.

## Main declarations

* `prob_selected_le`, `selected_exceeds`, `selected_isValid_of_le`, `prob_selected_le_two_mul`.
* `selected_separate_isValid`, `selected_recalibrated_isValid`.
* `selected_sanity`, `selected_separate_sanity`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset
open DifferentialTreatment (IsValidPValue flagDist flagPValue flagPValue_isValid
  prob_smallest_flagPValue familywise_gt prob_flag_axis)

variable {Ω : Type*} [Fintype Ω] {P : FinDist Ω} {k : ℕ}

/-! ### Bounds for a choice on the same data -/

/-- **A choice among `k` combinations costs at most a factor `k`.** Let each of the `k` p-values be
valid. The rule `choose` may read all the data. Then the chosen p-value is at most `a` with
probability at most `k a`. -/
theorem prob_selected_le {p : Fin k → Ω → ℝ} (valid : ∀ i, IsValidPValue P (p i))
    (choose : Ω → Fin k) {a : ℝ} (nonneg : 0 ≤ a) :
    P.probOf (fun ω => p (choose ω) ω ≤ a) ≤ k * a := by
  -- a law has at least one outcome, so there is at least one candidate
  have : Nonempty (Fin k) := P.nonempty.map choose
  refine (P.probOf_mono fun ω small => ?_).trans
    ((prob_exists_le valid nonneg).trans_eq (by rw [Fintype.card_fin]))
  exact ⟨choose ω, small⟩

/-- **Counterexample: the choice breaks the level.** Let `k ≥ 2` and `0 < α < 1`. Toss `k`
independent coins that show heads with probability `α`. The p-value `i` is `α` on heads and `1` on
tails (`flagPValue`). Each p-value is valid. Some rule `choose` gives a p-value at most `α` with
probability `1 - (1 - α)^k`, which is above `α`. In the proof the rule takes the smallest p-value.
-/
theorem selected_exceeds {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (two : 2 ≤ k) :
    (∀ i : Fin k, IsValidPValue (flagDist h0.le h1.le k) (flagPValue α i)) ∧
      (∃ choose : (Fin k → Bool) → Fin k, (flagDist h0.le h1.le k).probOf
        (fun ω => flagPValue α (choose ω) ω ≤ α) = 1 - (1 - α) ^ k) ∧
      α < 1 - (1 - α) ^ k := by
  have : NeZero k := ⟨by omega⟩
  have smallest : ∀ ω : Fin k → Bool, ∃ i, univ.inf' univ_nonempty (fun j => flagPValue α j ω) =
      flagPValue α i ω := fun ω =>
    let ⟨i, _, attained⟩ := exists_mem_eq_inf' univ_nonempty fun j => flagPValue α j ω
    ⟨i, attained⟩
  choose choose attained using smallest
  refine ⟨flagPValue_isValid h0.le h1.le, ⟨choose, ?_⟩, familywise_gt h0 h1 two⟩
  rw [← prob_smallest_flagPValue h0.le h1]
  simp only [FinDist.probOf, attained]

/-- **No cost when every candidate is at least a valid p-value.** If `q` is valid and no candidate
p-value is ever below `q`, the chosen p-value is valid, for every number of candidates and every
rule. -/
theorem selected_isValid_of_le {p : Fin k → Ω → ℝ} {q : Ω → ℝ} (valid : IsValidPValue P q)
    (above : ∀ i ω, q ω ≤ p i ω) (choose : Ω → Fin k) :
    IsValidPValue P fun ω => p (choose ω) ω :=
  isValidPValue_of_le valid fun ω => above (choose ω) ω

/-- **At most a factor two when no candidate p-value is below both tests.** Let the p-values `q` and
`q'` of two tests be valid. Suppose every candidate p-value is at least the smaller of the two. Then
the chosen p-value is at most `a` with probability at most `2 a`, for every number of candidates. -/
theorem prob_selected_le_two_mul {p : Fin k → Ω → ℝ} {q q' : Ω → ℝ} (valid : IsValidPValue P q)
    (valid' : IsValidPValue P q') (above : ∀ i ω, min (q ω) (q' ω) ≤ p i ω) (choose : Ω → Fin k)
    {a : ℝ} (nonneg : 0 ≤ a) : P.probOf (fun ω => p (choose ω) ω ≤ a) ≤ 2 * a := by
  refine (P.probOf_le_add (F := fun ω => q ω ≤ a) (H := fun ω => q' ω ≤ a) fun ω small => ?_).trans
    (by linarith [valid a nonneg, valid' a nonneg])
  exact min_le_iff.1 ((above _ ω).trans small)

/-- **Eq. 7 meets the condition of `prob_selected_le_two_mul`.** The combined p-value is at least
the smaller of the p-values of the two tests. -/
theorem min_smallest_le_combined {G : Type*} [Fintype G] [Nonempty G] (pRef pAbs : G → ℝ) :
    min (smallestPValue pRef) (smallestPValue pAbs) ≤ combinedPValue pRef pAbs :=
  min_le_max.trans (max_smallest_le_combined pRef pAbs)

/-- **A choice among the first test, the second test and Eq. 7.** When both tests are valid, the
chosen p-value is at most `a` with probability at most `2 a`. -/
theorem prob_selected_tests_or_combined_le {G : Type*} [Fintype G] [Nonempty G]
    {pRef pAbs : Ω → G → ℝ} (validRef : IsValidPValue P fun ω => smallestPValue (pRef ω))
    (validAbs : IsValidPValue P fun ω => smallestPValue (pAbs ω)) (choose : Ω → Fin 3) {a : ℝ}
    (nonneg : 0 ≤ a) :
    P.probOf (fun ω => (![smallestPValue (pRef ω), smallestPValue (pAbs ω),
      combinedPValue (pRef ω) (pAbs ω)] : Fin 3 → ℝ) (choose ω) ≤ a) ≤ 2 * a :=
  prob_selected_le_two_mul (p := fun i ω => (![smallestPValue (pRef ω), smallestPValue (pAbs ω),
      combinedPValue (pRef ω) (pAbs ω)] : Fin 3 → ℝ) i) validRef validAbs
    (fun i ω => by
      fin_cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
      · exact min_smallest_le_combined _ _) choose nonneg

/-! ### Two repairs -/

/-- **Choose on some audits, report on others.** The first stage draws the audits `s` that the
choice reads. The second stage draws the new audit, whose law `κ s` may depend on `s`. Suppose that
every candidate p-value of the new audit is valid, whatever `s` is. Then the chosen p-value is
valid. -/
theorem selected_separate_isValid {A B : Type*} [Fintype A] [Fintype B] (P₀ : FinDist A)
    (κ : A → FinDist B) {p : Fin k → B → ℝ} (valid : ∀ s i, IsValidPValue (κ s) (p i))
    (choose : A → Fin k) :
    IsValidPValue (P₀.compose κ) fun ω => p (choose ω.1) ω.2 := by
  intro t nonneg
  rw [FinDist.probOf, FinDist.expect_compose]
  exact P₀.expect_le_of_le fun s => valid s (choose s) t nonneg

/-- **The smallest candidate p-value as a statistic.** Each candidate `p i` is a function of the
data `y`. Take the smallest candidate, recompute it on every shuffle, and compare. The p-value of
this test is valid when the shuffles keep the law of all the data that the candidates read. For
Eq. 7 the data are those of both tests, so this null is stronger than the null of either test. The
order dual `ᵒᵈ` turns "smaller" into "larger". -/
theorem selected_recalibrated_isValid {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
    [NeZero k] {data : Ω → Y} (null : LawInvariant Γ P data) (p : Fin k → Y → ℝ) :
    IsValidPValue P fun ω => exactPValue Γ
      (fun y => OrderDual.toDual (univ.inf' univ_nonempty fun i => p i y)) (data ω) :=
  fun _ nonneg => exact_valid_of_lawInvariant Γ P data null _ nonneg

/-- **Sanity check.** The hypotheses of the bounds hold in a case that is not trivial. Two
independent tests at level `1/20` are valid. Some rule `choose` rejects with probability `39/400`.
This is above `1/20` and below the bound `1/10`. -/
theorem selected_sanity :
    let P := flagDist (α := 1 / 20) (by norm_num) (by norm_num) 2
    (∀ i : Fin 2, IsValidPValue P (flagPValue (1 / 20) i)) ∧
      ∃ choose : (Fin 2 → Bool) → Fin 2,
        P.probOf (fun ω => flagPValue (1 / 20) (choose ω) ω ≤ 1 / 20) = 39 / 400 := by
  obtain ⟨valid, ⟨choose, chance⟩, -⟩ :=
    selected_exceeds (k := 2) (α := 1 / 20) (by norm_num) (by norm_num) le_rfl
  exact ⟨valid, choose, chance.trans (by norm_num)⟩

/-- **Sanity check for separate audits.** Take the two tests of `selected_sanity`. Choose on one
draw and report the chosen test on a new, independent draw. For every rule `choose`, the chance of a
rejection is `1/20`, which is the level. -/
theorem selected_separate_sanity (choose : (Fin 2 → Bool) → Fin 2) :
    let P := flagDist (α := 1 / 20) (by norm_num) (by norm_num) 2
    (P.compose fun _ => P).probOf (fun ω => flagPValue (1 / 20) (choose ω.1) ω.2 ≤ 1 / 20) =
      1 / 20 := by
  intro P
  have each : ∀ i : Fin 2, P.probOf (fun ω => flagPValue (1 / 20) i ω ≤ 1 / 20) = 1 / 20 :=
    fun i => by
      have event : ∀ ω : Fin 2 → Bool, flagPValue (1 / 20) i ω ≤ 1 / 20 ↔ ω i = true := fun ω => by
        cases hω : ω i <;> norm_num [flagPValue, hω]
      simp only [FinDist.probOf, event]
      exact prob_flag_axis i
  rw [FinDist.probOf, FinDist.expect_compose]
  exact (congrArg P.expect (funext fun s => each (choose s))).trans (P.expect_const (1 / 20))

end LeanInterp.DifferentialTreatmentTest
