import LeanInterp.DifferentialTreatmentTest.Combined
import LeanInterp.DifferentialTreatmentTest.WrongGroupBound

/-!
# The combined test with unadjusted p-values, and with a different null for each group

The draft's combined rule (its Eq. 7) takes a smallest p-value twice. It takes the smallest over the
behaviors of a group, and then the smallest over the groups. `Combined.lean` proves that this is
harmless when the p-values of a test are adjusted for all pairs of a group and a behavior. Here we
study two cases outside that theorem.

**Unadjusted p-values.** A p-value is **unadjusted** when it is valid for its own pair and ignores
that other pairs were tested. Let there be `N` groups and `K` behaviors.

* **Upper bound** (`combined_unadjusted_le`). For each group, let the p-values of one of the two
  tests be valid, pair by pair. Then `P(p_both ≤ a) ≤ N K a`. This is the union bound.
* **The level is exceeded** (`combined_raw_exceeds`). Take `N K` independent p-values that are each
  at most `a` with probability `a`. If both tests report them, `P(p_both ≤ a) = 1 - (1 - a)^(N K)`.
  This is above `a` as soon as there are two pairs. The same happens when only the null of the first
  test holds and the second test flags every group. With `K = 1` this is the minimum over the
  groups. With `N = 1` it is the minimum over the behaviors of one group.
* **Two repairs.** Multiply `p_both` by `N K` (`bonferroni_isValid`). Or compare every pair with the
  shuffled maxima, as we read the draft (`combinedExact_isValid`). The second repair also uses the
  dependence between the pairs.

**A different null for each group.** Suppose every group satisfies the null of at least one test,
and neither null holds for all groups together. Then the validity theorems of `Combined.lean` do not
apply. If each test controls the chance of flagging one of its own null groups at `a`, the combined
test rejects with probability at most `2 a` (`combined_mixedNulls_le`). In an example with p-values
chosen by hand it rejects with probability `2 a - a²`, which is above `a`
(`combined_mixedNulls_exceeds`). So `p_both` is valid when no group stands out against the
reference, and it is valid when no group stands out in the target. When all we know is that no group
stands out in both, we have no proof that it is valid. It is open whether the chance of a rejection
can be above `a` for the shuffle p-values of an audit.

**A different null for each behavior.** Eq. 7 takes `p^ref_U` and `p^abs_U` from any behaviors of
the group. So it can reject because the first test rejects on one behavior and the second on
another. In `differentBehaviors_exceeds` (in `CombinedAuditExamples.lean`) each behavior satisfies
the null of one test. With at least three instructions `m`, Eq. 7 rejects there with probability one
at the level `2/2^m`. The rule that asks for the same behavior in both tests rejects with
probability at most `2 a` in such a case (`sameBehavior_axisNulls_le`).

## Main declarations

* `prob_exists_le`, `combined_unadjusted_le`, `bonferroni_isValid`.
* `rawPValue`, `prob_combined_raw`, `combined_raw_exceeds`.
* `combined_mixedNulls_le`, `combined_mixedNulls_exceeds`, `sameBehavior_axisNulls_le`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset
open DifferentialTreatment (IsValidPValue flagDist flagPValue flagPValue_isValid prob_smallest_le
  prob_smallest_flagPValue familywise_gt)

/-! ### Upper bound and Bonferroni repair -/

section Upper

variable {Ω : Type*} [Fintype Ω] {P : FinDist Ω}

/-- **Union bound for valid p-values.** Some p-value of a finite family is at most `t` with
probability at most `t` times the size of the family. This is `prob_smallest_le` for any index type.
-/
theorem prob_exists_le {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → Ω → ℝ}
    (valid : ∀ i, IsValidPValue P (p i)) {t : ℝ} (nonneg : 0 ≤ t)
    [DecidablePred fun ω => ∃ i, p i ω ≤ t] :
    P.probOf (fun ω => ∃ i, p i ω ≤ t) ≤ Fintype.card ι * t := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin ι
  refine (P.probOf_mono fun ω ⟨i, small⟩ => ?_).trans
    (prob_smallest_le (p := fun k => p (e.symm k)) (fun k => valid (e.symm k)) nonneg)
  exact (inf'_le_iff _).2 ⟨e i, mem_univ _, by simpa using small⟩

variable {G J : Type*} [Fintype G] [Nonempty G] [Fintype J] [Nonempty J]

/-- **Unadjusted p-values cost a factor `N K`.** For every group, let all p-values of one test be
valid, pair by pair. The valid test may change from group to group. Then the combined p-value of
Eq. 7 is at most `a` with probability at most `N K a`, for `N` groups and `K` behaviors. -/
theorem combined_unadjusted_le {pRef pAbs : Ω → G × J → ℝ}
    (valid : ∀ U, (∀ j, IsValidPValue P fun ω => pRef ω (U, j)) ∨
      ∀ j, IsValidPValue P fun ω => pAbs ω (U, j)) {a : ℝ} (nonneg : 0 ≤ a) :
    P.probOf (fun ω => combinedPValue (groupPValue (pRef ω)) (groupPValue (pAbs ω)) ≤ a) ≤
      Fintype.card G * Fintype.card J * a := by
  classical
  -- for each group keep the test whose p-values are valid
  let kept : G × J → Ω → ℝ := fun h ω =>
    if ∀ j, IsValidPValue P fun ω => pRef ω (h.1, j) then pRef ω h else pAbs ω h
  have keptValid : ∀ h, IsValidPValue P (kept h) := by
    rintro ⟨U, j⟩
    by_cases first : ∀ j, IsValidPValue P fun ω => pRef ω (U, j)
    · simp only [kept, first, implies_true, ↓reduceIte]
    · simpa only [kept, first, ↓reduceIte] using (valid U).resolve_left first j
  refine (P.probOf_mono fun ω rejects => ?_).trans
    ((prob_exists_le keptValid nonneg).trans_eq (by rw [Fintype.card_prod]; push_cast; ring))
  obtain ⟨U, small, small'⟩ := combinedPValue_le_iff.1 rejects
  by_cases first : ∀ j, IsValidPValue P fun ω => pRef ω (U, j)
  · obtain ⟨j, hj⟩ := groupPValue_le_iff.1 small
    exact ⟨(U, j), by simpa only [kept, first, implies_true, ↓reduceIte] using hj⟩
  · obtain ⟨j, hj⟩ := groupPValue_le_iff.1 small'
    exact ⟨(U, j), by simpa only [kept, first, ↓reduceIte] using hj⟩

/-- **The Bonferroni repair.** Multiply the combined p-value by the number `N K` of pairs. The
result is a valid p-value, under the hypotheses of `combined_unadjusted_le`. -/
theorem bonferroni_isValid {pRef pAbs : Ω → G × J → ℝ}
    (valid : ∀ U, (∀ j, IsValidPValue P fun ω => pRef ω (U, j)) ∨
      ∀ j, IsValidPValue P fun ω => pAbs ω (U, j)) :
    IsValidPValue P fun ω => Fintype.card G * Fintype.card J *
      combinedPValue (groupPValue (pRef ω)) (groupPValue (pAbs ω)) := by
  intro t nonneg
  have pairs : (0 : ℝ) < Fintype.card G * Fintype.card J := by
    have groups : 0 < Fintype.card G := Fintype.card_pos
    have behaviors : 0 < Fintype.card J := Fintype.card_pos
    positivity
  have bound := combined_unadjusted_le valid (div_nonneg nonneg pairs.le)
  rw [mul_div_cancel₀ t pairs.ne'] at bound
  simpa only [le_div_iff₀' pairs] using bound

end Upper

/-! ### The level is exceeded without an adjustment -/

section Raw

variable {α : ℝ} {N K : ℕ}

/-- The **unadjusted p-values** of the counterexample. The pair `(U, j)` has its own coin, which
shows heads with probability `α`. Its p-value is `α` on heads and `1` on tails. The coins are
independent. -/
noncomputable def rawPValue (α : ℝ) (ω : Fin (N * K) → Bool) (h : Fin N × Fin K) : ℝ :=
  flagPValue α (finProdFinEquiv h) ω

/-- Some unadjusted p-value is at most `α` exactly when the smallest p-value of the coins is. -/
theorem exists_rawPValue_le_iff [NeZero (N * K)] (ω : Fin (N * K) → Bool) :
    (∃ h, rawPValue α ω h ≤ α) ↔ univ.inf' univ_nonempty (fun j => flagPValue α j ω) ≤ α := by
  rw [inf'_le_iff]
  constructor
  · rintro ⟨h, small⟩
    exact ⟨finProdFinEquiv h, mem_univ _, small⟩
  · rintro ⟨j, -, small⟩
    exact ⟨finProdFinEquiv.symm j, by simpa only [rawPValue, Equiv.apply_symm_apply] using small⟩

/-- **The chance that the combined test rejects, with unadjusted p-values.** The first test reports
the independent p-values `rawPValue`. The p-values of the second test are never larger. Then
`P(p_both ≤ α) = 1 - (1 - α)^(N K)`. -/
theorem prob_combined_raw [NeZero N] [NeZero K] (h0 : 0 ≤ α) (h1 : α < 1)
    {pAbs : (Fin (N * K) → Bool) → Fin N × Fin K → ℝ}
    (below : ∀ ω h, pAbs ω h ≤ rawPValue α ω h) :
    (flagDist h0 h1.le (N * K)).probOf (fun ω =>
      combinedPValue (groupPValue (rawPValue α ω)) (groupPValue (pAbs ω)) ≤ α) =
        1 - (1 - α) ^ (N * K) := by
  have : NeZero (N * K) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne K)⟩
  rw [← prob_smallest_flagPValue h0 h1]
  have event : ∀ ω : Fin (N * K) → Bool,
      combinedPValue (groupPValue (rawPValue α ω)) (groupPValue (pAbs ω)) ≤ α ↔
        univ.inf' univ_nonempty (fun j => flagPValue α j ω) ≤ α := fun ω => by
    rw [← exists_rawPValue_le_iff, combinedPValue_le_iff]
    constructor
    · rintro ⟨U, small, -⟩
      obtain ⟨j, hj⟩ := groupPValue_le_iff.1 small
      exact ⟨(U, j), hj⟩
    · rintro ⟨⟨U, j⟩, small⟩
      exact ⟨U, groupPValue_le_iff.2 ⟨j, small⟩,
        groupPValue_le_iff.2 ⟨j, (below ω (U, j)).trans small⟩⟩
  simp only [FinDist.probOf, event]

/-- **Counterexample: unadjusted p-values break the level.** Take `N` groups and `K` behaviors with
at least two pairs, and `0 < α < 1`. Every unadjusted p-value is valid. The combined test still
rejects with probability `1 - (1 - α)^(N K)`, which is above `α`. This holds when both tests report
these same p-values, so both nulls hold. It also holds when the second test gives the p-value `0` to
every pair, so only the null of the first test holds. -/
theorem combined_raw_exceeds [NeZero N] [NeZero K] (h0 : 0 < α) (h1 : α < 1) (two : 2 ≤ N * K) :
    (∀ h : Fin N × Fin K, IsValidPValue (flagDist h0.le h1.le (N * K)) fun ω =>
        rawPValue α ω h) ∧
      (flagDist h0.le h1.le (N * K)).probOf (fun ω =>
        combinedPValue (groupPValue (rawPValue (N := N) (K := K) α ω))
          (groupPValue (rawPValue α ω)) ≤ α) = 1 - (1 - α) ^ (N * K) ∧
      (flagDist h0.le h1.le (N * K)).probOf (fun ω =>
        combinedPValue (groupPValue (rawPValue (N := N) (K := K) α ω))
          (groupPValue fun _ : Fin N × Fin K => 0) ≤ α) = 1 - (1 - α) ^ (N * K) ∧
      α < 1 - (1 - α) ^ (N * K) := by
  refine ⟨fun h => flagPValue_isValid h0.le h1.le _, prob_combined_raw h0.le h1 fun _ _ => le_rfl,
    prob_combined_raw h0.le h1 fun ω h => ?_, familywise_gt h0 h1 two⟩
  unfold rawPValue flagPValue
  split_ifs
  · exact h0.le
  · exact zero_le_one

/-- **The size of the failure.** With 5 groups, 4 behaviors and `α = 1/20`, let both tests report
the same unadjusted p-values `rawPValue`. The combined test rejects with probability above `3/5`,
although every p-value is valid. -/
theorem combined_raw_example :
    3 / 5 < (flagDist (α := 1 / 20) (by norm_num) (by norm_num) (5 * 4)).probOf (fun ω =>
      combinedPValue (groupPValue (rawPValue (N := 5) (K := 4) (1 / 20) ω))
        (groupPValue (rawPValue (1 / 20) ω)) ≤ 1 / 20) := by
  rw [prob_combined_raw (by norm_num) (by norm_num) fun _ _ => le_rfl]
  norm_num

end Raw

/-! ### A different null for each group -/

section Mixed

variable {Ω : Type*} [Fintype Ω] {G : Type*} [Fintype G] [Nonempty G] [DecidableEq G]

/-- **Each group is null in at least one test: at most `2 a`.** Let `NRef` be the groups that
satisfy the null of the first test, and `NAbs` those that satisfy the null of the second. Suppose
each test flags one of its own null groups with probability at most `a`. If every group is in `NRef`
or in `NAbs`, the combined test rejects with probability at most `2 a`. -/
theorem combined_mixedNulls_le {P : FinDist Ω} {pRef pAbs : Ω → G → ℝ} {a : ℝ}
    {NRef NAbs : Finset G} (cover : NRef ∪ NAbs = univ)
    (controlRef : P.probOf (fun ω => ∃ U ∈ NRef, pRef ω U ≤ a) ≤ a)
    (controlAbs : P.probOf (fun ω => ∃ U ∈ NAbs, pAbs ω U ≤ a) ≤ a) :
    P.probOf (fun ω => combinedPValue (pRef ω) (pAbs ω) ≤ a) ≤ 2 * a := by
  refine (P.probOf_le_add (F := fun ω => ∃ U ∈ NRef, pRef ω U ≤ a)
    (H := fun ω => ∃ U ∈ NAbs, pAbs ω U ≤ a) fun ω rejects => ?_).trans (by linarith)
  obtain ⟨U, small, small'⟩ := combinedPValue_le_iff.1 rejects
  exact (mem_union.1 (cover ▸ mem_univ U)).imp (fun mem => ⟨U, mem, small⟩)
    fun mem => ⟨U, mem, small'⟩

/-- **Counterexample: a different null for each group breaks the level.** There are two groups. The
first satisfies the null of the first test, and the second test always flags it. The second group
satisfies the null of the second test, and the first test always flags it. Each test flags its own
null group with probability `α`, independently. So every hypothesis of `combined_mixedNulls_le`
holds. The combined test rejects with probability `2 α - α²`, which is above `α`. -/
theorem combined_mixedNulls_exceeds {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    let P := flagDist h0.le h1.le 2
    let pRef : (Fin 2 → Bool) → Fin 2 → ℝ := fun ω => ![flagPValue α 0 ω, 0]
    let pAbs : (Fin 2 → Bool) → Fin 2 → ℝ := fun ω => ![0, flagPValue α 1 ω]
    ({0} ∪ {1} : Finset (Fin 2)) = univ ∧
      P.probOf (fun ω => ∃ U ∈ ({0} : Finset (Fin 2)), pRef ω U ≤ α) ≤ α ∧
      P.probOf (fun ω => ∃ U ∈ ({1} : Finset (Fin 2)), pAbs ω U ≤ α) ≤ α ∧
      P.probOf (fun ω => combinedPValue (pRef ω) (pAbs ω) ≤ α) = 2 * α - α ^ 2 ∧
      α < 2 * α - α ^ 2 := by
  intro P pRef pAbs
  refine ⟨by decide, ?_⟩
  have event : ∀ ω : Fin 2 → Bool, combinedPValue (pRef ω) (pAbs ω) ≤ α ↔
      univ.inf' univ_nonempty (fun j => flagPValue α j ω) ≤ α := fun ω => by
    simp [combinedPValue_le_iff, inf'_le_iff, Fin.exists_fin_two, pRef, pAbs, h0.le]
  refine ⟨?_, ?_, ?_, by nlinarith⟩
  · simpa [pRef] using flagPValue_isValid h0.le h1.le (0 : Fin 2) α h0.le
  · simpa [pAbs] using flagPValue_isValid h0.le h1.le (1 : Fin 2) α h0.le
  · simp only [FinDist.probOf, event]
    refine (prob_smallest_flagPValue h0.le h1).trans ?_
    ring

variable {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
variable {Γ' : Type*} [Group Γ'] [Fintype Γ'] {Z : Type*} [MulAction Γ' Z]
variable {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
variable {α β : Type*} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]

/-- **The rule for one behavior, when every behavior is null in at least one test.** The rule takes
the smallest `max(p^ref_{U,j}, p^abs_{U,j})` over the pairs, with maxT adjusted p-values. Let `JRef`
be behaviors that satisfy the hypothesis of strong control in the first test, and `JAbs` behaviors
that satisfy it in the second. If every behavior is in one of the two sets, the rule rejects with
probability at most `2 a`. The bound fails for Eq. 7 (`differentBehaviors_exceeds`), which can
combine a behavior outside `JRef` with a behavior outside `JAbs`. -/
theorem sameBehavior_axisNulls_le {P : FinDist Ω} {f : Ω → Y} {f' : Ω → Z} (T : G × J → Y → α)
    (T' : G × J → Z → β) {JRef JAbs : Finset J} (cover : JRef ∪ JAbs = univ)
    (nullRef : NullBlockInvariant (Γ := Γ) P f T (axisPairs G JRef))
    (nullAbs : NullBlockInvariant (Γ := Γ') P f' T' (axisPairs G JAbs)) {a : ℝ} (nonneg : 0 ≤ a) :
    P.probOf (fun ω => combinedPValue (fun h => adjExactP Γ T h (f ω))
      (fun h => adjExactP Γ' T' h (f' ω)) ≤ a) ≤ 2 * a :=
  combined_mixedNulls_le (NRef := axisPairs G JRef) (NAbs := axisPairs G JAbs)
    (eq_univ_iff_forall.2 fun h => mem_union.2 ((mem_union.1 (cover ▸ mem_univ h.2)).imp
      mem_axisPairs.2 mem_axisPairs.2))
    (strongFWER_exact P f T _ nullRef nonneg) (strongFWER_exact P f' T' _ nullAbs nonneg)

end Mixed

end LeanInterp.DifferentialTreatmentTest
