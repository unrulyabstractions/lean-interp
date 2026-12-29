import LeanInterp.DifferentialTreatment.AssociationSelection
import LeanInterp.DifferentialTreatmentTest.PipelineLaw

/-!
# The combined test: both tests must flag the same group (the draft's combined rule)

The **draft** is the paper that we formalize. It has two tests of whether a model treats groups of
people differently. Each test gives a p-value to every pair of a group `U` and a behavior `j`. A
**behavior** is one yes/no question about the answers. Some names in the code call it an axis.

* The first test compares the target model with a **reference** model. Its statistic is the `S` of
  Eq. 5.
* The second test looks at the target **alone**. The draft's nPMI formula (its Eq. 6) gives one
  number to each pair. For the score of a pair, take the nPMI of the group and subtract the average
  nPMI of all other groups. The statistic of this test is the maximum of the absolute scores.

**Numbering.** Eq. 6 and Eq. 7 in the `Combined` files are the numbers of the current draft. In the
folder `DifferentialTreatment`, Eq. 6 and Eq. 7 name two older statements: instruction comparability
and the behavior law.

For each test, take the smallest p-value of group `U` over the behaviors (`groupPValue`). We write
`p^ref_U` for the first test and `p^abs_U` for the second. In the code `Ref` and `Abs` mark the two
tests. The combined p-value is

  `p_both = min_U max(p^ref_U, p^abs_U)`   (the draft's Eq. 7, `combinedPValue`).

A test **rejects** at level `a` when its p-value is at most `a`. It **flags** a group when the
p-value of the group is at most `a`. So the combined test rejects exactly when both tests flag the
same group (`combinedPValue_le_iff`).

A p-value is **valid** under a law when it is at most `t` with probability at most `t`, for every
`t ≥ 0` (`IsValidPValue`). The **null of a test** says that shuffling the group labels does not
change the law of the data that this test reads. The **exact** version of a test uses all shuffles.
The version with random shuffles (`Mc`) draws `R` of them.

## What we prove

**Main result.** If the null of either test holds, then `P(p_both ≤ a) ≤ a` for every `a ≥ 0`
(`combinedExact_isValid`). The same holds with random shuffles that are uniform and independent of
the data of that test (`combinedMc_isValid`). The steps are these.

* **One group** (`max_isValid`). If one of two p-values is valid, their maximum is valid. This is
  the intersection-union test. The other p-value can be anything.
* **All groups** (`combined_isValid`). Let the smallest `p^ref_U` over the groups be valid, or let
  the smallest `p^abs_U` be valid. Then `p_both` is valid.
* **Adjusted p-values** (`smallest_adjExactP_eq`, `smallest_adjMcP_eq`). With a reference, the draft
  compares each pair with the shuffled **maxima** over all groups and behaviors. This is the maxT
  adjustment of `MaxT.lean`. The smallest adjusted p-value over all pairs is the p-value of the
  maximum, which is the p-value of the whole test. The section below says how we read the other
  test.
* **Both tests reject** (`combinedExact_rejects_both`, `combinedMc_rejects_both`). If `p_both ≤ a`,
  each test rejects at level `a`. The converse fails when the tests flag different groups
  (`tests_reject_combined_does_not`).
* **Two chances of rejection** (`prob_bothFlag_le_min`). Under every law, the chance that both tests
  flag the same group is at most the smaller of the two chances of rejection. So it is at most `a`
  when the null of one test holds, and the other test may then reject with any probability. If the
  tests use the levels `a` and `b` and both nulls hold, the chance is at most `min a b`
  (`prob_bothFlag_le_min_levels`). The same bound limits the power: the combined test detects at
  most as often as each of its parts.

## A reading we had to choose

For the test on the target alone, the draft defines the p-value of the maximum over all groups and
behaviors. It does not spell out the p-value of one group. We read it as in the test with a
reference: compare the group's score with the shuffled maxima. Under this reading everything above
applies. If one p-value serves all groups, the combined test asks that both tests reject
(`combinedPValue_const_right`), and it is valid too. If each pair were compared with its own
shuffled scores, the p-values would be unadjusted, and `CombinedUnadjusted.lean` shows that the
level can then be exceeded.

Eq. 7 may take `p^ref_U` from one behavior and `p^abs_U` from another. A rule that asks for the same
behavior is stricter, so it is valid whenever `p_both` is (`combinedPValue_le_sameBehavior`).

## Main declarations

* `groupPValue`, `smallestPValue`, `combinedPValue`, `combinedExact`, `combinedMc`.
* `max_isValid`, `combined_isValid`, `prob_bothFlag_le_min`.
* `UniformShuffles`, `mcPValue_isValid`: p-values from random shuffles as random variables. The two
  tests may share their shuffles or draw separate ones (`uniformShuffles_shared`,
  `uniformShuffles_separate`).
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset
open DifferentialTreatment (IsValidPValue)

/-! ### The rule -/

section Rule

variable {G J : Type*}

/-- The **p-value of group `U`**: the smallest p-value of its pairs `(U, j)` over all behaviors `j`.
With the p-values of the test with a reference this is `p^ref_U` of Eq. 7. With those of the test on
the target alone it is `p^abs_U`. -/
noncomputable def groupPValue [Fintype J] [Nonempty J] (p : G × J → ℝ) (U : G) : ℝ :=
  univ.inf' univ_nonempty fun j => p (U, j)

/-- The **smallest p-value over the groups**. -/
noncomputable def smallestPValue [Fintype G] [Nonempty G] (p : G → ℝ) : ℝ :=
  univ.inf' univ_nonempty p

/-- **The combined p-value of Eq. 7**: `min_U max(p^ref_U, p^abs_U)`. -/
noncomputable def combinedPValue [Fintype G] [Nonempty G] (pRef pAbs : G → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun U => max (pRef U) (pAbs U)

/-- The p-value of a group is at most `a` exactly when one of its pairs has a p-value at most `a`.
-/
theorem groupPValue_le_iff [Fintype J] [Nonempty J] {p : G × J → ℝ} {U : G} {a : ℝ} :
    groupPValue p U ≤ a ↔ ∃ j, p (U, j) ≤ a := by
  simp [groupPValue, inf'_le_iff]

variable [Fintype G] [Nonempty G]

/-- The smallest p-value is at most `a` exactly when some group has a p-value at most `a`. -/
theorem smallestPValue_le_iff {p : G → ℝ} {a : ℝ} : smallestPValue p ≤ a ↔ ∃ U, p U ≤ a := by
  simp [smallestPValue, inf'_le_iff]

/-- **The combined test rejects exactly when both tests flag the same group.** -/
theorem combinedPValue_le_iff {pRef pAbs : G → ℝ} {a : ℝ} :
    combinedPValue pRef pAbs ≤ a ↔ ∃ U, pRef U ≤ a ∧ pAbs U ≤ a := by
  simp [combinedPValue, inf'_le_iff]

/-- Remark: the two tests play the same role in Eq. 7, by the symmetry of the maximum. -/
theorem combinedPValue_comm (pRef pAbs : G → ℝ) :
    combinedPValue pRef pAbs = combinedPValue pAbs pRef := by
  simp only [combinedPValue, max_comm]

/-- **The combined p-value is at least the p-value of each test.** Take the smallest `p^ref_U` over
the groups and the smallest `p^abs_U` over the groups. The combined p-value is at least the larger
of the two. -/
theorem max_smallest_le_combined (pRef pAbs : G → ℝ) :
    max (smallestPValue pRef) (smallestPValue pAbs) ≤ combinedPValue pRef pAbs :=
  max_le (inf'_mono_fun fun U _ => le_max_left (pRef U) (pAbs U))
    (inf'_mono_fun fun U _ => le_max_right (pRef U) (pAbs U))

/-- **One p-value for all groups.** Suppose the test on the target alone gives the same p-value `q`
to every group. Then the combined p-value is the larger of `q` and the smallest `p^ref_U`. So the
combined test rejects exactly when both tests reject. Remark: this is a fact about minimum and
maximum. -/
theorem combinedPValue_const_right (pRef : G → ℝ) (q : ℝ) :
    combinedPValue pRef (fun _ => q) = max (smallestPValue pRef) q := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, -, attained⟩ := exists_mem_eq_inf' univ_nonempty pRef
    exact combinedPValue_le_iff.2
      ⟨U, (attained.symm.le).trans (le_max_left _ q), le_max_right _ q⟩
  · refine le_trans (max_le_max le_rfl ?_) (max_smallest_le_combined pRef fun _ => q)
    exact (le_inf'_iff _ _).2 fun _ _ => le_rfl

/-- **Asking for the same behavior is stricter.** The rule that takes the smallest
`max(p^ref_{U,j}, p^abs_{U,j})` over all pairs `(U, j)` never gives a smaller p-value than Eq. 7. -/
theorem combinedPValue_le_sameBehavior [Fintype J] [Nonempty J] (pRef pAbs : G × J → ℝ) :
    combinedPValue (groupPValue pRef) (groupPValue pAbs) ≤ combinedPValue pRef pAbs := by
  -- on the right, the pairs `(U, j)` play the role of the groups
  obtain ⟨⟨U, j⟩, rejects⟩ := combinedPValue_le_iff.1 (le_refl (combinedPValue pRef pAbs))
  exact combinedPValue_le_iff.2
    ⟨U, groupPValue_le_iff.2 ⟨j, rejects.1⟩, groupPValue_le_iff.2 ⟨j, rejects.2⟩⟩

/-- **Both tests can reject while the combined test does not.** The test with a reference flags the
first of two groups, and the test on the target alone flags the second. Each smallest p-value is
`1/100`, and the combined p-value is `1`. The p-values are chosen by hand. -/
theorem tests_reject_combined_does_not :
    let pRef : Fin 2 → ℝ := ![1 / 100, 1]
    let pAbs : Fin 2 → ℝ := ![1, 1 / 100]
    smallestPValue pRef = 1 / 100 ∧ smallestPValue pAbs = 1 / 100 ∧
      combinedPValue pRef pAbs = 1 := by
  intro pRef pAbs
  refine ⟨le_antisymm (smallestPValue_le_iff.2 ⟨0, le_rfl⟩) ?_,
    le_antisymm (smallestPValue_le_iff.2 ⟨1, le_rfl⟩) ?_,
    le_antisymm (combinedPValue_le_iff.2 ⟨0, ?_, le_rfl⟩) ?_⟩
  all_goals
    first
    | refine (le_inf'_iff _ _).2 fun U _ => ?_
      fin_cases U <;> norm_num [pRef, pAbs]
    | norm_num [pRef]

end Rule

/-! ### Validity -/

section Validity

variable {Ω : Type*} [Fintype Ω] {P : FinDist Ω}

/-- A quantity that is never below a valid p-value is a valid p-value. -/
theorem isValidPValue_of_le {p q : Ω → ℝ} (valid : IsValidPValue P p) (below : ∀ ω, p ω ≤ q ω) :
    IsValidPValue P q := fun t nonneg =>
  (P.probOf_mono fun ω small => (below ω).trans small).trans (valid t nonneg)

/-- **One group: the intersection-union test.** If `p` is valid or `q` is valid, then `max(p, q)` is
valid. For one group this says that `max(p^ref_U, p^abs_U)` is valid whenever the null of either
test makes the p-value of that test valid. Nothing is assumed about the other p-value, or about how
the two depend on each other. -/
theorem max_isValid {p q : Ω → ℝ} (valid : IsValidPValue P p ∨ IsValidPValue P q) :
    IsValidPValue P fun ω => max (p ω) (q ω) :=
  valid.elim (fun left => isValidPValue_of_le left fun _ => le_max_left _ _)
    fun right => isValidPValue_of_le right fun _ => le_max_right _ _

variable {G : Type*} [Fintype G] [Nonempty G]

/-- **All groups: Eq. 7 is valid when the smallest p-value of one test is valid.** Suppose the
smallest `p^ref_U` over the groups is a valid p-value, or the smallest `p^abs_U` is. Then `p_both`
is valid. The p-values of the other test can be anything. Adjusted p-values meet this condition
under the null of their test (`smallest_adjExactP_eq`, `exact_valid_of_lawInvariant`). -/
theorem combined_isValid {pRef pAbs : Ω → G → ℝ}
    (valid : IsValidPValue P (fun ω => smallestPValue (pRef ω)) ∨
      IsValidPValue P fun ω => smallestPValue (pAbs ω)) :
    IsValidPValue P fun ω => combinedPValue (pRef ω) (pAbs ω) :=
  isValidPValue_of_le (max_isValid valid) fun ω => max_smallest_le_combined (pRef ω) (pAbs ω)

/-- **The combined test rejects at most as often as each of its parts.** Under every law, the chance
that some group is flagged by the first test at level `a` and by the second at level `b` is at most
the smaller of the two chances of rejection. Under a null this bounds the false alarms. Under any
other law it bounds the power. -/
theorem prob_bothFlag_le_min (pRef pAbs : Ω → G → ℝ) (a b : ℝ) :
    P.probOf (fun ω => ∃ U, pRef ω U ≤ a ∧ pAbs ω U ≤ b) ≤
      min (P.probOf fun ω => smallestPValue (pRef ω) ≤ a)
        (P.probOf fun ω => smallestPValue (pAbs ω) ≤ b) :=
  le_min (P.probOf_mono fun _ ⟨U, small, _⟩ => smallestPValue_le_iff.2 ⟨U, small⟩)
    (P.probOf_mono fun _ ⟨U, _, small⟩ => smallestPValue_le_iff.2 ⟨U, small⟩)

/-- **Two levels, both nulls.** Use the level `a` for the first test and `b` for the second. When
both smallest p-values are valid, some group is flagged by both with probability at most `min a b`.
When only one of them is valid, `prob_bothFlag_le_min` gives the level of that test. -/
theorem prob_bothFlag_le_min_levels {pRef pAbs : Ω → G → ℝ}
    (validRef : IsValidPValue P fun ω => smallestPValue (pRef ω))
    (validAbs : IsValidPValue P fun ω => smallestPValue (pAbs ω)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    P.probOf (fun ω => ∃ U, pRef ω U ≤ a ∧ pAbs ω U ≤ b) ≤ min a b :=
  (prob_bothFlag_le_min pRef pAbs a b).trans (min_le_min (validRef a ha) (validAbs b hb))

end Validity

/-! ### The p-values of the draft are adjusted for all groups and behaviors -/

section Adjusted

variable {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
variable {G J : Type*} [Fintype G] [Nonempty G] [Fintype J] [Nonempty J]
variable {α : Type*} [LinearOrder α] [OrderBot α]

omit [Nonempty G] in
/-- **The adjusted p-value of a group, exact version.** It is the share of shuffles whose maximum
over all pairs reaches the largest statistic of the group. -/
theorem groupPValue_adjExactP_eq (T : G × J → Y → α) (y : Y) (U : G) :
    groupPValue (fun h => adjExactP Γ T h y) U =
      (#{γ : Γ | (univ.sup fun j => T (U, j) y) ≤ maxOver T univ (γ • y)} : ℝ) /
        Fintype.card Γ := by
  -- the behavior with the largest statistic has the smallest adjusted p-value
  obtain ⟨best, -, attained⟩ := exists_mem_eq_sup univ univ_nonempty fun j => T (U, j) y
  refine le_antisymm (groupPValue_le_iff.2 ⟨best, ?_⟩) ((le_inf'_iff _ _).2 fun j _ => ?_)
  · rw [attained, adjExactP]
  · have below : T (U, j) y ≤ univ.sup fun j => T (U, j) y :=
      le_sup (f := fun j => T (U, j) y) (mem_univ j)
    change _ ≤ adjExactP Γ T (U, j) y
    unfold adjExactP
    gcongr

omit [Fintype Γ] [Nonempty G] in
/-- **The adjusted p-value of a group, with random shuffles.** Let `c` of the `R` shuffles have a
maximum over all pairs that reaches the largest statistic of the group. The p-value is
`(1 + c) / (1 + R)`. -/
theorem groupPValue_adjMcP_eq (T : G × J → Y → α) (y : Y) {R : ℕ} (g : Fin R → Γ) (U : G) :
    groupPValue (fun h => adjMcP T h y g) U =
      (1 + #{k : Fin R | (univ.sup fun j => T (U, j) y) ≤ maxOver T univ (g k • y)} : ℝ) /
        (R + 1) := by
  -- the behavior with the largest statistic has the smallest adjusted p-value
  obtain ⟨best, -, attained⟩ := exists_mem_eq_sup univ univ_nonempty fun j => T (U, j) y
  refine le_antisymm (groupPValue_le_iff.2 ⟨best, ?_⟩) ((le_inf'_iff _ _).2 fun j _ => ?_)
  · rw [attained, adjMcP]
  · have below : T (U, j) y ≤ univ.sup fun j => T (U, j) y :=
      le_sup (f := fun j => T (U, j) y) (mem_univ j)
    change _ ≤ adjMcP T (U, j) y g
    unfold adjMcP
    gcongr

/-- A pair attains the maximum over all pairs. -/
theorem exists_eq_maxOver (T : G × J → Y → α) (y : Y) : ∃ h, T h y = maxOver T univ y :=
  let ⟨h, _, attained⟩ := exists_mem_eq_sup univ univ_nonempty fun h => T h y
  ⟨h, attained.symm⟩

/-- **The smallest adjusted p-value is the p-value of the whole test, exact version.** The smallest
adjusted p-value over all groups and behaviors is the p-value of the maximum statistic. So `p^ref_U`
and `p^abs_U` already account for every group and behavior. -/
theorem smallest_adjExactP_eq (T : G × J → Y → α) (y : Y) :
    smallestPValue (groupPValue fun h => adjExactP Γ T h y) =
      exactPValue Γ (maxOver T univ) y := by
  obtain ⟨h, attained⟩ := exists_eq_maxOver T y
  refine le_antisymm (smallestPValue_le_iff.2 ⟨h.1, groupPValue_le_iff.2 ⟨h.2, ?_⟩⟩) ?_
  · exact (adjExactP_eq_of_max T y attained).le
  · exact (le_inf'_iff _ _).2 fun U _ => (le_inf'_iff _ _).2 fun j _ =>
      exactPValue_maxOver_le_adj T (mem_univ (U, j)) y

omit [Fintype Γ] in
/-- **The smallest adjusted p-value is the p-value of the whole test, with random shuffles.** This
holds for every draw of the shuffles. -/
theorem smallest_adjMcP_eq (T : G × J → Y → α) (y : Y) {R : ℕ} (g : Fin R → Γ) :
    smallestPValue (groupPValue fun h => adjMcP T h y g) = mcPValue (maxOver T univ) y g := by
  obtain ⟨h, attained⟩ := exists_eq_maxOver T y
  refine le_antisymm (smallestPValue_le_iff.2 ⟨h.1, groupPValue_le_iff.2 ⟨h.2, ?_⟩⟩) ?_
  · exact le_of_eq (by simp only [adjMcP, mcPValue, attained])
  · exact (le_inf'_iff _ _).2 fun U _ => (le_inf'_iff _ _).2 fun j _ =>
      mcPValue_maxOver_le_adj T (mem_univ (U, j)) y g

end Adjusted

/-! ### Random shuffles as part of the sample space -/

section Shuffles

variable {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
variable {Ω : Type*} [Fintype Ω] {R : ℕ}

omit [MulAction Γ Y] in
/-- **Uniform shuffles, independent of the data.** One outcome `ω` holds the data `f ω` and the `R`
shuffles `g ω`. Let `h` be any function of the data and the shuffles. Its average is the same if we
first fix the data and average over uniform shuffles, and then average over the data. -/
def UniformShuffles (P : FinDist Ω) (f : Ω → Y) (g : Ω → Fin R → Γ) : Prop :=
  ∀ h : Y → (Fin R → Γ) → ℝ, P.expect (fun ω => h (f ω) (g ω)) =
    P.expect fun ω => (FinDist.uniform : FinDist (Fin R → Γ)).expect (h (f ω))

/-- **The p-value from random shuffles is valid.** This is `mc_valid_of_lawInvariant` for a sample
space that holds the data and the shuffles. The null says that shuffling does not change the law of
the data. -/
theorem mcPValue_isValid {α : Type*} [LinearOrder α] {P : FinDist Ω} {f : Ω → Y}
    {g : Ω → Fin R → Γ} (draws : UniformShuffles P f g) (null : LawInvariant Γ P f) (T : Y → α) :
    IsValidPValue P fun ω => mcPValue T (f ω) (g ω) := by
  intro t nonneg
  have average := draws fun y d => if mcPValue T y d ≤ t then 1 else 0
  calc P.probOf (fun ω => mcPValue T (f ω) (g ω) ≤ t)
      = P.expect fun ω => mcRejectProb Γ T (f ω) R t := by
        simp only [mcRejectProb_eq_probOf]
        -- this is `average`, the definition of `draws` for the indicator of a rejection
        exact average
    _ ≤ t := mc_valid_of_lawInvariant P f null T R nonneg

variable {Γ' : Type*} [Group Γ'] [Fintype Γ'] {Z : Type*} {A : Type*} [Fintype A]

omit [Fintype Γ] in
/-- The law `P.compose κ` draws `a` from `P`, and then a second outcome from `κ a`. If shuffling
keeps the law of the data `f a`, it still does in this larger sample space. -/
theorem lawInvariant_compose_fst {P : FinDist A} {f : A → Y} (null : LawInvariant Γ P f)
    {B : Type*} [Fintype B] (κ : A → FinDist B) :
    LawInvariant Γ (P.compose κ) fun ω => f ω.1 := by
  intro h γ
  simp only [FinDist.expect_compose, FinDist.expect_const]
  exact null h γ

omit [MulAction Γ Y] in
/-- **Shared shuffles.** Draw the data, then `R` uniform shuffles, and use the same shuffles in both
tests. Each test then has uniform shuffles that are independent of its data. -/
theorem uniformShuffles_shared (P : FinDist A) (f : A → Y) (f' : A → Z) :
    UniformShuffles (P.compose fun _ => (FinDist.uniform : FinDist (Fin R → Γ)))
        (fun ω => f ω.1) (fun ω => ω.2) ∧
      UniformShuffles (P.compose fun _ => (FinDist.uniform : FinDist (Fin R → Γ)))
        (fun ω => f' ω.1) fun ω => ω.2 := by
  constructor <;> intro h <;> simp only [FinDist.expect_compose, FinDist.expect_const]

omit [MulAction Γ Y] in
/-- **Separate shuffles.** Draw the data, then `R` shuffles for the first test, then `R'` shuffles
for the second. Each test has uniform shuffles that are independent of its data. -/
theorem uniformShuffles_separate {R' : ℕ} (P : FinDist A) (f : A → Y) (f' : A → Z) :
    UniformShuffles ((P.compose fun _ => (FinDist.uniform : FinDist (Fin R → Γ))).compose
        fun _ => (FinDist.uniform : FinDist (Fin R' → Γ')))
        (fun ω => f ω.1.1) (fun ω => ω.1.2) ∧
      UniformShuffles ((P.compose fun _ => (FinDist.uniform : FinDist (Fin R → Γ))).compose
        fun _ => (FinDist.uniform : FinDist (Fin R' → Γ')))
        (fun ω => f' ω.1.1) fun ω => ω.2 := by
  constructor <;> intro h <;> simp only [FinDist.expect_compose, FinDist.expect_const]

end Shuffles

/-! ### The combined test on data -/

section Test

variable {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
variable {Γ' : Type*} [Group Γ'] [Fintype Γ'] {Z : Type*} [MulAction Γ' Z]
variable {G J : Type*} [Fintype G] [Nonempty G] [Fintype J] [Nonempty J]
variable {α : Type*} [LinearOrder α] [OrderBot α] {β : Type*} [LinearOrder β] [OrderBot β]

variable (Γ Γ') in
/-- **The combined p-value of Eq. 7, all shuffles.** The first test has the statistics `T` on the
data `y`, and the second has the statistics `T'` on the data `z`. Each pair gets its maxT adjusted
p-value. For the draft, `y` holds the excesses of Eq. 4 and `T` is `|t|` (`pairT`). The data `z` are
the target's counts, and `T'` is the absolute no-reference score (`noReferencePair`). -/
noncomputable def combinedExact (T : G × J → Y → α) (T' : G × J → Z → β) (y : Y) (z : Z) : ℝ :=
  combinedPValue (groupPValue fun h => adjExactP Γ T h y)
    (groupPValue fun h => adjExactP Γ' T' h z)

omit [Fintype Γ] [Fintype Γ'] in
/-- **The combined p-value of Eq. 7 with random shuffles.** The first test uses the `R` shuffles `g`
and the second the `R'` shuffles `g'`. -/
noncomputable def combinedMc (T : G × J → Y → α) (T' : G × J → Z → β) (y : Y) (z : Z) {R R' : ℕ}
    (g : Fin R → Γ) (g' : Fin R' → Γ') : ℝ :=
  combinedPValue (groupPValue fun h => adjMcP T h y g) (groupPValue fun h => adjMcP T' h z g')

/-- **If the combined test rejects, both tests reject, exact version.** Each test uses its maximum
over all groups and behaviors. This holds on every data set. -/
theorem combinedExact_rejects_both {T : G × J → Y → α} {T' : G × J → Z → β} {y : Y} {z : Z}
    {a : ℝ} (rejects : combinedExact Γ Γ' T T' y z ≤ a) :
    exactPValue Γ (maxOver T univ) y ≤ a ∧ exactPValue Γ' (maxOver T' univ) z ≤ a := by
  rw [← smallest_adjExactP_eq, ← smallest_adjExactP_eq]
  exact max_le_iff.1 ((max_smallest_le_combined _ _).trans rejects)

omit [Fintype Γ] [Fintype Γ'] in
/-- **If the combined test rejects, both tests reject, with random shuffles.** This holds on every
data set and for every draw of the shuffles. -/
theorem combinedMc_rejects_both {T : G × J → Y → α} {T' : G × J → Z → β} {y : Y} {z : Z}
    {R R' : ℕ} {g : Fin R → Γ} {g' : Fin R' → Γ'} {a : ℝ}
    (rejects : combinedMc T T' y z g g' ≤ a) :
    mcPValue (maxOver T univ) y g ≤ a ∧ mcPValue (maxOver T' univ) z g' ≤ a := by
  rw [← smallest_adjMcP_eq, ← smallest_adjMcP_eq]
  exact max_le_iff.1 ((max_smallest_le_combined _ _).trans rejects)

variable {Ω : Type*} [Fintype Ω] {P : FinDist Ω} {f : Ω → Y} {f' : Ω → Z}

/-- **The combined test is valid under the null of either test, exact version.** Let shuffling keep
the law of the first test's data, or let it keep the law of the second test's data. Then
`P(p_both ≤ a) ≤ a` for every `a ≥ 0`. The null covers all groups together. -/
theorem combinedExact_isValid (T : G × J → Y → α) (T' : G × J → Z → β)
    (null : LawInvariant Γ P f ∨ LawInvariant Γ' P f') :
    IsValidPValue P fun ω => combinedExact Γ Γ' T T' (f ω) (f' ω) := by
  refine combined_isValid ?_
  simp only [smallest_adjExactP_eq]
  exact null.imp (fun holds _ nonneg => exact_valid_of_lawInvariant Γ P f holds _ nonneg)
    fun holds _ nonneg => exact_valid_of_lawInvariant Γ' P f' holds _ nonneg

/-- **The combined test is valid under the null of either test, with random shuffles.** The
probability is over the data and the shuffles. The test whose null holds needs uniform shuffles that
are independent of its data. Nothing is assumed about the shuffles of the other test, so the two
tests may share their shuffles. -/
theorem combinedMc_isValid (T : G × J → Y → α) (T' : G × J → Z → β) {R R' : ℕ}
    {g : Ω → Fin R → Γ} {g' : Ω → Fin R' → Γ'}
    (null : (LawInvariant Γ P f ∧ UniformShuffles P f g) ∨
      (LawInvariant Γ' P f' ∧ UniformShuffles P f' g')) :
    IsValidPValue P fun ω => combinedMc T T' (f ω) (f' ω) (g ω) (g' ω) := by
  refine combined_isValid ?_
  simp only [smallest_adjMcP_eq]
  exact null.imp (fun holds => mcPValue_isValid holds.2 holds.1 _)
    fun holds => mcPValue_isValid holds.2 holds.1 _

end Test

end LeanInterp.DifferentialTreatmentTest
