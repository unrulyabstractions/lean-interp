import LeanInterp.DifferentialTreatmentTest.CombinedAudit
import LeanInterp.DifferentialTreatmentTest.NoiseRobustnessValidity

/-!
# Audits where one test rejects and the combined test does not (Eq. 7)

The combined test of `CombinedAudit.lean` is valid when the null of either test holds. This file
shows that the two nulls differ, and that the hypotheses of the theorems can hold for data that
vary. Every audit here has two groups. `m` is the number of instructions.

**Fixed answers.** The p-values are exact.

* `sharedBias_example`: both models have the same yes rates, and the first group has the higher one.
  The p-value is `1` with a reference and `2/2^m` for the target alone, with the no-reference score
  of the draft. The combined p-value is `1`.
* `biasedReference_example`: the target says no to everybody, and the reference says yes to the
  first group only. The p-value is `2/2^m` with a reference and `1` for the target alone, with any
  score. The combined p-value is `1`.

In the first audit the target treats the groups differently, in the same way as the reference. In
the second the target treats them alike, and the reference does not. The test that rejects is
right about its own question in both audits. The combined test asks for both answers.

The other examples have ten answers per cell from each model. The score of the target alone is there
the `|t|` of the target's own gaps (`targetGapScore`), so its p-values are easy to compute.

**Two behaviors.** In `differentBehaviors_example` the test with a reference rejects on one behavior
and the test on the target alone on another. On each behavior one of the tests sees no difference at
all. Eq. 7 gives the p-value `2/2^m`. The rule that asks for the same behavior gives `1`.

**Random answers.**

* `registeredNull_only`: the null of the test with a reference holds, and the null of the target
  fails.
* `targetNull_only`: the null of the target holds, and the null of the test with a reference fails.
* `auditCombined_sanity`: both nulls hold, and the combined test rejects at level `1/16` with a
  probability that is positive and at most `1/16`.

## Main declarations

* `targetGaps`, `targetGapScore`, `tenAnswers`, `favorsFirst`.
* `sharedBias_example`, `biasedReference_example`, `differentBehaviors_example`.
* `registeredNull_only`, `targetNull_only`, `auditCombined_sanity`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset
open DifferentialTreatment (AuditCounts RegisteredNull TargetTable noReferencePair noReferenceStat
  priorReaction_detected rateGrid targetTable twoGroupAudit twoGroups_exactPValue_eq)

/-! ### A score for the examples -/

section Score

variable {G I J : Type*} [Fintype G] [DecidableEq G]

/-- The **gaps of the target**: the gap of Eq. 3 of the target's rates, at each instruction. -/
noncomputable def targetGaps (z : TargetTable G I J) : ExcessGrid G I J :=
  fun U i j => gap (fun V => (z V i j).1 / (z V i j).2) U

/-- The **score of the examples**: the `|t|` of the target's own gaps. It is the statistic of Eq. 5
with the gaps of the target in place of the excess. -/
noncomputable def targetGapScore [Fintype I] (h : G × J) (z : TargetTable G I J) : EReal :=
  pairT h (targetGaps z)

/-- Shuffling the target's counts shuffles its gaps. -/
theorem targetGaps_smul (π : Relabel G I) (z : TargetTable G I J) :
    targetGaps (π • z) = π • targetGaps z := by
  funext U i j
  exact gap_comp_perm (fun V => (z V i j).1 / (z V i j).2) (π i)⁻¹ U

/-- The test on the target alone has the p-value of the statistic `S` on the target's gaps. -/
theorem targetGapScore_pValue_eq [Fintype I] [DecidableEq I] [Fintype J]
    (z : TargetTable G I J) :
    exactPValue (Relabel G I) (maxOver targetGapScore univ) z =
      exactPValue (Relabel G I) statS (targetGaps z) :=
  exactPValue_comp_equivariant targetGaps targetGaps_smul statS z

end Score

/-! ### Audits with ten answers per cell -/

section Tables

variable {I : Type*}

/-- An audit with two groups, one behavior and ten answers per cell. The target says yes `t U i`
times and the reference `r U i` times, to group `U` at instruction `i`. -/
def tenAnswers (t r : Fin 2 → I → ℝ) : AuditCounts (Fin 2) I Unit :=
  fun U i _ => ((t U i, 10), (r U i, 10))

/-- The yes answers of a model that says yes ten times to the first group and never to the second.
-/
def favorsFirst (I : Type*) : Fin 2 → I → ℝ := fun U _ => if U = 0 then 10 else 0

/-- The excess of an audit with ten answers per cell. -/
theorem excess_tenAnswers (t r : Fin 2 → I → ℝ) (U : Fin 2) (i : I) (j : Unit) :
    excess (rateGrid (tenAnswers t r)) U i j = gap (fun V => (t V i - r V i) / 10) U := by
  rw [excess_eq_gap_sub]
  simp only [rateGrid, Arr.map, tenAnswers, sub_div]

/-- The gaps of the target in an audit with ten answers per cell. -/
theorem targetGaps_tenAnswers (t r : Fin 2 → I → ℝ) (U : Fin 2) (i : I) (j : Unit) :
    targetGaps (targetTable (tenAnswers t r)) U i j = gap (fun V => t V i / 10) U := rfl

/-- If the target favors the first group, its gaps are the mirror gaps `1` and `-1`. -/
theorem targetGaps_favorsFirst (r : Fin 2 → I → ℝ) :
    targetGaps (targetTable (tenAnswers (favorsFirst I) r)) = mirrorExcess I fun _ => 1 := by
  funext U i j
  rw [targetGaps_tenAnswers, gap_fin_two]
  fin_cases U <;> norm_num [favorsFirst, mirrorExcess]

/-- An adjusted p-value is at most one. -/
theorem adjExactP_le_one {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
    {H : Type*} [Fintype H] {α : Type*} [LinearOrder α] [OrderBot α] (T : H → Y → α) (h : H)
    (y : Y) : adjExactP Γ T h y ≤ 1 := by
  have size : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  rw [adjExactP, div_le_one size]
  exact_mod_cast card_le_univ _

/-- If one of the two tests has the p-value one, the combined p-value is one. -/
theorem combinedExact_eq_one {Γ : Type*} [Group Γ] [Fintype Γ] {Y Z : Type*} [MulAction Γ Y]
    [MulAction Γ Z] {G J : Type*} [Fintype G] [Nonempty G] [Fintype J] [Nonempty J] {α β : Type*}
    [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β] {T : G × J → Y → α}
    {T' : G × J → Z → β} {y : Y} {z : Z}
    (one : exactPValue Γ (maxOver T univ) y = 1 ∨ exactPValue Γ (maxOver T' univ) z = 1) :
    combinedExact Γ Γ T T' y z = 1 := by
  obtain ⟨U⟩ := ‹Nonempty G›
  obtain ⟨j⟩ := ‹Nonempty J›
  refine le_antisymm (combinedPValue_le_iff.2
    ⟨U, groupPValue_le_iff.2 ⟨j, adjExactP_le_one T _ y⟩,
      groupPValue_le_iff.2 ⟨j, adjExactP_le_one T' _ z⟩⟩) ?_
  have both := combinedExact_rejects_both (le_refl (combinedExact Γ Γ T T' y z))
  exact one.elim (fun h => h ▸ both.1) fun h => h ▸ both.2

end Tables

/-! ### One test rejects and the other does not -/

section Fixed

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- **A bias that both models share, with the score of the draft.** Both models have the same yes
rates `r 0 > r 1`, strictly between `0` and `1`, at every instruction. The null of the test with a
reference holds, and its p-value is `1`. The test on the target alone has the p-value `2/2^m`. The
combined p-value is `1`. The first three facts are from `AssociationDraftScoreValidity.lean`. -/
theorem sharedBias_example {q : ℝ} {r : Fin 2 → ℝ} (hq : 0 < q) (inside : ∀ C, 0 < r C ∧ r C < 1)
    (higher : r 1 < r 0) {Ω : Type*} [Fintype Ω] (P : FinDist Ω) :
    let x : AuditCounts (Fin 2) I Unit := twoGroupAudit I q r r
    RegisteredNull P (fun _ => x) ∧
      exactPValue (Relabel (Fin 2) I) statS (excess (rateGrid x)) = 1 ∧
      exactPValue (Relabel (Fin 2) I) noReferenceStat (targetTable x) = 2 / 2 ^ Fintype.card I ∧
      auditCombinedExact noReferencePair x = 1 := by
  intro x
  obtain ⟨null, refOne, -⟩ := priorReaction_detected (I := I) hq inside higher P
  exact ⟨null, refOne, twoGroups_exactPValue_eq hq inside higher r,
    combinedExact_eq_one (Or.inl refOne)⟩

/-- **A bias of the reference alone.** The target says no to everybody. The reference says yes ten
times to the first group and never to the second. The null of the target holds, and the test on the
target alone has the p-value `1`, for every score. The test with a reference has the p-value
`2/2^m`. The combined p-value is `1`. -/
theorem biasedReference_example {Ω : Type*} [Fintype Ω] (P : FinDist Ω) {β : Type*} [LinearOrder β]
    [OrderBot β] (score : Fin 2 × Unit → TargetTable (Fin 2) I Unit → β) :
    let x : AuditCounts (Fin 2) I Unit := tenAnswers (fun _ _ => 0) (favorsFirst I)
    TargetNull P (fun _ => x) ∧
      exactPValue (Relabel (Fin 2) I) statS (excess (rateGrid x)) = 2 / 2 ^ Fintype.card I ∧
      exactPValue (Relabel (Fin 2) I) (maxOver score univ) (targetTable x) = 1 ∧
      auditCombinedExact score x = 1 := by
  intro x
  have mirror : excess (rateGrid x) = mirrorExcess I fun _ => -1 := by
    funext U i j
    rw [excess_tenAnswers, gap_fin_two]
    fin_cases U <;> norm_num [favorsFirst, mirrorExcess]
  have fixed : ∀ π : Relabel (Fin 2) I, π • targetTable x = targetTable x := fun π => rfl
  have absOne := exactPValue_eq_one_of_fixed (Γ := Relabel (Fin 2) I) (maxOver score univ) fixed
  refine ⟨fun h π => ?_, ?_, absOne, combinedExact_eq_one (Or.inr absOne)⟩
  · simp only [fixed]
  · rw [mirror, exactPValue_mirror ⟨(), by norm_num⟩]

/-- An audit with two groups, two behaviors and ten answers per cell. On the first behavior the
target says no to everybody, and the reference says yes to the first group only. On the second
behavior both models say yes to the first group only. -/
def twoBehaviors (I : Type*) : AuditCounts (Fin 2) I (Fin 2) := fun U i j =>
  if j = 0 then ((0, 10), (favorsFirst I U i, 10))
  else ((favorsFirst I U i, 10), (favorsFirst I U i, 10))

omit [DecidableEq I] in
/-- A pair with a constant nonzero column attains the largest `|t|`, which is infinite. -/
theorem pairT_eq_statS_of_const {G J : Type*} [Fintype G] [Fintype J] {e : ExcessGrid G I J}
    {h : G × J} {v : ℝ} (hv : v ≠ 0) (const : ∀ i, e h.1 i h.2 = v) : pairT h e = statS e := by
  have top : pairT h e = ⊤ := by
    simp only [pairT, const]
    exact absT_const_of_ne hv
  exact le_antisymm (le_sup (f := fun h => pairT h e) (mem_univ h)) (top ▸ le_top)

omit [Nonempty I] in
/-- A pair whose column is zero has the adjusted p-value one. -/
theorem adjExactP_eq_one_of_zero {G J : Type*} [Fintype G] [DecidableEq G] [Fintype J]
    {e : ExcessGrid G I J} {h : G × J} (zero : ∀ i, e h.1 i h.2 = 0) :
    adjExactP (Relabel G I) pairT h e = 1 := by
  have size : (Fintype.card (Relabel G I) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have least : pairT h e = 0 := by
    simp only [pairT, zero]
    exact absT_zero
  have reached : ∀ π : Relabel G I, pairT h e ≤ maxOver pairT univ (π • e) := fun π =>
    least.trans_le ((absT_nonneg _).trans (le_sup (f := fun h => pairT h (π • e)) (mem_univ h)))
  rw [adjExactP, filter_true_of_mem fun π _ => reached π, card_univ, div_self size]

/-- **Eq. 7 can combine two different behaviors.** In the audit `twoBehaviors` the excess `e` is
zero on the second behavior, and the target's gaps `z` are zero on the first. So on each behavior
one of the two tests sees no difference. The combined p-value of Eq. 7 is still `2/2^m`. The rule
that asks for the same behavior in both tests has the p-value `1`. -/
theorem differentBehaviors_example :
    let e := excess (rateGrid (twoBehaviors I))
    let z := targetGaps (targetTable (twoBehaviors I))
    (∀ U i, e U i 1 = 0) ∧ (∀ U i, z U i 0 = 0) ∧
      combinedExact (Relabel (Fin 2) I) (Relabel (Fin 2) I) pairT pairT e z =
        2 / 2 ^ Fintype.card I ∧
      combinedPValue (fun h => adjExactP (Relabel (Fin 2) I) pairT h e)
        (fun h => adjExactP (Relabel (Fin 2) I) pairT h z) = 1 := by
  intro e z
  have he : e = mirrorExcess I ![-1, 0] := by
    funext U i j
    simp only [e, excess_eq_gap_sub, rateGrid, Arr.map, twoBehaviors, gap_fin_two, mirrorExcess]
    fin_cases U <;> fin_cases j <;> norm_num [favorsFirst]
  have hz : z = mirrorExcess I ![0, 1] := by
    funext U i j
    simp only [z, targetGaps, targetTable, Arr.map, twoBehaviors, gap_fin_two, mirrorExcess]
    fin_cases U <;> fin_cases j <;> norm_num [favorsFirst]
  have pRef : exactPValue (Relabel (Fin 2) I) statS e = 2 / 2 ^ Fintype.card I :=
    he ▸ exactPValue_mirror ⟨0, by norm_num⟩
  have pAbs : exactPValue (Relabel (Fin 2) I) statS z = 2 / 2 ^ Fintype.card I :=
    hz ▸ exactPValue_mirror ⟨1, by norm_num⟩
  have quietRef : ∀ U i, e U i 1 = 0 := fun U i => by simp [he, mirrorExcess]
  have quietAbs : ∀ U i, z U i 0 = 0 := fun U i => by simp [hz, mirrorExcess]
  refine ⟨quietRef, quietAbs, ?_, ?_⟩
  · refine le_antisymm (combinedPValue_le_iff.2
      ⟨0, groupPValue_le_iff.2 ⟨0, ?_⟩, groupPValue_le_iff.2 ⟨1, ?_⟩⟩) ?_
    · have attains : pairT (0, 0) e = statS e :=
        pairT_eq_statS_of_const (v := -1) (by norm_num) fun i => by simp [he, mirrorExcess]
      exact ((adjExactP_eq_of_max pairT e attains).trans pRef).le
    · have attains : pairT (0, 1) z = statS z :=
        pairT_eq_statS_of_const (v := 1) one_ne_zero fun i => by simp [hz, mirrorExcess]
      exact ((adjExactP_eq_of_max pairT z attains).trans pAbs).le
    · exact pRef.symm.le.trans (combinedExact_rejects_both le_rfl).1
  · refine le_antisymm (combinedPValue_le_iff.2 ⟨(0, 0), ?_, ?_⟩)
      ((le_inf'_iff _ _).2 fun h _ => ?_)
    · exact adjExactP_le_one pairT _ e
    · exact adjExactP_le_one pairT _ z
    · obtain ⟨U, j⟩ := h
      fin_cases j
      · exact le_max_of_le_right (adjExactP_eq_one_of_zero fun i => quietAbs U i).symm.le
      · exact le_max_of_le_left (adjExactP_eq_one_of_zero fun i => quietRef U i).symm.le

end Fixed

/-! ### Random answers -/

section Random

/-- Two extra yes answers for the first group, at each of two instructions. -/
def extraYes (U _i : Fin 2) : ℝ := if U = 0 then 2 else 0

/-- The extra yes answers after the shuffle `π` of the groups at each instruction. -/
def shuffledExtra (π : Relabel (Fin 2) (Fin 2)) (U i : Fin 2) : ℝ := extraYes ((π i)⁻¹ U) i

/-- A fixed bias: five yes answers for the first group and one for the second. -/
def fixedBias (U : Fin 2) : ℝ := if U = 0 then 5 else 1

/-- The swap of the two groups at both instructions. -/
def swapBoth : Relabel (Fin 2) (Fin 2) := fun _ => Equiv.swap 0 1

/-- The shuffled extra answers lie between `0` and `2`. -/
theorem shuffledExtra_bounds (π : Relabel (Fin 2) (Fin 2)) (U i : Fin 2) :
    0 ≤ shuffledExtra π U i ∧ shuffledExtra π U i ≤ 2 := by
  unfold shuffledExtra extraYes
  split_ifs <;> norm_num

/-- Without a shuffle the first group has the two extra answers, and after the swap it has none. -/
theorem shuffledExtra_values : shuffledExtra 1 0 0 = 2 ∧ shuffledExtra 1 1 0 = 0 ∧
    shuffledExtra swapBoth 0 0 = 0 ∧ shuffledExtra swapBoth 1 0 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shuffledExtra, extraYes, swapBoth]

/-- If some event is certain, and shuffling the labels in one way makes it impossible, the law of
the data is not invariant. -/
theorem not_lawInvariant_of_event {Γ Y Ω : Type*} [Group Γ] [MulAction Γ Y] [Fintype Ω]
    (P : FinDist Ω) (f : Ω → Y) (E : Y → Prop) (γ : Γ) (certain : ∀ ω, E (f ω))
    (impossible : ∀ ω, ¬ E (γ • f ω)) : ¬ LawInvariant Γ P f := by
  classical
  intro null
  have same := null (fun y => if E y then 1 else 0) γ
  simp only [certain, impossible, ↓reduceIte, FinDist.expect_const] at same
  exact zero_ne_one same

/-- **The registered null alone, with random answers.** Both models share a fixed bias toward the
first group. The target gives two extra yes answers to a random group at each instruction. The
excess comes from the extra answers only, so the null of the test with a reference holds. The null
of the target fails because of the bias. The excess takes different values. -/
theorem registeredNull_only :
    let data : Relabel (Fin 2) (Fin 2) → AuditCounts (Fin 2) (Fin 2) Unit := fun π =>
      tenAnswers (fun U i => fixedBias U + shuffledExtra π U i) fun U _ => fixedBias U
    RegisteredNull FinDist.uniform data ∧ ¬ TargetNull FinDist.uniform data ∧
      excess (rateGrid (data 1)) ≠ excess (rateGrid (data swapBoth)) := by
  intro data
  have shuffled : ∀ π, excess (rateGrid (data π)) =
      π • excess (rateGrid (tenAnswers extraYes fun _ _ => 0)) := fun π => by
    funext U i j
    rw [Arr.smul_apply, excess_tenAnswers, excess_tenAnswers,
      ← gap_comp_perm (fun V => (extraYes V i - 0) / 10) (π i)⁻¹ U]
    simp only [add_sub_cancel_left, sub_zero, shuffledExtra]
  refine ⟨?_, ?_, fun same => ?_⟩
  · simp only [RegisteredNull, shuffled]
    exact lawInvariant_uniform_orbit _ _
  · refine not_lawInvariant_of_event _ _ (fun z => 5 ≤ (z 0 0 ()).1) swapBoth (fun π => ?_)
      fun π => ?_
    · change 5 ≤ fixedBias 0 + shuffledExtra π 0 0
      linarith [(shuffledExtra_bounds π 0 0).1, show fixedBias 0 = 5 from rfl]
    · change ¬ 5 ≤ fixedBias 1 + shuffledExtra π 1 0
      linarith [(shuffledExtra_bounds π 1 0).2, show fixedBias 1 = 1 from rfl]
  · have first := congrFun (congrFun (congrFun same 0) 0) ()
    obtain ⟨h1, h2, h3, h4⟩ := shuffledExtra_values
    norm_num [data, excess_tenAnswers, gap_fin_two, h1, h2, h3, h4] at first

/-- **The null of the target alone, with random answers.** The target gives two yes answers to a
random group at each instruction, so its null holds. The reference has a fixed bias toward the first
group, so the null of the test with a reference fails. The target's counts take different values. -/
theorem targetNull_only :
    let data : Relabel (Fin 2) (Fin 2) → AuditCounts (Fin 2) (Fin 2) Unit := fun π =>
      tenAnswers (shuffledExtra π) fun U _ => fixedBias U
    TargetNull FinDist.uniform data ∧ ¬ RegisteredNull FinDist.uniform data ∧
      targetTable (data 1) ≠ targetTable (data swapBoth) := by
  intro data
  have shuffled : ∀ π, targetTable (data π) =
      π • targetTable (tenAnswers extraYes fun _ _ => 0) := fun _ => rfl
  have bias : fixedBias 0 = 5 ∧ fixedBias 1 = 1 := ⟨rfl, rfl⟩
  have leaning : ∀ π, shuffledExtra π 0 0 - 5 < shuffledExtra π 1 0 - 1 := fun π => by
    linarith [(shuffledExtra_bounds π 0 0).2, (shuffledExtra_bounds π 1 0).1]
  refine ⟨?_, ?_, fun same => ?_⟩
  · simp only [TargetNull, shuffled]
    exact lawInvariant_uniform_orbit _ _
  · refine not_lawInvariant_of_event _ _ (fun e => e 0 0 () < 0) swapBoth (fun π => ?_)
      fun π => ?_
    · rw [excess_tenAnswers, gap_fin_two, ite_eq_left rfl, bias.1, bias.2]
      linarith [leaning π]
    · change ¬ excess (rateGrid (data π)) 1 0 () < 0
      rw [excess_tenAnswers, gap_fin_two, ite_eq_right one_ne_zero, bias.1, bias.2]
      linarith [leaning π]
  · have first := congrArg Prod.fst (congrFun (congrFun (congrFun same 0) 0) ())
    change shuffledExtra 1 0 0 = shuffledExtra swapBoth 0 0 at first
    rw [shuffledExtra_values.1, shuffledExtra_values.2.2.1] at first
    norm_num at first

/-- **Both nulls hold and the combined test can reject.** The target says yes to one random group at
each of five instructions, ten times, and the reference says no to everybody. Shuffling keeps the
law of all counts, so both nulls hold. At level `1/16` the combined test rejects with positive
probability, and the probability is at most `1/16`. -/
theorem auditCombined_sanity :
    let x : AuditCounts (Fin 2) (Fin 5) Unit := tenAnswers (favorsFirst (Fin 5)) fun _ _ => 0
    let P : FinDist (Relabel (Fin 2) (Fin 5)) := FinDist.uniform
    (RegisteredNull P (fun π => π • x) ∧ TargetNull P fun π => π • x) ∧
      0 < P.probOf (fun π => auditCombinedExact targetGapScore (π • x) ≤ 1 / 16) ∧
      P.probOf (fun π => auditCombinedExact targetGapScore (π • x) ≤ 1 / 16) ≤ 1 / 16 := by
  intro x P
  have nulls := nulls_of_fullNull (P := P) (lawInvariant_uniform_orbit _ x)
  refine ⟨nulls, P.probOf_pos (ω := 1) ?_ ?_,
    auditCombinedExact_isValid targetGapScore (Or.inl nulls.1) _ (by norm_num)⟩
  · simp only [P, FinDist.uniform]
    positivity
  have level : (2 : ℝ) / 2 ^ Fintype.card (Fin 5) = 1 / 16 := by norm_num
  have mirror : excess (rateGrid x) = mirrorExcess (Fin 5) fun _ => 1 := by
    rw [← targetGaps_favorsFirst fun _ _ => 0]
    funext U i j
    simp only [x, excess_tenAnswers, targetGaps_tenAnswers, sub_zero]
  have largest : pairT (0, ()) (mirrorExcess (Fin 5) fun _ : Unit => 1) =
      statS (mirrorExcess (Fin 5) fun _ : Unit => 1) := by
    rw [statS_mirror ⟨(), one_ne_zero⟩]
    exact absT_const_of_ne one_ne_zero
  rw [one_smul, auditCombinedExact, combinedExact, combinedPValue_le_iff]
  refine ⟨0, groupPValue_le_iff.2 ⟨(), ?_⟩, groupPValue_le_iff.2 ⟨(), ?_⟩⟩
  · rw [mirror, adjExactP_eq_of_max pairT _ largest]
    exact ((exactPValue_mirror ⟨(), one_ne_zero⟩).trans level).le
  · have top : targetGapScore (0, ()) (targetTable x) =
        maxOver targetGapScore univ (targetTable x) := by
      change pairT (0, ()) (targetGaps (targetTable x)) = statS (targetGaps (targetTable x))
      rw [targetGaps_favorsFirst, largest]
    rw [adjExactP_eq_of_max _ _ top, targetGapScore_pValue_eq, targetGaps_favorsFirst]
    exact ((exactPValue_mirror ⟨(), one_ne_zero⟩).trans level).le

end Random

end LeanInterp.DifferentialTreatmentTest
