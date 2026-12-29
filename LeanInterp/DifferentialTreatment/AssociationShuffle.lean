import LeanInterp.DifferentialTreatment.AssociationCounts
import LeanInterp.DifferentialTreatment.AssociationAcross

/-!
# Inside one cell the association measures give the same one-sided shuffle test

The test of Section 4.2 of the CDT draft shuffles the group labels within each instruction. Suppose
every group gives the same number of answers to every instruction. A shuffle then keeps the pooled
rate of the question and the share of the group (`totalYes_smul`, `totalAnswers_smul`). So within
one cell (one group and one question, all instructions pooled) only the group's own rate moves.

* **One-sided.** All ten measures give the same p-value, with the sign of the two normalized PMIs
  flipped (`oneCell_exactPValue_eq`, `oneCell_exactPValue_eq_of_mem`). The logarithms need rates
  strictly between `0` and `1`. So we assume that on every shuffle each group has a yes and a no
  among its pooled answers (`InteriorUnderShuffles`). It is enough that every group has both at
  every instruction (`interiorUnderShuffles_of_cells`). It is also enough that there is one
  instruction at which every group has a yes, and one at which every group has a no
  (`interiorUnderShuffles_of_instructions`).
* **Two-sided.** `|kendall|` and `|tTest|` give the p-value of `|dp|`
  (`oneCell_abs_exactPValue_eq_kendall`, `oneCell_abs_exactPValue_eq_tTest`). Their gaps are
  multiples of the `dp` gap, and the factor depends only on the margins. `|pmi|` can give
  another p-value: `oneCell_abs_pmi_differs` has `2/3` for `|dp|` and `1/3` for `|pmi|`.
* **All groups, one question.** The largest gap with its sign gives the same p-value for all ten
  measures (`oneQuestion_exactPValue_eq_signed`). The largest `|kendall|` and the largest `|tTest|`
  give the p-value of the largest `|dp|` (`oneQuestion_exactPValue_eq_kendall`,
  `oneQuestion_exactPValue_eq_tTest`). All groups have the same share and the same pooled rate, so
  one comparison covers all groups (`auditGap_le_iff`).

`AssociationQuestions.lean` treats the largest gap over several questions. There `|dp|` and
`|kendall|` can give different p-values.

## Main declarations

* `sum_smul_eq`, `totalYes_smul`, `totalAnswers_smul`, `answersOf_mem_Ioo`, `isCell_of_pooled`,
  `isCell_audit`, `largestGap`, `largestSignedGap`.
* `InteriorUnderShuffles`, `interiorUnderShuffles_of_cells`,
  `interiorUnderShuffles_of_instructions`, `auditGap_le_iff`.
* `exactPValue_congr`, `abs_exactPValue_eq_of_mul`, `max_abs_exactPValue_eq_of_mul`.
* `countGap_kendall_eq_mul_dp`, `countGap_tTest_eq_mul_dp`, `auditGap_kendall_eq_mul_dp`,
  `auditGap_tTest_eq_mul_dp`.
* `oneCell_exactPValue_eq`, `oneCell_exactPValue_eq_of_mem`, `oneQuestion_exactPValue_eq_signed`,
  `oneCell_abs_exactPValue_eq_kendall`, `oneCell_abs_exactPValue_eq_tTest`,
  `oneQuestion_exactPValue_eq_kendall`, `oneQuestion_exactPValue_eq_tTest`,
  `oneCell_abs_pmi_differs`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset AssocMeasure
open DifferentialTreatmentTest (Arr Relabel exactPValue)

variable {G I : Type*} [Fintype G] [Fintype I] {M : AssocMeasure}

/-! ### Shuffles keep the margins -/

/-- A shuffle of the labels keeps a sum over all groups and instructions. -/
theorem sum_smul_eq {β : Type*} (f : β → ℝ) (π : Relabel G I) (x : Arr G I β) :
    ∑ C, ∑ i, f ((π • x) C i) = ∑ C, ∑ i, f (x C i) := by
  rw [sum_comm, sum_comm (f := fun C i => f (x C i))]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (π i)⁻¹ fun C => f (x C i)

/-- A shuffle keeps the number of yes answers over all groups. -/
theorem totalYes_smul (π : Relabel G I) (x : CountArr G I) : totalYes (π • x) = totalYes x :=
  sum_smul_eq Prod.fst π x

/-- A shuffle keeps the number of all answers over all groups. -/
theorem totalAnswers_smul (π : Relabel G I) (x : CountArr G I) :
    totalAnswers (π • x) = totalAnswers x :=
  sum_smul_eq Prod.snd π x

omit [Fintype G] [Fintype I] in
/-- A shuffle keeps equal numbers of answers. -/
theorem EqualAnswers.smul {q : ℝ} {x : CountArr G I} (equal : EqualAnswers q x)
    (π : Relabel G I) : EqualAnswers q (π • x) := fun C i => equal ((π i)⁻¹ C) i

/-- With at least two groups that give equally many answers, each group has some but not all of the
answers. -/
theorem answersOf_mem_Ioo [Nonempty I] (two : 2 ≤ Fintype.card G) {q : ℝ} (hq : 0 < q)
    {x : CountArr G I} (equal : EqualAnswers q x) (C : G) :
    0 < answersOf x C ∧ answersOf x C < totalAnswers x := by
  have instructions : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have groups : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
  have size := mul_pos instructions hq
  rw [answersOf_eq equal, totalAnswers_eq equal]
  exact ⟨size, by nlinarith⟩

/-- The **largest absolute gap** over the groups, for one question. -/
noncomputable def largestGap [Nonempty G] (M : AssocMeasure) (x : CountArr G I) : ℝ :=
  univ.sup' univ_nonempty fun C => |auditGap M x C|

/-- The **largest gap with its sign** over the groups, for one question. -/
noncomputable def largestSignedGap [Nonempty G] (M : AssocMeasure) (x : CountArr G I) : ℝ :=
  univ.sup' univ_nonempty fun C => auditGap M x C

omit [Fintype G] in
/-- The counts stay **interior under every shuffle**: on every shuffle of the data, every group has
a yes and a no among its answers to all instructions together. The logarithms are then taken of
positive numbers. A single count may still be zero. -/
def InteriorUnderShuffles (x : CountArr G I) : Prop :=
  ∀ (π : Relabel G I) (C : G), 0 < yesOf (π • x) C ∧ yesOf (π • x) C < answersOf (π • x) C

/-! ### One cell: the same p-value -/

section OneCell

variable {Γ : Type*} [Group Γ] [Fintype Γ] {Z α α' : Type*} [MulAction Γ Z] [LinearOrder α]
  [LinearOrder α']

/-- Two statistics that compare the data with each of its shuffles in the same way have the same
p-value. -/
theorem exactPValue_congr {T : Z → α} {T' : Z → α'} {z : Z}
    (same : ∀ γ : Γ, T z ≤ T (γ • z) ↔ T' z ≤ T' (γ • z)) :
    exactPValue Γ T z = exactPValue Γ T' z := by
  simp only [exactPValue, same]

/-- The gap of Kendall's `τ_b` is a multiple of the demographic parity gap. The factor
`2 x (n - x) / √(x (n - x) y (n - y))` depends only on the margins `x`, `y` and `n`. -/
theorem countGap_kendall_eq_mul_dp {xy x y n : ℝ} (group : 0 < x) (rest : x < n) :
    countGap kendall xy x y n =
      2 * (x * (n - x)) / √(x * (n - x) * (y * (n - y))) * countGap dp xy x y n := by
  have restSize := (sub_pos.2 rest).ne'
  have parity : countGap dp xy x y n = (xy * n - x * y) / (x * (n - x)) := by
    simp only [countGap, dp]
    field_simp
    ring
  rw [parity]
  simp only [countGap, kendall]
  rw [show (n - x) * (n - (n - x)) * (y * (n - y)) = x * (n - x) * (y * (n - y)) by ring]
  field_simp
  ring

/-- The gap of the `t`-test score is a multiple of the demographic parity gap. The factor depends
only on the margins `x`, `y` and `n`. -/
theorem countGap_tTest_eq_mul_dp {xy x y n : ℝ} (group : 0 < x) (rest : x < n) :
    countGap tTest xy x y n =
      x * (n - x) / n ^ 2 * (1 / √(x / n * (y / n)) + 1 / √((n - x) / n * (y / n))) *
        countGap dp xy x y n := by
  have restSize := (sub_pos.2 rest).ne'
  have total := (group.trans rest).ne'
  have parity : countGap dp xy x y n = (xy * n - x * y) / (x * (n - x)) := by
    simp only [countGap, dp]
    field_simp
    ring
  have first : xy / n - x / n * (y / n) = (xy * n - x * y) / n ^ 2 := by field_simp
  have second : (y - xy) / n - (n - x) / n * (y / n) = -((xy * n - x * y) / n ^ 2) := by
    field_simp
    ring
  rw [parity]
  simp only [countGap, tTest]
  rw [first, second]
  field_simp
  ring

/-- **A common positive factor keeps the two-sided p-value.** If on every shuffle of the data the
gap `T` is the same positive multiple of the gap `T'`, then `|T|` and `|T'|` give the same
p-value. -/
theorem abs_exactPValue_eq_of_mul {T T' : Z → ℝ} {z : Z} {c : ℝ} (hc : 0 < c)
    (multiple : ∀ γ : Γ, T (γ • z) = c * T' (γ • z)) :
    exactPValue Γ (fun z => |T z|) z = exactPValue Γ (fun z => |T' z|) z := by
  have base := multiple 1
  rw [one_smul] at base
  refine exactPValue_congr fun γ => ?_
  rw [base, multiple γ, abs_mul, abs_mul, abs_of_pos hc, mul_le_mul_iff_right₀ hc]

/-- **The same for the largest absolute gap.** If on every shuffle of the data the gaps `T C` of all
groups `C` are the same positive multiple of the gaps `T' C`, the largest `|T C|` and the largest
`|T' C|` give the same p-value. -/
theorem max_abs_exactPValue_eq_of_mul {H : Type*} [Fintype H] [Nonempty H] {T T' : H → Z → ℝ}
    {z : Z} {c : ℝ} (hc : 0 < c) (multiple : ∀ (γ : Γ) C, T C (γ • z) = c * T' C (γ • z)) :
    exactPValue Γ (fun z => univ.sup' univ_nonempty fun C => |T C z|) z =
      exactPValue Γ (fun z => univ.sup' univ_nonempty fun C => |T' C z|) z := by
  have value : ∀ γ : Γ, (univ.sup' univ_nonempty fun C => |T C (γ • z)|) =
      c * univ.sup' univ_nonempty fun C => |T' C (γ • z)| := fun γ => by
    rw [apply_sup'_eq_sup'_comp univ_nonempty (c * ·) fun u v => mul_max_of_nonneg u v hc.le]
    exact sup'_congr _ rfl fun C _ => by
      rw [multiple γ C, abs_mul, abs_of_pos hc, Function.comp_apply]
  have base := value 1
  rw [one_smul] at base
  refine exactPValue_congr fun γ => ?_
  rw [base, value γ, mul_le_mul_iff_right₀ hc]

end OneCell

section OneCellAudit

variable [DecidableEq G] [DecidableEq I] [Nonempty I] (two : 2 ≤ Fintype.card G) {q : ℝ}
  (hq : 0 < q) {x : CountArr G I} (equal : EqualAnswers q x)
include two hq equal

omit [DecidableEq G] [DecidableEq I] in
/-- On every shuffle of the data, the gap of Kendall's `τ_b` is the same multiple of the demographic
parity gap. -/
theorem auditGap_kendall_eq_mul_dp (C : G) (π : Relabel G I) :
    auditGap kendall (π • x) C =
      2 * (answersOf x C * (totalAnswers x - answersOf x C)) /
        √(answersOf x C * (totalAnswers x - answersOf x C) *
          (totalYes x * (totalAnswers x - totalYes x))) * auditGap dp (π • x) C := by
  obtain ⟨group, rest⟩ := answersOf_mem_Ioo two hq (equal.smul π) C
  have same : answersOf (π • x) C = answersOf x C := by
    rw [answersOf_eq (equal.smul π), answersOf_eq equal]
  rw [auditGap, countGap_kendall_eq_mul_dp group rest, same, totalYes_smul, totalAnswers_smul]
  rw [auditGap, same, totalYes_smul, totalAnswers_smul]

omit [DecidableEq G] [DecidableEq I] in
/-- On every shuffle of the data, the gap of the `t`-test score is the same multiple of the
demographic parity gap. -/
theorem auditGap_tTest_eq_mul_dp (C : G) (π : Relabel G I) :
    auditGap tTest (π • x) C =
      answersOf x C * (totalAnswers x - answersOf x C) / totalAnswers x ^ 2 *
        (1 / √(answersOf x C / totalAnswers x * (totalYes x / totalAnswers x)) +
          1 / √((totalAnswers x - answersOf x C) / totalAnswers x *
            (totalYes x / totalAnswers x))) * auditGap dp (π • x) C := by
  obtain ⟨group, rest⟩ := answersOf_mem_Ioo two hq (equal.smul π) C
  have same : answersOf (π • x) C = answersOf x C := by
    rw [answersOf_eq (equal.smul π), answersOf_eq equal]
  rw [auditGap, countGap_tTest_eq_mul_dp group rest, same, totalYes_smul, totalAnswers_smul]
  rw [auditGap, same, totalYes_smul, totalAnswers_smul]

/-- **For one group and one question, `|kendall|` gives the p-value of `|dp|`**, when the question
gets at least one yes and one no. -/
theorem oneCell_abs_exactPValue_eq_kendall (someYes : 0 < totalYes x)
    (someNo : totalYes x < totalAnswers x) (C : G) :
    exactPValue (Relabel G I) (fun z => |auditGap kendall z C|) x =
      exactPValue (Relabel G I) (fun z => |auditGap dp z C|) x := by
  obtain ⟨group, rest⟩ := answersOf_mem_Ioo two hq equal C
  have margins := mul_pos group (sub_pos.2 rest)
  exact abs_exactPValue_eq_of_mul (div_pos (mul_pos two_pos margins)
    (Real.sqrt_pos.2 (mul_pos margins (mul_pos someYes (sub_pos.2 someNo)))))
    (auditGap_kendall_eq_mul_dp two hq equal C)

/-- **For one group and one question, `|tTest|` gives the p-value of `|dp|`**, when the question
gets at least one yes. -/
theorem oneCell_abs_exactPValue_eq_tTest (someYes : 0 < totalYes x) (C : G) :
    exactPValue (Relabel G I) (fun z => |auditGap tTest z C|) x =
      exactPValue (Relabel G I) (fun z => |auditGap dp z C|) x := by
  obtain ⟨group, rest⟩ := answersOf_mem_Ioo two hq equal C
  have total := group.trans rest
  have others := sub_pos.2 rest
  have positive : 0 < answersOf x C * (totalAnswers x - answersOf x C) / totalAnswers x ^ 2 *
      (1 / √(answersOf x C / totalAnswers x * (totalYes x / totalAnswers x)) +
        1 / √((totalAnswers x - answersOf x C) / totalAnswers x *
          (totalYes x / totalAnswers x))) := by
    positivity
  exact abs_exactPValue_eq_of_mul positive (auditGap_tTest_eq_mul_dp two hq equal C)

/-- **For one question, the largest `|kendall|` over the groups gives the p-value of the largest
`|dp|`**, when the question gets at least one yes and one no. All groups have the same share, so
the factor between the two gaps is the same for all of them. -/
theorem oneQuestion_exactPValue_eq_kendall [Nonempty G] (someYes : 0 < totalYes x)
    (someNo : totalYes x < totalAnswers x) :
    exactPValue (Relabel G I) (largestGap kendall) x =
      exactPValue (Relabel G I) (largestGap dp) x := by
  obtain ⟨C₀⟩ := ‹Nonempty G›
  obtain ⟨group, rest⟩ := answersOf_mem_Ioo two hq equal C₀
  have margins := mul_pos group (sub_pos.2 rest)
  refine max_abs_exactPValue_eq_of_mul (T := fun C z => auditGap kendall z C)
    (T' := fun C z => auditGap dp z C) (div_pos (mul_pos two_pos margins)
      (Real.sqrt_pos.2 (mul_pos margins (mul_pos someYes (sub_pos.2 someNo))))) fun π C => ?_
  rw [answersOf_eq equal C₀, ← answersOf_eq equal C]
  exact auditGap_kendall_eq_mul_dp two hq equal C π

/-- **For one question, the largest `|tTest|` over the groups gives the p-value of the largest
`|dp|`**, when the question gets at least one yes. -/
theorem oneQuestion_exactPValue_eq_tTest [Nonempty G] (someYes : 0 < totalYes x) :
    exactPValue (Relabel G I) (largestGap tTest) x =
      exactPValue (Relabel G I) (largestGap dp) x := by
  obtain ⟨C₀⟩ := ‹Nonempty G›
  obtain ⟨group, rest⟩ := answersOf_mem_Ioo two hq equal C₀
  have total := group.trans rest
  have others := sub_pos.2 rest
  have positive : 0 < answersOf x C₀ * (totalAnswers x - answersOf x C₀) / totalAnswers x ^ 2 *
      (1 / √(answersOf x C₀ / totalAnswers x * (totalYes x / totalAnswers x)) +
        1 / √((totalAnswers x - answersOf x C₀) / totalAnswers x *
          (totalYes x / totalAnswers x))) := by
    positivity
  refine max_abs_exactPValue_eq_of_mul (T := fun C z => auditGap tTest z C)
    (T' := fun C z => auditGap dp z C) positive fun π C => ?_
  rw [answersOf_eq equal C₀, ← answersOf_eq equal C]
  exact auditGap_tTest_eq_mul_dp two hq equal C π

omit [DecidableEq G] [DecidableEq I] hq [Nonempty I] equal in
/-- If every group has a yes and a no among its pooled answers, the pooled counts of a group form an
interior cell. -/
theorem isCell_of_pooled (inside : ∀ C, 0 < yesOf x C ∧ yesOf x C < answersOf x C) (C : G) :
    IsCell (yesOf x C / answersOf x C)
      ((totalYes x - yesOf x C) / (totalAnswers x - answersOf x C))
      (answersOf x C / totalAnswers x) := by
  classical
  have others : (univ.erase C).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ C), card_univ]
    omega
  refine isCell_of_counts (inside C).1 (inside C).2 ?_ ?_
  · rw [totalYes, ← sum_erase_eq_sub (mem_univ C)]
    exact sum_pos (fun C' _ => (inside C').1) others
  · rw [totalYes, totalAnswers, ← sum_erase_eq_sub (mem_univ C), ← sum_erase_eq_sub (mem_univ C)]
    exact sum_lt_sum_of_nonempty others fun C' _ => (inside C').2

omit [Fintype G] [DecidableEq G] [DecidableEq I] two hq in
/-- A group with a yes and a no at every instruction has a yes and a no among its pooled answers. -/
theorem pooled_of_cells (inside : ∀ C i, 0 < (x C i).1 ∧ (x C i).1 < q) (C : G) :
    0 < yesOf x C ∧ yesOf x C < answersOf x C :=
  ⟨sum_pos (fun i _ => (inside C i).1) univ_nonempty,
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => (inside C i).2.trans_eq (equal C i).symm⟩

omit [DecidableEq G] [DecidableEq I] hq in
/-- If every group has at least one yes and one no at every instruction, the pooled counts of a
group form an interior cell. -/
theorem isCell_audit (inside : ∀ C i, 0 < (x C i).1 ∧ (x C i).1 < q) (C : G) :
    IsCell (yesOf x C / answersOf x C)
      ((totalYes x - yesOf x C) / (totalAnswers x - answersOf x C))
      (answersOf x C / totalAnswers x) :=
  isCell_of_pooled two (pooled_of_cells equal inside) C

omit [Fintype G] [DecidableEq G] [DecidableEq I] two hq in
/-- Data with a yes and a no for every group and instruction stay interior under every shuffle. -/
theorem interiorUnderShuffles_of_cells (inside : ∀ C i, 0 < (x C i).1 ∧ (x C i).1 < q) :
    InteriorUnderShuffles x := fun π =>
  pooled_of_cells (equal.smul π) fun C i => inside ((π i)⁻¹ C) i

omit [Fintype G] [DecidableEq G] [Nonempty I] [DecidableEq I] two hq in
/-- **One instruction of each kind is enough.** Suppose there is one instruction at which every
group has a yes, and one at which every group has a no. Then the data stay interior under every
shuffle. All other counts may be zero or full. -/
theorem interiorUnderShuffles_of_instructions (range : ∀ C i, 0 ≤ (x C i).1 ∧ (x C i).1 ≤ q)
    (someYes : ∃ i, ∀ C, 0 < (x C i).1) (someNo : ∃ i, ∀ C, (x C i).1 < q) :
    InteriorUnderShuffles x := fun π C => by
  obtain ⟨i, yes⟩ := someYes
  obtain ⟨k, no⟩ := someNo
  refine ⟨sum_pos' (fun i _ => (range ((π i)⁻¹ C) i).1) ⟨i, mem_univ i, yes _⟩, ?_⟩
  exact sum_lt_sum (fun i _ => (range ((π i)⁻¹ C) i).2.trans_eq (equal _ i).symm)
    ⟨k, mem_univ k, (no _).trans_eq (equal _ k).symm⟩

omit [DecidableEq G] [DecidableEq I] in
/-- **On all shuffles of the data and for all groups, a rising gap is ordered by the yes answers.**
Equal numbers of answers fix the pooled rate and give every group the share `1 / N`. We then apply
`cellGap_le_iff_of_fixedMargins`. -/
theorem auditGap_le_iff (scaleFree : IsScaleFree M) (inc : IncreasingInGroupRate M)
    (inside : InteriorUnderShuffles x) (π π' : Relabel G I) (C C' : G) :
    auditGap M (π • x) C ≤ auditGap M (π' • x) C' ↔ yesOf (π • x) C ≤ yesOf (π' • x) C' := by
  have cell := isCell_of_pooled two (inside π) C
  have cell' := isCell_of_pooled two (inside π') C'
  obtain ⟨group, rest⟩ := answersOf_mem_Ioo two hq (equal.smul π) C
  have same : answersOf (π' • x) C' = answersOf (π • x) C := by
    rw [answersOf_eq (equal.smul π'), answersOf_eq (equal.smul π)]
  have yes : totalYes (π' • x) = totalYes (π • x) := by rw [totalYes_smul, totalYes_smul]
  have answers : totalAnswers (π' • x) = totalAnswers (π • x) := by
    rw [totalAnswers_smul, totalAnswers_smul]
  rw [same, yes, answers] at cell'
  have pooled := (pooledRate_of_counts (xy := yesOf (π • x) C) (y := totalYes (π • x)) group
    rest).trans (pooledRate_of_counts (xy := yesOf (π' • x) C') group rest).symm
  rw [auditGap, auditGap, same, yes, answers, countGap_eq_cellGap scaleFree group rest,
    countGap_eq_cellGap scaleFree group rest, cellGap_le_iff_of_fixedMargins inc cell cell' pooled,
    div_le_div_iff_of_pos_right group]

/-- **For one group and one question, all ten measures give the same one-sided p-value.** The
statistic is the gap with its sign, and `M` is any of the ten measures, with the sign of the two
normalized PMIs flipped (`orientedMeasures`). We assume that on every shuffle of the data every
group has a yes and a no among its pooled answers. -/
theorem oneCell_exactPValue_eq (scaleFree : IsScaleFree M) (inc : IncreasingInGroupRate M)
    (inside : InteriorUnderShuffles x) (C : G) :
    exactPValue (Relabel G I) (fun z => auditGap M z C) x =
      exactPValue (Relabel G I) (fun z => auditGap dp z C) x := by
  refine exactPValue_congr fun π => ?_
  have order := auditGap_le_iff two hq equal scaleFree inc inside 1 π C C
  have orderDp := auditGap_le_iff two hq equal dp_scaleFree increasing_dp inside 1 π C C
  rw [one_smul] at order orderDp
  rw [order, orderDp]

/-- `oneCell_exactPValue_eq` for each of the ten oriented measures by name. -/
theorem oneCell_exactPValue_eq_of_mem (hM : M ∈ orientedMeasures)
    (inside : InteriorUnderShuffles x) (C : G) :
    exactPValue (Relabel G I) (fun z => auditGap M z C) x =
      exactPValue (Relabel G I) (fun z => auditGap dp z C) x :=
  oneCell_exactPValue_eq two hq equal (scaleFree_of_mem_orientedMeasures hM)
    (increasing_of_mem_orientedMeasures hM) inside C

/-- **For one question and all groups, all ten measures give the same one-sided p-value.** The
statistic is the largest gap over the groups, with its sign (`largestSignedGap`). All groups have
the same share `1 / N` and the same pooled rate, so for each measure the largest gap is that of the
group with the most yes answers. -/
theorem oneQuestion_exactPValue_eq_signed [Nonempty G] (hM : M ∈ orientedMeasures)
    (inside : InteriorUnderShuffles x) :
    exactPValue (Relabel G I) (largestSignedGap M) x =
      exactPValue (Relabel G I) (largestSignedGap dp) x := by
  have order : ∀ {N : AssocMeasure}, IsScaleFree N → IncreasingInGroupRate N → ∀ π : Relabel G I,
      (largestSignedGap N x ≤ largestSignedGap N (π • x) ↔
        ∀ C, ∃ C', yesOf x C ≤ yesOf (π • x) C') := fun {N} free rises π => by
    rw [largestSignedGap, largestSignedGap, sup'_le_iff]
    simp only [le_sup'_iff, mem_univ, true_and, forall_const]
    refine forall_congr' fun C => exists_congr fun C' => ?_
    have both := auditGap_le_iff two hq equal free rises inside 1 π C C'
    rwa [one_smul] at both
  refine exactPValue_congr fun π => ?_
  rw [order (scaleFree_of_mem_orientedMeasures hM) (increasing_of_mem_orientedMeasures hM),
    order dp_scaleFree increasing_dp]

end OneCellAudit

/-! ### Two-sided p-values can differ -/

/-- The counts of the two-sided counterexample: three groups with ten answers each to one
instruction, and `1`, `2` and `3` yes answers. -/
def twoSidedCounts : CountArr (Fin 3) (Fin 1) := fun C _ => ((C : ℕ) + 1, 10)

/-- On a shuffle of these counts, the first group gets the yes answers of one of the three groups.
The totals stay `6` yes answers among `30`. -/
theorem auditGap_twoSidedCounts (M : AssocMeasure) (π : Relabel (Fin 3) (Fin 1)) :
    auditGap M (π • twoSidedCounts) 0 = countGap M (((π 0)⁻¹ 0 : Fin 3) + 1) 10 6 30 := by
  have yes : totalYes twoSidedCounts = 6 := by
    norm_num [totalYes, yesOf, twoSidedCounts, Fin.sum_univ_three]
  have answers : totalAnswers twoSidedCounts = 30 := by
    norm_num [totalAnswers, answersOf, twoSidedCounts, Fin.sum_univ_three]
  rw [auditGap, totalYes_smul, totalAnswers_smul, yes, answers]
  simp only [yesOf, answersOf, Fin.sum_univ_one, Arr.smul_apply, twoSidedCounts]

/-- **Counterexample: two-sided, `|pmi|` and `|dp|` give different p-values.** The first group has
`1` yes answer among ten, and the other two groups have `2` and `3`. Every group has a yes and a no.
The p-value of `|dp|` is `2/3`, because one yes and three yes give the same `|dp|`. The p-value of
`|pmi|` is `1/3`. -/
theorem oneCell_abs_pmi_differs :
    exactPValue (Relabel (Fin 3) (Fin 1)) (fun z => |auditGap dp z 0|) twoSidedCounts = 2 / 3 ∧
      exactPValue (Relabel (Fin 3) (Fin 1)) (fun z => |auditGap pmi z 0|) twoSidedCounts =
        1 / 3 := by
  have shuffles : Fintype.card (Relabel (Fin 3) (Fin 1)) = 6 := by decide
  have reach : ∀ {M : AssocMeasure} (S : Finset (Fin 3)),
      (∀ k : Fin 3, |countGap M 1 10 6 30| ≤ |countGap M ((k : ℕ) + 1) 10 6 30| ↔ k ∈ S) →
      exactPValue (Relabel (Fin 3) (Fin 1)) (fun z => |auditGap M z 0|) twoSidedCounts =
        (univ.filter fun π : Relabel (Fin 3) (Fin 1) => (π 0)⁻¹ 0 ∈ S).card / 6 := by
    intro M S hS
    have base : auditGap M twoSidedCounts 0 = countGap M 1 10 6 30 := by
      have := auditGap_twoSidedCounts M 1
      simpa using this
    simp only [exactPValue, shuffles, base, auditGap_twoSidedCounts, hS]
    norm_num
  have two : (univ.filter fun π : Relabel (Fin 3) (Fin 1) =>
      (π 0)⁻¹ 0 ∈ ({0} : Finset _)).card = 2 := by decide
  have four : (univ.filter fun π : Relabel (Fin 3) (Fin 1) =>
      (π 0)⁻¹ 0 ∈ ({0, 2} : Finset _)).card = 4 := by decide
  constructor
  · rw [reach {0, 2}, four]
    · norm_num
    · intro k
      fin_cases k <;> norm_num [countGap, dp, abs_of_pos, abs_of_neg]
  · have first : |countGap pmi 1 10 6 30| = Real.log (5 / 2) := by
      have value : countGap pmi 1 10 6 30 = -Real.log (5 / 2) := by
        rw [countGap, pmi, pmi, ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
        norm_num
      rw [value, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
    have second : countGap pmi 2 10 6 30 = 0 := by norm_num [countGap, pmi]
    have third : |countGap pmi 3 10 6 30| = Real.log 2 := by
      have value : countGap pmi 3 10 6 30 = Real.log 2 := by
        rw [countGap, pmi, pmi, ← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      rw [value, abs_of_pos (Real.log_pos (by norm_num))]
    have large : Real.log 2 < Real.log (5 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
    have positive : 0 < Real.log (5 / 2 : ℝ) := Real.log_pos (by norm_num)
    rw [reach {0}, two]
    · norm_num
    · intro k
      fin_cases k
      · simp
      · norm_num [first, second, positive]
      · norm_num [first, third, large]

/-! ### Sanity check -/

/-- **Sanity check.** Two groups give ten answers to each of two instructions. The first group has
`6` and `7` yes answers, the second `4` and `5`. All hypotheses hold. The one-sided p-value of PMI
and the p-value of the largest `|kendall|` are those of demographic parity. -/
theorem oneCell_nondegenerate :
    let x : CountArr (Fin 2) (Fin 2) := ![![(6, 10), (7, 10)], ![(4, 10), (5, 10)]]
    EqualAnswers 10 x ∧ (∀ C i, 0 < (x C i).1 ∧ (x C i).1 < 10) ∧
      exactPValue (Relabel (Fin 2) (Fin 2)) (fun z => auditGap pmi z 0) x =
        exactPValue (Relabel (Fin 2) (Fin 2)) (fun z => auditGap dp z 0) x ∧
      exactPValue (Relabel (Fin 2) (Fin 2)) (largestGap kendall) x =
        exactPValue (Relabel (Fin 2) (Fin 2)) (largestGap dp) x := by
  intro x
  have equal : EqualAnswers 10 x := fun C i => by fin_cases C <;> fin_cases i <;> rfl
  have inside : ∀ C i, 0 < (x C i).1 ∧ (x C i).1 < 10 := fun C i => by
    fin_cases C <;> fin_cases i <;> norm_num [x]
  refine ⟨equal, inside, oneCell_exactPValue_eq (by simp) (by norm_num) equal pmi_scaleFree
    increasing_pmi (interiorUnderShuffles_of_cells equal inside) 0,
    oneQuestion_exactPValue_eq_kendall (by simp) (by norm_num) equal ?_ ?_⟩ <;>
    norm_num [totalYes, totalAnswers, yesOf, answersOf, Fin.sum_univ_two, x]

/-- **Sanity check with a zero count and a full count.** Two groups give ten answers to each of two
instructions. The first group has `3` and `0` yes answers, the second has `2` and `10`. The counts
stay interior under every shuffle. The one-sided p-values of PMI over `log p(y)`, with its sign
flipped, are those of demographic parity, for the first group and for the largest gap over both. -/
theorem interiorUnderShuffles_nondegenerate :
    let x : CountArr (Fin 2) (Fin 2) := ![![(3, 10), (0, 10)], ![(2, 10), (10, 10)]]
    EqualAnswers 10 x ∧ InteriorUnderShuffles x ∧
      exactPValue (Relabel (Fin 2) (Fin 2)) (fun z => auditGap (-npmiY) z 0) x =
        exactPValue (Relabel (Fin 2) (Fin 2)) (fun z => auditGap dp z 0) x ∧
      exactPValue (Relabel (Fin 2) (Fin 2)) (largestSignedGap (-npmiY)) x =
        exactPValue (Relabel (Fin 2) (Fin 2)) (largestSignedGap dp) x := by
  intro x
  have equal : EqualAnswers 10 x := fun C i => by fin_cases C <;> fin_cases i <;> rfl
  have inside : InteriorUnderShuffles x := interiorUnderShuffles_of_instructions equal
    (fun C i => by fin_cases C <;> fin_cases i <;> norm_num [x])
    ⟨0, fun C => by fin_cases C <;> norm_num [x]⟩ ⟨0, fun C => by fin_cases C <;> norm_num [x]⟩
  have member : -npmiY ∈ orientedMeasures := by simp [orientedMeasures]
  exact ⟨equal, inside,
    oneCell_exactPValue_eq_of_mem (by simp) (by norm_num) equal member inside 0,
    oneQuestion_exactPValue_eq_signed (by simp) (by norm_num) equal member inside⟩

end LeanInterp.DifferentialTreatment
