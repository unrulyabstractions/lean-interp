import LeanInterp.DifferentialTreatmentTest.IdentifiedGroup
import LeanInterp.DifferentialTreatmentTest.SignedStatistic

/-!
# Worked examples for the current naming rule

All examples share one small audit, the **contest audit**, with three groups and two instructions.
Every base rate is `0`. Each axis is of one of two kinds. On a **steady axis** group `0` moves by
the same amount at both instructions, so its spread is zero and its statistic is infinite. On an
**uneven axis** group `1` moves by slightly different amounts at the two instructions, so its
statistic is large and finite. The table gives the excess of each group at the two instructions, and
its `|t|`.

| Group | Steady axis | `|t|` | Uneven axis | `|t|` |
|---|---|---|---|---|
| 0 | `3/4`, `3/4` | `∞` | `−3/4`, `1/20` | `7/8` |
| 1 | `−3/4`, `0` | `1` | `3/4`, `13/20` | `14` |
| 2 | `0`, `−3/4` | `1` | `0`, `−7/10` | `1` |

We draw `R` shuffles that all swap groups `0` and `1` at the second instruction. This is one
possible draw of the Monte Carlo test. After this shuffle the largest `|t|` lies between `1` and
`8/7`. Group `0` on steady axes and group `1` on uneven axes exceed it, so their p-value is
`1/(R + 1)`. Every other pair has `|t| ≤ 1`, so its p-value is `1`. Only the first two kinds of pair
reject when `1/(R + 1) ≤ a < 1` (`mem_rejectSetMc_contest`). With `R = 19` the smaller p-value is
exactly `0.05`.

* `dominant_group_not_named`: three steady and four uneven axes. Group `0` has the largest
  statistic, `∞`, and three most differentiating behaviors. Group `1` has four. Nobody is named.
* `sanity_identified`: three steady axes. Group `0` is named, so the rule is not vacuous.
* `earlier_rule_names_current_does_not`: two steady axes. The earlier rule names group `0` and the
  current rule names no one.
* `sanity_identifyNull`: the complete null holds with three groups and random relabelling.
* `sanity_identify_axisNulls`: the hypothesis of `registered_identifyMc_le_of_axisNulls` holds for
  five axes, two of which carry a fixed effect, while the complete null fails.

`SignedStatisticExamples.lean` reuses this audit for the signed test.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-! ### The statistic on two instructions -/

/-- The mean of a column with two entries. -/
theorem colMean_fin_two (d : Fin 2 → ℝ) : colMean d = (d 0 + d 1) / 2 := by
  simp [colMean, Fin.sum_univ_two]

/-- The standard error `s / √m` of a column with two entries is half their distance. -/
theorem colSD_div_sqrt_fin_two (d : Fin 2 → ℝ) :
    colSD d / √(Fintype.card (Fin 2)) = |d 0 - d 1| / 2 := by
  have hss : (∑ i, (d i - colMean d) ^ 2) / ((Fintype.card (Fin 2) : ℝ) - 1) =
      2 * (|d 0 - d 1| / 2) ^ 2 := by
    rw [Fin.sum_univ_two, colMean_fin_two, div_pow, sq_abs]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    ring
  rw [colSD, hss, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  field_simp

/-- On two different entries `x` and `y`, the statistic is `t = (x + y) / |x − y|`. -/
theorem tStat_fin_two {d : Fin 2 → ℝ} (h : d 0 ≠ d 1) :
    tStat d = (((d 0 + d 1) / |d 0 - d 1| : ℝ) : EReal) := by
  have habs : |d 0 - d 1| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 h)
  have hsd : colSD d ≠ 0 := by
    intro h0
    have := colSD_div_sqrt_fin_two d
    rw [h0, zero_div] at this
    exact habs (by linarith)
  rw [tStat, ite_eq_right hsd, colSD_div_sqrt_fin_two, colMean_fin_two]
  congr 1
  field_simp

/-- On two different entries `x` and `y`, the two-sided statistic is `|t| = |x + y| / |x − y|`. -/
theorem absT_fin_two {d : Fin 2 → ℝ} (h : d 0 ≠ d 1) :
    absT d = ((|d 0 + d 1| / |d 0 - d 1| : ℝ) : EReal) := by
  rw [absT_eq_max, tStat_fin_two h, ← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_max,
    ← abs_eq_max_neg, abs_div, abs_abs]

/-! ### The audit -/

section Contest

variable {J : Type*}

/-- The target rates on a **steady axis**, by group and instruction. -/
noncomputable def steadyRate : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![0, 1 / 2], ![1 / 2, 0]]

/-- The target rates on a **uneven axis**, by group and instruction. -/
noncomputable def unevenRate : Fin 3 → Fin 2 → ℝ := ![![0, 1 / 2], ![1, 9 / 10], ![1 / 2, 0]]

/-- The **contest audit**: three groups and two instructions. The axes in `steady` are steady and
the others are uneven. Every reference rate is zero. -/
noncomputable def contestRates (steady : J → Bool) : RateGrid (Fin 3) (Fin 2) J :=
  fun c i j => (if steady j then steadyRate c i else unevenRate c i, 0)

/-- The excesses on a steady axis. -/
noncomputable def steadyExcess : Fin 3 → Fin 2 → ℝ :=
  ![![3 / 4, 3 / 4], ![-3 / 4, 0], ![0, -3 / 4]]

/-- The excesses on a uneven axis. -/
noncomputable def unevenExcess : Fin 3 → Fin 2 → ℝ :=
  ![![-3 / 4, 1 / 20], ![3 / 4, 13 / 20], ![0, -7 / 10]]

/-- The gap among three groups, written with the sum over all groups. -/
theorem gap_fin_three (p : Fin 3 → ℝ) (c : Fin 3) :
    gap p c = p c - (p 0 + p 1 + p 2 - p c) / 2 := by
  rw [gap, sum_erase_eq_sub (mem_univ c), Fin.sum_univ_three]
  norm_num

/-- The excesses of the contest audit are the two tables. -/
theorem excess_contestRates (steady : J → Bool) (c : Fin 3) (i : Fin 2) (j : J) :
    excess (contestRates steady) c i j =
      if steady j then steadyExcess c i else unevenExcess c i := by
  simp only [excess, contestRates, gap_fin_three]
  cases steady j <;> fin_cases c <;> fin_cases i <;>
    norm_num [steadyRate, unevenRate, steadyExcess, unevenExcess]

/-- The shuffle that swaps groups `0` and `1` at the second instruction and does nothing at the
first. -/
def swapSecond : Relabel (Fin 3) (Fin 2) := ![1, Equiv.swap 0 1]

/-- The swap of groups `0` and `1` keeps group `2`. -/
theorem swap_zero_one_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide

/-- The `|t|` of the three groups on a steady axis: `∞`, `1`, `1`. -/
theorem absT_steadyExcess (c : Fin 3) : absT (steadyExcess c) = ![⊤, 1, 1] c := by
  fin_cases c
  · have hconst : steadyExcess 0 = fun _ => 3 / 4 := by
      funext i
      fin_cases i <;> rfl
    simpa [hconst] using absT_const_of_ne (I := Fin 2) (v := 3 / 4) (by norm_num)
  · exact (absT_fin_two (by norm_num [steadyExcess])).trans (by norm_num [steadyExcess])
  · exact (absT_fin_two (by norm_num [steadyExcess])).trans (by norm_num [steadyExcess])

/-- The `|t|` of the three groups on a uneven axis: `7/8`, `14`, `1`. -/
theorem absT_unevenExcess (c : Fin 3) :
    absT (unevenExcess c) = ((![7 / 8, 14, 1] c : ℝ) : EReal) := by
  fin_cases c <;>
    exact (absT_fin_two (by norm_num [unevenExcess])).trans (by norm_num [unevenExcess, abs_div])

/-- The `|t|` of the three groups on a steady axis after the shuffle: `1`, `0`, `1`. -/
theorem absT_steadyExcess_swapSecond (c : Fin 3) :
    absT (fun i => steadyExcess ((swapSecond i)⁻¹ c) i) = ((![1, 0, 1] c : ℝ) : EReal) := by
  fin_cases c <;>
    exact (absT_fin_two (by norm_num [steadyExcess, swapSecond, swap_zero_one_two])).trans
      (by norm_num [steadyExcess, swapSecond, swap_zero_one_two])

/-- The `|t|` of the three groups on a uneven axis after the shuffle: `1/14`, `8/7`, `1`. -/
theorem absT_unevenExcess_swapSecond (c : Fin 3) :
    absT (fun i => unevenExcess ((swapSecond i)⁻¹ c) i) =
      ((![1 / 14, 8 / 7, 1] c : ℝ) : EReal) := by
  fin_cases c <;>
    exact (absT_fin_two (by norm_num [unevenExcess, swapSecond, swap_zero_one_two])).trans
      (by norm_num [unevenExcess, swapSecond, swap_zero_one_two])

/-- The `|t|` of every pair of the contest audit. -/
theorem pairT_contest (steady : J → Bool) (c : Fin 3) (j : J) :
    pairT (c, j) (excess (contestRates steady)) =
      if steady j then ![⊤, 1, 1] c else ((![7 / 8, 14, 1] c : ℝ) : EReal) := by
  simp only [pairT, excess_contestRates]
  split_ifs
  · exact absT_steadyExcess c
  · exact absT_unevenExcess c

/-- The `|t|` of every pair of the contest audit after the shuffle. -/
theorem pairT_swapSecond_contest (steady : J → Bool) (c : Fin 3) (j : J) :
    pairT (c, j) (swapSecond • excess (contestRates steady)) =
      ((if steady j then ![1, 0, 1] c else ![1 / 14, 8 / 7, 1] c : ℝ) : EReal) := by
  simp only [pairT, Arr.smul_apply, excess_contestRates]
  split_ifs
  · exact absT_steadyExcess_swapSecond c
  · exact absT_unevenExcess_swapSecond c

/-- After the shuffle the maximum `|t|` is at most `8/7`. -/
theorem statS_swapSecond_contest_le [Fintype J] (steady : J → Bool) :
    statS (swapSecond • excess (contestRates steady)) ≤ ((8 / 7 : ℝ) : EReal) := by
  refine Finset.sup_le ?_
  rintro ⟨c, j⟩ -
  rw [pairT_swapSecond_contest, EReal.coe_le_coe_iff]
  split_ifs <;> fin_cases c <;> norm_num

/-- After the shuffle the maximum `|t|` is at least `1`, when there is an axis. -/
theorem one_le_statS_swapSecond_contest [Fintype J] (steady : J → Bool) (j : J) :
    1 ≤ statS (swapSecond • excess (contestRates steady)) := by
  have htwo : pairT (2, j) (swapSecond • excess (contestRates steady)) = 1 := by
    rw [pairT_swapSecond_contest]
    split_ifs <;> simp
  exact htwo ▸ le_sup (f := fun h => pairT h (swapSecond • excess (contestRates steady)))
    (mem_univ (2, j))

/-! ### Draws that repeat one shuffle -/

section ConstantDraws

variable {Γ Y α : Type*} [Group Γ] [MulAction Γ Y] [LinearOrder α]

/-- When all `R` draws are the shuffle `γ`, the p-value is `1` if `γ` reaches the observed
statistic, and `1/(R + 1)` otherwise. -/
theorem mcPValue_const (T : Y → α) (y : Y) (γ : Γ) (R : ℕ) :
    mcPValue T y (fun _ : Fin R => γ) =
      if T y ≤ T (γ • y) then 1 else 1 / ((R : ℝ) + 1) := by
  have hR : (R : ℝ) + 1 ≠ 0 := by positivity
  by_cases h : T y ≤ T (γ • y)
  · simp [mcPValue, h, add_comm, hR]
  · simp [mcPValue, h]

/-- The analogue of `mcPValue_const` for the maxT adjusted p-value of a pair. -/
theorem adjMcP_const {H : Type*} [Fintype H] [OrderBot α] (T : H → Y → α) (h : H) (y : Y) (γ : Γ)
    (R : ℕ) : adjMcP T h y (fun _ : Fin R => γ) =
      if T h y ≤ maxOver T univ (γ • y) then 1 else 1 / ((R : ℝ) + 1) := by
  have hR : (R : ℝ) + 1 ≠ 0 := by positivity
  by_cases hle : T h y ≤ maxOver T univ (γ • y)
  · simp [adjMcP, hle, add_comm, hR]
  · simp [adjMcP, hle]

end ConstantDraws

/-! ### Who rejects in the contest audit -/

variable [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- **The rejecting pairs of the contest audit.** Draw `R` copies of the shuffle `swapSecond`. At
every level `a` with `1/(R + 1) ≤ a < 1`, group `0` rejects on the steady axes, group `1` rejects on
the uneven axes, and no other pair rejects. -/
theorem mem_rejectSetMc_contest (steady : J → Bool) {R : ℕ} {a : ℝ}
    (hlow : 1 / ((R : ℝ) + 1) ≤ a) (hhigh : a < 1) (c : Fin 3) (j : J) :
    (c, j) ∈ rejectSetMc (excess (contestRates steady)) (fun _ : Fin R => swapSecond) a ↔
      c = if steady j then 0 else 1 := by
  have hone := one_le_statS_swapSecond_contest steady j
  have hmax := statS_swapSecond_contest_le steady
  have hiff : (c, j) ∈ rejectSetMc (excess (contestRates steady)) (fun _ : Fin R => swapSecond) a ↔
      ¬ pairT (c, j) (excess (contestRates steady)) ≤
        statS (swapSecond • excess (contestRates steady)) := by
    simp only [rejectSetMc, mem_filter, mem_univ, true_and, adjMcP_const, statS]
    split_ifs with h
    · simp only [h, not_true_eq_false, iff_false, not_le, hhigh]
    · simp only [h, not_false_eq_true, hlow]
  have small : ∀ {r : ℝ}, r ≤ 1 →
      (r : EReal) ≤ statS (swapSecond • excess (contestRates steady)) := fun hr =>
    (EReal.coe_le_coe_iff.2 hr).trans hone
  have large : ∀ {t : EReal}, ((8 / 7 : ℝ) : EReal) < t →
      ¬ t ≤ statS (swapSecond • excess (contestRates steady)) := fun ht =>
    not_le.2 (hmax.trans_lt ht)
  rw [hiff, pairT_contest]
  cases steady j <;> fin_cases c
  · simpa using small (r := 7 / 8) (by norm_num)
  · simpa using large (t := ((14 : ℝ) : EReal)) (EReal.coe_lt_coe_iff.2 (by norm_num))
  · simpa using hone
  · simpa using large (EReal.coe_lt_top _)
  · simpa using hone
  · simpa using hone

/-- When every shuffle is `swapSecond` and `1/(R + 1) ≤ a < 1`, the most differentiating behaviors
of group `0` are exactly the steady axes. -/
theorem mostDifferentiating_contest_zero (steady : J → Bool) {R : ℕ} {a : ℝ}
    (hlow : 1 / ((R : ℝ) + 1) ≤ a) (hhigh : a < 1) :
    mostDifferentiating (excess (contestRates steady)) (fun _ : Fin R => swapSecond) a 0 =
      univ.filter fun j => steady j = true := by
  ext j
  rw [mostDifferentiating, mem_axesOf, mem_rejectSetMc_contest steady hlow hhigh]
  cases h : steady j <;> simp [h]

/-- Under the same conditions, the most differentiating behaviors of group `1` are exactly the
uneven axes. -/
theorem mostDifferentiating_contest_one (steady : J → Bool) {R : ℕ} {a : ℝ}
    (hlow : 1 / ((R : ℝ) + 1) ≤ a) (hhigh : a < 1) :
    mostDifferentiating (excess (contestRates steady)) (fun _ : Fin R => swapSecond) a 1 =
      univ.filter fun j => steady j = false := by
  ext j
  rw [mostDifferentiating, mem_axesOf, mem_rejectSetMc_contest steady hlow hhigh]
  cases h : steady j <;> simp [h]

/-- Under the same conditions, group `2` has no most differentiating behavior. -/
theorem mostDifferentiating_contest_two (steady : J → Bool) {R : ℕ} {a : ℝ}
    (hlow : 1 / ((R : ℝ) + 1) ≤ a) (hhigh : a < 1) :
    mostDifferentiating (excess (contestRates steady)) (fun _ : Fin R => swapSecond) a 2 = ∅ := by
  ext j
  rw [mostDifferentiating, mem_axesOf, mem_rejectSetMc_contest steady hlow hhigh]
  cases steady j <;> simp

omit [DecidableEq J] in
/-- With a steady axis, group `0` has the infinite statistic. -/
theorem groupStat_contest_zero (steady : J → Bool) {j : J} (hj : steady j = true) :
    groupStat (excess (contestRates steady)) 0 = ⊤ := by
  refine top_le_iff.1 (le_trans (le_of_eq ?_) (pairT_le_groupStat _ 0 j))
  rw [pairT_contest]
  simp [hj]

omit [DecidableEq J] in
/-- With a steady axis, the registered statistic of the contest audit is infinite. -/
theorem statS_contest (steady : J → Bool) {j : J} (hj : steady j = true) :
    statS (excess (contestRates steady)) = ⊤ := by
  have h := le_sup (f := groupStat (excess (contestRates steady))) (mem_univ 0)
  rw [groupStat_contest_zero steady hj, ← statS_eq_sup_groupStat] at h
  exact top_le_iff.1 h

omit [DecidableEq J] in
/-- Every group other than `0` has a finite statistic. -/
theorem groupStat_contest_lt_top (steady : J → Bool) {c : Fin 3} (hc : c ≠ 0) :
    groupStat (excess (contestRates steady)) c < ⊤ := by
  refine lt_of_le_of_lt (Finset.sup_le fun j _ => ?_) (EReal.coe_lt_top 14)
  rw [pairT_contest]
  have h1 : (1 : EReal) ≤ ((14 : ℝ) : EReal) := by exact_mod_cast (by norm_num : (1 : ℝ) ≤ 14)
  cases steady j <;> fin_cases c
  · exact absurd rfl hc
  · simp
  · simpa using h1
  · exact absurd rfl hc
  · simpa using h1
  · simpa using h1

/-! ### The examples for the naming rule -/

/-- **One group has the largest statistic, another has more behaviors, and nobody is named.** Seven
axes: the first three are steady and the last four are uneven. Every shuffle drawn is `swapSecond`,
and `1/(R + 1) ≤ a < 1`, for example `R = 19` and `a = 0.05`. Group `0` has the strictly largest
statistic, and it has three most differentiating behaviors, so it meets the threshold. Group `1` has
four. The largest statistic and the most behaviors belong to different groups, and the run names no
one. -/
theorem dominant_group_not_named {R : ℕ} {a : ℝ} (hlow : 1 / ((R : ℝ) + 1) ≤ a) (hhigh : a < 1) :
    let e := excess (contestRates fun j : Fin 7 => decide (j < 3))
    let g : Fin R → Relabel (Fin 3) (Fin 2) := fun _ => swapSecond
    (∀ c, c ≠ 0 → groupStat e c < groupStat e 0) ∧
      #(mostDifferentiating e g a 0) = 3 ∧ #(mostDifferentiating e g a 1) = 4 ∧
      identifyMc e g a = none := by
  intro e g
  have hdom : ∀ c, c ≠ 0 → groupStat e c < groupStat e 0 := fun c hc =>
    (groupStat_contest_lt_top _ hc).trans_eq
      (groupStat_contest_zero (fun j : Fin 7 => decide (j < 3)) (j := 0) (by decide)).symm
  have hzero : #(mostDifferentiating e g a 0) = 3 := by
    rw [mostDifferentiating_contest_zero _ hlow hhigh]
    decide
  have hfour : #(mostDifferentiating e g a 1) = 4 := by
    rw [mostDifferentiating_contest_one _ hlow hhigh]
    decide
  refine ⟨hdom, hzero, hfour, ?_⟩
  exact identifyGroup_eq_none_of_dominant_without_plurality hdom (by decide : (1 : Fin 3) ≠ 0)
    ((hzero.trans_le (by norm_num)).trans hfour.ge)

/-- **Sanity for the rule: it does name a group.** With three steady axes, group `0` has the largest
statistic, rejects on all three axes, and is named. -/
theorem sanity_identified {R : ℕ} {a : ℝ} (hlow : 1 / ((R : ℝ) + 1) ≤ a) (hhigh : a < 1) :
    identifyMc (excess (contestRates fun _ : Fin 3 => true)) (fun _ : Fin R => swapSecond) a =
      some 0 := by
  rw [identifyMc_eq_some_iff, mostDifferentiating_contest_zero _ hlow hhigh,
    groupStat_contest_zero (fun _ : Fin 3 => true) (j := 0) rfl]
  refine ⟨fun _ => le_top, by simp, fun c hc => ?_⟩
  fin_cases c
  · exact absurd rfl hc
  · exact (congrArg card (mostDifferentiating_contest_one _ hlow hhigh)).trans_lt (by simp)
  · exact (congrArg card (mostDifferentiating_contest_two _ hlow hhigh)).trans_lt (by simp)

/-- **The two rules can differ below 21 axes.** With two steady axes, group `0` rejects on both. The
earlier rule names it, because its threshold there is two. The current rule names no one. -/
theorem earlier_rule_names_current_does_not {R : ℕ} {a : ℝ} (hlow : 1 / ((R : ℝ) + 1) ≤ a)
    (hhigh : a < 1) :
    let e := excess (contestRates fun _ : Fin 2 => true)
    let g : Fin R → Relabel (Fin 3) (Fin 2) := fun _ => swapSecond
    nameGroup (rejectSetMc e g a) 0 = some 0 ∧ identifyMc e g a = none := by
  intro e g
  have hzero : #(axesOf (rejectSetMc e g a) 0) = 2 :=
    (congrArg card (mostDifferentiating_contest_zero _ hlow hhigh)).trans (by simp)
  have hone : #(axesOf (rejectSetMc e g a) 1) = 0 :=
    (congrArg card (mostDifferentiating_contest_one _ hlow hhigh)).trans (by simp)
  have htwo : #(axesOf (rejectSetMc e g a) 2) = 0 :=
    (congrArg card (mostDifferentiating_contest_two _ hlow hhigh)).trans (by simp)
  refine ⟨ite_eq_left ⟨fun c hc => ?_, ?_⟩, identifyGroup_eq_none_of_card_lt_three (by simp) _ _⟩
  · rw [hzero]
    fin_cases c
    · exact absurd rfl hc
    · exact hone.trans_lt (by norm_num)
    · exact htwo.trans_lt (by norm_num)
  · rw [hzero, namingThreshold_eq]
    simp

/-! ### Null laws with three groups -/

omit [Fintype J] [DecidableEq J] in
/-- **Sanity for the complete null.** Relabel the contest audit uniformly at random. The law of the
excess is then invariant, for every choice of steady axes. With three steady axes the audit before
relabelling is one outcome, and there the Monte Carlo rule names group `0` for one draw
(`sanity_identified`). So a name can occur under the null, and `registered_identifyMc_le` bounds an
event that can happen. -/
theorem sanity_identifyNull (steady : J → Bool) :
    LawInvariant (Relabel (Fin 3) (Fin 2))
      (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 2)))
      (fun π => excess (π • contestRates steady)) := by
  simp only [excess_smul]
  exact lawInvariant_uniform_orbit _ _

/-- Five axes with three groups. The axes `0`, `1` and `2` are relabelled at random by `π`. On the
axes `3` and `4` group `0` always gains the same amount. -/
noncomputable def twoEffectData (π : Relabel (Fin 3) (Fin 2)) :
    RateGrid (Fin 3) (Fin 2) (Fin 5) :=
  fun c i j => if j < 3 then (π • contestRates fun _ => true) c i j
    else contestRates (fun _ => true) c i j

/-- **Sanity for `registered_identifyMc_le_of_axisNulls`.** In `twoEffectData` two axes lie outside
`J0 = {0, 1, 2}`. The law of the excess on `J0` is invariant. The complete null fails, because group
`0` has excess `3/4` on axis `3` in every outcome. -/
theorem sanity_identify_axisNulls :
    let J0 : Finset (Fin 5) := univ.filter fun j => j < 3
    (#J0ᶜ ≤ 2) ∧
      LawInvariant (Relabel (Fin 3) (Fin 2))
        (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 2)))
        (fun π => axisSlice J0 (excess (twoEffectData π))) ∧
      ¬ LawInvariant (Relabel (Fin 3) (Fin 2))
        (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 2)))
        (fun π => excess (twoEffectData π)) := by
  intro J0
  refine ⟨by decide, ?_, fun hinv => ?_⟩
  · have hslice : ∀ π, axisSlice J0 (excess (twoEffectData π)) =
        π • axisSlice J0 (excess (contestRates fun _ => true)) := by
      intro π
      rw [← axisSlice_smul, ← excess_smul]
      funext c i j
      have hj : j.val < 3 := (mem_filter.1 j.property).2
      simp only [axisSlice, excess, twoEffectData, hj, ↓reduceIte]
    simp only [hslice]
    exact lawInvariant_uniform_orbit _ _
  · have hfix : ∀ π c i, excess (twoEffectData π) c i 3 = steadyExcess c i := by
      intro π c i
      have := excess_contestRates (fun _ : Fin 5 => true) c i 3
      simpa [excess, twoEffectData] using this
    have h := hinv (fun e => e 0 0 3) (fun _ => Equiv.swap 0 1)
    simp only [Arr.smul_apply, hfix, FinDist.expect_const, Equiv.swap_inv,
      Equiv.swap_apply_left] at h
    norm_num [steadyExcess] at h

end Contest

end LeanInterp.DifferentialTreatmentTest
