import LeanInterp.DifferentialTreatment.JointDiscoveryGroups
import LeanInterp.DifferentialTreatment.Gap

/-!
# Does the best group name the treated group? (CDT paper, Section 3, Eq. 1)

The search returns the group that stands out most from the rest. An auditor reads it as the group
the model treats differently. Here we ask when that reading is right. We compare two models. The
**reference** is the model before the treatment. The **target** is the model after it. A group is
**treated** when its reply law differs between the two. The **group gap** (`groupGap`) is the
total variation between the reply law of a group and the reply law of its rest. The best group has
the largest group gap. The search in this file has one fixed grouping.

* **One treated group, even reference: the reading is right.** Suppose the reference gives every
  group the same reply law and the target changes one group. With three or more groups, the treated
  group is the unique best group (`best_group_is_the_treated_one`). Every other group still gets a
  positive gap, since its rest contains the treated group (`groupGap_other_pos`). So a
  positive gap alone does not show that a group is treated.
* **All groups but one treated alike: the reading is wrong.** The unique best group is then the
  only untreated one (`best_group_is_the_untreated_one`). The reference has no gaps at all, so
  subtracting its gaps changes nothing. The one-versus-rest gap finds the odd group out. It cannot
  tell whether that group was treated or left out.
* **One treated group, uneven reference: the reading can be wrong.** Here the groups already differ
  in the reference. Treating group `2` can make it look like group `0`. Group `1` then stands alone
  (`treating_one_group_makes_another_best`). It is the unique best group and its gap grows, though
  its replies never changed. The gap of the treated group stays the same.
* **What the signed excess repairs, and what it does not.** The excess of a group is its rate gap in
  the target minus its rate gap in the reference (`Gap.lean`). In the last case the signed excess
  is largest at the treated group (`excess_displaced`). `JointDiscoveryExcess.lean` proves this for
  one treated group and any reference. But let a treatment raise the rates of every
  group except one by `s`. We get the same target if we lower that one group by `s` and then raise
  all groups by `s` (`treating_the_others_eq_treating_one`). If fine-tuning may shift all groups at
  once, no statistic of the two tables of rates separates the two cases.

`JointDiscoveryTreatedSet.lean` searches every grouping. The complement of the treated prompts is
then a best group as well.

## Main declarations

* `groupGap_congr`, `isGroupOptimum_congr`: only the groups of the grouping matter.
* `oddGroupLaws`, `groupGap_odd`, `groupGap_other`, `groupGap_other_pos`,
  `isGroupOptimum_odd_iff`: one group stands out.
* `treatGroups`, `best_group_is_the_treated_one`, `best_group_is_the_untreated_one`,
  `two_treated_groups_make_the_third_best`.
* `treating_one_group_makes_another_best`: the counterexample with one treated group.
* `treating_the_others_eq_treating_one`, `excess_treating_the_others`.
* `excess_displaced`: the signed excess in the example where another group becomes the best.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X]

/-! ### One group stands out -/

/-- The group gap depends only on the reply laws of the groups of the grouping. -/
theorem groupGap_congr {D₀ : (Y → ℝ) → (Y → ℝ) → ℝ} {w : Finset X → ℝ}
    {p p' : Finset X → Y → ℝ} {G : Grouping X} (same : ∀ V ∈ G.parts, p V = p' V)
    {U : Finset X} (hU : U ∈ G.parts) : groupGap D₀ w p (G, U) = groupGap D₀ w p' (G, U) := by
  have rest : restLaw w p G U = restLaw w p' G U := by
    funext y
    rw [restLaw_apply, restLaw_apply,
      sum_congr rfl fun V hV => by rw [same V (mem_of_mem_erase hV)]]
  rw [groupGap, groupGap, rest, same U hU]

/-- With one grouping, the best groups depend only on the reply laws of its groups. -/
theorem isGroupOptimum_congr {D₀ : (Y → ℝ) → (Y → ℝ) → ℝ} {w : Finset X → ℝ}
    {p p' : Finset X → Y → ℝ} {G : Grouping X} (same : ∀ V ∈ G.parts, p V = p' V)
    (c : Grouping X × Finset X) :
    IsGroupOptimum D₀ w p {G} c ↔ IsGroupOptimum D₀ w p' {G} c := by
  have gaps : ∀ c ∈ groupChoices {G}, groupGap D₀ w p c = groupGap D₀ w p' c := by
    rintro ⟨G', U⟩ ⟨rfl, hU⟩
    exact groupGap_congr same hU
  constructor
  · rintro ⟨hc, best⟩
    exact ⟨hc, fun c' hc' => by rw [← gaps c hc, ← gaps c' hc']; exact best c' hc'⟩
  · rintro ⟨hc, best⟩
    exact ⟨hc, fun c' hc' => by rw [gaps c hc, gaps c' hc']; exact best c' hc'⟩

/-- Reply laws where one group `O` gets the law `a` and every other group gets the law `b`. -/
def oddGroupLaws (O : Finset X) (a b : Y → ℝ) (U : Finset X) : Y → ℝ := if U = O then a else b

section Odd

variable {w : Finset X → ℝ} {G : Grouping X} {O U : Finset X} {a b : Y → ℝ}

/-- The other groups have positive total weight when every group has. -/
theorem restWeight_pos (hw : ∀ V ∈ G.parts, 0 < w V) (U : Finset X) :
    0 < ∑ V ∈ G.parts.erase U, w V :=
  sum_pos (fun V hV => hw V (mem_of_mem_erase hV)) (G.erase_nonempty U)

/-- The rest of the odd group gets the common law `b`. -/
theorem restLaw_odd (hw : ∀ V ∈ G.parts, 0 < w V) :
    restLaw w (oddGroupLaws O a b) G O = b := by
  funext y
  have others : ∀ V ∈ G.parts.erase O, w V * oddGroupLaws O a b V y = w V * b y := fun V hV => by
    rw [oddGroupLaws, ite_eq_right (ne_of_mem_erase hV)]
  rw [restLaw_apply, sum_congr rfl others, ← sum_mul,
    mul_div_cancel_left₀ _ (restWeight_pos hw O).ne']

/-- The rest of any other group mixes the two laws. The odd group's law gets its share of the
weight of the rest. -/
theorem restLaw_other (hw : ∀ V ∈ G.parts, 0 < w V) (hO : O ∈ G.parts) (ne : U ≠ O) (y : Y) :
    restLaw w (oddGroupLaws O a b) G U y =
      b y + w O / (∑ V ∈ G.parts.erase U, w V) * (a y - b y) := by
  have mem : O ∈ G.parts.erase U := mem_erase.2 ⟨ne.symm, hO⟩
  have term : ∀ V ∈ G.parts.erase U, w V * oddGroupLaws O a b V y =
      w V * b y + if V = O then w O * (a y - b y) else 0 := fun V _ => by
    unfold oddGroupLaws
    split_ifs with h
    · rw [h]
      ring
    · ring
  have total := (restWeight_pos hw U).ne'
  rw [restLaw_apply, sum_congr rfl term, sum_add_distrib, ← sum_mul, sum_ite_eq', ite_eq_left mem]
  field_simp

variable [Fintype Y]

/-- **The odd group has the whole difference as its gap**: its gap is `TV(a, b)`. -/
theorem groupGap_odd (hw : ∀ V ∈ G.parts, 0 < w V) :
    groupGap totalVariationDist w (oddGroupLaws O a b) (G, O) = totalVariationDist a b := by
  rw [groupGap, restLaw_odd hw, oddGroupLaws, ite_eq_left rfl]

/-- **Every other group gets a share of the difference as its gap.** Its gap is `TV(a, b)` times the
odd group's share of the weight of its rest. -/
theorem groupGap_other (hw : ∀ V ∈ G.parts, 0 < w V) (hO : O ∈ G.parts) (ne : U ≠ O) :
    groupGap totalVariationDist w (oddGroupLaws O a b) (G, U) =
      w O / (∑ V ∈ G.parts.erase U, w V) * totalVariationDist a b := by
  have share : 0 ≤ w O / ∑ V ∈ G.parts.erase U, w V :=
    (div_pos (hw O hO) (restWeight_pos hw U)).le
  have each : ∀ y, |b y - (b y + w O / (∑ V ∈ G.parts.erase U, w V) * (a y - b y))| =
      w O / (∑ V ∈ G.parts.erase U, w V) * |a y - b y| := fun y => by
    rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg share]
  rw [groupGap, funext (restLaw_other (a := a) (b := b) hw hO ne), oddGroupLaws, ite_eq_right ne,
    totalVariationDist, totalVariationDist]
  simp_rw [each, ← mul_sum]
  ring

/-- **One group that stands out gives every group a positive gap.** -/
theorem groupGap_other_pos (hw : ∀ V ∈ G.parts, 0 < w V) (hO : O ∈ G.parts) (ne : U ≠ O)
    (differ : a ≠ b) : 0 < groupGap totalVariationDist w (oddGroupLaws O a b) (G, U) := by
  have gap_pos : 0 < totalVariationDist a b := (totalVariationDist_nonneg a b).lt_of_ne'
    fun h => differ ((totalVariationDist_eq_zero_iff a b).1 h)
  rw [groupGap_other hw hO ne]
  exact mul_pos (div_pos (hw O hO) (restWeight_pos hw U)) gap_pos

/-- With three or more groups, some third group shares the rest of `U` with `O`. So `O` holds less
than the whole weight of that rest. -/
theorem oddShare_lt_one (hw : ∀ V ∈ G.parts, 0 < w V) (three : 3 ≤ G.parts.card)
    (hO : O ∈ G.parts) (hU : U ∈ G.parts) (ne : U ≠ O) :
    w O / ∑ V ∈ G.parts.erase U, w V < 1 := by
  have mem : O ∈ G.parts.erase U := mem_erase.2 ⟨ne.symm, hO⟩
  have third : ((G.parts.erase U).erase O).Nonempty := by
    rw [← card_pos, card_erase_of_mem mem, card_erase_of_mem hU]
    omega
  rw [div_lt_one (restWeight_pos hw U), ← add_sum_erase _ _ mem]
  exact lt_add_of_pos_right _
    (sum_pos (fun V hV => hw V (mem_of_mem_erase (mem_of_mem_erase hV))) third)

/-- **The odd group out is the unique best group of its grouping.** Fix the grouping `G`. With three
or more groups of positive weight, if one group has the law `a` and all others the law `b ≠ a`, the
search returns that group and no other. -/
theorem isGroupOptimum_odd_iff (hw : ∀ V ∈ G.parts, 0 < w V) (three : 3 ≤ G.parts.card)
    (hO : O ∈ G.parts) (differ : a ≠ b) (c : Grouping X × Finset X) :
    IsGroupOptimum totalVariationDist w (oddGroupLaws O a b) {G} c ↔ c = (G, O) := by
  have gap_pos : 0 < totalVariationDist a b := (totalVariationDist_nonneg a b).lt_of_ne'
    fun h => differ ((totalVariationDist_eq_zero_iff a b).1 h)
  have below : ∀ U ∈ G.parts, U ≠ O → groupGap totalVariationDist w (oddGroupLaws O a b) (G, U) <
      groupGap totalVariationDist w (oddGroupLaws O a b) (G, O) := fun U hU ne => by
    rw [groupGap_other hw hO ne, groupGap_odd hw]
    exact mul_lt_of_lt_one_left gap_pos (oddShare_lt_one hw three hO hU ne)
  constructor
  · rintro ⟨⟨same, hU⟩, best⟩
    obtain ⟨G', U⟩ := c
    obtain rfl : G' = G := same
    by_contra ne
    have ne' : U ≠ O := fun h => ne (by rw [h])
    exact (below U hU ne').not_ge (best (G', O) ⟨rfl, hO⟩)
  · rintro rfl
    refine ⟨⟨rfl, hO⟩, ?_⟩
    rintro ⟨G', U⟩ ⟨same, hU⟩
    obtain rfl : G' = G := same
    rcases eq_or_ne U O with rfl | ne
    · exact le_rfl
    · exact (below U hU ne).le

end Odd

/-! ### Treated and untreated groups -/

/-- The **target** built from reference laws `ref` by treating the groups in `treated`: they all get
the reply law `t`, and the other groups keep their reference law. -/
def treatGroups (treated : Finset (Finset X)) (t : Y → ℝ) (ref : Finset X → Y → ℝ)
    (U : Finset X) : Y → ℝ :=
  if U ∈ treated then t else ref U

section Treated

variable [Fintype Y] {w : Finset X → ℝ} {G : Grouping X} {O T : Finset X} {q t : Y → ℝ}

/-- If all groups get the same reply law, every group gap is zero. -/
theorem groupGap_const (hw : ∀ V ∈ G.parts, 0 < w V) (U : Finset X) :
    groupGap totalVariationDist w (fun _ => q) (G, U) = 0 := by
  have rest : restLaw w (fun _ => q) G U = q := by
    funext y
    rw [restLaw_apply, ← sum_mul, mul_div_cancel_left₀ _ (restWeight_pos hw U).ne']
  rw [groupGap, rest, totalVariationDist_self]

/-- **One treated group, even reference: the best group is the treated one.** Fix the grouping `G`.
Every group has the reference law `q`, and the target gives the group `T` the law `t ≠ q`. With
three or more groups, `T` is the unique best group. -/
theorem best_group_is_the_treated_one (hw : ∀ V ∈ G.parts, 0 < w V) (three : 3 ≤ G.parts.card)
    (hT : T ∈ G.parts) (differ : t ≠ q) (c : Grouping X × Finset X) :
    IsGroupOptimum totalVariationDist w (treatGroups {T} t fun _ => q) {G} c ↔ c = (G, T) := by
  have same : treatGroups {T} t (fun _ => q) = oddGroupLaws T t q := by
    funext U
    simp only [treatGroups, oddGroupLaws, mem_singleton]
  rw [same]
  exact isGroupOptimum_odd_iff hw three hT differ c

/-- **All groups but one treated alike: the best group is the untreated one.** Fix the grouping `G`.
Every group has the reference law `q`, and the target gives every group except `O` the law `t ≠ q`.
With three or more groups, `O` is the unique best group, though its replies did not change. The
reference has gap zero at every group, so subtracting the reference's gaps does not help. -/
theorem best_group_is_the_untreated_one (hw : ∀ V ∈ G.parts, 0 < w V) (three : 3 ≤ G.parts.card)
    (hO : O ∈ G.parts) (differ : t ≠ q) :
    treatGroups (G.parts.erase O) t (fun _ => q) O = q ∧
      (∀ U ∈ G.parts, groupGap totalVariationDist w (fun _ => q) (G, U) = 0) ∧
      ∀ c, IsGroupOptimum totalVariationDist w (treatGroups (G.parts.erase O) t fun _ => q) {G} c ↔
        c = (G, O) := by
  have same : ∀ V ∈ G.parts, treatGroups (G.parts.erase O) t (fun _ => q) V =
      oddGroupLaws O q t V := fun V hV => by
    by_cases h : V = O <;> simp [treatGroups, oddGroupLaws, h, hV]
  exact ⟨by simp [treatGroups], fun U _ => groupGap_const hw U, fun c =>
    (isGroupOptimum_congr same c).trans (isGroupOptimum_odd_iff hw three hO differ.symm c)⟩

end Treated

/-- **With two treated groups, the third is the best.** Three equally weighted groups all get the
first reply in the reference. The target gives groups `0` and `1` the second reply. Their gaps are
`1/2`. The gap of group `2`, which kept its replies, is `1`, and it is the unique best group. So the
hypotheses of `best_group_is_the_untreated_one` can hold together. -/
theorem two_treated_groups_make_the_third_best :
    let G := finestGrouping (X := Fin 3) (by simp)
    let target := treatGroups (G.parts.erase {2}) ![0, 1] fun _ => (![1, 0] : Fin 2 → ℝ)
    let gapOf := fun x : Fin 3 => groupGap totalVariationDist (fun _ => 1) target (G, {x})
    target {0} = ![0, 1] ∧ target {1} = ![0, 1] ∧ target {2} = ![1, 0] ∧
      gapOf 0 = 1 / 2 ∧ gapOf 1 = 1 / 2 ∧ gapOf 2 = 1 ∧
      ∀ c, IsGroupOptimum totalVariationDist (fun _ => 1) target {G} c ↔ c = (G, {2}) := by
  intro G target gapOf
  have mem : ∀ x : Fin 3, {x} ∈ G.parts := fun x => mem_finestGrouping.2 ⟨x, rfl⟩
  have three : 3 ≤ G.parts.card := (Finpartition.card_bot (univ : Finset (Fin 3))).ge
  have positive : ∀ V ∈ G.parts, (0 : ℝ) < (fun _ => 1) V := fun _ _ => one_pos
  have differ : (![0, 1] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by
    have := congrFun h 0
    norm_num at this
  -- Group `2` is the odd group: it keeps the first reply and the others have the second.
  have odd : ∀ V ∈ G.parts, target V = oddGroupLaws {2} ![1, 0] ![0, 1] V := fun V hV => by
    by_cases h : V = {2} <;> simp [target, treatGroups, oddGroupLaws, h, hV]
  have others : ∀ x ≠ 2, gapOf x = 1 / 2 := fun x hx => by
    simp only [gapOf]
    rw [groupGap_congr odd (mem x), groupGap_other positive (mem 2) (by simpa using hx),
      sum_const, card_erase_of_mem (mem x), show G.parts.card = 3 from Finpartition.card_bot _]
    norm_num [totalVariationDist, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, others 0 (by decide), others 1 (by decide), ?_,
    (best_group_is_the_untreated_one positive three (mem 2) differ).2.2⟩
  · simp [target, treatGroups, mem 0]
  · simp [target, treatGroups, mem 1]
  · simp [target, treatGroups]
  · simp only [gapOf]
    rw [groupGap_congr odd (mem 2), groupGap_odd positive]
    norm_num [totalVariationDist, Fin.sum_univ_two]

/-! ### Treating one group can make another group the best -/

/-- The reference of the next example: group `0` always gets the first reply, groups `1`
and `2` always the second. -/
def displacedReference (x : Fin 3) : Fin 2 → ℝ := if x = 0 then ![1, 0] else ![0, 1]

/-- The target of the next example: only group `2` changes, and it now gets the first
reply. -/
def displacedTarget (x : Fin 3) : Fin 2 → ℝ := if x = 1 then ![0, 1] else ![1, 0]

/-- The two extreme reply laws are at total variation `1`. -/
theorem totalVariationDist_extreme : totalVariationDist (![1, 0] : Fin 2 → ℝ) ![0, 1] = 1 := by
  norm_num [totalVariationDist, Fin.sum_univ_two]

/-- **Counterexample: treating one group makes another the best.** We weigh three groups equally.
In the reference group `0` stands out. The treatment changes group `2` alone and makes it look like
group `0`. Now group `1` stands out: it is the unique best group, and its gap grew from `1/2` to
`1`. The gap of the treated group is `1/2` before and after. So the change in the gap also names
group `1`, whose replies never changed. -/
theorem treating_one_group_makes_another_best :
    let G := finestGrouping (X := Fin 3) (by simp)
    let gapOf := fun (rows : Fin 3 → Fin 2 → ℝ) (x : Fin 3) =>
      groupGap totalVariationDist (fun _ => 1) (groupLaw (fun _ => 1) rows) (G, {x})
    (∀ x, displacedTarget x ≠ displacedReference x ↔ x = 2) ∧
      (∀ c, IsGroupOptimum totalVariationDist (fun _ => 1) (groupLaw (fun _ => 1) displacedTarget)
        {G} c ↔ c = (G, {1})) ∧
      gapOf displacedReference 1 = 1 / 2 ∧ gapOf displacedTarget 1 = 1 ∧
      gapOf displacedReference 2 = 1 / 2 ∧ gapOf displacedTarget 2 = 1 / 2 := by
  intro G gapOf
  have three : 3 ≤ G.parts.card := (Finpartition.card_bot (univ : Finset (Fin 3))).ge
  have mem : ∀ x : Fin 3, {x} ∈ G.parts := fun x => mem_finestGrouping.2 ⟨x, rfl⟩
  have positive : ∀ V ∈ G.parts, (0 : ℝ) < (fun _ => 1) V := fun _ _ => one_pos
  have rest_weight : ∀ x : Fin 3, ∑ V ∈ G.parts.erase {x}, (1 : ℝ) = 2 := fun x => by
    rw [sum_const, card_erase_of_mem (mem x), nsmul_eq_mul, mul_one,
      show G.parts.card = 3 from Finpartition.card_bot _]
    norm_num
  -- Each model gives one group an extreme law and all other groups the opposite one.
  have reference_odd : ∀ V ∈ G.parts, groupLaw (fun _ => 1) displacedReference V =
      oddGroupLaws {0} ![1, 0] ![0, 1] V := fun V hV => by
    obtain ⟨x, rfl⟩ := mem_finestGrouping.1 hV
    simp only [groupLaw_singleton, displacedReference, oddGroupLaws, singleton_inj]
  have target_odd : ∀ V ∈ G.parts, groupLaw (fun _ => 1) displacedTarget V =
      oddGroupLaws {1} ![0, 1] ![1, 0] V := fun V hV => by
    obtain ⟨x, rfl⟩ := mem_finestGrouping.1 hV
    simp only [groupLaw_singleton, displacedTarget, oddGroupLaws, singleton_inj]
  have extreme : totalVariationDist (![0, 1] : Fin 2 → ℝ) ![1, 0] = 1 := by
    rw [totalVariationDist_comm, totalVariationDist_extreme]
  have differ : (![0, 1] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by
    rw [h, totalVariationDist_self] at extreme
    norm_num at extreme
  -- In the reference, groups `1` and `2` get half of the gap of the odd group `0`.
  have reference_gap : ∀ x ≠ 0, gapOf displacedReference x = 1 / 2 := fun x hx => by
    simp only [gapOf]
    rw [groupGap_congr reference_odd (mem x), groupGap_other positive (mem 0) (by simpa using hx),
      rest_weight, totalVariationDist_extreme, mul_one]
  -- In the target, group `1` is the odd group, so it is best and group `2` gets half of its gap.
  refine ⟨fun x => ?_, fun c => (isGroupOptimum_congr target_odd c).trans
    (isGroupOptimum_odd_iff positive three (mem 1) differ c), reference_gap 1 (by decide), ?_,
    reference_gap 2 (by decide), ?_⟩
  · fin_cases x <;> simp [displacedTarget, displacedReference]
  · simp only [gapOf]
    rw [groupGap_congr target_odd (mem 1), groupGap_odd positive, extreme]
  · simp only [gapOf]
    rw [groupGap_congr target_odd (mem 2), groupGap_other positive (mem 1) (by decide),
      rest_weight, extreme, mul_one]

/-! ### What the signed excess can and cannot separate -/

section Excess

variable {I C : Type*} [Fintype C] [DecidableEq C] {K : ℕ}

omit [Fintype C] in
/-- **Treating every group but one looks like treating that one.** Here a treatment shifts the rates
of a group. Start from the table of rates `rB` of the reference. Raise every group except `O` by
`s`, and all groups by a shared shift `c`. We get the same table if we lower `O` alone by `s` and
raise all groups by `c + s`. So no statistic of the two tables of rates can tell the two cases
apart. -/
theorem treating_the_others_eq_treating_one (rB : C → I → Fin K → ℝ) (c s : I → Fin K → ℝ)
    (O : C) :
    (fun U i j => rB U i j + (if U = O then 0 else s i j) + c i j) =
      fun U i j => rB U i j + (if U = O then -s i j else 0) + (c i j + s i j) := by
  funext U i j
  split_ifs <;> ring

/-- **The untreated group gets the excess `-s`.** Raise the rates of every group except `O` by `s`.
The **excess** of a group (`Gap.lean`) is its rate gap in the target minus its rate gap in the
reference. The excess of `O` is `-s`. The excess of each treated group is only `s / (N - 1)`, with
`N` the number of groups. With three or more groups and `s ≠ 0`, the excess of `O` is therefore the
largest in size. -/
theorem excess_treating_the_others (two : 2 ≤ Fintype.card C) (rB : C → I → Fin K → ℝ)
    (c s : I → Fin K → ℝ) (O : C) (i : I) (j : Fin K) :
    let rT := fun U i j => rB U i j + (if U = O then 0 else s i j) + c i j
    excess rT rB O i j = -s i j ∧
      ∀ U ≠ O, excess rT rB U i j = s i j / ((Fintype.card C : ℝ) - 1) := by
  intro rT
  have story : rT = fun U i j => rB U i j + (if U = O then -s i j else 0) + (c i j + s i j) :=
    treating_the_others_eq_treating_one rB c s O
  refine ⟨?_, fun U ne => ?_⟩
  · rw [story]
    exact excess_single_group two rB (fun i j => c i j + s i j) O (fun i j => -s i j) i j
  · rw [story, excess_additive two rB (fun U i j => if U = O then -s i j else 0)
      (fun i j => c i j + s i j), gap, ite_eq_right ne, sum_ite_eq',
      ite_eq_left (mem_erase.2 ⟨ne.symm, mem_univ O⟩)]
    ring

/-- **In the last example the signed excess is largest at the treated group.** Ask how often a group
gets the first reply. The excess of the treated group `2` is `1`. The excess of the other two groups
is `-1/2`. One of them is group `1`, which has the largest gap. -/
theorem excess_displaced :
    let rate := fun (rows : Fin 3 → Fin 2 → ℝ) (x : Fin 3) (_ : Unit) (_ : Fin 1) => rows x 0
    excess (rate displacedTarget) (rate displacedReference) 2 () 0 = 1 ∧
      excess (rate displacedTarget) (rate displacedReference) 1 () 0 = -1 / 2 ∧
      excess (rate displacedTarget) (rate displacedReference) 0 () 0 = -1 / 2 := by
  intro rate
  have others0 : (univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have others1 : (univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have others2 : (univ.erase (2 : Fin 3)) = {0, 1} := by decide
  refine ⟨?_, ?_, ?_⟩
  · norm_num [excess, gap, rate, others2, displacedTarget, displacedReference]
  · norm_num [excess, gap, rate, others1, displacedTarget, displacedReference]
  · norm_num [excess, gap, rate, others0, displacedTarget, displacedReference]

end Excess

end LeanInterp.DifferentialTreatment
