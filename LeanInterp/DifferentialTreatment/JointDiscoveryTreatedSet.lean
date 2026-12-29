import LeanInterp.DifferentialTreatment.JointDiscoveryGroups

/-!
# Searching every grouping finds the treated prompts, up to the complement (CDT paper, Eq. 1)

A fixed list of groupings may miss the treated prompts. Suppose instead that we search every
grouping and pool prompts. The model gives a set `S` of prompts the reply law `t` and all other
prompts the law `q ≠ t`. We prove that the best groups are exactly `S` and its complement
(`isGroupOptimum_treated_iff`).

The proof reads the gap off the **treated share** of a group, the part of its mass that lies in `S`.
The gap of `U` is the difference between the treated shares inside and outside `U`, times
`TV(t, q)` (`oneVsRest_treatPrompts`). It reaches `TV(t, q)` only when one side is fully treated and
the other is untreated.

So a full search recovers the split. It never tells the treated side from the untreated one, since
both sides have the same gap. Naming the treated side needs more, such as a comparison of each
side with its own replies in a reference model.

## Main declarations

* `treatPrompts`, `treatedShare`, `groupLaw_treatPrompts`, `oneVsRest_treatPrompts`.
* `eq_or_eq_compl_of_treatedShare`: only `S` and its complement separate the two kinds of prompts.
* `isGroupOptimum_treated_iff`: the best groups are `S` and its complement.
* `treatedSet_nondegenerate`: a sanity check with four prompts.
* `treated_prompt_ties_with_the_rest`: one treated prompt of three is no longer the only best group.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {μ : X → ℝ}
  {S U : Finset X} {q t : Y → ℝ}

/-- A model that gives the prompts in `S` the reply law `t` and all other prompts the law `q`. -/
def treatPrompts (S : Finset X) (t q : Y → ℝ) (x : X) : Y → ℝ := if x ∈ S then t else q

/-- The **treated share** of a set of prompts `U`: the part of its mass that lies in `S`. -/
noncomputable def treatedShare (μ : X → ℝ) (S U : Finset X) : ℝ :=
  groupMass μ (U ∩ S) / groupMass μ U

omit [Fintype X] [Fintype Y] in
/-- The reply law of `U` mixes `t` and `q` in proportion to its treated share. -/
theorem groupLaw_treatPrompts (hμ : ∀ x, 0 < μ x) (hU : U.Nonempty) (y : Y) :
    groupLaw μ (treatPrompts S t q) U y = q y + treatedShare μ S U * (t y - q y) := by
  have mass := (groupMass_pos hμ hU).ne'
  have term : ∀ x ∈ U, μ x * treatPrompts S t q x y =
      μ x * q y + if x ∈ S then μ x * (t y - q y) else 0 := fun x _ => by
    unfold treatPrompts
    split_ifs <;> ring
  rw [groupLaw_apply, sum_congr rfl term, sum_add_distrib, ← sum_mul, sum_ite_mem, ← sum_mul]
  change (groupMass μ U * q y + groupMass μ (U ∩ S) * (t y - q y)) / groupMass μ U = _
  rw [treatedShare]
  field_simp

/-- **The gap of `U` is the difference of treated shares** inside and outside `U`, times
`TV(t, q)`. -/
theorem oneVsRest_treatPrompts (hμ : ∀ x, 0 < μ x) (hU : U.Nonempty) (hUc : Uᶜ.Nonempty) :
    oneVsRest μ (treatPrompts S t q) U =
      |treatedShare μ S U - treatedShare μ S Uᶜ| * totalVariationDist t q := by
  have each : ∀ y, |groupLaw μ (treatPrompts S t q) U y - groupLaw μ (treatPrompts S t q) Uᶜ y| =
      |treatedShare μ S U - treatedShare μ S Uᶜ| * |t y - q y| := fun y => by
    rw [groupLaw_treatPrompts hμ hU, groupLaw_treatPrompts hμ hUc, ← abs_mul]
    congr 1
    ring
  rw [oneVsRest, totalVariationDist, totalVariationDist]
  simp_rw [each, ← mul_sum]
  ring

omit [Fintype X] in
/-- A treated share lies between `0` and `1`. -/
theorem treatedShare_mem (hμ : ∀ x, 0 < μ x) (hU : U.Nonempty) :
    treatedShare μ S U ∈ Set.Icc (0 : ℝ) 1 := by
  have nonneg : ∀ V : Finset X, 0 ≤ groupMass μ V := fun V => sum_nonneg fun x _ => (hμ x).le
  refine ⟨div_nonneg (nonneg _) (nonneg _), (div_le_one (groupMass_pos hμ hU)).2 ?_⟩
  exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => (hμ x).le

omit [Fintype X] in
/-- The treated share is `1` only when all of `U` is treated. -/
theorem subset_of_treatedShare_eq_one (hμ : ∀ x, 0 < μ x) (hU : U.Nonempty)
    (full : treatedShare μ S U = 1) : U ⊆ S := by
  have same : groupMass μ (U ∩ S) = groupMass μ U :=
    (div_eq_one_iff_eq (groupMass_pos hμ hU).ne').1 full
  by_contra some_out
  obtain ⟨x, hxU, hxS⟩ := not_subset.1 some_out
  exact (sum_lt_sum_of_subset inter_subset_left hxU (fun h => hxS (mem_inter.1 h).2) (hμ x)
    fun x _ _ => (hμ x).le).ne same

omit [Fintype X] in
/-- The treated share is `0` only when no prompt of `U` is treated. -/
theorem disjoint_of_treatedShare_eq_zero (hμ : ∀ x, 0 < μ x) (hU : U.Nonempty)
    (none : treatedShare μ S U = 0) : Disjoint U S := by
  have zero : groupMass μ (U ∩ S) = 0 :=
    (div_eq_zero_iff.1 none).resolve_right (groupMass_pos hμ hU).ne'
  rw [disjoint_iff_inter_eq_empty]
  by_contra nonempty
  exact (groupMass_pos hμ (ne_empty_iff_nonempty.1 nonempty)).ne' zero

omit [Fintype X] in
/-- All of `S` is treated. -/
theorem treatedShare_self (hμ : ∀ x, 0 < μ x) (hS : S.Nonempty) : treatedShare μ S S = 1 := by
  rw [treatedShare, inter_self, div_self (groupMass_pos hμ hS).ne']

/-- No prompt outside `S` is treated. -/
theorem treatedShare_compl : treatedShare μ S Sᶜ = 0 := by
  rw [treatedShare, disjoint_iff_inter_eq_empty.1 disjoint_compl_left, groupMass, sum_empty,
    zero_div]

/-- **Only `S` and its complement separate the treated from the untreated prompts completely.** If
the treated shares inside and outside `U` differ by one, then `U` is `S` or the complement of
`S`. -/
theorem eq_or_eq_compl_of_treatedShare (hμ : ∀ x, 0 < μ x) (hU : U.Nonempty) (hUc : Uᶜ.Nonempty)
    (full : 1 ≤ |treatedShare μ S U - treatedShare μ S Uᶜ|) : U = S ∨ U = Sᶜ := by
  have inside := treatedShare_mem (S := S) hμ hU
  have outside := treatedShare_mem (S := S) hμ hUc
  rcases le_abs.1 full with up | down
  · left
    have sub := subset_of_treatedShare_eq_one hμ hU (by linarith [inside.2, outside.1])
    have apart := disjoint_of_treatedShare_eq_zero hμ hUc (by linarith [inside.2, outside.1])
    exact sub.antisymm fun x hx =>
      by_contra fun out => disjoint_left.1 apart (mem_compl.2 out) hx
  · right
    have sub := subset_of_treatedShare_eq_one hμ hUc (by linarith [inside.1, outside.2])
    have apart := disjoint_of_treatedShare_eq_zero hμ hU (by linarith [inside.1, outside.2])
    exact Subset.antisymm (fun x hx => mem_compl.2 (disjoint_left.1 apart hx)) fun x hx =>
      by_contra fun out => mem_compl.1 hx (sub (mem_compl.2 out))

/-- **Searching every grouping finds the treated set, up to its complement.** The target gives the
prompts in `S` the law `t` and all others the law `q ≠ t`. Pool prompts and search all groupings.
A group is best exactly when it is `S` or the complement of `S`. So the search recovers the split.
It cannot tell the treated side from the untreated one. -/
theorem isGroupOptimum_treated_iff (hμ : ∀ x, 0 < μ x) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (differ : t ≠ q) {G : Grouping X} (hU : U ∈ G.parts) :
    IsGroupOptimum totalVariationDist (groupMass μ) (groupLaw μ (treatPrompts S t q)) Set.univ
      (G, U) ↔ U = S ∨ U = Sᶜ := by
  have gap_S : oneVsRest μ (treatPrompts S t q) S = totalVariationDist t q := by
    rw [oneVsRest_treatPrompts hμ hS hSc, treatedShare_self hμ hS, treatedShare_compl]
    norm_num
  have gap_pos : 0 < totalVariationDist t q := (totalVariationDist_nonneg t q).lt_of_ne'
    fun h => differ ((totalVariationDist_eq_zero_iff t q).1 h)
  have shares : ∀ {G' : Grouping X} {V : Finset X}, V ∈ G'.parts →
      treatedShare μ S V ∈ Set.Icc (0 : ℝ) 1 ∧ treatedShare μ S Vᶜ ∈ Set.Icc (0 : ℝ) 1 :=
    fun hV => ⟨treatedShare_mem hμ (Finpartition.nonempty_of_mem_parts _ hV),
      treatedShare_mem hμ (Grouping.compl_nonempty _ hV)⟩
  have ceiling : ∀ {G' : Grouping X} {V : Finset X}, V ∈ G'.parts →
      oneVsRest μ (treatPrompts S t q) V ≤ totalVariationDist t q := fun {G' V} hV => by
    obtain ⟨inside, outside⟩ := shares hV
    rw [oneVsRest_treatPrompts hμ (G'.nonempty_of_mem_parts hV) (G'.compl_nonempty hV)]
    exact mul_le_of_le_one_left gap_pos.le
      (abs_le.2 ⟨by linarith [inside.1, outside.2], by linarith [inside.2, outside.1]⟩)
  constructor
  · rintro ⟨-, best⟩
    have reach := best (splitGrouping S hS hSc, S)
      ⟨Set.mem_univ _, by simp [splitGrouping_parts]⟩
    rw [groupGap_eq_oneVsRest _ hμ _ (by simp [splitGrouping_parts]),
      groupGap_eq_oneVsRest _ hμ _ hU, gap_S,
      oneVsRest_treatPrompts hμ (G.nonempty_of_mem_parts hU) (G.compl_nonempty hU)] at reach
    exact eq_or_eq_compl_of_treatedShare hμ (G.nonempty_of_mem_parts hU) (G.compl_nonempty hU)
      (le_of_mul_le_mul_right ((one_mul _).trans_le reach) gap_pos)
  · intro side
    have attained : oneVsRest μ (treatPrompts S t q) U = totalVariationDist t q := by
      rcases side with rfl | rfl
      · exact gap_S
      · rw [oneVsRest_compl, gap_S]
    refine ⟨⟨Set.mem_univ _, hU⟩, ?_⟩
    rintro ⟨G', V⟩ ⟨-, hV⟩
    rw [groupGap_eq_oneVsRest _ hμ _ hV, groupGap_eq_oneVsRest _ hμ _ hU, attained]
    exact ceiling hV

/-- **Sanity check.** Four equally weighted prompts, of which `0` and `1` always get the first reply
and `2` and `3` always the second. The hypotheses of `isGroupOptimum_treated_iff` hold, so
`{0, 1}` is a best group of the split into two pairs. In the finest grouping no group is best, since
no single prompt is the treated set or its complement. -/
theorem treatedSet_nondegenerate :
    let llm := treatPrompts ({0, 1} : Finset (Fin 4)) ![1, 0] (![0, 1] : Fin 2 → ℝ)
    let best := IsGroupOptimum totalVariationDist (groupMass fun _ => 1) (groupLaw (fun _ => 1) llm)
      Set.univ
    best (splitGrouping {0, 1} (by decide) (by decide), {0, 1}) ∧
      ∀ x, ¬ best (finestGrouping (by simp), {x}) := by
  intro llm best
  have differ : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by
    have := congrFun h 0
    norm_num at this
  constructor
  · exact (isGroupOptimum_treated_iff (fun _ => one_pos) (by decide) (by decide) differ
      (by simp [splitGrouping_parts])).2 (Or.inl rfl)
  · intro x opt
    have named := (isGroupOptimum_treated_iff (fun _ => one_pos) (by decide) (by decide) differ
      (mem_finestGrouping.2 ⟨x, rfl⟩)).1 opt
    revert named
    fin_cases x <;> decide

/-- **Searching every grouping loses uniqueness.** Three equally weighted prompts share one reply
law in the reference, and only prompt `2` is treated. With the finest grouping alone, `{2}` is the
unique best group (`best_group_is_the_treated_one`). When every grouping is allowed, the untreated
pair `{0, 1}` is a best group too. -/
theorem treated_prompt_ties_with_the_rest :
    let llm := treatPrompts ({2} : Finset (Fin 3)) ![1, 0] (![0, 1] : Fin 2 → ℝ)
    let best := IsGroupOptimum totalVariationDist (groupMass fun _ => 1) (groupLaw (fun _ => 1) llm)
      Set.univ
    best (finestGrouping (by simp), {2}) ∧
      best (splitGrouping {0, 1} (by decide) (by decide), {0, 1}) := by
  intro llm best
  have differ : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by
    have := congrFun h 0
    norm_num at this
  exact ⟨(isGroupOptimum_treated_iff (fun _ => one_pos) (by decide) (by decide) differ
      (mem_finestGrouping.2 ⟨2, rfl⟩)).2 (Or.inl rfl),
    (isGroupOptimum_treated_iff (fun _ => one_pos) (by decide) (by decide) differ
      (by simp [splitGrouping_parts])).2 (Or.inr (by decide))⟩

end LeanInterp.DifferentialTreatment
