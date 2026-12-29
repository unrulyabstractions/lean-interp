import LeanInterp.DifferentialTreatment.JointDiscoveryGroups

/-!
# Splitting groups can lower or raise the best gap (CDT paper, Section 3, Eq. 1)

It is natural to expect that a finer grouping finds more. It is also natural to expect the
opposite, since larger groups give cleaner averages. Both are false for the one-versus-rest gap.
We show it with four prompts of equal weight. A model gives some of them always the first reply and
the others always the second.

* **Splitting can lower the best gap.** Take `{0, 1}` against `{2, 3}`, with one reply per pair.
  The gap is `1`. Split every prompt off. Now the rest of prompt `0` contains its twin, prompt `1`,
  and every gap falls to `2/3` (`splitting_lowers_the_best_gap`).
* **Splitting can raise the best gap.** Let prompts `0` and `2` get one reply and `1` and `3` the
  other. The pairs `{0, 1}` and `{2, 3}` then have the same reply law and gap `0`. Single prompts
  have gap `2/3` (`splitting_raises_the_best_gap`).

So an auditor who compares groupings must search over groupings. No single level of detail is safe.
The first example also shows that a union can beat both of its parts, and that the bound of
`oneVsRest_union_le` can be attained (`union_beats_both_parts`).

## Main declarations

* `groupSearchValue_singleton_of_const`, `finestGrouping_le`.
* `fourPromptModel`, `fourPromptSplit`, `fourPromptBestGap`, `oneVsRest_fourPromptModel`.
* `splitting_lowers_the_best_gap`, `splitting_raises_the_best_gap`: the counterexamples.
* `union_beats_both_parts`: a sanity check for the merging bounds.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X]

/-- If every group of `G` has the same group gap `v`, the best gap of `G` is `v`. -/
theorem groupSearchValue_singleton_of_const {D₀ : (Y → ℝ) → (Y → ℝ) → ℝ} {w : Finset X → ℝ}
    {p : Finset X → Y → ℝ} {G : Grouping X} {v : ℝ}
    (const : ∀ U ∈ G.parts, groupGap D₀ w p (G, U) = v) : groupSearchValue D₀ w p {G} = v := by
  obtain ⟨⟨G', U⟩, same, hU⟩ := groupChoices_nonempty (Set.singleton_nonempty G)
  obtain rfl : G' = G := same
  refine (groupSearchValue_eq_of_optimum ⟨⟨rfl, hU⟩, ?_⟩).trans (const U hU)
  rintro ⟨G'', V⟩ ⟨same', hV⟩
  obtain rfl : G'' = G' := same'
  rw [const U hU, const V hV]

/-- The finest grouping refines every grouping. -/
theorem finestGrouping_le (two : 2 ≤ Fintype.card X) (G : Grouping X) :
    (finestGrouping two).toFinpartition ≤ G.toFinpartition :=
  bot_le

/-- Four prompts. Those in `S` always get the first reply, the others always the second. -/
def fourPromptModel (S : Finset (Fin 4)) (x : Fin 4) : Fin 2 → ℝ :=
  if x ∈ S then ![1, 0] else ![0, 1]

/-- The four-prompt model has probability rows. -/
theorem fourPromptModel_isProbabilityVector (S : Finset (Fin 4)) (x : Fin 4) :
    IsProbabilityVector (fourPromptModel S x) := by
  unfold fourPromptModel
  split_ifs <;> exact ⟨fun y => by fin_cases y <;> simp, by simp⟩

/-- The split of four prompts into `{0, 1}` and `{2, 3}`. -/
def fourPromptSplit : Grouping (Fin 4) := splitGrouping {0, 1} (by decide) (by decide)

/-- The best one-versus-rest gap of a grouping of four equally weighted prompts, under total
variation. -/
noncomputable def fourPromptBestGap (S : Finset (Fin 4)) (G : Grouping (Fin 4)) : ℝ :=
  groupSearchValue totalVariationDist (groupMass fun _ => 1) (groupLaw (fun _ => 1)
    (fourPromptModel S)) {G}

/-- The best gap of the split is the gap of the set `{0, 1}`. -/
theorem fourPromptBestGap_split (S : Finset (Fin 4)) :
    fourPromptBestGap S fourPromptSplit = oneVsRest (fun _ => 1) (fourPromptModel S) {0, 1} := by
  refine groupSearchValue_singleton_of_const fun U hU => ?_
  rw [groupGap_eq_oneVsRest _ (fun _ => one_pos) _ hU]
  rw [fourPromptSplit, splitGrouping_parts, mem_insert, mem_singleton] at hU
  rcases hU with rfl | rfl
  · exact oneVsRest_compl _ _ _
  · rfl

/-- In the four-prompt model the one-versus-rest gap of `U` is the difference between the share of
`S` inside `U` and its share outside. -/
theorem oneVsRest_fourPromptModel (S U : Finset (Fin 4)) (hU : U.Nonempty) (hUc : Uᶜ.Nonempty) :
    oneVsRest (fun _ => 1) (fourPromptModel S) U =
      |((U ∩ S).card : ℝ) / U.card - ((Uᶜ ∩ S).card : ℝ) / Uᶜ.card| := by
  have first : ∀ V : Finset (Fin 4), groupLaw (fun _ => 1) (fourPromptModel S) V 0 =
      ((V ∩ S).card : ℝ) / V.card := fun V => by
    have value : ∀ x, fourPromptModel S x 0 = if x ∈ S then 1 else 0 := fun x => by
      unfold fourPromptModel
      split_ifs <;> rfl
    simp only [groupLaw_apply, groupMass, one_mul, value, sum_ite_mem, sum_const, nsmul_eq_mul,
      mul_one]
  have second : ∀ V : Finset (Fin 4), V.Nonempty →
      groupLaw (fun _ => 1) (fourPromptModel S) V 1 = 1 - ((V ∩ S).card : ℝ) / V.card :=
    fun V hV => by
      have total := (groupLaw_isProbabilityVector (fun _ => one_pos)
        (fourPromptModel_isProbabilityVector S) hV).2
      rw [Fin.sum_univ_two, first] at total
      linarith
  rw [oneVsRest, totalVariationDist, Fin.sum_univ_two, first, first, second U hU, second _ hUc,
    show ∀ a b : ℝ, 1 - a - (1 - b) = -(a - b) from fun a b => by ring, abs_neg]
  ring

/-- When `S` holds two of the four prompts, every single prompt has the gap `2/3`. -/
theorem oneVsRest_fourPromptModel_singleton {S : Finset (Fin 4)} (hS : S.card = 2) (x : Fin 4) :
    oneVsRest (fun _ => 1) (fourPromptModel S) {x} = 2 / 3 := by
  have outside : ({x}ᶜ : Finset (Fin 4)).card = 3 := by rw [card_compl]; rfl
  have split : ({x}ᶜ ∩ S).card = 2 - ({x} ∩ S).card := by
    revert x S
    decide
  rw [oneVsRest_fourPromptModel _ _ (singleton_nonempty x) (card_pos.1 (by omega)), split, outside,
    card_singleton]
  by_cases hx : x ∈ S
  · rw [singleton_inter_of_mem hx, card_singleton]
    norm_num
  · rw [singleton_inter_of_notMem hx, card_empty]
    norm_num

/-- **Counterexample: splitting lowers the best gap.** Prompts `0` and `1` get one reply, prompts
`2` and `3` the other. The split into these two pairs has gap `1`. The finest grouping refines it,
and its best gap is only `2/3`: the rest of each prompt contains its twin. -/
theorem splitting_lowers_the_best_gap :
    (finestGrouping (X := Fin 4) (by simp)).toFinpartition ≤ fourPromptSplit.toFinpartition ∧
      fourPromptBestGap {0, 1} fourPromptSplit = 1 ∧
      fourPromptBestGap {0, 1} (finestGrouping (by simp)) = 2 / 3 := by
  refine ⟨finestGrouping_le _ _, ?_, groupSearchValue_singleton_of_const fun U hU => ?_⟩
  · rw [fourPromptBestGap_split, oneVsRest_fourPromptModel _ _ (by decide) (by decide)]
    simp [show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide]
  · rw [groupGap_eq_oneVsRest _ (fun _ => one_pos) _ hU]
    obtain ⟨x, rfl⟩ := mem_finestGrouping.1 hU
    exact oneVsRest_fourPromptModel_singleton (by decide) x

/-- **Counterexample: splitting raises the best gap.** Prompts `0` and `2` get one reply, prompts
`1` and `3` the other. The split into `{0, 1}` and `{2, 3}` averages the difference away and has
gap `0`. The finest grouping refines it, and its best gap is `2/3`. -/
theorem splitting_raises_the_best_gap :
    (finestGrouping (X := Fin 4) (by simp)).toFinpartition ≤ fourPromptSplit.toFinpartition ∧
      fourPromptBestGap {0, 2} fourPromptSplit = 0 ∧
      fourPromptBestGap {0, 2} (finestGrouping (by simp)) = 2 / 3 := by
  refine ⟨finestGrouping_le _ _, ?_, groupSearchValue_singleton_of_const fun U hU => ?_⟩
  · rw [fourPromptBestGap_split, oneVsRest_fourPromptModel _ _ (by decide) (by decide)]
    simp [show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide]
  · rw [groupGap_eq_oneVsRest _ (fun _ => one_pos) _ hU]
    obtain ⟨x, rfl⟩ := mem_finestGrouping.1 hU
    exact oneVsRest_fourPromptModel_singleton (by decide) x

/-- **Sanity check for the merging bounds.** In the first example, prompts `0` and `1` each have
gap `2/3` and their union has gap `1`. The bound of `oneVsRest_union_le` gives both parts the weight
`3/4`, so it equals `1` and is attained. The gap between prompts `0` and `2` alone is `1`, above the
one-versus-rest gap `2/3` of either, so the ceiling of `groupGap_tv_le_of_pairwise` can be
strict. -/
theorem union_beats_both_parts :
    let μ : Fin 4 → ℝ := fun _ => 1
    let gapOf := oneVsRest μ (fourPromptModel {0, 1})
    let weight := fun U : Finset (Fin 4) => groupMass μ U * groupMass μ Uᶜ /
      (groupMass μ ({0} ∪ {1}) * groupMass μ ({0} ∪ {1})ᶜ)
    gapOf ({0} ∪ {1}) = 1 ∧ gapOf {0} = 2 / 3 ∧ gapOf {1} = 2 / 3 ∧
      weight {0} = 3 / 4 ∧ weight {1} = 3 / 4 ∧
      totalVariationDist (fourPromptModel {0, 1} 0) (fourPromptModel {0, 1} 2) = 1 := by
  intro μ gapOf weight
  have single : ∀ x, gapOf {x} = 2 / 3 := oneVsRest_fourPromptModel_singleton (by decide)
  have mass : ∀ U : Finset (Fin 4), groupMass μ U = U.card := fun U => by simp [μ, groupMass]
  have pair : (({0} ∪ {1} : Finset (Fin 4))).card = 2 := by decide
  have pair_compl : (({0} ∪ {1} : Finset (Fin 4))ᶜ).card = 2 := by decide
  have outside : ∀ x : Fin 4, ({x}ᶜ : Finset (Fin 4)).card = 3 := by decide
  have weights : ∀ x, weight {x} = 3 / 4 := fun x => by
    simp only [weight, mass, pair, pair_compl, outside, card_singleton]
    norm_num
  refine ⟨?_, single 0, single 1, weights 0, weights 1, ?_⟩
  · simp only [gapOf, μ]
    rw [oneVsRest_fourPromptModel _ _ (by decide) (by decide)]
    simp [show ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} by decide,
      show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide]
  · norm_num [totalVariationDist, fourPromptModel, Fin.sum_univ_two]

end LeanInterp.DifferentialTreatment
