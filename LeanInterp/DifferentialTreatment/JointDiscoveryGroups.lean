import LeanInterp.DifferentialTreatment.GroupSearch
import LeanInterp.DifferentialTreatment.JointDiscoveryReduction

/-!
# How the group search depends on the grouping (CDT paper, Section 3, Eq. 1)

The search over groups compares each group with the rest of its grouping. Here we ask how the best
gap changes when we merge groups or split them. The divergence between reply laws is total
variation `TV`.

* **Two groups always tie.** Suppose the divergence is symmetric. With two groups each is the rest
  of the other, so both get the same gap (`groupGap_swap_of_two`). The search then finds that the
  two differ. It cannot say which one the model treats differently.
* **Pooling prompts, only the group matters.** Weigh each group by its share of the prompts. Then
  the rest of `U` is every prompt outside `U`, whatever the grouping (`restLaw_groupLaw`). So
  splits into two groups already find the best gap of all groupings
  (`groupSearchValue_univ_eq_twoGroups`).
* **What merging preserves.** Let `m(U)` be the mass of `U`. The **mass-weighted gap**
  `m(U) m(¬U) TV(p_U, p_¬U)` of a union of groups is at most the sum over the groups
  (`massGap_le_sum`). Dividing by the masses bounds the gap of the union (`oneVsRest_union_le`).
  The weights in that bound add up to more than one, so a union can beat every one of its parts.
* **The largest gap has no monotonicity.** Splitting groups can lower the best gap or raise it.
  `JointDiscoverySplitting.lean` has both counterexamples.
* **What repairs it.** Compare the parts with the rest of the union, leaving their siblings out.
  Then some part has at least the gap of the union (`exists_part_tv_ge`).
* **A ceiling.** No one-versus-rest gap exceeds the largest gap between two groups
  (`groupGap_tv_le_of_pairwise`). Pooling only dilutes.

The facts about TV used here are classical: the triangle inequality and convexity.

## Main declarations

* `restLaw_of_two`, `groupGap_swap_of_two`, `jointObjective_swap_of_two`,
  `IsGroupOptimum.swap_of_two`: the tie.
* `restLaw_groupLaw`, `oneVsRest`, `oneVsRest_compl`, `splitGrouping`,
  `groupSearchValue_univ_eq_twoGroups`: pooling prompts.
* `groupLaw_eq_subsetReplyLaw`, `oneVsRest_eq_splitTV`, `isGroupOptimum_univ_iff_isBestGroup`: the
  same search as in `GroupSearch.lean`.
* `contrast`, `massGap`, `massGap_eq`, `massGap_le_sum`, `massGap_le_sum_of_refines`,
  `oneVsRest_union_le`, `one_lt_union_weights`: merging.
* `tv_mixture_le`, `tv_groupLaw_le_sum`, `exists_part_tv_ge`, `groupGap_tv_le_of_pairwise`:
  convexity.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] {K : ℕ}

/-! ### Two groups always tie -/

section TwoGroups

variable {w : Finset X → ℝ} {p : Finset X → Y → ℝ} {G : Grouping X} {U V : Finset X}

/-- With two groups, the rest of one is the other. -/
theorem restLaw_of_two (two : G.parts.card = 2) (hU : U ∈ G.parts) (hV : V ∈ G.parts)
    (ne : V ≠ U) (hw : w V ≠ 0) : restLaw w p G U = p V := by
  have one : (G.parts.erase U).card = 1 := by rw [card_erase_of_mem hU, two]
  obtain ⟨V', only⟩ := card_eq_one.1 one
  obtain rfl : V = V' := mem_singleton.1 (only ▸ mem_erase.2 ⟨ne, hV⟩)
  funext y
  rw [restLaw_apply, only, sum_singleton, sum_singleton, mul_div_cancel_left₀ _ hw]

/-- **Two groups have the same group gap**, for every symmetric divergence between reply laws. -/
theorem groupGap_swap_of_two {D₀ : (Y → ℝ) → (Y → ℝ) → ℝ} (symm : ∀ q r, D₀ q r = D₀ r q)
    (hw : ∀ W ∈ G.parts, w W ≠ 0) (two : G.parts.card = 2) (hU : U ∈ G.parts)
    (hV : V ∈ G.parts) : groupGap D₀ w p (G, U) = groupGap D₀ w p (G, V) := by
  rcases eq_or_ne V U with rfl | ne
  · rfl
  · rw [groupGap, groupGap, restLaw_of_two two hU hV ne (hw V hV),
      restLaw_of_two two hV hU ne.symm (hw U hU), symm]

/-- **Two groups have the same joint objective**, under every characterization, for every symmetric
divergence between behavior laws. -/
theorem jointObjective_swap_of_two [Fintype Y] {D : LawDivergence K}
    (symm : ∀ P Q, D P Q = D Q P) (hw : ∀ W ∈ G.parts, w W ≠ 0) (two : G.parts.card = 2)
    (hU : U ∈ G.parts) (hV : V ∈ G.parts) (Λ : Characterization Y K) :
    jointObjective D w p (G, U) Λ = jointObjective D w p (G, V) Λ :=
  groupGap_swap_of_two (D₀ := fun q r => D (behaviorLaw Λ q) (behaviorLaw Λ r))
    (fun _ _ => symm _ _) hw two hU hV

/-- **With two groups the best group is never unique.** If one group of a two-group grouping solves
the group search, so does the other. -/
theorem IsGroupOptimum.swap_of_two {D₀ : (Y → ℝ) → (Y → ℝ) → ℝ} {𝒢 : Set (Grouping X)}
    (symm : ∀ q r, D₀ q r = D₀ r q) (hw : ∀ W ∈ G.parts, w W ≠ 0) (two : G.parts.card = 2)
    (hV : V ∈ G.parts) (opt : IsGroupOptimum D₀ w p 𝒢 (G, U)) :
    IsGroupOptimum D₀ w p 𝒢 (G, V) :=
  ⟨⟨opt.1.1, hV⟩, fun c' hc' =>
    (opt.2 c' hc').trans_eq (groupGap_swap_of_two symm hw two opt.1.2 hV)⟩

end TwoGroups

/-! ### Pooling prompts -/

section Pooling

variable (μ : X → ℝ) (llm : X → Y → ℝ)

/-- A sum over the prompts of the other groups is a sum over all prompts outside `U`. -/
theorem sum_parts_erase (G : Grouping X) {U : Finset X} (hU : U ∈ G.parts) (f : X → ℝ) :
    ∑ V ∈ G.parts.erase U, ∑ x ∈ V, f x = ∑ x ∈ Uᶜ, f x := by
  have total : ∑ V ∈ G.parts, ∑ x ∈ V, f x = ∑ x, f x :=
    (sum_biUnion G.disjoint).symm.trans (by rw [G.biUnion_parts])
  have peel := add_sum_erase G.parts (fun V => ∑ x ∈ V, f x) hU
  have halves := sum_add_sum_compl U f
  linarith

variable {μ}

/-- **Pooling prompts, the rest of `U` is every prompt outside `U`.** With weights equal to the
groups' masses, the rest's reply law is the reply law of the complement. It does not depend on how
the grouping splits the complement. -/
theorem restLaw_groupLaw (hμ : ∀ x, 0 < μ x) (G : Grouping X) {U : Finset X} (hU : U ∈ G.parts) :
    restLaw (groupMass μ) (groupLaw μ llm) G U = groupLaw μ llm Uᶜ := by
  have cancel : ∀ y, ∀ V ∈ G.parts.erase U,
      groupMass μ V * groupLaw μ llm V y = ∑ x ∈ V, μ x * llm x y := fun y V hV =>
    mul_div_cancel₀ _ (groupMass_pos hμ (G.nonempty_of_mem_parts (mem_of_mem_erase hV))).ne'
  funext y
  rw [restLaw_apply, sum_congr rfl (cancel y), sum_parts_erase G hU]
  simp only [groupMass, sum_parts_erase G hU, groupLaw_apply]

/-- The complement of a group is nonempty, since there are at least two groups. -/
theorem Grouping.compl_nonempty (G : Grouping X) {U : Finset X} (hU : U ∈ G.parts) :
    Uᶜ.Nonempty := by
  obtain ⟨V, hV⟩ := G.erase_nonempty U
  obtain ⟨x, hx⟩ := G.nonempty_of_mem_parts (mem_of_mem_erase hV)
  exact ⟨x, mem_compl.2 fun hxU =>
    ne_of_mem_erase hV (G.eq_of_mem_parts (mem_of_mem_erase hV) hU hx hxU)⟩

variable (μ) [Fintype Y]

/-- The **one-versus-rest gap** of a set of prompts `U`: the total variation between its reply law
and the reply law of all other prompts. -/
noncomputable def oneVsRest (U : Finset X) : ℝ :=
  totalVariationDist (groupLaw μ llm U) (groupLaw μ llm Uᶜ)

/-- A set of prompts and its complement have the same one-versus-rest gap. -/
theorem oneVsRest_compl (U : Finset X) : oneVsRest μ llm Uᶜ = oneVsRest μ llm U := by
  rw [oneVsRest, oneVsRest, compl_compl, totalVariationDist_comm]

variable {μ}

/-- Pooling prompts, the group gap of `U` is its one-versus-rest gap, whatever the grouping. -/
theorem groupGap_eq_oneVsRest (hμ : ∀ x, 0 < μ x) (G : Grouping X) {U : Finset X}
    (hU : U ∈ G.parts) :
    groupGap totalVariationDist (groupMass μ) (groupLaw μ llm) (G, U) = oneVsRest μ llm U := by
  rw [groupGap, restLaw_groupLaw llm hμ G hU, oneVsRest]

/-- The **split** of the prompts into a set `S` and its complement, both nonempty. -/
def splitGrouping (S : Finset X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : Grouping X where
  toFinpartition := (Finpartition.indiscrete hS.ne_empty).extend (b := Sᶜ) (c := univ)
    hSc.ne_empty disjoint_compl_right (by simp)
  two_le := by
    have ne : S ≠ Sᶜ := fun h => by
      obtain ⟨x, hx⟩ := hS
      exact mem_compl.1 (h ▸ hx) hx
    simp [Finpartition.extend, Finpartition.indiscrete, card_pair ne.symm]

/-- The groups of a split are the set and its complement. -/
theorem splitGrouping_parts (S : Finset X) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    (splitGrouping S hS hSc).parts = {Sᶜ, S} := by
  simp [splitGrouping, Finpartition.extend, Finpartition.indiscrete]

omit [Fintype Y] in
/-- The reply law of a group is the one of `GroupSearch.lean`. -/
theorem groupLaw_eq_subsetReplyLaw (U : Finset X) :
    groupLaw μ llm U = GroupSearch.subsetReplyLaw μ llm U := by
  funext y
  rw [GroupSearch.subsetReplyLaw_apply]
  rfl

/-- The one-versus-rest gap is the objective `splitTV` of `GroupSearch.lean`. -/
theorem oneVsRest_eq_splitTV (U : Finset X) :
    oneVsRest μ llm U = GroupSearch.splitTV μ llm U := by
  rw [oneVsRest, groupLaw_eq_subsetReplyLaw, groupLaw_eq_subsetReplyLaw, GroupSearch.splitTV]

/-- **The bridge to `GroupSearch.lean`.** Pool the prompts and allow every grouping. Then a group is
best in the sense of Eq. 1 exactly when it is a best group for `splitTV`. So the results there on
Max-Cut, on greedy search and on fixed rosters are about this search. -/
theorem isGroupOptimum_univ_iff_isBestGroup (hμ : ∀ x, 0 < μ x) (G : Grouping X) {U : Finset X}
    (hU : U ∈ G.parts) :
    IsGroupOptimum totalVariationDist (groupMass μ) (groupLaw μ llm) Set.univ (G, U) ↔
      GroupSearch.IsBestGroup (GroupSearch.splitTV μ llm) U := by
  constructor
  · rintro ⟨-, best⟩
    refine ⟨⟨G.nonempty_of_mem_parts hU, G.compl_nonempty hU⟩, fun T hT => ?_⟩
    have member : T ∈ (splitGrouping T hT.1 hT.2).parts := by simp [splitGrouping_parts]
    have le := best (splitGrouping T hT.1 hT.2, T) ⟨Set.mem_univ _, member⟩
    rwa [groupGap_eq_oneVsRest llm hμ _ member, groupGap_eq_oneVsRest llm hμ G hU,
      oneVsRest_eq_splitTV, oneVsRest_eq_splitTV] at le
  · rintro ⟨-, best⟩
    refine ⟨⟨Set.mem_univ _, hU⟩, ?_⟩
    rintro ⟨G', T⟩ ⟨-, hT⟩
    rw [groupGap_eq_oneVsRest llm hμ G' hT, groupGap_eq_oneVsRest llm hμ G hU,
      oneVsRest_eq_splitTV, oneVsRest_eq_splitTV]
    exact best T ⟨G'.nonempty_of_mem_parts hT, G'.compl_nonempty hT⟩

/-- **Pooling prompts, two-group splits are enough.** The best group gap over all groupings equals
the best over the groupings with exactly two groups. -/
theorem groupSearchValue_univ_eq_twoGroups (hμ : ∀ x, 0 < μ x) (two : 2 ≤ Fintype.card X) :
    groupSearchValue totalVariationDist (groupMass μ) (groupLaw μ llm) Set.univ =
      groupSearchValue totalVariationDist (groupMass μ) (groupLaw μ llm)
        {G | G.parts.card = 2} := by
  have split_mem : ∀ (G : Grouping X) (U : Finset X), U ∈ G.parts → ∃ c ∈ groupChoices
      {G : Grouping X | G.parts.card = 2}, groupGap totalVariationDist (groupMass μ)
        (groupLaw μ llm) c = groupGap totalVariationDist (groupMass μ) (groupLaw μ llm) (G, U) := by
    intro G U hU
    have hS := G.nonempty_of_mem_parts hU
    have hSc := G.compl_nonempty hU
    have member : U ∈ (splitGrouping U hS hSc).parts := by simp [splitGrouping_parts]
    have ne : Uᶜ ≠ U := fun h => by
      obtain ⟨x, hx⟩ := hS
      exact mem_compl.1 (h.symm ▸ hx) hx
    refine ⟨(splitGrouping U hS hSc, U), ⟨?_, member⟩, ?_⟩
    · rw [Set.mem_ofPred_eq, splitGrouping_parts, card_pair ne]
    · rw [groupGap_eq_oneVsRest llm hμ _ member, groupGap_eq_oneVsRest llm hμ G hU]
  have start : (groupChoices (Set.univ : Set (Grouping X))).Nonempty :=
    groupChoices_nonempty ⟨finestGrouping two, Set.mem_univ _⟩
  refine le_antisymm (csSup_le (start.image _) ?_) (csSup_le ?_ ?_)
  · rintro _ ⟨⟨G, U⟩, hc, rfl⟩
    obtain ⟨c, hc', same⟩ := split_mem G U hc.2
    exact same ▸ groupGap_le_groupSearchValue hc'
  · obtain ⟨⟨G, U⟩, hc⟩ := start
    obtain ⟨c, hc', -⟩ := split_mem G U hc.2
    exact ⟨_, Set.mem_image_of_mem _ hc'⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact groupGap_le_groupSearchValue ⟨Set.mem_univ _, hc.2⟩

end Pooling

/-! ### Merging groups -/

section Merging

variable (μ : X → ℝ) (llm : X → Y → ℝ)

/-- The **contrast** of a set of prompts `U` at the reply `y`: the total mass times the mass of `y`
inside `U`, minus the mass of `U` times the total mass of `y`. It is zero when `U` gets the overall
reply law. Unlike the gap, it is additive over disjoint sets. -/
def contrast (U : Finset X) (y : Y) : ℝ :=
  groupMass μ univ * ∑ x ∈ U, μ x * llm x y - groupMass μ U * ∑ x, μ x * llm x y

/-- **The contrast is additive** over a family of disjoint sets. -/
theorem contrast_biUnion {P : Finset (Finset X)} (disjoint : (P : Set (Finset X)).PairwiseDisjoint
    id) (y : Y) : contrast μ llm (P.biUnion id) y = ∑ U ∈ P, contrast μ llm U y := by
  simp only [contrast, groupMass, sum_biUnion disjoint, id]
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul]

variable {μ}

/-- The contrast is the difference between the reply laws of `U` and of its complement, times both
masses. -/
theorem contrast_eq (hμ : ∀ x, 0 < μ x) {U : Finset X} (hU : U.Nonempty) (hUc : Uᶜ.Nonempty)
    (y : Y) : contrast μ llm U y =
      groupMass μ U * groupMass μ Uᶜ * (groupLaw μ llm U y - groupLaw μ llm Uᶜ y) := by
  have inside := mul_div_cancel₀ (∑ x ∈ U, μ x * llm x y) (groupMass_pos hμ hU).ne'
  have outside := mul_div_cancel₀ (∑ x ∈ Uᶜ, μ x * llm x y) (groupMass_pos hμ hUc).ne'
  have total : ∑ x, μ x * llm x y = ∑ x ∈ U, μ x * llm x y + ∑ x ∈ Uᶜ, μ x * llm x y :=
    (sum_add_sum_compl U _).symm
  have mass : groupMass μ univ = groupMass μ U + groupMass μ Uᶜ := (sum_add_sum_compl U _).symm
  change groupMass μ U * groupLaw μ llm U y = _ at inside
  change groupMass μ Uᶜ * groupLaw μ llm Uᶜ y = _ at outside
  rw [contrast, total, mass, ← inside, ← outside]
  ring

variable (μ) [Fintype Y]

/-- The **mass-weighted gap** `m(U) m(¬U) TV(p_U, p_¬U)` of a set of prompts. -/
noncomputable def massGap (U : Finset X) : ℝ :=
  groupMass μ U * groupMass μ Uᶜ * oneVsRest μ llm U

variable {μ}

/-- The mass-weighted gap is half the total size of the contrast. -/
theorem massGap_eq (hμ : ∀ x, 0 < μ x) {U : Finset X} (hU : U.Nonempty) (hUc : Uᶜ.Nonempty) :
    massGap μ llm U = (1 / 2) * ∑ y, |contrast μ llm U y| := by
  have mass : 0 ≤ groupMass μ U * groupMass μ Uᶜ :=
    (mul_pos (groupMass_pos hμ hU) (groupMass_pos hμ hUc)).le
  have each : ∀ y, |contrast μ llm U y| =
      groupMass μ U * groupMass μ Uᶜ * |groupLaw μ llm U y - groupLaw μ llm Uᶜ y| := fun y => by
    rw [contrast_eq llm hμ hU hUc, abs_mul, abs_of_nonneg mass]
  simp_rw [each, ← mul_sum]
  rw [massGap, oneVsRest, totalVariationDist]
  ring

/-- **Merging groups: the mass-weighted gap is subadditive.** The mass-weighted gap of a union of
disjoint groups is at most the sum of the groups' mass-weighted gaps. -/
theorem massGap_le_sum (hμ : ∀ x, 0 < μ x) {P : Finset (Finset X)}
    (nonempty : ∀ U ∈ P, U.Nonempty) (disjoint : (P : Set (Finset X)).PairwiseDisjoint id)
    (hP : (P.biUnion id).Nonempty) (hPc : (P.biUnion id)ᶜ.Nonempty) :
    massGap μ llm (P.biUnion id) ≤ ∑ U ∈ P, massGap μ llm U := by
  have proper : ∀ U ∈ P, Uᶜ.Nonempty := fun U hU =>
    hPc.mono (compl_subset_compl.2 (subset_biUnion_of_mem id hU))
  rw [massGap_eq llm hμ hP hPc,
    sum_congr rfl fun U hU => massGap_eq llm hμ (nonempty U hU) (proper U hU), ← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by norm_num)
  rw [contrast_biUnion μ llm disjoint]
  exact abs_sum_le_sum_abs _ _

/-- **Refining a grouping: the mass-weighted gap can only spread out.** If the grouping `F` refines
the grouping `G`, the mass-weighted gap of a group `V` of `G` is at most the sum over the groups of
`F` inside `V`. -/
theorem massGap_le_sum_of_refines (hμ : ∀ x, 0 < μ x) {F G : Grouping X}
    (refines : F.toFinpartition ≤ G.toFinpartition) {V : Finset X} (hV : V ∈ G.parts) :
    massGap μ llm V ≤ ∑ U ∈ F.parts with U ⊆ V, massGap μ llm U := by
  have union : (F.parts.filter (· ⊆ V)).biUnion id = V := by
    ext x
    simp only [mem_biUnion, mem_filter, id]
    constructor
    · rintro ⟨U, ⟨-, sub⟩, hx⟩
      exact sub hx
    · intro hx
      obtain ⟨U, hU, hxU⟩ := F.exists_mem (mem_univ x)
      obtain ⟨V', hV', sub⟩ := refines hU
      exact ⟨U, ⟨hU, G.eq_of_mem_parts hV' hV (sub hxU) hx ▸ sub⟩, hxU⟩
  have bound := massGap_le_sum llm hμ (P := F.parts.filter (· ⊆ V))
    (fun U hU => F.nonempty_of_mem_parts (mem_filter.1 hU).1)
    (F.disjoint.subset (coe_subset.2 (filter_subset _ _)))
    (union.symm ▸ G.nonempty_of_mem_parts hV) (union.symm ▸ G.compl_nonempty hV)
  rwa [union] at bound

/-- **The gap of a union of two groups, with explicit weights.** The gap of `U ∪ V` is at most the
combination of the gaps of `U` and `V` with weights `m(U) m(¬U) / (m(U ∪ V) m(¬(U ∪ V)))` and the
same for `V`. These weights add up to more than one (`one_lt_union_weights`). -/
theorem oneVsRest_union_le (hμ : ∀ x, 0 < μ x) {U V : Finset X} (hU : U.Nonempty)
    (hV : V.Nonempty) (disjoint : Disjoint U V) (proper : (U ∪ V)ᶜ.Nonempty) :
    oneVsRest μ llm (U ∪ V) ≤
      groupMass μ U * groupMass μ Uᶜ / (groupMass μ (U ∪ V) * groupMass μ (U ∪ V)ᶜ) *
          oneVsRest μ llm U +
        groupMass μ V * groupMass μ Vᶜ / (groupMass μ (U ∪ V) * groupMass μ (U ∪ V)ᶜ) *
          oneVsRest μ llm V := by
  have ne : U ≠ V := fun h => hU.ne_empty (disjoint_self.1 (h ▸ disjoint : Disjoint U U))
  have union : ({U, V} : Finset (Finset X)).biUnion id = U ∪ V := by simp
  have merged := massGap_le_sum llm hμ (P := {U, V}) (by simp [hU, hV])
    (by simpa [Set.pairwiseDisjoint_insert, ne] using disjoint)
    (union.symm ▸ hU.mono subset_union_left) (union.symm ▸ proper)
  rw [union, sum_pair ne] at merged
  have mass : 0 < groupMass μ (U ∪ V) * groupMass μ (U ∪ V)ᶜ :=
    mul_pos (groupMass_pos hμ (hU.mono subset_union_left)) (groupMass_pos hμ proper)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ mass, mul_comm]
  exact merged

omit [Fintype Y] in
/-- The two weights in `oneVsRest_union_le` add up to more than one. So the bound allows a union to
have a larger gap than both of its parts. -/
theorem one_lt_union_weights (hμ : ∀ x, 0 < μ x) {U V : Finset X} (hU : U.Nonempty)
    (hV : V.Nonempty) (disjoint : Disjoint U V) (proper : (U ∪ V)ᶜ.Nonempty) :
    1 < groupMass μ U * groupMass μ Uᶜ / (groupMass μ (U ∪ V) * groupMass μ (U ∪ V)ᶜ) +
      groupMass μ V * groupMass μ Vᶜ / (groupMass μ (U ∪ V) * groupMass μ (U ∪ V)ᶜ) := by
  have total : ∀ W : Finset X, groupMass μ W + groupMass μ Wᶜ = groupMass μ univ :=
    fun W => sum_add_sum_compl W μ
  have union : groupMass μ (U ∪ V) = groupMass μ U + groupMass μ V := sum_union disjoint
  have u := groupMass_pos hμ hU
  have v := groupMass_pos hμ hV
  have r := groupMass_pos hμ proper
  have restU : groupMass μ Uᶜ = groupMass μ V + groupMass μ (U ∪ V)ᶜ := by
    linarith [total U, total (U ∪ V)]
  have restV : groupMass μ Vᶜ = groupMass μ U + groupMass μ (U ∪ V)ᶜ := by
    linarith [total V, total (U ∪ V)]
  rw [restU, restV, union, ← add_div, lt_div_iff₀ (mul_pos (add_pos u v) r)]
  nlinarith [mul_pos u v]

end Merging

/-! ### Convexity of total variation -/

section Convexity

variable [Fintype Y]

/-- **Total variation is convex in its first law.** The distance from a weighted average of laws to
`q` is at most the weighted average of the distances to `q`. -/
theorem tv_mixture_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (total : ∑ i ∈ s, a i = 1) (r : ι → Y → ℝ) (q : Y → ℝ) :
    totalVariationDist (fun y => ∑ i ∈ s, a i * r i y) q ≤
      ∑ i ∈ s, a i * totalVariationDist (r i) q := by
  have each : ∀ y, |∑ i ∈ s, a i * r i y - q y| ≤ ∑ i ∈ s, a i * |r i y - q y| := fun y => by
    have centered : ∑ i ∈ s, a i * r i y - q y = ∑ i ∈ s, a i * (r i y - q y) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, total, one_mul]
    rw [centered]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg (ha i hi)]
  simp only [totalVariationDist]
  calc 1 / 2 * ∑ y, |∑ i ∈ s, a i * r i y - q y|
      ≤ 1 / 2 * ∑ y, ∑ i ∈ s, a i * |r i y - q y| :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => each y) (by norm_num)
    _ = ∑ i ∈ s, a i * (1 / 2 * ∑ y, |r i y - q y|) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]
        ring

/-- A weighted average of numbers that are at most `B` is at most `B`. -/
theorem sum_mul_le_of_le {ι : Type*} {s : Finset ι} {a t : ι → ℝ} {B : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (total : ∑ i ∈ s, a i = 1) (ht : ∀ i ∈ s, t i ≤ B) :
    ∑ i ∈ s, a i * t i ≤ B :=
  (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ht i hi) (ha i hi)).trans_eq
    (by rw [← sum_mul, total, one_mul])

omit [Fintype X] in
/-- **A union of groups against a fixed law.** For disjoint groups, the distance from the union's
reply law to `q` is at most the average of the groups' distances, weighted by their shares
`m(U) / m(union)` of the union. -/
theorem tv_groupLaw_le_sum {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (llm : X → Y → ℝ)
    {P : Finset (Finset X)} (hP : P.Nonempty) (nonempty : ∀ U ∈ P, U.Nonempty)
    (disjoint : (P : Set (Finset X)).PairwiseDisjoint id) (q : Y → ℝ) :
    totalVariationDist (groupLaw μ llm (P.biUnion id)) q ≤
      ∑ U ∈ P, groupMass μ U / groupMass μ (P.biUnion id) *
        totalVariationDist (groupLaw μ llm U) q := by
  have mass_union : groupMass μ (P.biUnion id) = ∑ U ∈ P, groupMass μ U := sum_biUnion disjoint
  have union_pos : 0 < groupMass μ (P.biUnion id) :=
    mass_union ▸ sum_pos (fun U hU => groupMass_pos hμ (nonempty U hU)) hP
  have mixture : groupLaw μ llm (P.biUnion id) = fun y =>
      ∑ U ∈ P, groupMass μ U / groupMass μ (P.biUnion id) * groupLaw μ llm U y := by
    funext y
    rw [groupLaw_apply, sum_biUnion disjoint, sum_div]
    refine sum_congr rfl fun U hU => ?_
    have := (groupMass_pos hμ (nonempty U hU)).ne'
    simp only [groupLaw_apply, id]
    field_simp
  rw [mixture]
  refine tv_mixture_le P (fun U hU => ?_) ?_ _ q
  · exact div_nonneg (groupMass_pos hμ (nonempty U hU)).le union_pos.le
  · rw [← sum_div, ← mass_union, div_self union_pos.ne']

omit [Fintype X] in
/-- **Leaving siblings out of the rest repairs monotonicity.** Split a group into disjoint parts and
compare each part with a fixed law `q`, such as the law of the rest of the whole group. Some part is
at least as far from `q` as the whole group is. -/
theorem exists_part_tv_ge {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (llm : X → Y → ℝ)
    {P : Finset (Finset X)} (hP : P.Nonempty) (nonempty : ∀ U ∈ P, U.Nonempty)
    (disjoint : (P : Set (Finset X)).PairwiseDisjoint id) (q : Y → ℝ) :
    ∃ U ∈ P, totalVariationDist (groupLaw μ llm (P.biUnion id)) q ≤
      totalVariationDist (groupLaw μ llm U) q := by
  obtain ⟨U, hU, best⟩ := exists_max_image P (fun U => totalVariationDist (groupLaw μ llm U) q) hP
  have mass_union : groupMass μ (P.biUnion id) = ∑ U ∈ P, groupMass μ U := sum_biUnion disjoint
  have union_pos : 0 < groupMass μ (P.biUnion id) :=
    mass_union ▸ sum_pos (fun U hU => groupMass_pos hμ (nonempty U hU)) hP
  refine ⟨U, hU, (tv_groupLaw_le_sum hμ llm hP nonempty disjoint q).trans
    (sum_mul_le_of_le (fun V hV => ?_) ?_ best)⟩
  · exact div_nonneg (groupMass_pos hμ (nonempty V hV)).le union_pos.le
  · rw [← sum_div, ← mass_union, div_self union_pos.ne']

/-- **Pooling only dilutes.** A group's one-versus-rest gap is at most `B` whenever its gap to every
other single group is at most `B`. So no one-versus-rest gap exceeds the largest gap between two
groups. This holds for all positive weights. -/
theorem groupGap_tv_le_of_pairwise {w : Finset X → ℝ} {p : Finset X → Y → ℝ}
    (model : IsGroupModel w p) (G : Grouping X) (U : Finset X) {B : ℝ}
    (pairwise : ∀ V ∈ G.parts.erase U, totalVariationDist (p U) (p V) ≤ B) :
    groupGap totalVariationDist w p (G, U) ≤ B := by
  have total := model.restWeight_pos G U
  have weight : ∀ V ∈ G.parts.erase U, 0 ≤ w V / ∑ V ∈ G.parts.erase U, w V := fun V hV =>
    div_nonneg (model.weight_pos V (G.nonempty_of_mem_parts (mem_of_mem_erase hV))).le total.le
  have weights_one : ∑ V ∈ G.parts.erase U, w V / ∑ V ∈ G.parts.erase U, w V = 1 := by
    rw [← sum_div, div_self total.ne']
  have mixture : restLaw w p G U =
      fun y => ∑ V ∈ G.parts.erase U, w V / (∑ V ∈ G.parts.erase U, w V) * p V y := by
    funext y
    rw [restLaw_apply, sum_div]
    exact sum_congr rfl fun V _ => by ring
  rw [groupGap, totalVariationDist_comm, mixture]
  refine (tv_mixture_le _ weight weights_one p (p U)).trans
    (sum_mul_le_of_le weight weights_one fun V hV => ?_)
  rw [totalVariationDist_comm]
  exact pairwise V hV

end Convexity

end LeanInterp.DifferentialTreatment
