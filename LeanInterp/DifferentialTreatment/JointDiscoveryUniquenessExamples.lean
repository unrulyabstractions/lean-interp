import LeanInterp.DifferentialTreatment.JointDiscoveryUniqueness

/-!
# Examples of unique and tied solutions (CDT paper, Section 3, Eq. 1)

These examples go with `JointDiscoveryUniqueness.lean`. Each has three equally weighted groups of
one prompt, and the search has one fixed grouping.

* `uniqueSolution_nondegenerate`: a unique solution, with margin `1/8`.
* `restrictedLead_nondegenerate`: the hypothesis of `IsJointOptimum.group_eq_of_lt` holds for a set
  `H` with a single yes/no axis.
* `two_best_groups_tie`: two groups with different reply laws tie, so no margin exists.
* `tv_margin_without_axis_margin`: one group leads by `2/5` in total variation, and another group
  has the largest gap on a one-to-one axis.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-- **Sanity check: a unique solution exists.** In the three-group example, with one axis and every
characterization allowed, the joint problem has a unique solution. It names group `2`, and its
characterization tells the two replies apart. The best group has margin `1/8`. -/
theorem uniqueSolution_nondegenerate :
    let p := groupLaw (fun _ => 1) threeGroupModel
    let G := finestGrouping (X := Fin 3) (by simp)
    HasUniqueSolution lawTV (fun _ => 1) p {G} (Set.univ : Set (Characterization (Fin 2) 1))
        (G, {2}) (injectiveAxes (Fin 2) 1) ∧
      HasGroupMargin totalVariationDist (fun _ => 1) p {G} (G, {2}) (1 / 8) := by
  intro p G
  have mem : ({2} : Finset (Fin 3)) ∈ G.parts := mem_finestGrouping.2 ⟨2, rfl⟩
  have three : 3 ≤ G.parts.card := (Finpartition.card_bot (univ : Finset (Fin 3))).ge
  have model : IsGroupModel (fun _ => 1) p :=
    isGroupModel_one (fun _ => one_pos) threeGroupModel_isProbabilityVector
  -- Group `2` is the odd group, so it is the unique best group. Its gap is
  -- `TV(skewLaw, evenLaw) = 1/4`, which is `cdt_exists.2`.
  have odd : ∀ V ∈ G.parts, p V = oddGroupLaws {2} skewLaw evenLaw V := fun V hV => by
    obtain ⟨x, rfl⟩ := mem_finestGrouping.1 hV
    simp only [p, groupLaw_singleton, threeGroupModel, oddGroupLaws, singleton_inj]
  have positive : ∀ V ∈ G.parts, (0 : ℝ) < (fun _ => 1) V := fun _ _ => one_pos
  have differ : skewLaw ≠ evenLaw := fun h => by
    have gap := cdt_exists.2
    rw [h, totalVariationDist_self] at gap
    norm_num at gap
  have best : ∀ c, IsGroupOptimum totalVariationDist (fun _ => 1) p {G} c ↔ c = (G, {2}) :=
    fun c => (isGroupOptimum_congr odd c).trans (isGroupOptimum_odd_iff positive three mem differ c)
  have gap2 : groupGap totalVariationDist (fun _ => 1) p (G, {2}) = 1 / 4 := by
    rw [groupGap_congr odd mem, groupGap_odd positive, cdt_exists.2]
  have inj := injectiveAxes_injective (Y := Fin 2) Nat.one_pos
  have opt := (isJointOptimum_iff_isGroupOptimum (𝒢 := {G}) model dataProcessing_tv lossless_tv
    (fun _ _ => trivial) (Set.mem_univ (injectiveAxes (Fin 2) 1)) inj).2 ((best _).2 rfl)
  have value : jointObjective lawTV (fun _ => 1) p (G, {2}) (injectiveAxes (Fin 2) 1) = 1 / 4 :=
    (lossless_tv _ _ _ inj).trans gap2
  refine ⟨⟨opt, fun c' Λ' opt' => ?_⟩, ?_⟩
  -- Any other solution names group `2` and sees a difference, so it tells the two replies apart.
  · obtain rfl : c' = (G, {2}) := (best c').1 (opt'.isGroupOptimum model dataProcessing_tv
      lossless_tv (fun _ _ => trivial) (Set.mem_univ (injectiveAxes (Fin 2) 1)) inj)
    have mass := (model.law {2} (singleton_nonempty _)).2.trans
      (model.restLaw_isProbabilityVector G {2}).2.symm
    have value' : (1 / 4 : ℝ) ≤ jointObjective lawTV (fun _ => 1) p (G, {2}) Λ' :=
      value ▸ opt'.2 _ opt.1.1 _ (Set.mem_univ _)
    refine ⟨rfl, sameDistinctions_of_two_replies (by simp) mass ?_ ?_⟩
    · exact (value.trans_gt (by norm_num)).ne'
    · exact (lt_of_lt_of_le (by norm_num) value').ne'
  -- The margin is the one of a group that stands out among three.
  · have margin := groupMargin_odd mem skewLaw evenLaw
    rw [cdt_exists.2, show G.parts.card = 3 from Finpartition.card_bot _] at margin
    intro c' hc' ne
    obtain ⟨x, rfl⟩ := mem_groupChoices_finest.1 hc'
    have bound := margin _ hc' ne
    rw [groupGap_congr odd mem, groupGap_congr odd hc'.2]
    norm_num at bound ⊢
    exact bound

/-- Three reply laws: always the first reply, always the second, and a fair mix. -/
noncomputable def tiedModel (x : Fin 3) : Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1 / 2, 1 / 2]] x

/-- **Counterexample to uniqueness: two of three groups tie.** The three groups have three different
reply laws. Groups `0` and `1` both have gap `3/4`, the largest, and group `2` has gap `0`. So the
search has two answers, and neither of them has a positive margin. -/
theorem two_best_groups_tie :
    let G := finestGrouping (X := Fin 3) (by simp)
    let p := groupLaw (fun _ => 1) tiedModel
    let gapOf := fun x : Fin 3 => groupGap totalVariationDist (fun _ => 1) p (G, {x})
    gapOf 0 = 3 / 4 ∧ gapOf 1 = 3 / 4 ∧ gapOf 2 = 0 ∧
      IsGroupOptimum totalVariationDist (fun _ => 1) p {G} (G, {0}) ∧
      IsGroupOptimum totalVariationDist (fun _ => 1) p {G} (G, {1}) ∧
      (¬ ∃ γ > 0, HasGroupMargin totalVariationDist (fun _ => 1) p {G} (G, {0}) γ) ∧
      ¬ ∃ γ > 0, HasGroupMargin totalVariationDist (fun _ => 1) p {G} (G, {1}) γ := by
  intro G p gapOf
  have gaps : ∀ x, gapOf x = totalVariationDist (tiedModel x)
      fun y => (1 / 2) * ∑ x' ∈ univ.erase x, tiedModel x' y := fun x => by
    simp only [gapOf, groupGap, p]
    rw [groupLaw_singleton, funext (restLaw_finest_apply (fun _ => rfl) tiedModel (by simp) x)]
    norm_num
  -- Compute the three gaps. The rest of a group is the even mix of the other two laws.
  have gap0 : gapOf 0 = 3 / 4 := by
    rw [gaps, show univ.erase (0 : Fin 3) = {1, 2} by decide]
    norm_num [totalVariationDist, tiedModel, Fin.sum_univ_two, abs_of_pos, abs_of_neg]
  have gap1 : gapOf 1 = 3 / 4 := by
    rw [gaps, show univ.erase (1 : Fin 3) = {0, 2} by decide]
    norm_num [totalVariationDist, tiedModel, Fin.sum_univ_two, abs_of_pos, abs_of_neg]
  have gap2 : gapOf 2 = 0 := by
    rw [gaps, show univ.erase (2 : Fin 3) = {0, 1} by decide]
    norm_num [totalVariationDist, tiedModel, Fin.sum_univ_two]
  have choice : ∀ x, (G, {x}) ∈ groupChoices {G} := fun x => mem_groupChoices_finest.2 ⟨x, rfl⟩
  -- No gap is above `3/4`, so groups `0` and `1` are both best, and a margin would forbid that.
  have below : ∀ c ∈ groupChoices {G}, groupGap totalVariationDist (fun _ => 1) p c ≤ 3 / 4 := by
    intro c hc
    obtain ⟨x, rfl⟩ := mem_groupChoices_finest.1 hc
    change gapOf x ≤ 3 / 4
    fin_cases x
    · exact gap0.le
    · exact gap1.le
    · exact gap2.trans_le (by norm_num)
  have best0 : IsGroupOptimum totalVariationDist (fun _ => 1) p {G} (G, {0}) :=
    ⟨choice 0, fun c hc => (below c hc).trans gap0.ge⟩
  have best1 : IsGroupOptimum totalVariationDist (fun _ => 1) p {G} (G, {1}) :=
    ⟨choice 1, fun c hc => (below c hc).trans gap1.ge⟩
  exact ⟨gap0, gap1, gap2, best0, best1,
    fun margin => absurd ((exists_groupMargin_iff best0).1 margin _ best1) (by decide),
    fun margin => absurd ((exists_groupMargin_iff best1).1 margin _ best0) (by decide)⟩

/-- **Sanity check: a sufficient lead for a set `H` with one axis.** In the three-group example, ask
only whether the reply is the first one. At group `2` this axis has objective `1/4`. The gap of
every other group is smaller. So `IsJointOptimum.group_eq_of_lt` applies, and every solution over
this `H` names group `2`. -/
theorem restrictedLead_nondegenerate :
    let p := groupLaw (fun _ => 1) threeGroupModel
    let G := finestGrouping (X := Fin 3) (by simp)
    let H : Set (Characterization (Fin 2) 1) := {indicatorAxis 0}
    jointObjective lawTV (fun _ => 1) p (G, {2}) (indicatorAxis 0) = 1 / 4 ∧
      (∀ c ∈ groupChoices {G}, c.2 ≠ {2} → groupGap totalVariationDist (fun _ => 1) p c <
        jointObjective lawTV (fun _ => 1) p (G, {2}) (indicatorAxis 0)) ∧
      ∀ c Λ, IsJointOptimum lawTV (fun _ => 1) p {G} H c Λ → c.2 = {2} := by
  intro p G H
  have model : IsGroupModel (fun _ => 1) p :=
    isGroupModel_one (fun _ => one_pos) threeGroupModel_isProbabilityVector
  have own : p {2} = skewLaw := (groupLaw_singleton threeGroupModel 2).trans (by
    simp [threeGroupModel])
  have rest : restLaw (fun _ => 1) p G {2} = evenLaw := by
    funext y
    rw [restLaw_finest_apply (fun _ => rfl) threeGroupModel (by simp) 2,
      show univ.erase (2 : Fin 3) = {0, 1} by decide]
    norm_num [threeGroupModel]
    ring
  have mass := (model.law {2} (singleton_nonempty _)).2.trans
    (model.restLaw_isProbabilityVector G {2}).2.symm
  have value : jointObjective lawTV (fun _ => 1) p (G, {2}) (indicatorAxis 0) = 1 / 4 := by
    refine (lawTV_indicatorAxis 0 mass).trans ?_
    rw [own, rest]
    norm_num [skewLaw, evenLaw, abs_of_neg]
  have gap2 : groupGap totalVariationDist (fun _ => 1) p (G, {2}) = 1 / 4 := by
    rw [groupGap, own, rest, cdt_exists.2]
  have lead : ∀ c ∈ groupChoices {G}, c.2 ≠ {2} → groupGap totalVariationDist (fun _ => 1) p c <
      jointObjective lawTV (fun _ => 1) p (G, {2}) (indicatorAxis 0) := fun c hc ne => by
    have margin := uniqueSolution_nondegenerate.2 c hc ne
    rw [gap2] at margin
    rw [value]
    linarith
  exact ⟨value, lead, fun c Λ opt => IsJointOptimum.group_eq_of_lt (H := H) (c := (G, {2})) model
    dataProcessing_tv (fun _ _ => trivial) (mem_groupChoices_finest.2 ⟨2, rfl⟩) rfl lead opt⟩

/-- The axis that places three replies at the scores `0`, `1/2` and `1`. -/
noncomputable def evenlySpacedAxis : Characterization (Fin 3) 1 where
  score y _ := (y : ℝ) / 2
  score_mem y _ := by fin_cases y <;> norm_num

/-- The evenly spaced axis gives distinct replies distinct scores. -/
theorem evenlySpacedAxis_injective : Function.Injective evenlySpacedAxis.score := fun y y' h => by
  have same : (y : ℝ) / 2 = (y' : ℝ) / 2 := congrFun h 0
  exact Fin.ext (by exact_mod_cast (div_left_inj₀ (two_ne_zero' ℝ)).1 same)

/-- Three groups with three replies. Group `0` splits evenly between the two outer replies. Group
`1` always gets the middle reply. Group `2` gets it nine times out of ten. -/
noncomputable def outerRepliesModel (x : Fin 3) : Fin 3 → ℝ :=
  ![![1 / 2, 0, 1 / 2], ![0, 1, 0], ![1 / 10, 9 / 10, 0]] x

/-- **Counterexample: a margin in total variation gives no margin on an axis.** Group `0` leads
every other group by `2/5` in total variation. The evenly spaced axis is one-to-one, so it keeps
every total variation. But the mean score of group `0` is close to that of the others. The gap in
mean score is `1/40` for groups `0` and `1`, and `1/20` for group `2`. A search that ranks by this
gap heads for group `2`. -/
theorem tv_margin_without_axis_margin :
    let p := groupLaw (fun _ => 1) outerRepliesModel
    let G := finestGrouping (X := Fin 3) (by simp)
    let axisGap := fun x : Fin 3 => |axisMean evenlySpacedAxis (p {x}) 0 -
      axisMean evenlySpacedAxis (restLaw (fun _ => 1) p G {x}) 0|
    (∀ x, IsProbabilityVector (outerRepliesModel x)) ∧
      HasGroupMargin totalVariationDist (fun _ => 1) p {G} (G, {0}) (2 / 5) ∧
      axisGap 0 = 1 / 40 ∧ axisGap 1 = 1 / 40 ∧ axisGap 2 = 1 / 20 := by
  intro p G axisGap
  have own : ∀ x, p {x} = outerRepliesModel x := groupLaw_singleton outerRepliesModel
  have rest : ∀ x, restLaw (fun _ => 1) p G {x} =
      fun y => (1 / 2) * ∑ x' ∈ univ.erase x, outerRepliesModel x' y := fun x => by
    rw [funext (restLaw_finest_apply (fun _ => rfl) outerRepliesModel (by simp) x)]
    norm_num
  have others0 : (univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have others1 : (univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have others2 : (univ.erase (2 : Fin 3)) = {0, 1} := by decide
  have gaps : ∀ x, groupGap totalVariationDist (fun _ => 1) p (G, {x}) =
      ![19 / 20, 11 / 20, 2 / 5] x := fun x => by
    rw [groupGap, own, rest]
    fin_cases x <;> simp [others0, others1, others2, outerRepliesModel, totalVariationDist,
      Fin.sum_univ_three] <;> norm_num [abs_of_pos, abs_of_neg]
  refine ⟨fun x => ?_, fun c hc ne => ?_, ?_, ?_, ?_⟩
  · fin_cases x <;> refine ⟨fun y => ?_, ?_⟩ <;>
      first
      | (fin_cases y <;> norm_num [outerRepliesModel])
      | norm_num [outerRepliesModel, Fin.sum_univ_three]
  · obtain ⟨x, rfl⟩ := mem_groupChoices_finest.1 hc
    rw [gaps, gaps]
    fin_cases x
    · exact absurd rfl ne
    · norm_num
    · norm_num
  all_goals
    simp only [axisGap, own, rest, axisMean, evenlySpacedAxis]
    simp [others0, others1, others2, outerRepliesModel, Fin.sum_univ_three]
    norm_num [abs_of_pos, abs_of_neg]

end LeanInterp.DifferentialTreatment
