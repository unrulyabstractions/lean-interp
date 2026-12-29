import LeanInterp.DifferentialTreatment.JointDiscoveryIdentify

/-!
# When is the solution of the joint problem unique? (CDT paper, Section 3, Eq. 1)

The joint problem writes its solution `(U*, Λ*)` as if there were only one. We ask when that is so,
with total variation as the divergence. The **group gap** (`groupGap`) is the total variation
between the reply law of a group and the reply law of its rest.

* **Rewriting the scores of `Λ*` gives another solution.** Rewrite the scores of an optimal `Λ` with
  a one-to-one map. Halving them is an example. The result separates the groups exactly as well. So
  if `H` is closed under one-to-one re-encodings, every solution has a second one next to it
  (`optimal_characterization_not_unique`).
* **Uniqueness up to the partition of replies.** Total variation sees only which replies `Λ` scores
  alike (`lawTV_eq_of_sameDistinctions`). So we call the solution unique when all solutions name
  the same group and split the replies in the same way (`HasUniqueSolution`).
* **Even this fails when every characterization is allowed.** The most that a characterization can
  show is the group gap. It shows all of it exactly when it never gives the same score to a reply
  that favors the group and a reply that favors the rest (`lawTV_eq_tv_iff_separates`). Many
  partitions do that. With three or more replies and all characterizations allowed, some two optimal
  characterizations split the replies differently (`optimal_partition_not_unique`). With exactly two
  replies, all characterizations that see a difference split the replies in the same way
  (`sameDistinctions_of_two_replies`). So with three or more replies a unique `Λ*` has to come from
  an `H` that leaves some characterizations out.
* **`U*` is unique exactly when there is a margin.** The best group is the only one if and only if
  its gap beats every other group's gap by some `γ > 0` (`exists_groupMargin_iff`). One group that
  stands out among `N` equally weighted groups has the margin `TV(a, b) (N - 2) / (N - 1)`
  (`groupMargin_odd`). With two groups that margin is zero.
* **Over all groupings `U*` is never unique.** When prompts are pooled, a group ties with its
  complement, and some other grouping offers the complement. So `HasUniqueSolution` and
  `HasGroupMargin` with `γ > 0` can hold only for a restricted `𝒢`, such as one grouping with three
  or more groups. `JointDiscoveryComplement.lean` proves this and gives the versions up to
  complement.
* **Ties happen.** Three groups with three different laws can have two best groups
  (`two_best_groups_tie`).

Uniqueness matters for a search on samples (`JointDiscoveryConsistency.lean`). Suppose every
solution of the joint problem names `U*`. Then the search names `U*` with probability tending to
one. If `H` contains a one-to-one characterization, a positive margin of `U*` gives this uniqueness
and bounds the error. Without a unique group those results only say that the search finds some
solution. The margin has to be in the quantity that the search ranks. For an `H` without a
one-to-one characterization, a margin between reply laws can belong to a group that the search does
not name (`report_names_another_group` in `JointDiscoverySharedSample.lean`). Such an `H` needs a
margin of the joint objective (`HasJointMargin` in `JointDiscoveryAnyFamily.lean`). A margin in
total variation gives no margin in the gap of a single axis (`tv_margin_without_axis_margin`).

## Main declarations

* `sameDistinctions_equivalence`, `IsJointOptimum.of_sameDistinctions`: solutions that differ only
  in how they write the scores. `SameDistinctions` and the fact about total variation are in
  `DiscoveryInvariance.lean`.
* `ClosedUnderReencoding`, `closedUnderReencoding_univ`, `optimal_characterization_not_unique`.
* `lawTV_eq_tv_iff_separates`, `likelihoodRatio_coarsest`, `optimal_partition_not_unique`,
  `score_injective_of_two_replies`, `sameDistinctions_of_two_replies`.
* `HasUniqueSolution`, `HasGroupMargin`, `IsGroupOptimum.group_eq_of_margin`,
  `exists_groupMargin_iff`, `IsJointOptimum.group_eq_of_margin`,
  `HasGroupMargin.jointObjective_add_le`, `IsJointOptimum.group_eq_of_lt`.
* `groupMargin_odd`: the margin of one group that stands out.

`JointDiscoveryUniquenessExamples.lean` has a unique solution, a tie and the other examples.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] {K K' : ℕ}

/-! ### Total variation sees only the partition of replies -/

/-- Drawing the same distinctions (`SameDistinctions`) is an equivalence relation. Two
characterizations are equivalent when they split the replies into the same classes of equal
score. -/
theorem sameDistinctions_equivalence :
    Equivalence (SameDistinctions (Y := Y) (K := K) (K' := K)) where
  refl _ _ _ := Iff.rfl
  symm same y y' := (same y y').symm
  trans same same' y y' := (same y y').trans (same' y y')

section Reencoding

variable [Fintype Y] {w : Finset X → ℝ} {p : Finset X → Y → ℝ} {𝒢 : Set (Grouping X)}
  {H : Set (Characterization Y K)} {c : Grouping X × Finset X} {Λ Λ' : Characterization Y K}

/-- **A solution stays a solution under every rewriting of its scores that keeps the partition of
replies**, as long as the rewritten characterization is in `H`. -/
theorem IsJointOptimum.of_sameDistinctions (opt : IsJointOptimum lawTV w p 𝒢 H c Λ)
    (mem : Λ' ∈ H) (same : SameDistinctions Λ Λ') : IsJointOptimum lawTV w p 𝒢 H c Λ' :=
  ⟨⟨opt.1.1, mem⟩, fun c' hc' Λ'' hΛ'' =>
    (opt.2 c' hc' Λ'' hΛ'').trans_eq (lawTV_eq_of_sameDistinctions same _ _).symm⟩

/-- `H` is **closed under re-encoding**. Take a member of `H` and rewrite its scores with a
one-to-one map on `[0, 1]^K`. If the result is a characterization, then it is in `H`. -/
def ClosedUnderReencoding (H : Set (Characterization Y K)) : Prop :=
  ∀ Λ ∈ H, ∀ φ : (Fin K → ℝ) → Fin K → ℝ, Set.InjOn φ (scoreCube K) →
    ∀ Λ' : Characterization Y K, (∀ y, Λ'.score y = φ (Λ.score y)) → Λ' ∈ H

omit [Fintype Y] in
/-- The set of all characterizations is closed under re-encoding. -/
theorem closedUnderReencoding_univ :
    ClosedUnderReencoding (Set.univ : Set (Characterization Y K)) :=
  fun _ _ _ _ _ _ => Set.mem_univ _

/-- **The optimal characterization is not unique as a map.** Suppose `H` is closed under
re-encoding and there is at least one axis and one reply. Then for every solution `(c, Λ)` there is
a solution `(c, Λ')` with the same group, other scores and the same partition of replies. The
divergence is total variation. -/
theorem optimal_characterization_not_unique [Nonempty Y] (hK : 0 < K)
    (closed : ClosedUnderReencoding H) (opt : IsJointOptimum lawTV w p 𝒢 H c Λ) :
    ∃ Λ', Λ' ≠ Λ ∧ SameDistinctions Λ Λ' ∧ IsJointOptimum lawTV w p 𝒢 H c Λ' := by
  -- Two candidates: move every score halfway toward `0`, or halfway toward `1`.
  let toward (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : Characterization Y K :=
    { score := fun y j => (s + Λ.score y j) / 2
      score_mem := fun y j => by
        obtain ⟨h0, h1⟩ := Λ.score_mem y j
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩ }
  have solution : ∀ s hs, SameDistinctions Λ (toward s hs) ∧
      IsJointOptimum lawTV w p 𝒢 H c (toward s hs) := fun s hs => by
    have undo : ∀ z z' : Fin K → ℝ, (fun j => (s + z j) / 2) = (fun j => (s + z' j) / 2) →
        z = z' := fun z z' h => funext fun j => by linarith [congrFun h j]
    have same : SameDistinctions Λ (toward s hs) := fun y y' =>
      ⟨fun h => by simp only [toward, h], fun h => undo _ _ h⟩
    exact ⟨same, opt.of_sameDistinctions (closed Λ opt.1.2 (fun z j => (s + z j) / 2)
      (fun z _ z' _ h => undo z z' h) _ fun _ => rfl) same⟩
  by_cases fixed : toward 0 ⟨le_rfl, zero_le_one⟩ = Λ
  · refine ⟨toward 1 ⟨zero_le_one, le_rfl⟩, fun fixed' => ?_, solution 1 ⟨zero_le_one, le_rfl⟩⟩
    -- A score cannot be its own midpoint with both `0` and `1`.
    obtain ⟨y⟩ := ‹Nonempty Y›
    have low : (0 + Λ.score y ⟨0, hK⟩) / 2 = Λ.score y ⟨0, hK⟩ :=
      congrFun (congrFun (congrArg (·.score) fixed) y) ⟨0, hK⟩
    have high : (1 + Λ.score y ⟨0, hK⟩) / 2 = Λ.score y ⟨0, hK⟩ :=
      congrFun (congrFun (congrArg (·.score) fixed') y) ⟨0, hK⟩
    linarith
  · exact ⟨_, fixed, solution 0 ⟨le_rfl, zero_le_one⟩⟩

end Reencoding

/-! ### Which characterizations reach the total variation between the reply laws -/

section Attainment

variable [Fintype Y] {p q : Y → ℝ} {Λ : Characterization Y K}

/-- **A characterization keeps the whole total variation exactly when it keeps the two sides
apart.** `TV(β^Λ_p, β^Λ_q) = TV(p, q)` if and only if `Λ` never gives the same score to a reply that
is more likely under `p` and a reply that is more likely under `q`. This is the equality case of the
data processing inequality for total variation, as in `lawTV_recode_eq_iff`. -/
theorem lawTV_eq_tv_iff_separates :
    lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) = totalVariationDist p q ↔
      ∀ y y', Λ.score y = Λ.score y' → ¬ (q y < p y ∧ p y' < q y') := by
  -- Group the replies by their score. Then use the equality case of the triangle inequality.
  have fibers : ∑ y, |p y - q y| =
      ∑ z ∈ univ.image Λ.score, ∑ y with Λ.score y = z, |p y - q y| :=
    (sum_fiberwise_of_maps_to (fun y _ => mem_image_of_mem _ (mem_univ y)) _).symm
  have triangle : ∀ z ∈ univ.image Λ.score, |∑ y with Λ.score y = z, (p y - q y)| ≤
      ∑ y with Λ.score y = z, |p y - q y| := fun _ _ => abs_sum_le_sum_abs _ _
  rw [lawTV_behaviorLaw, totalVariationDist, fibers, mul_right_inj' (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  simp only [behaviorLaw, ← sum_sub_distrib]
  rw [sum_eq_sum_iff_of_le triangle]
  simp only [abs_sum_eq_sum_abs_iff, mem_filter, mem_univ, true_and]
  constructor
  · rintro all y y' alike ⟨up, down⟩
    exact (mul_neg_of_pos_of_neg (sub_pos.2 up) (sub_neg.2 down)).not_ge
      (all (Λ.score y') (mem_image_of_mem _ (mem_univ y')) y alike y' rfl)
  · rintro all z - y rfl y' alike
    refine not_lt.1 fun opposite => ?_
    rcases mul_neg_iff.1 opposite with ⟨up, down⟩ | ⟨down, up⟩
    · exact all y y' alike.symm ⟨sub_pos.1 up, sub_neg.1 down⟩
    · exact all y' y alike ⟨sub_pos.1 up, sub_neg.1 down⟩

/-- **The likelihood-ratio characterization is the coarsest optimal one.** The likelihood-ratio test
asks whether a reply is more likely under `p` than under `q`. Suppose no reply is equally likely
under both laws. Then a characterization that keeps the whole total variation scores two replies
alike only when the test gives them the same answer. -/
theorem likelihoodRatio_coarsest (noTie : ∀ y, p y ≠ q y)
    (full : lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) = totalVariationDist p q) {y y' : Y}
    (alike : Λ.score y = Λ.score y') :
    likelihoodRatioTest p q y = likelihoodRatioTest p q y' := by
  have separates := lawTV_eq_tv_iff_separates.1 full
  have one_way := separates y y' alike
  have other_way := separates y' y alike.symm
  unfold likelihoodRatioTest
  rcases (noTie y).lt_or_gt with h | h <;> rcases (noTie y').lt_or_gt with h' | h'
  · simp [h.not_gt, h'.not_gt]
  · exact absurd ⟨h', h⟩ other_way
  · exact absurd ⟨h, h'⟩ one_way
  · simp [h, h']

end Attainment

section RichFamily

variable [Fintype Y] {w : Finset X → ℝ} {p : Finset X → Y → ℝ} {𝒢 : Set (Grouping X)}
  {c : Grouping X × Finset X}

/-- **With three replies, even the partition is not unique.** Allow every characterization, with at
least one axis and at least three replies. Then the best group comes with two solutions that split
the replies differently: the one-to-one characterization, and the likelihood-ratio one, which has
only two scores. -/
theorem optimal_partition_not_unique (hK : 0 < K) (three : 3 ≤ Fintype.card Y)
    (model : IsGroupModel w p) (opt : IsGroupOptimum totalVariationDist w p 𝒢 c) :
    ∃ Λ Λ' : Characterization Y K, IsJointOptimum lawTV w p 𝒢 Set.univ c Λ ∧
      IsJointOptimum lawTV w p 𝒢 Set.univ c Λ' ∧ ¬ SameDistinctions Λ Λ' := by
  classical
  refine ⟨injectiveAxes Y K, likelihoodRatioAxes (p c.2) (restLaw w p c.1 c.2),
    (isJointOptimum_iff_isGroupOptimum model dataProcessing_tv lossless_tv (fun _ _ => trivial)
      (Set.mem_univ _) (injectiveAxes_injective hK)).2 opt,
    jointOptimum_likelihoodRatio hK model opt (Set.mem_univ _), fun same => ?_⟩
  -- Two of the three replies fall on the same side of the likelihood-ratio test.
  obtain ⟨y, y', ne, side⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y => decide (restLaw w p c.1 c.2 y < p c.2 y)) (by rw [Fintype.card_bool]; omega)
  refine ne (injectiveAxes_injective hK ((same y y').2 (funext fun _ => ?_)))
  have side' : restLaw w p c.1 c.2 y < p c.2 y ↔ restLaw w p c.1 c.2 y' < p c.2 y' :=
    decide_eq_decide.1 side
  simp only [likelihoodRatioAxes, likelihoodRatioTest, side']

omit [Fintype X] [DecidableEq X] in
/-- With exactly two replies, a characterization that sees some difference between two laws of equal
mass tells the two replies apart. -/
theorem score_injective_of_two_replies (two : Fintype.card Y = 2) {p q : Y → ℝ}
    (mass : ∑ y, p y = ∑ y, q y) {Λ : Characterization Y K}
    (sees : lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) ≠ 0) : Function.Injective Λ.score := by
  classical
  intro y y' alike
  by_contra ne
  have all : ∀ y'', Λ.score y'' = Λ.score y := fun y'' => by
    have pair : ({y, y'} : Finset Y) = univ :=
      eq_univ_of_card _ (by rw [card_pair ne, two])
    rcases mem_insert.1 (pair ▸ mem_univ y'' : y'' ∈ ({y, y'} : Finset Y)) with rfl | h
    · rfl
    · rw [mem_singleton.1 h, alike]
  have same : behaviorLaw Λ p = behaviorLaw Λ q := by
    funext z
    simp only [behaviorLaw, all]
    by_cases h : Λ.score y = z
    · simpa [h] using mass
    · simp [h]
  exact sees (by simp [same, lawTV])

omit [Fintype X] [DecidableEq X] in
/-- **With exactly two replies the partition is unique.** Two characterizations that both see some
difference between two laws of equal mass both tell the two replies apart. -/
theorem sameDistinctions_of_two_replies (two : Fintype.card Y = 2) {p q : Y → ℝ}
    (mass : ∑ y, p y = ∑ y, q y) {Λ : Characterization Y K} {Λ' : Characterization Y K'}
    (sees : lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) ≠ 0)
    (sees' : lawTV (behaviorLaw Λ' p) (behaviorLaw Λ' q) ≠ 0) : SameDistinctions Λ Λ' :=
  fun _ _ => (score_injective_of_two_replies two mass sees).eq_iff.trans
    (score_injective_of_two_replies two mass sees').eq_iff.symm

end RichFamily

/-! ### A unique group needs a margin -/

/-- The joint problem **has a unique solution** `(c, Λ)` when every solution names the same group
and splits the replies in the same way. The grouping that contains the group may differ, and so may
the scores. -/
def HasUniqueSolution (D : LawDivergence K) (w : Finset X → ℝ) (p : Finset X → Y → ℝ)
    [Fintype Y] (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K))
    (c : Grouping X × Finset X) (Λ : Characterization Y K) : Prop :=
  IsJointOptimum D w p 𝒢 H c Λ ∧
    ∀ c' Λ', IsJointOptimum D w p 𝒢 H c' Λ' → c'.2 = c.2 ∧ SameDistinctions Λ Λ'

/-- The choice `c` has **margin** `γ` in the group search: every choice that names another group has
a gap at least `γ` below the gap of `c`. -/
def HasGroupMargin (D₀ : (Y → ℝ) → (Y → ℝ) → ℝ) (w : Finset X → ℝ) (p : Finset X → Y → ℝ)
    (𝒢 : Set (Grouping X)) (c : Grouping X × Finset X) (γ : ℝ) : Prop :=
  ∀ c' ∈ groupChoices 𝒢, c'.2 ≠ c.2 → groupGap D₀ w p c' + γ ≤ groupGap D₀ w p c

section Margin

variable {D : LawDivergence K} {D₀ : (Y → ℝ) → (Y → ℝ) → ℝ} {R : (Y → ℝ) → (Y → ℝ) → Prop}
  {w : Finset X → ℝ} {p : Finset X → Y → ℝ} {𝒢 : Set (Grouping X)}
  {H : Set (Characterization Y K)} {c c' : Grouping X × Finset X} {γ : ℝ}

/-- **A positive margin makes the best group unique.** -/
theorem IsGroupOptimum.group_eq_of_margin (hγ : 0 < γ) (hc : c ∈ groupChoices 𝒢)
    (margin : HasGroupMargin D₀ w p 𝒢 c γ) (opt : IsGroupOptimum D₀ w p 𝒢 c') : c'.2 = c.2 := by
  by_contra ne
  linarith [margin c' opt.1 ne, opt.2 c hc]

/-- **The best group is unique exactly when it has a positive margin.** The direction from
uniqueness to a margin uses that there are finitely many groupings. This is a general fact about a
maximum over a finite set. -/
theorem exists_groupMargin_iff (opt : IsGroupOptimum D₀ w p 𝒢 c) :
    (∃ γ > 0, HasGroupMargin D₀ w p 𝒢 c γ) ↔ ∀ c', IsGroupOptimum D₀ w p 𝒢 c' → c'.2 = c.2 := by
  constructor
  · rintro ⟨γ, hγ, margin⟩ c' opt'
    exact opt'.group_eq_of_margin hγ opt.1 margin
  · intro unique
    let others : Set (Grouping X × Finset X) := {c' ∈ groupChoices 𝒢 | c'.2 ≠ c.2}
    have below : ∀ c' ∈ others, groupGap D₀ w p c' < groupGap D₀ w p c := fun c' hc' =>
      (opt.2 c' hc'.1).lt_of_ne fun tie =>
        hc'.2 (unique c' ⟨hc'.1, fun c'' hc'' => (opt.2 c'' hc'').trans_eq tie.symm⟩)
    rcases others.eq_empty_or_nonempty with none | some
    · exact ⟨1, one_pos, fun c' hc' ne => absurd (show c' ∈ others from ⟨hc', ne⟩) (none ▸ id)⟩
    · obtain ⟨second, mem, best⟩ :=
        Set.exists_max_image others (groupGap D₀ w p) others.toFinite some
      exact ⟨groupGap D₀ w p c - groupGap D₀ w p second, sub_pos.2 (below second mem),
        fun c' hc' ne => by linarith [best c' ⟨hc', ne⟩]⟩

variable [Fintype Y]

/-- **With a positive margin, every joint solution names the same group.** Suppose scoring never
increases the divergence (`DataProcessing`) and one-to-one scoring keeps it
(`LosslessWhenInjective`). Suppose `H` contains a one-to-one characterization. If the choice `c` has
a positive margin in the group search, then every joint solution names the group of `c`. The
hypothesis `valid` says that the reply laws satisfy the side condition `R` of the data processing
inequality. -/
theorem IsJointOptimum.group_eq_of_margin (model : IsGroupModel w p) (dp : DataProcessing R D D₀)
    (lossless : LosslessWhenInjective D D₀)
    (valid : ∀ c ∈ groupChoices 𝒢, R (p c.2) (restLaw w p c.1 c.2)) {Λ₀ : Characterization Y K}
    (rich : Λ₀ ∈ H) (inj : Function.Injective Λ₀.score) (hγ : 0 < γ) (hc : c ∈ groupChoices 𝒢)
    (margin : HasGroupMargin D₀ w p 𝒢 c γ) {Λ : Characterization Y K}
    (opt : IsJointOptimum D w p 𝒢 H c' Λ) : c'.2 = c.2 :=
  (opt.isGroupOptimum model dp lossless valid rich inj).group_eq_of_margin hγ hc margin

/-- **For a rich `H`, a margin between reply laws is a margin of the joint objective.** Let `Λ₀` be
one-to-one and let `c` have margin `γ` in the group search. Then the pair `(c, Λ₀)` beats every pair
that names another group by at least `γ`. The error bound for the sampled search
(`joint_search_wrong_group_le` in `JointDiscoveryConsistency.lean`) needs a margin of this kind. -/
theorem HasGroupMargin.jointObjective_add_le (margin : HasGroupMargin D₀ w p 𝒢 c γ)
    (model : IsGroupModel w p) (dp : DataProcessing R D D₀) (lossless : LosslessWhenInjective D D₀)
    (valid : ∀ c ∈ groupChoices 𝒢, R (p c.2) (restLaw w p c.1 c.2)) {Λ₀ : Characterization Y K}
    (inj : Function.Injective Λ₀.score) (hc' : c' ∈ groupChoices 𝒢) (ne : c'.2 ≠ c.2)
    (Λ : Characterization Y K) :
    jointObjective D w p c' Λ + γ ≤ jointObjective D w p c Λ₀ :=
  ((add_le_add_left (jointObjective_le_groupGap model dp hc' (valid c' hc') Λ) γ).trans
    (margin c' hc' ne)).trans_eq (lossless Λ₀ _ _ inj).symm

/-- **A sufficient lead for a restricted `H`.** Suppose scoring never increases the divergence
(`DataProcessing`). Suppose some `Λ ∈ H` has an objective at the choice `c` that is larger than the
group gap of every other group. Then every joint solution names the group of `c`. Here `H` needs no
one-to-one characterization. -/
theorem IsJointOptimum.group_eq_of_lt (model : IsGroupModel w p) (dp : DataProcessing R D D₀)
    (valid : ∀ c ∈ groupChoices 𝒢, R (p c.2) (restLaw w p c.1 c.2)) (hc : c ∈ groupChoices 𝒢)
    {Λ Λ' : Characterization Y K} (hΛ : Λ ∈ H)
    (lead : ∀ c' ∈ groupChoices 𝒢, c'.2 ≠ c.2 → groupGap D₀ w p c' < jointObjective D w p c Λ)
    (opt : IsJointOptimum D w p 𝒢 H c' Λ') : c'.2 = c.2 := by
  by_contra ne
  exact ((jointObjective_le_groupGap model dp opt.1.1 (valid c' opt.1.1) Λ').trans_lt
    (lead c' opt.1.1 ne)).not_ge (opt.2 c hc Λ hΛ)

/-- **The margin of a group that stands out.** Among `N` equally weighted groups, let one group `O`
have the reply law `a` and all others the law `b`. Then `O` has margin
`TV(a, b) (N - 2) / (N - 1)`. It is zero for two groups, which always tie. -/
theorem groupMargin_odd {G : Grouping X} {O : Finset X} (hO : O ∈ G.parts) (a b : Y → ℝ) :
    HasGroupMargin totalVariationDist (fun _ => 1) (oddGroupLaws O a b) {G} (G, O)
      (totalVariationDist a b * (((G.parts.card : ℝ) - 2) / ((G.parts.card : ℝ) - 1))) := by
  rintro ⟨G', U⟩ ⟨same, hU⟩ ne
  obtain rfl : G' = G := same
  have positive : ∀ V ∈ G'.parts, (0 : ℝ) < (fun _ => 1) V := fun _ _ => one_pos
  have weight : ∑ V ∈ G'.parts.erase U, (1 : ℝ) = (G'.parts.card : ℝ) - 1 := by
    rw [sum_const, card_erase_of_mem hU, nsmul_eq_mul, mul_one, Nat.cast_pred (card_pos.2 ⟨U, hU⟩)]
  have others : (0 : ℝ) < (G'.parts.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ G'.parts.card := by exact_mod_cast G'.two_le
    linarith
  rw [groupGap_other positive hO ne, groupGap_odd positive, weight]
  apply le_of_eq
  field_simp
  ring

end Margin

end LeanInterp.DifferentialTreatment
