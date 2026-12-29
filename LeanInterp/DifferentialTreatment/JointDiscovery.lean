import LeanInterp.DifferentialTreatment.Discovery
import LeanInterp.DifferentialTreatment.LawBasics
import Mathlib.Order.Partition.Finpartition

/-!
# Joint discovery over groupings, groups and characterizations (CDT paper, Section 3, Eq. 1)

`Discovery.lean` fixes one group and searches for the characterization that separates it best from
the rest. The full problem also searches for the group. A **grouping** splits the prompts into two
or more groups. An auditor holds a set `𝒢` of candidate groupings and a set `H` of
characterizations, and looks for

  `(U*, Λ*) = argmax_{U ∈ G ∈ 𝒢, Λ ∈ H} D(β^Λ_U, β^Λ_¬U)`,

where `¬U` pools the other groups of `G`. The behavior law `β^Λ_U` is the law of the scores that `Λ`
gives to the replies of group `U`, and `D` is a divergence between such laws. This file states the
problem. Adding groupings or characterizations never lowers the best value, which is immediate from
the definition. These files study the problem further.

* `JointDiscoveryReduction.lean`: when `H` is rich, only the search over groups matters.
* `JointDiscoveryGroups.lean`, `JointDiscoverySplitting.lean`: how the best gap changes when groups
  merge or split.
* `JointDiscoveryIdentify.lean`, `JointDiscoveryTreatedSet.lean`: when the best group is the
  treated one, and when it is not.
* `JointDiscoveryUniqueness.lean`, `JointDiscoveryUniquenessExamples.lean`: when the solution is
  unique, and in what sense.
* `JointDiscoveryConsistency.lean`, `JointDiscoverySharedSample.lean`: when a search on samples
  names the group of the solution.
* `JointDiscoveryAnyFamily.lean`: one treated group is named by every `H` that sees the treatment.
* `JointDiscoveryComplement.lean`: over all groupings the solution is unique up to complement.
* `JointDiscoverySharedRate.lean`: an error bound when all groups share the replies.
* `JointDiscoveryExcess.lean`, `JointDiscoveryExcessLaws.lean`: the same questions for the excess
  over a reference model.
* `JointDiscoverySelection.lean`: what the search does to samples when nobody is treated.

The **reply law** of a group is the distribution of the model's reply to a prompt drawn from the
group. Pooling needs a convention. We keep a **weight** `w V` for each group `V`, and the rest of
`U` is the `w`-weighted average of the other groups' reply laws. Weights equal to the groups' shares
of the prompts pool the prompts themselves, as in Eq. 1. Equal weights give the average of Eq. 3.

## Main declarations

* `Grouping`, `finestGrouping`: splitting prompts into at least two groups.
* `groupLaw`, `restLaw`, `IsGroupModel`: the reply laws of a group and of its rest. Both are
  averages in the sense of `LawBasics.lean`.
* `groupChoices`, `jointObjective`, `IsJointOptimum`, `jointValue`: Eq. 1.
* `jointValue_mono`, `jointOptimum_mono`: a larger search has at least the same best value.
* `exists_jointOptimum`, `jointValue_eq_sSup_discoveryValue`: a solution exists for finite `H`, and
  the joint value is the best of the fixed-group values of `Discovery.lean`.
* `restLaw_finest_eq_restReplyLaw`, `jointObjective_finest`: the bridge to the matched design of
  `Setting.lean`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {K : ℕ}

/-! ### Groupings and the reply laws of their groups -/

/-- A **grouping** splits the prompts `X` into disjoint, nonempty **groups** that cover `X`. We ask
for at least two groups, since a lone group has no rest to compare with. -/
structure Grouping (X : Type*) [Fintype X] [DecidableEq X] extends
    Finpartition (univ : Finset X) where
  /-- There are at least two groups. -/
  two_le : 2 ≤ parts.card

/-- Two groupings with the same groups are equal. -/
theorem Grouping.ext_parts {G G' : Grouping X} (same : G.parts = G'.parts) : G = G' := by
  obtain ⟨P, _⟩ := G
  obtain ⟨P', _⟩ := G'
  congr
  exact Finpartition.ext same

/-- A finite set of prompts has finitely many groupings. -/
instance : Finite (Grouping X) :=
  Finite.of_injective (fun G : Grouping X => G.parts) fun _ _ => Grouping.ext_parts

/-- If we remove one group from a grouping, at least one group remains. -/
theorem Grouping.erase_nonempty (G : Grouping X) (U : Finset X) : (G.parts.erase U).Nonempty := by
  refine card_pos.1 ?_
  have := G.two_le
  have := pred_card_le_card_erase (s := G.parts) (a := U)
  omega

/-- The **finest grouping**: every prompt is its own group. -/
def finestGrouping (two : 2 ≤ Fintype.card X) : Grouping X where
  toFinpartition := ⊥
  two_le := by rwa [Finpartition.card_bot, card_univ]

/-- The groups of the finest grouping are the singletons. -/
theorem mem_finestGrouping {two : 2 ≤ Fintype.card X} {U : Finset X} :
    U ∈ (finestGrouping two).parts ↔ ∃ x, {x} = U := by
  simp [finestGrouping]

/-- In the finest grouping, a sum over the groups other than `{x}` is a sum over the prompts other
than `x`. -/
theorem sum_finestGrouping_erase {two : 2 ≤ Fintype.card X} (x : X) (f : Finset X → ℝ) :
    ∑ V ∈ (finestGrouping two).parts.erase {x}, f V = ∑ x' ∈ univ.erase x, f {x'} := by
  have others : (finestGrouping two).parts.erase {x} =
      (univ.erase x).map ⟨singleton, singleton_injective⟩ := by
    ext U
    simp only [mem_erase, mem_finestGrouping, mem_map, mem_univ, and_true,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨ne, x', rfl⟩
      exact ⟨x', fun h => ne (by rw [h]), rfl⟩
    · rintro ⟨x', ne, rfl⟩
      exact ⟨fun h => ne (singleton_injective h), x', rfl⟩
  rw [others, sum_map]
  rfl

/-- The **reply law of a group** `U`: draw a prompt from `μ` restricted to `U`, then a reply from
the model `llm`. It is the average law of the prompts of `U`. -/
noncomputable def groupLaw (μ : X → ℝ) (llm : X → Y → ℝ) (U : Finset X) : Y → ℝ :=
  averageLaw μ llm U

omit [Fintype X] [DecidableEq X] [Fintype Y] in
/-- The reply law of a group, written as a quotient. -/
theorem groupLaw_apply (μ : X → ℝ) (llm : X → Y → ℝ) (U : Finset X) (y : Y) :
    groupLaw μ llm U y = (∑ x ∈ U, μ x * llm x y) / groupMass μ U := rfl

/-- The **reply law of the rest** of `U` in the grouping `G`: the average law of the other groups,
with weights `w V`. With `w = 1` every other group counts equally, as in Eq. 3. With
`w = groupMass μ` the prompts of the other groups are pooled (`restLaw_groupLaw`, in
`JointDiscoveryGroups.lean`). -/
noncomputable def restLaw (w : Finset X → ℝ) (p : Finset X → Y → ℝ) (G : Grouping X)
    (U : Finset X) : Y → ℝ :=
  averageLaw w p (G.parts.erase U)

omit [Fintype Y] in
/-- The reply law of the rest, written as a quotient. -/
theorem restLaw_apply (w : Finset X → ℝ) (p : Finset X → Y → ℝ) (G : Grouping X) (U : Finset X)
    (y : Y) : restLaw w p G U y =
      (∑ V ∈ G.parts.erase U, w V * p V y) / ∑ V ∈ G.parts.erase U, w V := rfl

omit [Fintype Y] in
/-- With equal weights the rest is the equal average of the other groups, `equalRest` of
`LawBasics.lean`. -/
theorem restLaw_one (p : Finset X → Y → ℝ) (G : Grouping X) (U : Finset X) :
    restLaw (fun _ => 1) p G U = equalRest G.parts U p := rfl

/-- The standing assumptions on the weights `w` and the reply laws `p` of the groups: every
nonempty group has a positive weight, and its reply law is a probability vector. The laws of
different sets are not tied to each other. So a result for every group model also covers families of
laws that no model on prompts produces. -/
structure IsGroupModel (w : Finset X → ℝ) (p : Finset X → Y → ℝ) : Prop where
  /-- Nonempty groups have positive weight. -/
  weight_pos : ∀ U, U.Nonempty → 0 < w U
  /-- The reply law of a nonempty group is a probability vector. -/
  law : ∀ U, U.Nonempty → IsProbabilityVector (p U)

omit [Fintype X] [DecidableEq X] in
/-- The mass of a nonempty group is positive when every prompt has positive weight. -/
theorem groupMass_pos {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {U : Finset X} (hU : U.Nonempty) :
    0 < groupMass μ U :=
  sum_pos (fun x _ => hμ x) hU

omit [Fintype X] [DecidableEq X] in
/-- The reply law of a nonempty group is a probability vector. -/
theorem groupLaw_isProbabilityVector {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) {U : Finset X} (hU : U.Nonempty) :
    IsProbabilityVector (groupLaw μ llm U) :=
  averageLaw_isProbabilityVector (fun x _ => (hμ x).le) (groupMass_pos hμ hU)
    fun x _ => hllm x

omit [Fintype X] [DecidableEq X] in
/-- Prompts with positive weights and a model with probability rows give a group model that pools
prompts: the weight of a group is its mass. -/
theorem isGroupModel_groupMass {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) :
    IsGroupModel (groupMass μ) (groupLaw μ llm) :=
  ⟨fun _ => groupMass_pos hμ, fun _ => groupLaw_isProbabilityVector hμ hllm⟩

omit [Fintype X] [DecidableEq X] in
/-- The same reply laws with equal weights also give a group model. This is the
equal average of Eq. 3. -/
theorem isGroupModel_one {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) :
    IsGroupModel (fun _ => 1) (groupLaw μ llm) :=
  ⟨fun _ _ => one_pos, fun _ => groupLaw_isProbabilityVector hμ hllm⟩

section GroupModel

variable {w : Finset X → ℝ} {p : Finset X → Y → ℝ}

/-- The other groups of a grouping have positive total weight. -/
theorem IsGroupModel.restWeight_pos (model : IsGroupModel w p) (G : Grouping X) (U : Finset X) :
    0 < ∑ V ∈ G.parts.erase U, w V :=
  sum_pos (fun V hV => model.weight_pos V (G.nonempty_of_mem_parts (mem_of_mem_erase hV)))
    (G.erase_nonempty U)

/-- The rest's reply law is a probability vector. -/
theorem IsGroupModel.restLaw_isProbabilityVector (model : IsGroupModel w p) (G : Grouping X)
    (U : Finset X) : IsProbabilityVector (restLaw w p G U) := by
  have nonempty : ∀ V ∈ G.parts.erase U, V.Nonempty := fun V hV =>
    G.nonempty_of_mem_parts (mem_of_mem_erase hV)
  exact averageLaw_isProbabilityVector (fun V hV => (model.weight_pos V (nonempty V hV)).le)
    (model.restWeight_pos G U) fun V hV => model.law V (nonempty V hV)

end GroupModel

/-! ### The joint problem -/

/-- The **choices of the group search**: a grouping `G ∈ 𝒢` together with one of its groups. -/
def groupChoices (𝒢 : Set (Grouping X)) : Set (Grouping X × Finset X) :=
  {c | c.1 ∈ 𝒢 ∧ c.2 ∈ c.1.parts}

/-- More groupings give more choices. -/
theorem groupChoices_mono {𝒢 𝒢' : Set (Grouping X)} (sub : 𝒢 ⊆ 𝒢') :
    groupChoices 𝒢 ⊆ groupChoices 𝒢' :=
  fun _ hc => ⟨sub hc.1, hc.2⟩

/-- There is a choice as soon as there is a grouping. -/
theorem groupChoices_nonempty {𝒢 : Set (Grouping X)} (h𝒢 : 𝒢.Nonempty) :
    (groupChoices 𝒢).Nonempty := by
  obtain ⟨G, hG⟩ := h𝒢
  obtain ⟨U, hU⟩ := G.erase_nonempty ∅
  exact ⟨(G, U), hG, mem_of_mem_erase hU⟩

/-- With the finest grouping as the only candidate, a choice is a single prompt. -/
theorem mem_groupChoices_finest {two : 2 ≤ Fintype.card X} {c : Grouping X × Finset X} :
    c ∈ groupChoices {finestGrouping two} ↔ ∃ x, c = (finestGrouping two, {x}) := by
  constructor
  · rintro ⟨same, hU⟩
    obtain ⟨G, U⟩ := c
    obtain rfl : G = finestGrouping two := same
    obtain ⟨x, rfl⟩ := (mem_finestGrouping (two := two)).1 hU
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨rfl, (mem_finestGrouping (two := two)).2 ⟨x, rfl⟩⟩

/-- The **joint objective** of Eq. 1 at the choice `c = (G, U)` and the characterization `Λ`: the
divergence between the behavior laws of `U` and of the rest of `G`. -/
noncomputable def jointObjective (D : LawDivergence K) (w : Finset X → ℝ) (p : Finset X → Y → ℝ)
    (c : Grouping X × Finset X) (Λ : Characterization Y K) : ℝ :=
  discoveryObjective D (p c.2) (restLaw w p c.1 c.2) Λ

/-- `(c, Λ)` is **a solution of the joint problem**: it is an allowed choice, and no allowed choice
has a larger objective. -/
def IsJointOptimum (D : LawDivergence K) (w : Finset X → ℝ) (p : Finset X → Y → ℝ)
    (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K)) (c : Grouping X × Finset X)
    (Λ : Characterization Y K) : Prop :=
  (c ∈ groupChoices 𝒢 ∧ Λ ∈ H) ∧ ∀ c' ∈ groupChoices 𝒢, ∀ Λ' ∈ H,
    jointObjective D w p c' Λ' ≤ jointObjective D w p c Λ

/-- The set of values the joint objective takes on the search space. -/
noncomputable def jointValues (D : LawDivergence K) (w : Finset X → ℝ) (p : Finset X → Y → ℝ)
    (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K)) : Set ℝ :=
  Set.image2 (jointObjective D w p) (groupChoices 𝒢) H

/-- The **joint value**: the supremum of the objective over the search space. -/
noncomputable def jointValue (D : LawDivergence K) (w : Finset X → ℝ) (p : Finset X → Y → ℝ)
    (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K)) : ℝ :=
  sSup (jointValues D w p 𝒢 H)

section Joint

variable {D : LawDivergence K} {w : Finset X → ℝ} {p : Finset X → Y → ℝ}
  {𝒢 𝒢' : Set (Grouping X)} {H H' : Set (Characterization Y K)}

/-- **The joint value is monotone in the search.** Adding groupings or characterizations can only
raise the joint value, provided the smaller search is nonempty and the objective is bounded on the
larger one. It is immediate, because a supremum over a larger set is larger. -/
theorem jointValue_mono (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty) (sub𝒢 : 𝒢 ⊆ 𝒢') (subH : H ⊆ H')
    (bounded : BddAbove (jointValues D w p 𝒢' H')) :
    jointValue D w p 𝒢 H ≤ jointValue D w p 𝒢' H' :=
  csSup_le_csSup bounded ((groupChoices_nonempty h𝒢).image2 hH)
    (Set.image2_subset (groupChoices_mono sub𝒢) subH)

/-- **The score of a solution is monotone in the search.** A solution over a larger search scores at
least as high as a solution over a smaller one. This is immediate too. -/
theorem jointOptimum_mono {c c' : Grouping X × Finset X} {Λ Λ' : Characterization Y K}
    (opt : IsJointOptimum D w p 𝒢 H c Λ) (opt' : IsJointOptimum D w p 𝒢' H' c' Λ')
    (sub𝒢 : 𝒢 ⊆ 𝒢') (subH : H ⊆ H') :
    jointObjective D w p c Λ ≤ jointObjective D w p c' Λ' :=
  opt'.2 c (groupChoices_mono sub𝒢 opt.1.1) Λ (subH opt.1.2)

/-- The joint value is the objective of any solution. -/
theorem jointValue_eq_of_optimum {c : Grouping X × Finset X} {Λ : Characterization Y K}
    (opt : IsJointOptimum D w p 𝒢 H c Λ) : jointValue D w p 𝒢 H = jointObjective D w p c Λ := by
  refine IsGreatest.csSup_eq ⟨Set.mem_image2_of_mem opt.1.1 opt.1.2, ?_⟩
  rintro _ ⟨c', hc', Λ', hΛ', rfl⟩
  exact opt.2 c' hc' Λ' hΛ'

/-- **The joint problem has a solution** when there is a grouping and `H` is finite and nonempty,
as in an audit with a fixed list of characterizations. -/
theorem exists_jointOptimum (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty) (finite : H.Finite) :
    ∃ c Λ, IsJointOptimum D w p 𝒢 H c Λ := by
  obtain ⟨⟨c, Λ⟩, mem, best⟩ := Set.exists_max_image (groupChoices 𝒢 ×ˢ H)
    (fun s => jointObjective D w p s.1 s.2) ((groupChoices 𝒢).toFinite.prod finite)
    ((groupChoices_nonempty h𝒢).prod hH)
  exact ⟨c, Λ, mem, fun c' hc' Λ' hΛ' => best (c', Λ') ⟨hc', hΛ'⟩⟩

/-- **The joint value is the best fixed-group value.** Solve the fixed-group problem of
`Discovery.lean` for each group and keep the best group. This gives the joint value, when the
objective is bounded. -/
theorem jointValue_eq_sSup_discoveryValue (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty)
    (bounded : BddAbove (jointValues D w p 𝒢 H)) :
    jointValue D w p 𝒢 H =
      sSup ((fun c => discoveryValue D (p c.2) (restLaw w p c.1 c.2) H) '' groupChoices 𝒢) := by
  have fixed_le : ∀ c ∈ groupChoices 𝒢,
      discoveryValue D (p c.2) (restLaw w p c.1 c.2) H ≤ jointValue D w p 𝒢 H := fun c hc =>
    csSup_le_csSup bounded (hH.image _) (by
      rintro _ ⟨Λ, hΛ, rfl⟩
      exact Set.mem_image2_of_mem hc hΛ)
  have fixed_bounded : ∀ c ∈ groupChoices 𝒢,
      BddAbove (discoveryObjective D (p c.2) (restLaw w p c.1 c.2) '' H) := fun c hc =>
    bounded.mono (by
      rintro _ ⟨Λ, hΛ, rfl⟩
      exact Set.mem_image2_of_mem hc hΛ)
  refine le_antisymm (csSup_le ((groupChoices_nonempty h𝒢).image2 hH) ?_)
    (csSup_le ((groupChoices_nonempty h𝒢).image _) ?_)
  · rintro _ ⟨c, hc, Λ, hΛ, rfl⟩
    refine (le_csSup (fixed_bounded c hc) (Set.mem_image_of_mem _ hΛ)).trans
      (le_csSup ⟨jointValue D w p 𝒢 H, ?_⟩ (Set.mem_image_of_mem _ hc))
    rintro _ ⟨c', hc', rfl⟩
    exact fixed_le c' hc'
  · rintro _ ⟨c, hc, rfl⟩
    exact fixed_le c hc

end Joint

/-! ### The bridge to the matched design -/

section Bridge

variable {I G P : Type*} [Fintype I] [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G]

omit [Fintype X] [DecidableEq X] [Fintype Y] in
/-- The reply law of a group with a single prompt `x` is the model's reply law at `x`. -/
theorem groupLaw_singleton (llm : X → Y → ℝ) (x : X) : groupLaw (fun _ => 1) llm {x} = llm x := by
  funext y
  simp [groupLaw_apply, groupMass]

omit [Fintype Y] in
/-- In the finest grouping, with weight `1` on every single prompt, the rest of `x` averages the
other prompts' rows equally. -/
theorem restLaw_finest_apply {w : Finset X → ℝ} (hw : ∀ x, w {x} = 1) (llm : X → Y → ℝ)
    (two : 2 ≤ Fintype.card X) (x : X) (y : Y) :
    restLaw w (groupLaw (fun _ => 1) llm) (finestGrouping two) {x} y =
      (1 / ((Fintype.card X : ℝ) - 1)) * ∑ x' ∈ univ.erase x, llm x' y := by
  rw [restLaw_apply, sum_finestGrouping_erase, sum_finestGrouping_erase]
  simp only [groupLaw_singleton, hw, one_mul, sum_const, nsmul_eq_mul, mul_one, card_erase_cast]
  rw [div_eq_inv_mul, one_div]

omit [Fintype Y] in
/-- **The bridge to `Setting.lean`.** A matched design renders every instruction once for each
user group. Treat each user group as one prompt and use the finest grouping. With equal weights, the
rest of group `C` has the reply law `restReplyLaw`, the equal average over the other user groups
that `Discovery.lean` uses. -/
theorem restLaw_finest_eq_restReplyLaw (d : MatchedDesign I G P) (f : I → ℝ) (llm : P → Y → ℝ)
    (two : 2 ≤ Fintype.card G) (C : G) :
    restLaw (fun _ => 1) (groupLaw (fun _ => 1) (groupReplyLaw d f llm)) (finestGrouping two) {C} =
      restReplyLaw d f llm C := by
  funext y
  rw [restLaw_finest_apply (fun _ => rfl), restReplyLaw_apply]

omit [Fintype Y] in
/-- **The fixed-group problem is one slice of the joint problem.** At the finest grouping of a
matched design, with equal weights, the joint objective is the objective of `Discovery.lean`. -/
theorem jointObjective_finest (D : LawDivergence K) (d : MatchedDesign I G P) (f : I → ℝ)
    (llm : P → Y → ℝ) [Fintype Y] (two : 2 ≤ Fintype.card G) (C : G) (Λ : Characterization Y K) :
    jointObjective D (fun _ => 1) (groupLaw (fun _ => 1) (groupReplyLaw d f llm))
      (finestGrouping two, {C}) Λ =
      discoveryObjective D (groupReplyLaw d f llm C) (restReplyLaw d f llm C) Λ := by
  rw [jointObjective, restLaw_finest_eq_restReplyLaw, groupLaw_singleton]

end Bridge

end LeanInterp.DifferentialTreatment
