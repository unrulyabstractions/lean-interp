import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import LeanInterp.DifferentialTreatment.GroupSearchGreedy
import LeanInterp.DifferentialTreatment.JointDiscoveryIdentify

/-!
# The joint search is a group search for the divergence that `H` induces (CDT paper, Eq. 1)

`JointDiscoveryReduction.lean` removes the characterizations from the joint problem when `H`
contains a one-to-one characterization. A short list of yes/no questions never does. This file
removes them for every `H`. Write

  `D_H(p, q) = sup_{Λ ∈ H} D(β^Λ_p, β^Λ_q)`

for the **divergence that `H` induces** on reply laws. It is the value `discoveryValue` of
`Discovery.lean`. The joint value is the best group gap for `D_H`
(`jointValue_eq_groupSearchValue_induced`), for every `D` with a bounded objective.

**What `D_H` keeps from total variation.** From here on `D` is total variation. Under one
characterization, `TV(β^Λ_p, β^Λ_q)` depends only on the difference `p - q`, and it is a
**seminorm** of that difference: it is nonnegative, a sum has at most the sum of the values, and a
multiple has the multiple of the value. A supremum of bounded seminorms is again one
(`familySeminorm`). So `D_H` is symmetric, obeys the triangle inequality, and is convex. It can be
zero at two different laws, when no member of `H` tells them apart.

**What follows for every `H`.** The group-level theorems about total variation need only these
properties.

* Two groups tie (`groupGap_induced_swap_of_two`).
* No group gap exceeds the largest gap between two groups (`groupGap_induced_le_of_pairwise`).
* If one group has the law `a` and all others `b`, its gap is `D_H(a, b)` and every other group has
  a share of it (`groupGap_induced_odd`, `groupGap_induced_other`). With three or more groups it is
  the unique best group exactly when `D_H(a, b)` is not zero (`isGroupOptimum_induced_odd_iff`).
* Some single prompt has at least half of the best gap of any group (`best_single_half_induced`).

These are standard facts about seminorms. The statements for the search are our addition.

## Main declarations

* `scoreSeminorm`, `familySeminorm`, `discoveryValue_tv_eq_seminorm`.
* `discoveryValue_tv_comm`, `discoveryValue_tv_triangle`, `discoveryValue_tv_mixture_le`,
  `discoveryValue_tv_toward`, `discoveryValue_tv_le_tv`.
* `jointValue_eq_groupSearchValue_induced` and the group-level theorems named above.
* `induced_nondegenerate`: one question that sees part of a difference and misses another.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {X Y : Type*} {K : ℕ}

/-! ### The joint search as a group search -/

/-- **The joint value is the best group gap for the induced divergence.** This holds for every set
`H` of characterizations and every divergence `D` with a bounded objective. It restates
`jointValue_eq_sSup_discoveryValue`. -/
theorem jointValue_eq_groupSearchValue_induced [Fintype X] [DecidableEq X] [Fintype Y]
    {D : LawDivergence K} {w : Finset X → ℝ} {p : Finset X → Y → ℝ} {𝒢 : Set (Grouping X)}
    {H : Set (Characterization Y K)} (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty)
    (bounded : BddAbove (jointValues D w p 𝒢 H)) :
    jointValue D w p 𝒢 H = groupSearchValue (fun a b => discoveryValue D a b H) w p 𝒢 :=
  jointValue_eq_sSup_discoveryValue h𝒢 hH bounded

/-! ### The induced divergence is a seminorm of the difference -/

section Seminorm

variable [Fintype Y]

/-- The **seminorm of one characterization**: half the total size of the score masses of a
difference `d` of reply laws. At `d = p - q` it is the total variation between the behavior laws
of `p` and `q` (`lawTV_eq_scoreSeminorm`). -/
noncomputable def scoreSeminorm (Λ : Characterization Y K) : Seminorm ℝ (Y → ℝ) :=
  Seminorm.of (fun d => (1 / 2) * ∑ z ∈ univ.image Λ.score, |behaviorLaw Λ d z|)
    (fun d e => by
      rw [← mul_add, ← sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by norm_num)
      simp only [behaviorLaw, Pi.add_apply, sum_add_distrib]
      exact abs_add_le _ _)
    fun c d => by
      simp only [behaviorLaw, Pi.smul_apply, smul_eq_mul, ← mul_sum, abs_mul, Real.norm_eq_abs]
      ring

/-- The total variation between two behavior laws is the seminorm of the difference of the reply
laws. -/
theorem lawTV_eq_scoreSeminorm (Λ : Characterization Y K) (p q : Y → ℝ) :
    lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) = scoreSeminorm Λ (p - q) := by
  rw [lawTV_behaviorLaw]
  change _ = (1 / 2) * ∑ z ∈ univ.image Λ.score, |behaviorLaw Λ (p - q) z|
  simp only [behaviorLaw, Pi.sub_apply, sum_sub_distrib]

/-- No characterization makes a difference `d` larger than half its total size. -/
theorem scoreSeminorm_le (Λ : Characterization Y K) (d : Y → ℝ) :
    scoreSeminorm Λ d ≤ totalVariationDist d 0 := by
  have bound := lawTV_behaviorLaw_le Λ d 0
  rwa [lawTV_eq_scoreSeminorm, sub_zero] at bound

/-- The seminorms of all members of a family are bounded at each difference. -/
theorem bddAbove_scoreSeminorm (H : Set (Characterization Y K)) (d : Y → ℝ) :
    BddAbove (Set.range fun Λ : H => scoreSeminorm Λ.val d) :=
  ⟨totalVariationDist d 0, by rintro _ ⟨Λ, rfl⟩; exact scoreSeminorm_le Λ.val d⟩

/-- The **seminorm of a family** `H`: the supremum of the seminorms of its members. -/
noncomputable def familySeminorm (H : Set (Characterization Y K)) : Seminorm ℝ (Y → ℝ) :=
  Seminorm.of (fun d => ⨆ Λ : H, scoreSeminorm Λ.val d)
    (fun d e => Real.iSup_le (fun Λ => (map_add_le_add _ d e).trans (add_le_add
        (le_ciSup (bddAbove_scoreSeminorm H d) Λ) (le_ciSup (bddAbove_scoreSeminorm H e) Λ)))
      (add_nonneg (Real.iSup_nonneg fun Λ => apply_nonneg _ d)
        (Real.iSup_nonneg fun Λ => apply_nonneg _ e)))
    fun c d => by
      simp only [map_smul_eq_mul]
      exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm

/-- **The induced divergence is a seminorm of the difference** of the two reply laws. -/
theorem discoveryValue_tv_eq_seminorm (p q : Y → ℝ) (H : Set (Characterization Y K)) :
    discoveryValue lawTV p q H = familySeminorm H (p - q) := by
  change sSup (discoveryObjective lawTV p q '' H) = ⨆ Λ : H, scoreSeminorm Λ.val (p - q)
  rw [sSup_image']
  exact iSup_congr fun Λ => lawTV_eq_scoreSeminorm Λ.val p q

variable (H : Set (Characterization Y K))

/-- The induced divergence is never negative. -/
theorem discoveryValue_tv_nonneg (p q : Y → ℝ) : 0 ≤ discoveryValue lawTV p q H := by
  rw [discoveryValue_tv_eq_seminorm]
  exact apply_nonneg _ _

/-- **Symmetry.** The induced divergence does not change when the two laws trade places. -/
theorem discoveryValue_tv_comm (p q : Y → ℝ) :
    discoveryValue lawTV p q H = discoveryValue lawTV q p H := by
  rw [discoveryValue_tv_eq_seminorm, discoveryValue_tv_eq_seminorm, map_sub_rev]

/-- **The triangle inequality** for the induced divergence. -/
theorem discoveryValue_tv_triangle (p q r : Y → ℝ) :
    discoveryValue lawTV p r H ≤ discoveryValue lawTV p q H + discoveryValue lawTV q r H := by
  simp only [discoveryValue_tv_eq_seminorm]
  have split := map_add_le_add (familySeminorm H) (p - q) (q - r)
  rwa [sub_add_sub_cancel] at split

/-- The induced divergence is at most the total variation between the reply laws. -/
theorem discoveryValue_tv_le_tv (p q : Y → ℝ) :
    discoveryValue lawTV p q H ≤ totalVariationDist p q := by
  refine Real.sSup_le ?_ (totalVariationDist_nonneg p q)
  rintro _ ⟨Λ, -, rfl⟩
  exact discoveryObjective_tv_le p q Λ

/-- **Moving part of the way.** The law `q + c (p - q)` lies at `|c|` times the induced divergence
of `p` from `q`. -/
theorem discoveryValue_tv_toward (p q : Y → ℝ) (c : ℝ) :
    discoveryValue lawTV (q + c • (p - q)) q H = |c| * discoveryValue lawTV p q H := by
  rw [discoveryValue_tv_eq_seminorm, discoveryValue_tv_eq_seminorm, add_sub_cancel_left,
    map_smul_eq_mul, Real.norm_eq_abs]

/-- **Convexity.** The induced divergence of a weighted average of laws from `q` is at most the
weighted average of the divergences. -/
theorem discoveryValue_tv_mixture_le {ι : Type*} (s : Finset ι) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (total : ∑ i ∈ s, c i = 1) (r : ι → Y → ℝ) (q : Y → ℝ) :
    discoveryValue lawTV (∑ i ∈ s, c i • r i) q H ≤
      ∑ i ∈ s, c i * discoveryValue lawTV (r i) q H := by
  have centered : ∑ i ∈ s, c i • r i - q = ∑ i ∈ s, c i • (r i - q) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, total, one_smul]
  simp only [discoveryValue_tv_eq_seminorm, centered]
  refine (map_sum_le_sum (familySeminorm H) s _).trans_eq (sum_congr rfl fun i hi => ?_)
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (hc i hi)]

end Seminorm

/-! ### Group-level theorems for every `H` -/

section Groups

variable [Fintype X] [DecidableEq X] [Fintype Y] {w : Finset X → ℝ} {p : Finset X → Y → ℝ}
  {G : Grouping X} {U V O : Finset X} {a b : Y → ℝ} (H : Set (Characterization Y K))

/-- **Two groups tie for every `H`**: the best objective over `H` is the same for both. -/
theorem groupGap_induced_swap_of_two (hw : ∀ W ∈ G.parts, w W ≠ 0) (two : G.parts.card = 2)
    (hU : U ∈ G.parts) (hV : V ∈ G.parts) :
    groupGap (fun a b => discoveryValue lawTV a b H) w p (G, U) =
      groupGap (fun a b => discoveryValue lawTV a b H) w p (G, V) :=
  groupGap_swap_of_two (discoveryValue_tv_comm H) hw two hU hV

/-- **Averaging only dilutes, for every `H`.** If the induced divergence of `U` from every other
single group is at most `B`, then so is its divergence from the rest. -/
theorem groupGap_induced_le_of_pairwise (model : IsGroupModel w p) (G : Grouping X)
    (U : Finset X) {B : ℝ}
    (pairwise : ∀ V ∈ G.parts.erase U, discoveryValue lawTV (p U) (p V) H ≤ B) :
    groupGap (fun a b => discoveryValue lawTV a b H) w p (G, U) ≤ B := by
  have total := model.restWeight_pos G U
  have weight : ∀ V ∈ G.parts.erase U, 0 ≤ w V / ∑ V ∈ G.parts.erase U, w V := fun V hV =>
    div_nonneg (model.weight_pos V (G.nonempty_of_mem_parts (mem_of_mem_erase hV))).le total.le
  have weights_one : ∑ V ∈ G.parts.erase U, w V / ∑ V ∈ G.parts.erase U, w V = 1 := by
    rw [← sum_div, div_self total.ne']
  have mixture : restLaw w p G U =
      ∑ V ∈ G.parts.erase U, (w V / ∑ V ∈ G.parts.erase U, w V) • p V := by
    funext y
    rw [restLaw_apply, sum_div, Finset.sum_apply]
    exact sum_congr rfl fun V _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [groupGap, discoveryValue_tv_comm, mixture]
  refine (discoveryValue_tv_mixture_le H _ weight weights_one p (p U)).trans
    (sum_mul_le_of_le weight weights_one fun V hV => ?_)
  rw [discoveryValue_tv_comm]
  exact pairwise V hV

/-- **The group that stands out has the whole induced divergence as its gap.** -/
theorem groupGap_induced_odd (hw : ∀ V ∈ G.parts, 0 < w V) :
    groupGap (fun a b => discoveryValue lawTV a b H) w (oddGroupLaws O a b) (G, O) =
      discoveryValue lawTV a b H := by
  rw [groupGap, restLaw_odd hw, oddGroupLaws, ite_eq_left rfl]

/-- **Every other group has a share of it**: the weight of `O` over the weight of the rest. -/
theorem groupGap_induced_other (hw : ∀ V ∈ G.parts, 0 < w V) (hO : O ∈ G.parts) (ne : U ≠ O) :
    groupGap (fun a b => discoveryValue lawTV a b H) w (oddGroupLaws O a b) (G, U) =
      w O / (∑ V ∈ G.parts.erase U, w V) * discoveryValue lawTV a b H := by
  have rest : restLaw w (oddGroupLaws O a b) G U =
      b + (w O / ∑ V ∈ G.parts.erase U, w V) • (a - b) := funext (restLaw_other hw hO ne)
  have share : 0 ≤ w O / ∑ V ∈ G.parts.erase U, w V :=
    (div_pos (hw O hO) (restWeight_pos hw U)).le
  rw [groupGap, rest, oddGroupLaws, ite_eq_right ne, discoveryValue_tv_comm,
    discoveryValue_tv_toward, abs_of_nonneg share]

/-- **The odd group out is the unique best group for every `H` that sees it.** Fix a grouping with
three or more groups of positive weight. Group `O` has the reply law `a` and all others have `b`.
The group search for the induced divergence returns `O` and no other group exactly when some member
of `H` sees the difference between `a` and `b`. With all characterizations this is
`isGroupOptimum_odd_iff`. -/
theorem isGroupOptimum_induced_odd_iff (hw : ∀ V ∈ G.parts, 0 < w V) (three : 3 ≤ G.parts.card)
    (hO : O ∈ G.parts) :
    (∀ c, IsGroupOptimum (fun a b => discoveryValue lawTV a b H) w (oddGroupLaws O a b) {G} c ↔
      c = (G, O)) ↔ discoveryValue lawTV a b H ≠ 0 := by
  constructor
  · intro named zero
    -- If `H` sees nothing, every gap is zero and another group is best too.
    obtain ⟨V, hV⟩ := G.erase_nonempty O
    have gaps : ∀ U, groupGap (fun a b => discoveryValue lawTV a b H) w (oddGroupLaws O a b)
        (G, U) = 0 := fun U => by
      rcases eq_or_ne U O with rfl | ne
      · rw [groupGap_induced_odd H hw, zero]
      · rw [groupGap_induced_other H hw hO ne, zero, mul_zero]
    refine ne_of_mem_erase hV
      (congrArg Prod.snd ((named (G, V)).1 ⟨⟨rfl, mem_of_mem_erase hV⟩, ?_⟩))
    rintro ⟨G', U⟩ ⟨rfl, -⟩
    rw [gaps, gaps]
  · intro sees c
    have positive := (discoveryValue_tv_nonneg H a b).lt_of_ne' sees
    have below : ∀ U ∈ G.parts, U ≠ O →
        groupGap (fun a b => discoveryValue lawTV a b H) w (oddGroupLaws O a b) (G, U) <
          groupGap (fun a b => discoveryValue lawTV a b H) w (oddGroupLaws O a b) (G, O) :=
      fun U hU ne => by
        rw [groupGap_induced_other H hw hO ne, groupGap_induced_odd H hw]
        exact mul_lt_of_lt_one_left positive (oddShare_lt_one hw three hO hU ne)
    constructor
    · rintro ⟨⟨same, hU⟩, best⟩
      obtain ⟨G', U⟩ := c
      obtain rfl : G' = G := same
      by_contra ne
      exact (below U hU fun h => ne (by rw [h])).not_ge (best (G', O) ⟨rfl, hO⟩)
    · rintro rfl
      refine ⟨⟨rfl, hO⟩, ?_⟩
      rintro ⟨G', U⟩ ⟨same, hU⟩
      obtain rfl : G' = G := same
      rcases eq_or_ne U O with rfl | ne
      · exact le_rfl
      · exact (below U hU ne).le

end Groups

/-- **Some single prompt has at least half of the best objective, for every `H`.** Compare any group
of prompts `S` with the rest, and give both the best characterization in `H`. Some single prompt
reaches at least half of the value of `S`. -/
theorem best_single_half_induced [Fintype X] [DecidableEq X] [Fintype Y] {μ : X → ℝ}
    (hμ : ∀ x, 0 < μ x) (llm : X → Y → ℝ) (H : Set (Characterization Y K)) {S : Finset X}
    (hS : GroupSearch.IsSplit S) :
    ∃ x, discoveryValue lawTV (groupLaw μ llm S) (groupLaw μ llm Sᶜ) H ≤
      2 * discoveryValue lawTV (groupLaw μ llm {x}) (groupLaw μ llm {x}ᶜ) H := by
  obtain ⟨x, -, best⟩ := exists_max_image univ (fun x : X =>
    discoveryValue lawTV (groupLaw μ llm {x}) (groupLaw μ llm {x}ᶜ) H) ⟨hS.1.choose, mem_univ _⟩
  refine ⟨x, Real.sSup_le ?_ (mul_nonneg zero_le_two (discoveryValue_tv_nonneg H _ _))⟩
  rintro _ ⟨Λ, hΛ, rfl⟩
  obtain ⟨x', half⟩ := GroupSearch.best_single_half_lawTV hμ llm Λ hS
  simp only [GroupSearch.splitLawTV, ← groupLaw_eq_subsetReplyLaw] at half
  refine half.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (best x' (mem_univ _))) zero_le_two)
  exact le_csSup (bddAbove_discoveryObjective_tv _ _ H) (Set.mem_image_of_mem _ hΛ)

/-! ### Sanity check -/

/-- **Sanity check: a question that sees part of a difference and misses another.** There are three
replies, and `H` holds the one question "is it reply `2`?". The laws `(1/2, 1/4, 1/4)` and
`(1/4, 1/4, 1/2)` have induced divergence `1/4`. The laws `(1/2, 1/4, 1/4)` and `(1/4, 1/2, 1/4)`
differ, with total variation `1/4`, and `H` gives them divergence `0`. So the induced divergence is
a seminorm of the difference and no norm. -/
theorem induced_nondegenerate :
    let H : Set (Characterization (Fin 3) 1) := {indicatorAxis 2}
    discoveryValue lawTV ![1 / 2, 1 / 4, 1 / 4] ![1 / 4, 1 / 4, 1 / 2] H = 1 / 4 ∧
      discoveryValue lawTV ![1 / 2, 1 / 4, 1 / 4] ![1 / 4, 1 / 2, 1 / 4] H = 0 ∧
      totalVariationDist (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) ![1 / 4, 1 / 2, 1 / 4] = 1 / 4 := by
  intro H
  have value : ∀ p q : Fin 3 → ℝ, ∑ y, p y = ∑ y, q y →
      discoveryValue lawTV p q H = |p 2 - q 2| := fun p q mass => by
    rw [discoveryValue, Set.image_singleton, csSup_singleton, discoveryObjective,
      lawTV_indicatorAxis 2 mass]
  refine ⟨?_, ?_, ?_⟩
  · rw [value _ _ (by norm_num [Fin.sum_univ_three])]
    norm_num [abs_of_nonneg, abs_of_neg]
  · rw [value _ _ (by norm_num [Fin.sum_univ_three])]
    norm_num
  · norm_num [totalVariationDist, Fin.sum_univ_three, abs_of_nonneg, abs_of_neg]

end LeanInterp.DifferentialTreatment
