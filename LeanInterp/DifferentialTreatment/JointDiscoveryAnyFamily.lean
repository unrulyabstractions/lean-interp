import LeanInterp.DifferentialTreatment.JointDiscoveryConsistency
import LeanInterp.DifferentialTreatment.UniformDiscoveryTV

/-!
# One group stands out: the joint search names it for every `H` (CDT paper, Section 3, Eq. 1)

The results of `JointDiscoveryUniqueness.lean` and `JointDiscoveryConsistency.lean` assume that `H`
holds a one-to-one characterization. A short list of yes/no questions about long replies never does.
Here we drop that assumption. The divergence is total variation, and the search has one grouping
`G`. One group `O` has the reply law `a` and every other group has the reply law `b`.

* **Every characterization ranks `O` first** (`jointObjective_odd`, `jointObjective_other`). Under
  any `Λ` the objective of `O` is `TV(β^Λ_a, β^Λ_b)`. The objective of another group `U` is that
  number times the share of `O` in the weight of the rest of `U`. With three or more groups the
  share is below one.
* **What identifies `O`** (`names_odd_group_iff`). With three or more groups, every joint solution
  names `O` exactly when some `Λ ∈ H` sees a difference between `a` and `b`.
* **The margin** (`jointMargin_odd`). The search ranks the joint objective, so the margin has to be
  a margin of the joint objective (`HasJointMargin`). If no other group has a share above `L`, the
  margin is `1 - L` times the largest `TV(β^Λ_a, β^Λ_b)` over `H`. For `N` groups of equal weight
  that is the factor `(N - 2) / (N - 1)`.
* **The error at `n` rounds** (`joint_search_outside_le`). Suppose the members of `H` give at most
  `m` score vectors. A joint margin `γ` bounds the chance of a wrong name by
  `N L 2^(m + 1) exp(-n γ² / 8)`, with `N` choices of a group and `L` splits of the replies. With
  `K` yes/no axes `m` is at most `2^K` (`joint_search_wrong_group_yesNo_le`), however many replies
  there are. The bound `joint_search_wrong_group_le` is the case of a one-to-one member of `H`,
  where `m` is the number of replies.

The sampling model is that of `JointDiscoveryConsistency.lean`: every round draws fresh replies for
each group and for each rest.

## Main declarations

* `lawTV_behaviorLaw_smul`: the total variation between behavior laws scales with the difference.
* `best_iff_of_shares`, `jointObjective_odd`, `jointObjective_other`, `names_odd_group_iff`.
* `HasJointMargin`, `IsJointOptimum.mem_names_of_margin`, `exists_jointMargin_iff`,
  `HasGroupMargin.hasJointMargin`, `jointMargin_odd`, `jointMargin_odd_equal`.
* `joint_search_names_tendsto`, `joint_search_outside_le`, `joint_search_wrong_group_yesNo_le`.
* `anyFamily_nondegenerate`: one yes/no question about three replies.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Filter Topology
open Consistency (IsBest prob_tv_wrong_le roundProb roundProb_le_one roundProb_mono searchCandidate)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {K : ℕ}

/-! ### The objective of every group -/

omit [Fintype X] [DecidableEq X] in
/-- **Total variation between behavior laws scales with the difference.** If the difference of `p`
and `q` is `r` times the difference of `p'` and `q'`, then the total variation that `Λ` sees is
`|r|` times as large. -/
theorem lawTV_behaviorLaw_smul (Λ : Characterization Y K) {p q p' q' : Y → ℝ} {r : ℝ}
    (scaled : ∀ y, p y - q y = r * (p' y - q' y)) :
    lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) =
      |r| * lawTV (behaviorLaw Λ p') (behaviorLaw Λ q') := by
  have each : ∀ z, |behaviorLaw Λ p z - behaviorLaw Λ q z| =
      |r| * |behaviorLaw Λ p' z - behaviorLaw Λ q' z| := fun z => by
    simp only [behaviorLaw, ← sum_sub_distrib, scaled, ← mul_sum, abs_mul]
  rw [lawTV_behaviorLaw, lawTV_behaviorLaw]
  simp_rw [each, ← mul_sum]
  ring

omit [Fintype X] [DecidableEq X] in
/-- Total variation between behavior laws is nonnegative. -/
theorem lawTV_behaviorLaw_nonneg (Λ : Characterization Y K) (p q : Y → ℝ) :
    0 ≤ lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) := by
  rw [lawTV_behaviorLaw]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)

/-- The joint objective depends only on the reply laws of the groups of the grouping. -/
theorem jointObjective_congr {D : LawDivergence K} {w : Finset X → ℝ} {p p' : Finset X → Y → ℝ}
    {G : Grouping X} (same : ∀ V ∈ G.parts, p V = p' V) {U : Finset X} (hU : U ∈ G.parts)
    (Λ : Characterization Y K) : jointObjective D w p (G, U) Λ = jointObjective D w p' (G, U) Λ :=
  groupGap_congr (D₀ := fun q r => D (behaviorLaw Λ q) (behaviorLaw Λ r)) same hU

/-- With one grouping, the joint solutions depend only on the reply laws of its groups. -/
theorem isJointOptimum_congr {D : LawDivergence K} {w : Finset X → ℝ} {p p' : Finset X → Y → ℝ}
    {G : Grouping X} (same : ∀ V ∈ G.parts, p V = p' V) {H : Set (Characterization Y K)}
    (c : Grouping X × Finset X) (Λ : Characterization Y K) :
    IsJointOptimum D w p {G} H c Λ ↔ IsJointOptimum D w p' {G} H c Λ := by
  have values : ∀ c' ∈ groupChoices {G}, jointObjective D w p c' = jointObjective D w p' c' := by
    rintro ⟨G', U⟩ ⟨rfl, hU⟩
    exact funext fun Λ' => jointObjective_congr same hU Λ'
  refine and_congr_right fun allowed => forall₄_congr fun c' hc' Λ' _ => ?_
  rw [values c' hc', values c allowed.1]

/-- **When every rival shows a fixed share of what the leader shows.** Candidate `O` has the value
`v Λ ≥ 0` under `Λ`, and every other candidate `U` has the value `share U * v Λ` with a share below
one. Let `H` be nonempty, and let there be another candidate. Then `O` is the only best candidate
over all `Λ ∈ H` if and only if some `Λ ∈ H` has `v Λ ≠ 0`. -/
theorem best_iff_of_shares {A L : Type*} {S : Set A} {H : Set L} {O : A} (hO : O ∈ S)
    (rival : ∃ U ∈ S, U ≠ O) (hH : H.Nonempty) {f : A → L → ℝ} {share : A → ℝ} {v : L → ℝ}
    (nonneg : ∀ Λ, 0 ≤ v Λ) (leader : ∀ Λ, f O Λ = v Λ)
    (rivals : ∀ U ∈ S, U ≠ O → ∀ Λ, f U Λ = share U * v Λ)
    (below : ∀ U ∈ S, U ≠ O → share U < 1) :
    (∀ U ∈ S, ∀ Λ ∈ H, (∀ U' ∈ S, ∀ Λ' ∈ H, f U' Λ' ≤ f U Λ) → U = O) ↔ ∃ Λ ∈ H, v Λ ≠ 0 := by
  constructor
  · intro named
    by_contra blind
    push Not at blind
    -- If every `v Λ` is zero, all values are zero and a rival is best too.
    have zero : ∀ U ∈ S, ∀ Λ ∈ H, f U Λ = 0 := fun U hU Λ hΛ => by
      rcases eq_or_ne U O with rfl | ne
      · rw [leader, blind Λ hΛ]
      · rw [rivals U hU ne, blind Λ hΛ, mul_zero]
    obtain ⟨U, hU, ne⟩ := rival
    obtain ⟨Λ, hΛ⟩ := hH
    exact ne (named U hU Λ hΛ fun U' hU' Λ' hΛ' => by rw [zero U' hU' Λ' hΛ', zero U hU Λ hΛ])
  · rintro ⟨Λ₁, mem, sees⟩ U hU Λ hΛ best
    by_contra ne
    -- The best `Λ` shows something at the rival, so it shows more at `O`.
    have reach := ((nonneg Λ₁).lt_of_ne' sees).trans_le (leader Λ₁ ▸ best O hO Λ₁ mem)
    have own := best O hO Λ hΛ
    rw [rivals U hU ne] at reach own
    rw [leader] at own
    rcases (nonneg Λ).eq_or_lt with zero | pos
    · rw [← zero, mul_zero] at reach
      exact reach.false
    · exact absurd own (not_le.2 (mul_lt_of_lt_one_left pos (below U hU ne)))

section Odd

variable {w : Finset X → ℝ} {G : Grouping X} {O U : Finset X} {a b : Y → ℝ}
  {H : Set (Characterization Y K)}

/-- **The group that stands out shows the whole difference that `Λ` sees.** -/
theorem jointObjective_odd (hw : ∀ V ∈ G.parts, 0 < w V) (Λ : Characterization Y K) :
    jointObjective lawTV w (oddGroupLaws O a b) (G, O) Λ =
      lawTV (behaviorLaw Λ a) (behaviorLaw Λ b) := by
  rw [jointObjective, restLaw_odd hw, oddGroupLaws, ite_eq_left rfl, discoveryObjective]

/-- **Every other group shows a share of it**: the odd group's share of the weight of its rest. The
share does not depend on `Λ`. -/
theorem jointObjective_other (hw : ∀ V ∈ G.parts, 0 < w V) (hO : O ∈ G.parts) (ne : U ≠ O)
    (Λ : Characterization Y K) :
    jointObjective lawTV w (oddGroupLaws O a b) (G, U) Λ =
      w O / (∑ V ∈ G.parts.erase U, w V) * lawTV (behaviorLaw Λ a) (behaviorLaw Λ b) := by
  have share : 0 ≤ w O / ∑ V ∈ G.parts.erase U, w V :=
    (div_pos (hw O hO) (restWeight_pos hw U)).le
  rw [jointObjective, discoveryObjective, ← abs_of_nonneg share, ← abs_neg]
  refine lawTV_behaviorLaw_smul Λ fun y => ?_
  rw [restLaw_other hw hO ne, oddGroupLaws, ite_eq_right ne]
  ring

/-- **Which `H` name the group that stands out.** Fix a grouping with three or more groups of
positive weight. Group `O` has the reply law `a` and every other group has `b`. Let `H` be any
nonempty set of characterizations. Then every joint solution names `O` if and only if some `Λ ∈ H`
sees a difference between `a` and `b`. No member of `H` has to be one-to-one. -/
theorem names_odd_group_iff (hw : ∀ V ∈ G.parts, 0 < w V) (three : 3 ≤ G.parts.card)
    (hO : O ∈ G.parts) (hH : H.Nonempty) :
    (∀ c Λ, IsJointOptimum lawTV w (oddGroupLaws O a b) {G} H c Λ → c = (G, O)) ↔
      ∃ Λ ∈ H, lawTV (behaviorLaw Λ a) (behaviorLaw Λ b) ≠ 0 := by
  obtain ⟨V₀, hV₀⟩ := G.erase_nonempty O
  have key := best_iff_of_shares (S := {U | U ∈ G.parts}) hO
    ⟨V₀, mem_of_mem_erase hV₀, ne_of_mem_erase hV₀⟩ hH
    (f := fun U Λ => jointObjective lawTV w (oddGroupLaws O a b) (G, U) Λ)
    (fun Λ => lawTV_behaviorLaw_nonneg Λ a b) (fun Λ => jointObjective_odd hw Λ)
    (fun U _ ne Λ => jointObjective_other hw hO ne Λ)
    fun U hU ne => oddShare_lt_one hw three hO hU ne
  rw [← key]
  constructor
  · intro named U hU Λ hΛ best
    refine congrArg Prod.snd (named (G, U) Λ ⟨⟨⟨rfl, hU⟩, hΛ⟩, ?_⟩)
    rintro ⟨G', V⟩ ⟨rfl, hV⟩ Λ' hΛ'
    exact best V hV Λ' hΛ'
  · rintro named ⟨G', U⟩ Λ ⟨⟨⟨rfl, hU⟩, hΛ⟩, best⟩
    rw [named U hU Λ hΛ fun V hV Λ' hΛ' => best (G', V) ⟨rfl, hV⟩ Λ' hΛ']

end Odd

/-! ### A margin of the joint objective -/

/-- The pair `(c₀, Λ₀)` has **joint margin** `γ` over every group outside `names`. A choice that
names a group outside `names` has a joint objective at least `γ` below that of `(c₀, Λ₀)`, under
every `Λ ∈ H`. With `names = {U}` this is a margin of the single group `U`. With
`names = {U, Uᶜ}` it is a margin up to the complement (`JointDiscoveryComplement.lean`). -/
def HasJointMargin (D : LawDivergence K) (w : Finset X → ℝ) (p : Finset X → Y → ℝ)
    (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K)) (names : Set (Finset X))
    (c₀ : Grouping X × Finset X) (Λ₀ : Characterization Y K) (γ : ℝ) : Prop :=
  ∀ c ∈ groupChoices 𝒢, c.2 ∉ names → ∀ Λ ∈ H,
    jointObjective D w p c Λ + γ ≤ jointObjective D w p c₀ Λ₀

section Margin

variable {D : LawDivergence K} {w : Finset X → ℝ} {p : Finset X → Y → ℝ}
  {𝒢 : Set (Grouping X)} {H : Set (Characterization Y K)} {names : Set (Finset X)}
  {c₀ c : Grouping X × Finset X} {Λ₀ Λ : Characterization Y K} {γ : ℝ}

/-- **With a positive joint margin every solution names a group in `names`.** -/
theorem IsJointOptimum.mem_names_of_margin (hγ : 0 < γ) (hc₀ : c₀ ∈ groupChoices 𝒢)
    (hΛ₀ : Λ₀ ∈ H) (margin : HasJointMargin D w p 𝒢 H names c₀ Λ₀ γ)
    (opt : IsJointOptimum D w p 𝒢 H c Λ) : c.2 ∈ names := by
  by_contra outside
  linarith [margin c opt.1.1 outside Λ opt.1.2, opt.2 c₀ hc₀ Λ₀ hΛ₀]

/-- With one grouping, the joint margin depends only on the reply laws of its groups. -/
theorem HasJointMargin.congr {p' : Finset X → Y → ℝ} {G : Grouping X} {O : Finset X}
    (margin : HasJointMargin D w p {G} H names (G, O) Λ₀ γ) (hO : O ∈ G.parts)
    (same : ∀ V ∈ G.parts, p V = p' V) : HasJointMargin D w p' {G} H names (G, O) Λ₀ γ := by
  rintro ⟨G', U⟩ ⟨rfl, hU⟩ outside Λ hΛ
  rw [← jointObjective_congr same hU, ← jointObjective_congr same hO]
  exact margin (G', U) ⟨rfl, hU⟩ outside Λ hΛ

/-- **For total variation, a positive joint margin exists exactly when every solution names a group
in `names`.** The pair `(c₀, Λ₀)` that leads by the margin is a solution. The statement holds for
every `H`, also an infinite one, because `H` makes finitely many splits of the replies. -/
theorem exists_jointMargin_iff (opt : IsJointOptimum lawTV w p 𝒢 H c₀ Λ₀) :
    (∃ γ > 0, HasJointMargin lawTV w p 𝒢 H names c₀ Λ₀ γ) ↔
      ∀ c Λ, IsJointOptimum lawTV w p 𝒢 H c Λ → c.2 ∈ names := by
  constructor
  · rintro ⟨γ, hγ, margin⟩ c Λ opt'
    exact opt'.mem_names_of_margin hγ opt.1.1 opt.1.2 margin
  · intro named
    let outside : Set (groupChoices 𝒢 × replySplits H) := {e | e.1.val.2 ∉ names}
    let value : groupChoices 𝒢 × replySplits H → ℝ := fun e =>
      jointObjective lawTV w p e.1.val (splitMember e.2)
    have below : ∀ e ∈ outside, value e < jointObjective lawTV w p c₀ Λ₀ := fun e he =>
      (opt.2 _ e.1.property _ (splitMember_mem e.2)).lt_of_ne fun tie =>
        he (named _ _ ⟨⟨e.1.property, splitMember_mem e.2⟩, fun c' hc' Λ' hΛ' =>
          (opt.2 c' hc' Λ' hΛ').trans_eq tie.symm⟩)
    -- Every member of `H` has the same objective as the member chosen for its split.
    have cover : ∀ c (hc : c ∈ groupChoices 𝒢), ∀ Λ ∈ H, ∃ s : replySplits H,
        jointObjective lawTV w p c Λ = value (⟨c, hc⟩, s) := fun c hc Λ hΛ => by
      obtain ⟨s, same⟩ := exists_splitMember hΛ
      exact ⟨s, (lawTV_eq_of_sameDistinctions same _ _).symm⟩
    rcases outside.eq_empty_or_nonempty with none | some
    · refine ⟨1, one_pos, fun c hc out Λ hΛ => ?_⟩
      obtain ⟨s, -⟩ := cover c hc Λ hΛ
      exact absurd (show ((⟨c, hc⟩, s) : groupChoices 𝒢 × replySplits H) ∈ outside from out)
        (none ▸ id)
    · obtain ⟨second, mem, best⟩ := Set.exists_max_image outside value outside.toFinite some
      refine ⟨jointObjective lawTV w p c₀ Λ₀ - value second, sub_pos.2 (below second mem),
        fun c hc out Λ hΛ => ?_⟩
      obtain ⟨s, same⟩ := cover c hc Λ hΛ
      rw [same]
      linarith [best (⟨c, hc⟩, s) out]

/-- **The rich case.** A margin between reply laws is a joint margin when `H` holds a one-to-one
`Λ₀`. The names are the single group of `c₀`. -/
theorem HasGroupMargin.hasJointMargin (margin : HasGroupMargin totalVariationDist w p 𝒢 c₀ γ)
    (model : IsGroupModel w p) (inj : Function.Injective Λ₀.score) :
    HasJointMargin lawTV w p 𝒢 H {c₀.2} c₀ Λ₀ γ := fun _ hc outside Λ _ =>
  margin.jointObjective_add_le model dataProcessing_tv lossless_tv (fun _ _ => trivial) inj hc
    outside Λ

end Margin

section OddMargin

variable {w : Finset X → ℝ} {G : Grouping X} {O : Finset X} {a b : Y → ℝ}
  {H : Set (Characterization Y K)} {Λ₀ : Characterization Y K}

/-- **The joint margin of a group that stands out.** Let `Λ₀` see the largest difference between `a`
and `b` in `H`. Suppose `O` holds at most the share `L` of the rest of every other group. Then `O`
has the joint margin `(1 - L) TV(β^Λ₀_a, β^Λ₀_b)`. -/
theorem jointMargin_odd (hw : ∀ V ∈ G.parts, 0 < w V) (hO : O ∈ G.parts) {L : ℝ}
    (shares : ∀ U ∈ G.parts, U ≠ O → w O / (∑ V ∈ G.parts.erase U, w V) ≤ L)
    (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ a) (behaviorLaw Λ b) ≤
      lawTV (behaviorLaw Λ₀ a) (behaviorLaw Λ₀ b)) :
    HasJointMargin lawTV w (oddGroupLaws O a b) {G} H {O} (G, O) Λ₀
      ((1 - L) * lawTV (behaviorLaw Λ₀ a) (behaviorLaw Λ₀ b)) := by
  rintro ⟨G', U⟩ ⟨same, hU⟩ outside Λ hΛ
  obtain rfl : G' = G := same
  have ne : U ≠ O := outside
  rw [jointObjective_other hw hO ne, jointObjective_odd hw]
  have share : 0 ≤ w O / ∑ V ∈ G'.parts.erase U, w V :=
    (div_pos (hw O hO) (restWeight_pos hw U)).le
  have first := mul_le_mul_of_nonneg_left (most Λ hΛ) share
  have second := mul_le_mul_of_nonneg_right (shares U hU ne) (lawTV_behaviorLaw_nonneg Λ₀ a b)
  linarith

/-- **Groups of equal weight.** With `N` groups the joint margin of the group that stands out is
`TV(β^Λ₀_a, β^Λ₀_b) (N - 2) / (N - 1)`. It is positive for `N ≥ 3` as soon as `Λ₀` sees a
difference, and zero for two groups. -/
theorem jointMargin_odd_equal (hO : O ∈ G.parts)
    (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ a) (behaviorLaw Λ b) ≤
      lawTV (behaviorLaw Λ₀ a) (behaviorLaw Λ₀ b)) :
    HasJointMargin lawTV (fun _ => 1) (oddGroupLaws O a b) {G} H {O} (G, O) Λ₀
      (lawTV (behaviorLaw Λ₀ a) (behaviorLaw Λ₀ b) *
        (((G.parts.card : ℝ) - 2) / ((G.parts.card : ℝ) - 1))) := by
  have many : (2 : ℝ) ≤ G.parts.card := by exact_mod_cast G.two_le
  have margin := jointMargin_odd (w := fun _ => 1) (H := H) (Λ₀ := Λ₀) (a := a) (b := b)
    (fun _ _ => one_pos) hO (L := 1 / ((G.parts.card : ℝ) - 1)) (fun U hU _ => by
      rw [sum_const, card_erase_of_mem hU, nsmul_eq_mul, mul_one,
        Nat.cast_pred (card_pos.2 ⟨U, hU⟩)]) most
  have factor : 1 - 1 / ((G.parts.card : ℝ) - 1) =
      ((G.parts.card : ℝ) - 2) / ((G.parts.card : ℝ) - 1) := by
    have : (G.parts.card : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rwa [factor, mul_comm] at margin

end OddMargin

/-! ### The sampled search -/

section Sampled

variable [DecidableEq Y] {w : Finset X → ℝ} {p : Finset X → Y → ℝ} {𝒢 : Set (Grouping X)}
  {H : Set (Characterization Y K)}

/-- **The report names one of the groups that the solutions name.** Suppose every solution of the
joint problem names a group in `names`. Then every reported triple names a group in `names`, with
probability tending to one. -/
theorem joint_search_names_tendsto (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty) (model : IsGroupModel w p)
    {names : Set (Finset X)} (named : ∀ c Λ, IsJointOptimum lawTV w p 𝒢 H c Λ → c.2 ∈ names) :
    Tendsto (fun n => roundProb (jointRoundLaw w p 𝒢) n fun zs => ∀ c Λ, IsReported H zs c Λ →
      c.val.2 ∈ names) atTop (𝓝 1) := by
  have rounds := jointRoundLaw_isProbabilityVector model 𝒢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (joint_search_consistent h𝒢 hH model)
    tendsto_const_nhds
    (fun n => roundProb_mono rounds fun _ all c Λ reported => named _ _ (all c Λ reported))
    fun n => roundProb_le_one rounds _

/-- **The error at every `n`, for every `H`.** Let `(c₀, Λ₀)` have the joint margin `γ ≥ 0` over the
groups outside `names`, and let every member of `H` give at most `m` score vectors. After `n` rounds
some reported triple names a group outside `names` with probability at most
`N L 2^(m + 1) exp(-n γ² / 8)`. Here `N` is the number of choices `(G, U)` and `L` is the number of
splits that `H` makes. No member of `H` has to be one-to-one. -/
theorem joint_search_outside_le (model : IsGroupModel w p) {names : Set (Finset X)}
    {c₀ : Grouping X × Finset X} (hc₀ : c₀ ∈ groupChoices 𝒢) {Λ₀ : Characterization Y K}
    (mem : Λ₀ ∈ H) {m : ℕ} (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) {γ : ℝ} (hγ : 0 ≤ γ)
    (margin : HasJointMargin lawTV w p 𝒢 H names c₀ Λ₀ γ) (n : ℕ) :
    roundProb (jointRoundLaw w p 𝒢) n
        (fun zs => ∃ c Λ, c.val.2 ∉ names ∧ IsReported H zs c Λ) ≤
      Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ (m + 1) *
        Real.exp (-(n * (γ ^ 2 / 8))) := by
  have rounds := jointRoundLaw_isProbabilityVector model 𝒢
  obtain ⟨s₀, same₀⟩ := exists_splitMember mem
  rw [← Nat.cast_mul, ← Fintype.card_prod]
  refine (roundProb_mono rounds ?_).trans
    (prob_tv_wrong_le (S := {e : groupChoices 𝒢 × replySplits H | e.1.val.2 ∈ names}) rounds
      (searchCandidate splitMember) (fun e => scores _ (splitMember_mem e.2)) hγ
      ⟨(⟨c₀, hc₀⟩, s₀), fun e outside => ?_⟩ n)
  · rintro zs ⟨c, Λ, outside, reported⟩
    obtain ⟨s, same⟩ := exists_splitMember reported.1
    exact ⟨(c, s), outside, reported.isBest same⟩
  · simp only [populationObjective_jointRoundLaw model]
    exact (margin _ e.1.property outside _ (splitMember_mem e.2)).trans_eq
      (lawTV_eq_of_sameDistinctions same₀ _ _).symm

/-- **The error with `K` yes/no axes.** The factor `2^(m + 1)` becomes `2^(2^K + 1)`. It depends on
the number of axes and not on the number of possible replies. -/
theorem joint_search_wrong_group_yesNo_le (model : IsGroupModel w p) {names : Set (Finset X)}
    {c₀ : Grouping X × Finset X} (hc₀ : c₀ ∈ groupChoices 𝒢) {Λ₀ : Characterization Y K}
    (mem : Λ₀ ∈ H) (yesNo : ∀ Λ ∈ H, ∀ y j, Λ.score y j = 0 ∨ Λ.score y j = 1) {γ : ℝ}
    (hγ : 0 ≤ γ) (margin : HasJointMargin lawTV w p 𝒢 H names c₀ Λ₀ γ) (n : ℕ) :
    roundProb (jointRoundLaw w p 𝒢) n
        (fun zs => ∃ c Λ, c.val.2 ∉ names ∧ IsReported H zs c Λ) ≤
      Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ (2 ^ K + 1) *
        Real.exp (-(n * (γ ^ 2 / 8))) :=
  joint_search_outside_le model hc₀ mem
    (fun Λ hΛ => UniformDiscovery.card_scoreVectors_le Λ (yesNo Λ hΛ)) hγ margin n

end Sampled

/-! ### Sanity check: one yes/no question about three replies -/

/-- The finest grouping offers one choice for every prompt. -/
theorem card_groupChoices_finest (two : 2 ≤ Fintype.card X) :
    Fintype.card (groupChoices {finestGrouping two}) = Fintype.card X := by
  refine (Fintype.card_of_bijective (f := fun x : X =>
    (⟨(finestGrouping two, {x}), mem_groupChoices_finest.2 ⟨x, rfl⟩⟩ :
      groupChoices {finestGrouping two})) ⟨fun x x' same => ?_, fun c => ?_⟩).symm
  · simpa using congrArg (fun c : groupChoices {finestGrouping two} => c.val.2) same
  · obtain ⟨x, hx⟩ := mem_groupChoices_finest.1 c.property
    exact ⟨x, Subtype.ext hx.symm⟩

/-- A single characterization makes a single split of the replies. -/
theorem card_replySplits_singleton {Z : Type*} [Finite Z] (Λ : Characterization Z K) :
    Fintype.card (replySplits {Λ}) = 1 := by
  refine Fintype.card_eq_one_iff.2 ⟨⟨_, Λ, rfl, rfl⟩, fun s => Subtype.ext ?_⟩
  obtain ⟨Λ', hΛ', hs⟩ := s.property
  rw [← hs, Set.mem_singleton_iff.1 hΛ']

/-- The reply law of the group that stands out in the sanity check. -/
noncomputable def oddLaw : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- The reply law of the other groups in the sanity check. -/
noncomputable def commonLaw : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

/-- `oddLaw` is a probability vector. -/
theorem oddLaw_isProbabilityVector : IsProbabilityVector oddLaw :=
  ⟨fun y => by fin_cases y <;> norm_num [oddLaw], by norm_num [oddLaw, Fin.sum_univ_three]⟩

/-- `commonLaw` is a probability vector. -/
theorem commonLaw_isProbabilityVector : IsProbabilityVector commonLaw :=
  ⟨fun y => by fin_cases y <;> norm_num [commonLaw], by norm_num [commonLaw, Fin.sum_univ_three]⟩

/-- **Sanity check.** Three equally weighted groups and three replies. Group `2` has the reply law
`(1/2, 1/2, 0)` and the others have `(1/4, 1/4, 1/2)`. The set `H` holds one yes/no question,
whether the reply is the first one. It gives the other two replies the same score, so it is not
one-to-one, and it sees `1/4` of the total variation `1/2`. Every joint solution still names group
`2`. The joint margin is `1/8`. After `n` rounds a wrong group is reported with probability at most
`24 exp(-n / 512)`. So the hypotheses of the results above hold together. -/
theorem anyFamily_nondegenerate :
    let G := finestGrouping (X := Fin 3) (by simp)
    let p := oddGroupLaws (X := Fin 3) {2} oddLaw commonLaw
    let H : Set (Characterization (Fin 3) 1) := {indicatorAxis 0}
    ¬ Function.Injective (indicatorAxis (0 : Fin 3)).score ∧
      totalVariationDist oddLaw commonLaw = 1 / 2 ∧
      lawTV (behaviorLaw (indicatorAxis 0) oddLaw) (behaviorLaw (indicatorAxis 0) commonLaw) =
        1 / 4 ∧
      (∀ c Λ, IsJointOptimum lawTV (fun _ => 1) p {G} H c Λ → c = (G, {2})) ∧
      HasJointMargin lawTV (fun _ => 1) p {G} H {{2}} (G, {2}) (indicatorAxis 0) (1 / 8) ∧
      ∀ n, roundProb (jointRoundLaw (fun _ => 1) p {G}) n
          (fun zs => ∃ c Λ, c.val.2 ∉ ({{2}} : Set (Finset (Fin 3))) ∧ IsReported H zs c Λ) ≤
        24 * Real.exp (-(n / 512)) := by
  intro G p H
  have model : IsGroupModel (fun _ => 1) p := ⟨fun _ _ => one_pos, fun U _ => by
    simp only [p, oddGroupLaws]
    split_ifs
    exacts [oddLaw_isProbabilityVector, commonLaw_isProbabilityVector]⟩
  have mem : ({2} : Finset (Fin 3)) ∈ G.parts := mem_finestGrouping.2 ⟨2, rfl⟩
  have card : G.parts.card = 3 := Finpartition.card_bot (univ : Finset (Fin 3))
  have sees : lawTV (behaviorLaw (indicatorAxis 0) oddLaw)
      (behaviorLaw (indicatorAxis 0) commonLaw) = 1 / 4 := by
    rw [lawTV_indicatorAxis 0
      (oddLaw_isProbabilityVector.2.trans commonLaw_isProbabilityVector.2.symm)]
    norm_num [oddLaw, commonLaw]
  have margin : HasJointMargin lawTV (fun _ => 1) p {G} H {{2}} (G, {2}) (indicatorAxis 0)
      (1 / 8) := by
    have base := jointMargin_odd_equal (a := oddLaw) (b := commonLaw) (H := H)
      (Λ₀ := indicatorAxis 0) mem fun Λ hΛ => by rw [Set.mem_singleton_iff.1 hΛ]
    rw [sees, card] at base
    norm_num at base
    exact base
  refine ⟨fun inj => ?_, ?_, sees, ?_, margin, fun n => ?_⟩
  · have alike : (indicatorAxis (0 : Fin 3)).score 1 = (indicatorAxis (0 : Fin 3)).score 2 := by
      funext _
      simp [indicatorAxis]
    exact absurd (inj alike) (by decide)
  · norm_num [totalVariationDist, oddLaw, commonLaw, Fin.sum_univ_three, abs_of_pos, abs_of_neg]
  · exact (names_odd_group_iff (fun _ _ => one_pos) card.ge mem ⟨_, rfl⟩).2
      ⟨_, rfl, by rw [sees]; norm_num⟩
  · -- Three choices, one split and at most two scores.
    have bound := joint_search_wrong_group_yesNo_le model (⟨rfl, mem⟩ : (G, {2}) ∈ groupChoices {G})
      (rfl : indicatorAxis 0 ∈ H) (fun Λ hΛ y j => by
        rw [Set.mem_singleton_iff.1 hΛ]
        by_cases h : y = 0 <;> simp [indicatorAxis, h]) (by norm_num) margin n
    rw [card_groupChoices_finest, card_replySplits_singleton, Fintype.card_fin] at bound
    refine bound.trans_eq ?_
    norm_num
    ring_nf

end LeanInterp.DifferentialTreatment
