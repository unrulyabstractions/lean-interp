import LeanInterp.DifferentialTreatment.ConsistentDiscoveryTV
import LeanInterp.DifferentialTreatment.JointDiscoveryUniquenessExamples

/-!
# The sampled joint search and a unique group (CDT paper, Section 3, Eq. 1)

An auditor does not know the reply laws. The auditor samples replies and estimates the total
variation of every allowed triple `(G, U, Λ)` from the samples. Then the auditor **reports** a
triple with the largest estimate. We ask when the reported group is the group `U*` of the population
problem. The set `H` of characterizations is arbitrary. The group weights `w` are any positive
weights, so the results cover prompts pooled as in Eq. 1 and the equal average of Eq. 3.

**Sampling model.** There are `n` independent rounds. In each round we draw, for every choice
`(G, U)`, one reply from the law of `U` and one reply from the law of its rest in `G`. All these
draws are independent. A group that occurs in two groupings is sampled afresh for each, and no rest
reuses the replies of the other groups. `JointDiscoverySharedSample.lean` treats a search that
reuses replies.

* **`H` may be infinite.** Total variation depends only on how `Λ` splits the replies into classes
  of equal score. There are finitely many replies, so there are finitely many splits. We keep one
  characterization for each split.
* **No uniqueness assumed** (`joint_search_consistent`). With probability tending to one, every
  reported triple solves the joint problem. When two groups tie, this does not say which one is
  reported.
* **A unique group** (`joint_search_names_unique_group`). Suppose every solution names the group
  `U*`. Then the reported group is `U*` with probability tending to one.
* **A group margin** (`joint_search_wrong_group_le`). Suppose `U*` leads every other group by `γ` in
  total variation, and `H` contains a one-to-one characterization. Then we bound the chance of
  reporting another group at every `n`. For `γ > 0` the bound decays like `exp(-n γ² / 8)`.
  `JointDiscoveryAnyFamily.lean` proves the same bound for every `H`, from a margin of the joint
  objective. `JointDiscoveryComplement.lean` treats the search over all groupings.

The proofs apply `ConsistentDiscoveryDivergence.lean` and `ConsistentDiscoveryTV.lean`.

## Main declarations

* `jointArm`, `jointRoundLaw`, `jointEstimate`, `IsReported`: the sampling model and the report.
* `replySplits`, `splitMember`: the splits that `H` makes, and one characterization for each.
* `exists_isReported`: some triple is always reported.
* `joint_search_consistent`, `joint_search_names_unique_group`, `joint_search_wrong_group_le`.
* `joint_search_nondegenerate`: a sanity check with three groups and all characterizations.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Filter Topology
open Consistency (IsBest continuous_discoveryObjective_lawTV empiricalLaw pluginObjective
  populationObjective prob_tv_wrong_le roundLaw_cellLaw roundProb roundProb_le_one roundProb_mono
  searchCandidate tendsto_prob_plugin_isBest)

variable {X Y : Type*} [Fintype X] [DecidableEq X] {K : ℕ}

/-! ### Finitely many splits of the replies -/

/-- The **splits** that `H` makes. A characterization splits the replies into classes of equal
score. -/
def replySplits (H : Set (Characterization Y K)) : Set (Setoid Y) :=
  (fun Λ => Setoid.ker Λ.score) '' H

/-- There are finitely many splits, since there are finitely many replies. -/
noncomputable instance replySplitsFintype [Finite Y] (H : Set (Characterization Y K)) :
    Fintype (replySplits H) :=
  have : Finite (Setoid Y) := Finite.of_injective (fun s : Setoid Y => s.r) fun _ _ same =>
    Setoid.ext fun y y' => iff_of_eq (congrFun (congrFun same y) y')
  Fintype.ofFinite _

variable {H : Set (Characterization Y K)}

/-- One member of `H` for each split. -/
noncomputable def splitMember (s : replySplits H) : Characterization Y K := s.property.choose

/-- The chosen member lies in `H`. -/
theorem splitMember_mem (s : replySplits H) : splitMember s ∈ H := s.property.choose_spec.1

/-- Every member of `H` draws the same distinctions as the member chosen for its split. -/
theorem exists_splitMember {Λ : Characterization Y K} (mem : Λ ∈ H) :
    ∃ s : replySplits H, SameDistinctions Λ (splitMember s) := by
  let s : replySplits H := ⟨Setoid.ker Λ.score, Λ, mem, rfl⟩
  have split : Setoid.ker (splitMember s).score = Setoid.ker Λ.score := s.property.choose_spec.2
  exact ⟨s, fun y y' => (Setoid.ext_iff.1 split y y').symm⟩

/-! ### The sampling model -/

/-- There are finitely many choices `(G, U)` with `G ∈ 𝒢` and `U ∈ G`. -/
noncomputable instance (𝒢 : Set (Grouping X)) : Fintype (groupChoices 𝒢) := Fintype.ofFinite _

/-- Choices can be compared, by classical logic. -/
noncomputable instance (𝒢 : Set (Grouping X)) : DecidableEq (groupChoices 𝒢) := Classical.decEq _

/-- The laws of the two **arms** of a choice `(G, U)`: the arm `true` draws a reply from the law of
`U`, and the arm `false` draws a reply from the law of its rest in `G`. -/
noncomputable def jointArm (w : Finset X → ℝ) (p : Finset X → Y → ℝ) (𝒢 : Set (Grouping X))
    (arm : groupChoices 𝒢 × Bool) : Y → ℝ :=
  if arm.2 then p arm.1.val.2 else restLaw w p arm.1.val.1 arm.1.val.2

variable [Fintype Y]

/-- Every arm draws from a probability vector. -/
theorem jointArm_isProbabilityVector {w : Finset X → ℝ} {p : Finset X → Y → ℝ}
    {𝒢 : Set (Grouping X)} (model : IsGroupModel w p) (arm : groupChoices 𝒢 × Bool) :
    IsProbabilityVector (jointArm w p 𝒢 arm) := by
  unfold jointArm
  split_ifs
  · exact model.law _ (arm.1.val.1.nonempty_of_mem_parts arm.1.property.2)
  · exact model.restLaw_isProbabilityVector _ _

/-- The law of **one round**: one reply from every arm of every choice, all independent. -/
noncomputable def jointRoundLaw (w : Finset X → ℝ) (p : Finset X → Y → ℝ) (𝒢 : Set (Grouping X)) :
    (groupChoices 𝒢 × Bool → Y) → ℝ :=
  cellLaw (jointArm w p 𝒢)

/-- The law of one round is a probability vector. -/
theorem jointRoundLaw_isProbabilityVector {w : Finset X → ℝ} {p : Finset X → Y → ℝ}
    (model : IsGroupModel w p) (𝒢 : Set (Grouping X)) :
    IsProbabilityVector (jointRoundLaw w p 𝒢) := by
  classical exact cellLaw_isProbabilityVector (jointArm_isProbabilityVector model)

variable [DecidableEq Y]

/-- The **estimate** of a triple on the sampled rounds `zs`. Take the empirical reply laws of `U`
and of its rest, score both with `Λ`, and compute the total variation. -/
noncomputable def jointEstimate {𝒢 : Set (Grouping X)} {n : ℕ}
    (zs : Fin n → groupChoices 𝒢 × Bool → Y) (c : groupChoices 𝒢) (Λ : Characterization Y K) : ℝ :=
  discoveryObjective lawTV (empiricalLaw (fun z => z (c, true)) zs)
    (empiricalLaw (fun z => z (c, false)) zs) Λ

/-- A triple is **reported** on the sampled rounds `zs` when `Λ` lies in `H` and no other allowed
triple has a larger estimate. -/
def IsReported (H : Set (Characterization Y K)) {𝒢 : Set (Grouping X)} {n : ℕ}
    (zs : Fin n → groupChoices 𝒢 × Bool → Y) (c : groupChoices 𝒢) (Λ : Characterization Y K) :
    Prop :=
  Λ ∈ H ∧ ∀ c', ∀ Λ' ∈ H, jointEstimate zs c' Λ' ≤ jointEstimate zs c Λ

variable {𝒢 : Set (Grouping X)} {w : Finset X → ℝ} {p : Finset X → Y → ℝ}

/-- **Some triple is always reported**, whatever the samples are. So the theorems below speak of at
least one triple. -/
theorem exists_isReported (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty) {n : ℕ}
    (zs : Fin n → groupChoices 𝒢 × Bool → Y) : ∃ c Λ, IsReported H zs c Λ := by
  have : Nonempty (groupChoices 𝒢) := (groupChoices_nonempty h𝒢).to_subtype
  have : Nonempty (replySplits H) := (hH.image _).to_subtype
  obtain ⟨best, largest⟩ := Finite.exists_max
    fun e : groupChoices 𝒢 × replySplits H => jointEstimate zs e.1 (splitMember e.2)
  refine ⟨best.1, splitMember best.2, splitMember_mem _, fun c' Λ' mem => ?_⟩
  obtain ⟨s, same⟩ := exists_splitMember mem
  exact (lawTV_eq_of_sameDistinctions same _ _).ge.trans (largest (c', s))

/-- If `(c, Λ)` is reported, then `c` with the member chosen for the split of `Λ` is best in the
finite search over choices and splits. -/
theorem IsReported.isBest {n : ℕ} {zs : Fin n → groupChoices 𝒢 × Bool → Y} {c : groupChoices 𝒢}
    {Λ : Characterization Y K} (reported : IsReported H zs c Λ) {s : replySplits H}
    (same : SameDistinctions Λ (splitMember s)) :
    IsBest (fun e => pluginObjective lawTV zs (searchCandidate splitMember e)) (c, s) :=
  fun e => (reported.2 e.1 _ (splitMember_mem e.2)).trans
    (lawTV_eq_of_sameDistinctions same _ _).ge

/-- The population value of a candidate of the finite search is the joint objective of Eq. 1. -/
theorem populationObjective_jointRoundLaw (model : IsGroupModel w p)
    (e : groupChoices 𝒢 × replySplits H) :
    populationObjective lawTV (jointRoundLaw w p 𝒢) (searchCandidate splitMember e) =
      jointObjective lawTV w p e.1.val (splitMember e.2) := by
  simp only [populationObjective, searchCandidate, jointRoundLaw,
    roundLaw_cellLaw (jointArm_isProbabilityVector model)]
  rfl

/-! ### What the report says -/

/-- **The sampled joint search is consistent.** Let `𝒢` be any nonempty set of groupings and `H` any
nonempty set of characterizations. With probability tending to one, every reported triple solves the
joint problem for total variation. -/
theorem joint_search_consistent (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty) (model : IsGroupModel w p) :
    Tendsto (fun n => roundProb (jointRoundLaw w p 𝒢) n fun zs => ∀ c Λ, IsReported H zs c Λ →
      IsJointOptimum lawTV w p 𝒢 H c.val Λ) atTop (𝓝 1) := by
  have : Nonempty (groupChoices 𝒢) := (groupChoices_nonempty h𝒢).to_subtype
  have : Nonempty (replySplits H) := (hH.image _).to_subtype
  have rounds := jointRoundLaw_isProbabilityVector model 𝒢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_prob_plugin_isBest rounds lawTV (searchCandidate (splitMember (H := H))) fun _ =>
      (continuous_discoveryObjective_lawTV _).continuousAt) tendsto_const_nhds
    (fun n => roundProb_mono rounds fun zs all c Λ reported => ?_)
    fun n => roundProb_le_one rounds _
  obtain ⟨s, same⟩ := exists_splitMember reported.1
  have best := all (c, s) (reported.isBest same)
  refine ⟨⟨c.property, reported.1⟩, fun c' hc' Λ' mem => ?_⟩
  obtain ⟨s', same'⟩ := exists_splitMember mem
  have le := best (⟨c', hc'⟩, s')
  simp only [populationObjective_jointRoundLaw model] at le
  exact (lawTV_eq_of_sameDistinctions same' _ _).ge.trans
    (le.trans (lawTV_eq_of_sameDistinctions same _ _).le)

/-- **With a unique group, the report names it.** Suppose every solution of the joint problem names
the group `U`. Then every reported triple names `U` with probability tending to one. The
characterization need not be unique. -/
theorem joint_search_names_unique_group (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty)
    (model : IsGroupModel w p) {U : Finset X}
    (unique : ∀ c Λ, IsJointOptimum lawTV w p 𝒢 H c Λ → c.2 = U) :
    Tendsto (fun n => roundProb (jointRoundLaw w p 𝒢) n fun zs => ∀ c Λ, IsReported H zs c Λ →
      c.val.2 = U) atTop (𝓝 1) := by
  have rounds := jointRoundLaw_isProbabilityVector model 𝒢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (joint_search_consistent h𝒢 hH model)
    tendsto_const_nhds
    (fun n => roundProb_mono rounds fun _ all c Λ reported => unique _ _ (all c Λ reported))
    fun n => roundProb_le_one rounds _

/-- **With a group margin, we bound the error at every `n`.** Let `c₀` have a margin `γ ≥ 0`
in total variation between reply laws, and let `H` contain a one-to-one characterization. Suppose
every member of `H` gives at most `m` score vectors. Then the chance that some reported triple names
another group than `c₀` is at most `N L 2^(m + 1) exp(-n γ² / 8)`. Here `N` is the number of choices
`(G, U)` and `L` is the number of splits that `H` makes. -/
theorem joint_search_wrong_group_le (model : IsGroupModel w p) {Λ₀ : Characterization Y K}
    (mem : Λ₀ ∈ H) (inj : Function.Injective Λ₀.score) {m : ℕ}
    (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) {c₀ : Grouping X × Finset X}
    (hc₀ : c₀ ∈ groupChoices 𝒢) {γ : ℝ} (hγ : 0 ≤ γ)
    (margin : HasGroupMargin totalVariationDist w p 𝒢 c₀ γ) (n : ℕ) :
    roundProb (jointRoundLaw w p 𝒢) n
        (fun zs => ∃ c Λ, c.val.2 ≠ c₀.2 ∧ IsReported H zs c Λ) ≤
      Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ (m + 1) *
        Real.exp (-(n * (γ ^ 2 / 8))) := by
  have rounds := jointRoundLaw_isProbabilityVector model 𝒢
  obtain ⟨s₀, same₀⟩ := exists_splitMember mem
  have inj₀ : Function.Injective (splitMember s₀).score := fun y y' h => inj ((same₀ y y').2 h)
  rw [← Nat.cast_mul, ← Fintype.card_prod]
  refine (roundProb_mono rounds ?_).trans
    (prob_tv_wrong_le (S := {e : groupChoices 𝒢 × replySplits H | e.1.val.2 = c₀.2}) rounds
      (searchCandidate splitMember) (fun e => scores _ (splitMember_mem e.2)) hγ
      ⟨(⟨c₀, hc₀⟩, s₀), fun e other => ?_⟩ n)
  · rintro zs ⟨c, Λ, other, reported⟩
    obtain ⟨s, same⟩ := exists_splitMember reported.1
    exact ⟨(c, s), other, reported.isBest same⟩
  · simpa only [populationObjective_jointRoundLaw model] using
      margin.jointObjective_add_le model dataProcessing_tv lossless_tv (fun _ _ => trivial) inj₀
        e.1.property other (splitMember e.2)

/-- **Sanity check.** Take the three-group example, two replies, one axis and all characterizations.
The set `H` is infinite, but it makes at most two splits. Group `2` has margin `1/8`, so the
hypotheses of the three theorems hold. The report names group `2` with probability tending to one.
After `n` rounds the chance of another group is at most `48 exp(-n / 512)`. -/
theorem joint_search_nondegenerate :
    let p := groupLaw (fun _ => 1) threeGroupModel
    let 𝒢 : Set (Grouping (Fin 3)) := {finestGrouping (by simp)}
    let H : Set (Characterization (Fin 2) 1) := Set.univ
    let rounds := jointRoundLaw (fun _ => 1) p 𝒢
    Tendsto (fun n => roundProb rounds n fun zs => ∀ c Λ, IsReported H zs c Λ → c.val.2 = {2})
        atTop (𝓝 1) ∧
      ∀ n, roundProb rounds n (fun zs => ∃ c Λ, c.val.2 ≠ {2} ∧ IsReported H zs c Λ) ≤
        48 * Real.exp (-(n / 512)) := by
  intro p 𝒢 H rounds
  have model : IsGroupModel (fun _ => 1) p :=
    isGroupModel_one (fun _ => one_pos) threeGroupModel_isProbabilityVector
  have inj := injectiveAxes_injective (Y := Fin 2) Nat.one_pos
  have margin := uniqueSolution_nondegenerate.2
  have best : (finestGrouping (X := Fin 3) (by simp), {2}) ∈ groupChoices 𝒢 :=
    mem_groupChoices_finest.2 ⟨2, rfl⟩
  constructor
  · -- The margin makes the group of every solution unique.
    exact joint_search_names_unique_group (Set.singleton_nonempty _)
      ⟨injectiveAxes (Fin 2) 1, Set.mem_univ _⟩ model fun c Λ opt =>
        IsJointOptimum.group_eq_of_margin model dataProcessing_tv lossless_tv (fun _ _ => trivial)
          (Set.mem_univ _) inj (by norm_num) best margin opt
  · intro n
    -- There are three choices, at most two splits and at most two scores.
    have choices : Fintype.card (groupChoices 𝒢) = 3 := by
      have bij : Function.Bijective fun x : Fin 3 =>
          (⟨(finestGrouping (by simp), {x}), mem_groupChoices_finest.2 ⟨x, rfl⟩⟩ :
            groupChoices 𝒢) := by
        refine ⟨fun x x' same => ?_, fun c => ?_⟩
        · simpa using congrArg (fun c : groupChoices 𝒢 => c.val.2) same
        · obtain ⟨x, hx⟩ := mem_groupChoices_finest.1 c.property
          exact ⟨x, Subtype.ext hx.symm⟩
      rw [← Fintype.card_of_bijective bij, Fintype.card_fin]
    have splits : Fintype.card (replySplits H) ≤ 2 := by
      -- A split of two replies is known once we know whether it puts them together.
      refine (Fintype.card_le_of_injective (fun s : replySplits H => s.val 0 1)
        fun s t same => ?_).trans_eq Fintype.card_prop
      have iff : s.val 0 1 ↔ t.val 0 1 := iff_of_eq same
      refine Subtype.ext (Setoid.ext fun y y' => ?_)
      fin_cases y <;> fin_cases y'
      · exact iff_of_true (s.val.refl _) (t.val.refl _)
      · exact iff
      · exact ⟨fun h => t.val.symm (iff.1 (s.val.symm h)),
          fun h => s.val.symm (iff.2 (t.val.symm h))⟩
      · exact iff_of_true (s.val.refl _) (t.val.refl _)
    have bound := joint_search_wrong_group_le model (Set.mem_univ _ : _ ∈ H) inj (m := 2)
      (fun _ _ => card_image_le.trans (by simp)) best (by norm_num) margin n
    refine bound.trans ?_
    have splits' : (Fintype.card (replySplits H) : ℝ) ≤ 2 := mod_cast splits
    have rate : (n : ℝ) * ((1 / 8) ^ 2 / 8) = n / 512 := by ring
    rw [choices, rate]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (Real.exp_pos _).le

end LeanInterp.DifferentialTreatment
