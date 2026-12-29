import LeanInterp.DifferentialTreatment.JointDiscoveryConsistency

/-!
# The joint search on one shared sample (CDT paper, Section 3, Eq. 1)

`JointDiscoveryConsistency.lean` draws fresh replies for every group and for every rest. An auditor
can reuse replies. Here every round draws one reply for every prompt. We estimate the reply
law of each prompt once. Then we solve the joint problem for the estimated laws. So every group,
every rest and every grouping uses the same replies, and the estimates depend on each other.

* **Sharing replies keeps the search consistent** (`shared_search_consistent`). With probability
  tending to one, every solution for the estimated laws is a solution for the true laws. Here `D` is
  total variation, and `𝒢` and `H` are any nonempty sets.
* **A unique group is named** (`shared_search_names_unique_group`), as with fresh replies.
* **A margin between reply laws is not enough for every `H`** (`report_names_another_group`). Here
  `H` holds no one-to-one characterization. One group leads by `1/4` in total variation, and the
  sampled search names another group with probability tending to one, with fresh and with shared
  replies.

`JointDiscoverySharedRate.lean` bounds the error at every number of rounds.

The first result holds because the joint objective is a continuous function of the prompt laws, and
the estimated laws converge to the true ones.

## Main declarations

* `exists_jointOptimum_tv`: with total variation a solution exists for every nonempty `H`.
* `tendsto_prob_estimate_isBest`: a search over finitely many candidates is consistent when each
  value is a continuous function of finitely many reply laws.
* `sharedLaws`, `shared_search_consistent`, `shared_search_names_unique_group`.
* `shared_search_nondegenerate`: a sanity check with three groups.
* `report_names_another_group`: the counterexample.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Filter Topology
open Consistency (IsBest continuous_discoveryObjective_lawTV empiricalLaw exists_hasMargin_isBest
  mem_of_isBest_of_close roundLaw roundLaw_cellLaw roundProb roundProb_le_one roundProb_mono
  roundProb_nonneg tendsto_one_of_not tendsto_prob_law_deviation)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {K : ℕ}
variable {𝒢 : Set (Grouping X)} {H : Set (Characterization Y K)}

/-! ### Solutions for total variation -/

omit [DecidableEq Y] in
/-- Two characterizations that draw the same distinctions have the same joint objective. -/
theorem jointObjective_eq_of_sameDistinctions (w : Finset X → ℝ) (p : Finset X → Y → ℝ)
    (c : Grouping X × Finset X) {Λ Λ' : Characterization Y K} (same : SameDistinctions Λ Λ') :
    jointObjective lawTV w p c Λ' = jointObjective lawTV w p c Λ :=
  lawTV_eq_of_sameDistinctions same _ _

omit [DecidableEq Y] in
/-- **With total variation the joint problem has a solution for every nonempty `H`**, finite or
not. -/
theorem exists_jointOptimum_tv (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty) (w : Finset X → ℝ)
    (p : Finset X → Y → ℝ) : ∃ c Λ, IsJointOptimum lawTV w p 𝒢 H c Λ := by
  obtain ⟨c, Λ, opt⟩ := exists_jointOptimum (D := lawTV) (w := w) (p := p) h𝒢
    (H := Set.range (splitMember (H := H)))
    (let ⟨_, mem⟩ := hH; ⟨_, Set.mem_range_self (exists_splitMember mem).choose⟩)
    (Set.finite_range _)
  obtain ⟨s, rfl⟩ := opt.1.2
  refine ⟨c, _, ⟨opt.1.1, splitMember_mem s⟩, fun c' hc' Λ' mem => ?_⟩
  obtain ⟨s', same⟩ := exists_splitMember mem
  exact (jointObjective_eq_of_sameDistinctions w p c' same).ge.trans
    (opt.2 c' hc' _ (Set.mem_range_self s'))

/-! ### A general consistency statement -/

omit [Fintype Y] in
/-- **A finite search with continuous values is consistent.** The value of each candidate is a
function of finitely many reply laws, and it is continuous at the true laws. Estimate these laws
from the same `n` rounds. Then every candidate that is best for the estimated laws is best for the
true laws, with probability tending to one. -/
theorem tendsto_prob_estimate_isBest [Finite Y] {Z F B : Type*} [Fintype Z] [Finite B] [Finite F]
    [Nonempty F] {q : Z → ℝ} (hq : IsProbabilityVector q) (reply : B → Z → Y)
    (value : F → (B → Y → ℝ) → ℝ)
    (continuous : ∀ e, ContinuousAt (value e) fun b => roundLaw q (reply b)) :
    Tendsto (fun n => roundProb q n fun zs =>
      ∀ e, IsBest (fun e' => value e' fun b => empiricalLaw (reply b) zs) e →
        IsBest (fun e' => value e' fun b => roundLaw q (reply b)) e) atTop (𝓝 1) := by
  have _ := Fintype.ofFinite F
  have _ := Fintype.ofFinite B
  have _ := Fintype.ofFinite Y
  obtain ⟨γ, γ_pos, margin⟩ :=
    exists_hasMargin_isBest fun e => value e fun b => roundLaw q (reply b)
  -- Continuity turns closeness of laws into closeness of values, candidate by candidate.
  have radius : ∀ e, ∃ s > 0, ∀ P : B → Y → ℝ, (∀ b y, |P b y - roundLaw q (reply b) y| < s) →
      |value e P - value e fun b => roundLaw q (reply b)| < γ / 2 := fun e => by
    obtain ⟨s, s_pos, near⟩ := Metric.continuousAt_iff.1 (continuous e) (γ / 2) (by linarith)
    refine ⟨s, s_pos, fun P close => ?_⟩
    have := near ((dist_pi_lt_iff s_pos).2 fun b => (dist_pi_lt_iff s_pos).2 fun y => by
      simpa only [Real.dist_eq] using close b y)
    simpa only [Real.dist_eq] using this
  choose s s_pos near using radius
  obtain ⟨e₁, -, smallest⟩ := exists_min_image univ s univ_nonempty
  refine tendsto_one_of_not hq (squeeze_zero (fun n => roundProb_nonneg hq _) (fun n => ?_)
    (tendsto_prob_law_deviation hq reply (s_pos e₁)))
  refine roundProb_mono hq fun zs fail => ?_
  by_contra none
  push Not at none fail
  obtain ⟨e, best, notBest⟩ := fail
  exact notBest (mem_of_isBest_of_close margin (fun e' =>
    near e' _ fun b y => (none b y).trans_le (smallest e' (mem_univ e'))) best)

/-! ### One shared sample -/

omit [DecidableEq Y] in
/-- The joint objective for total variation is continuous in the prompt laws. -/
theorem continuous_jointObjective_groupLaw (w : Finset X → ℝ) (μ : X → ℝ)
    (c : Grouping X × Finset X) (Λ : Characterization Y K) :
    Continuous fun P : X → Y → ℝ => jointObjective lawTV w (groupLaw μ P) c Λ := by
  have group : Continuous fun P : X → Y → ℝ => groupLaw μ P c.2 := by
    refine continuous_pi fun y => ?_
    simp only [groupLaw_apply]
    fun_prop
  have rest : Continuous fun P : X → Y → ℝ => restLaw w (groupLaw μ P) c.1 c.2 := by
    refine continuous_pi fun y => ?_
    simp only [restLaw_apply, groupLaw_apply]
    fun_prop
  have both := (continuous_discoveryObjective_lawTV (Y := Y) Λ).comp (group.prodMk rest)
  refine both.congr fun P => ?_
  simp only [Function.comp_apply, jointObjective]

/-- The **estimated prompt laws**. A round holds one reply for every prompt. The law of the prompt
`x` is estimated by the frequencies of its replies over the rounds. -/
noncomputable def sharedLaws {n : ℕ} (zs : Fin n → X → Y) (x : X) : Y → ℝ :=
  empiricalLaw (fun z => z x) zs

/-- **The joint search on one shared sample is consistent.** Every round draws one reply for every
prompt, all independent. Solve the joint problem for the estimated prompt laws. With probability
tending to one, every solution also solves the joint problem for the true prompt laws. The weights
`w` of the groups and `μ` of the prompts are known to the auditor. -/
theorem shared_search_consistent (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty) (w : Finset X → ℝ)
    (μ : X → ℝ) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) :
    Tendsto (fun n => roundProb (cellLaw llm) n fun zs => ∀ c Λ,
      IsJointOptimum lawTV w (groupLaw μ (sharedLaws zs)) 𝒢 H c Λ →
        IsJointOptimum lawTV w (groupLaw μ llm) 𝒢 H c Λ) atTop (𝓝 1) := by
  have : Nonempty (groupChoices 𝒢) := (groupChoices_nonempty h𝒢).to_subtype
  have : Nonempty (replySplits H) := (hH.image _).to_subtype
  have rounds := cellLaw_isProbabilityVector hllm
  have finite := tendsto_prob_estimate_isBest rounds (fun x (z : X → Y) => z x)
    (fun (e : groupChoices 𝒢 × replySplits H) P =>
      jointObjective lawTV w (groupLaw μ P) e.1.val (splitMember e.2))
    fun e => (continuous_jointObjective_groupLaw w μ _ _).continuousAt
  rw [show (fun x => roundLaw (cellLaw llm) fun z : X → Y => z x) = llm from
    funext fun x => roundLaw_cellLaw hllm x] at finite
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le finite tendsto_const_nhds
    (fun n => roundProb_mono rounds fun zs all c Λ opt => ?_) fun n => roundProb_le_one rounds _
  obtain ⟨s, same⟩ := exists_splitMember opt.1.2
  have best := all (⟨c, opt.1.1⟩, s) fun e =>
    (opt.2 _ e.1.property _ (splitMember_mem e.2)).trans
      (jointObjective_eq_of_sameDistinctions w _ c same).ge
  refine ⟨opt.1, fun c' hc' Λ' mem => ?_⟩
  obtain ⟨s', same'⟩ := exists_splitMember mem
  exact (jointObjective_eq_of_sameDistinctions w _ c' same').ge.trans
    ((best (⟨c', hc'⟩, s')).trans (jointObjective_eq_of_sameDistinctions w _ c same).le)

/-- **With a unique group, the shared sample names it.** Suppose every solution for the true laws
names the group `U`. Then every solution for the estimated laws names `U` with probability tending
to one. -/
theorem shared_search_names_unique_group (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty) (w : Finset X → ℝ)
    (μ : X → ℝ) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) {U : Finset X}
    (unique : ∀ c Λ, IsJointOptimum lawTV w (groupLaw μ llm) 𝒢 H c Λ → c.2 = U) :
    Tendsto (fun n => roundProb (cellLaw llm) n fun zs => ∀ c Λ,
      IsJointOptimum lawTV w (groupLaw μ (sharedLaws zs)) 𝒢 H c Λ → c.2 = U) atTop (𝓝 1) := by
  have rounds := cellLaw_isProbabilityVector hllm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (shared_search_consistent h𝒢 hH w μ hllm)
    tendsto_const_nhds
    (fun n => roundProb_mono rounds fun _ all c Λ opt => unique _ _ (all c Λ opt))
    fun n => roundProb_le_one rounds _

/-- **Sanity check.** Take the three-group example, two replies, one axis and all characterizations.
On one shared sample the search always has a solution, and it names group `2` with probability
tending to one. -/
theorem shared_search_nondegenerate :
    let 𝒢 : Set (Grouping (Fin 3)) := {finestGrouping (by simp)}
    let H : Set (Characterization (Fin 2) 1) := Set.univ
    let estimated := fun {n : ℕ} (zs : Fin n → Fin 3 → Fin 2) =>
      IsJointOptimum lawTV (fun _ => 1) (groupLaw (fun _ => 1) (sharedLaws zs)) 𝒢 H
    (∀ {n : ℕ} (zs : Fin n → Fin 3 → Fin 2), ∃ c Λ, estimated zs c Λ) ∧
      Tendsto (fun n => roundProb (cellLaw threeGroupModel) n fun zs =>
        ∀ c Λ, estimated zs c Λ → c.2 = {2}) atTop (𝓝 1) := by
  intro 𝒢 H estimated
  have some : H.Nonempty := ⟨injectiveAxes (Fin 2) 1, Set.mem_univ _⟩
  refine ⟨fun zs => exists_jointOptimum_tv (Set.singleton_nonempty _) some _ _,
    shared_search_names_unique_group (Set.singleton_nonempty _) some _ _
      threeGroupModel_isProbabilityVector fun c Λ opt => ?_⟩
  exact IsJointOptimum.group_eq_of_margin
    (isGroupModel_one (fun _ => one_pos) threeGroupModel_isProbabilityVector) dataProcessing_tv
    lossless_tv (fun _ _ => trivial) (Set.mem_univ _) (injectiveAxes_injective Nat.one_pos)
    (by norm_num) (mem_groupChoices_finest.2 ⟨2, rfl⟩) uniqueSolution_nondegenerate.2 opt

/-! ### A margin between reply laws is not enough for every `H` -/

/-- **Counterexample: a leading group that the report does not name.** Let `H` hold only the axis
that asks for reply `2`. Group `0` leads every other group by `1/4` in total variation between reply
laws. Every joint solution names group `1`, and group `1` has no margin between reply laws. The
sampled search names group `1` with probability tending to one, first with fresh replies and then
with shared replies. -/
theorem report_names_another_group :
    let p := groupLaw (fun _ => 1) restrictedModel
    let G := finestGrouping (X := Fin 3) (by simp)
    let H : Set (Characterization (Fin 3) 1) := {indicatorAxis 2}
    HasGroupMargin totalVariationDist (fun _ => 1) p {G} (G, {0}) (1 / 4) ∧
      (¬ ∃ γ > 0, HasGroupMargin totalVariationDist (fun _ => 1) p {G} (G, {1}) γ) ∧
      (∀ c Λ, IsJointOptimum lawTV (fun _ => 1) p {G} H c Λ → c.2 = {1}) ∧
      Tendsto (fun n => roundProb (jointRoundLaw (fun _ => 1) p {G}) n fun zs =>
        ∀ c Λ, IsReported H zs c Λ → c.val.2 = {1}) atTop (𝓝 1) ∧
      Tendsto (fun n => roundProb (cellLaw restrictedModel) n fun zs => ∀ c Λ,
        IsJointOptimum lawTV (fun _ => 1) (groupLaw (fun _ => 1) (sharedLaws zs)) {G} H c Λ →
          c.2 = {1}) atTop (𝓝 1) := by
  intro p G H
  have model : IsGroupModel (fun _ => 1) p :=
    isGroupModel_one (fun _ => one_pos) restrictedModel_isProbabilityVector
  have choice : ∀ x, (G, {x}) ∈ groupChoices {G} := fun x => mem_groupChoices_finest.2 ⟨x, rfl⟩
  have joint : ∀ c Λ, IsJointOptimum lawTV (fun _ => 1) p {G} H c Λ → c.2 = {1} := by
    rintro c Λ ⟨⟨hc, rfl⟩, best⟩
    obtain ⟨x, rfl⟩ := mem_groupChoices_finest.1 hc
    have le := best _ (choice 1) _ rfl
    rw [jointObjective_restrictedModel, jointObjective_restrictedModel] at le
    fin_cases x <;> first | rfl | (norm_num at le)
  refine ⟨fun c hc other => ?_, ?_, joint,
    joint_search_names_unique_group (Set.singleton_nonempty _) (Set.singleton_nonempty _) model
      joint,
    shared_search_names_unique_group (Set.singleton_nonempty _) (Set.singleton_nonempty _) _ _
      restrictedModel_isProbabilityVector joint⟩
  · obtain ⟨x, rfl⟩ := mem_groupChoices_finest.1 hc
    rw [groupGap_restrictedModel, groupGap_restrictedModel]
    fin_cases x <;> first | exact absurd rfl other | norm_num
  · rintro ⟨γ, pos, margin⟩
    have le := margin _ (choice 0) (by simp)
    rw [groupGap_restrictedModel, groupGap_restrictedModel] at le
    norm_num at le
    linarith

end LeanInterp.DifferentialTreatment
