import LeanInterp.DifferentialTreatment.JointDiscoveryAnyFamily
import LeanInterp.DifferentialTreatment.JointDiscoverySharedSample
import LeanInterp.DifferentialTreatment.JointDiscoveryTreatedSet

/-!
# Identification up to the complement (CDT paper, Section 3, Eq. 1)

Suppose the rest of a group pools all other prompts. Then a group `U` and its complement `Uᶜ` have
the same gap, because each is the rest of the other. This file says what that does to uniqueness and
restates the results on unique groups so that they also apply to a search over every grouping.

**The words we use.** A **grouping** splits the prompts into groups, and `𝒢` is the set of groupings
that the search may use. A **characterization** `Λ` gives every reply a vector of scores, and `H` is
the set of characterizations that the search may use. The **behavior law** `β^Λ_p` is the law of the
scores when the reply has the law `p`. We say that `Λ` **sees a difference** between `t` and `q`
when their behavior laws differ, that is, when their total variation is positive. The **joint
problem** (Eq. 1) asks for the grouping, the group `U` and the `Λ` with the largest divergence
between the behavior laws of `U` and of its rest. A solution **names** its group `U`. The **gap** of
`U` is the divergence between the reply laws of `U` and of its rest. A group has the **margin** `γ`
when every other group falls short of it by at least `γ`. The sampled search solves the joint
problem for the observed replies. With **fresh replies** every candidate group gets its own sample,
and with **shared replies** one sample serves all of them. All prompt weights `μ` are positive.

* **The obstruction** (`HasGroupMargin.le_zero_of_compl`). If `𝒢` offers both `U` and `Uᶜ`, then `U`
  has no positive margin, for every model and every symmetric divergence. When `𝒢` holds every
  grouping, no group is ever the only one named (`not_names_unique_group_univ`), and the joint
  problem never has a unique solution (`not_hasUniqueSolution_univ`). So with pooled prompts and all
  groupings the hypotheses of `joint_search_names_unique_group`, `joint_search_wrong_group_le` for
  `γ > 0`, and `shared_search_names_unique_group` never hold.
* **Which `𝒢` can have a unique group.** One grouping with three or more groups offers no
  complementary pair (`Grouping.compl_notMem_parts`). There the original theorems apply, as
  `uniqueSolution_nondegenerate` shows.
* **The margin up to the complement** (`HasGroupMarginUpToCompl`). It ignores `Uᶜ` as well as `U`. A
  positive one exists exactly when every best group is `U` or `Uᶜ`
  (`exists_groupMarginUpToCompl_iff`).
* **One treated set of prompts, all groupings, any `H`** (`names_treated_or_compl`). The model gives
  the prompts of `S` the reply law `t` and all others the law `q`. If some `Λ ∈ H` sees a difference
  between `t` and `q`, every joint solution names `S` or `Sᶜ`. The sampled search does so with
  probability tending to one, with fresh replies and with shared ones. With fresh replies the error
  decays exponentially (`fullSearch_wrong_split_le`).
* **Which side is treated** (`treated_side_iff`). The joint problem on the target does not tell `S`
  from `Sᶜ`. Compare each side with its own replies in the reference model. If only the prompts of
  `S` changed, then `S` is the side whose reply law moved.

## Main declarations

* `HasGroupMargin.le_zero_of_compl`, `not_names_unique_group_univ`, `not_hasUniqueSolution_univ`,
  `Grouping.compl_notMem_parts`.
* `HasGroupMarginUpToCompl`, `HasGroupMargin.upToCompl`, `exists_groupMarginUpToCompl_iff`,
  `HasGroupMarginUpToCompl.hasJointMargin`, `HasUniqueSolutionUpToCompl`.
* `jointObjective_treatPrompts`, `names_treated_or_compl`, `treated_uniqueUpToCompl`.
* `joint_search_names_group_or_compl`, `joint_search_wrong_split_le`,
  `shared_search_names_group_or_compl`, `fullSearch_wrong_split_le`.
* `treated_side_iff`, `fullSearch_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Filter Topology
open Consistency (roundProb roundProb_le_one roundProb_mono)

variable {X Y : Type*} [Fintype X] [DecidableEq X] {K : ℕ}

/-! ### The obstruction -/

section Obstruction

variable {μ : X → ℝ} {llm : X → Y → ℝ} {𝒢 : Set (Grouping X)} {G G' : Grouping X} {U : Finset X}

/-- **Pooling prompts, a group and its complement have the same gap**, in any two groupings that
offer them and for every symmetric divergence. -/
theorem groupGap_compl {D₀ : (Y → ℝ) → (Y → ℝ) → ℝ} (symm : ∀ q r, D₀ q r = D₀ r q)
    (hμ : ∀ x, 0 < μ x) (hU : U ∈ G.parts) (hUc : Uᶜ ∈ G'.parts) :
    groupGap D₀ (groupMass μ) (groupLaw μ llm) (G', Uᶜ) =
      groupGap D₀ (groupMass μ) (groupLaw μ llm) (G, U) := by
  rw [groupGap, groupGap, restLaw_groupLaw llm hμ G hU, restLaw_groupLaw llm hμ G' hUc,
    compl_compl, symm]

/-- A group is not its own complement. -/
theorem Grouping.compl_ne (G : Grouping X) (hU : U ∈ G.parts) : Uᶜ ≠ U := fun same => by
  obtain ⟨x, hx⟩ := G.nonempty_of_mem_parts hU
  exact mem_compl.1 (same.symm ▸ hx) hx

/-- **No positive margin when the complement is on offer.** Pool the prompts of the other groups and
take a symmetric divergence. If the search offers a group `U` and also its complement, then no
margin of `U` is positive, whatever the model is. -/
theorem HasGroupMargin.le_zero_of_compl {D₀ : (Y → ℝ) → (Y → ℝ) → ℝ}
    (symm : ∀ q r, D₀ q r = D₀ r q) (hμ : ∀ x, 0 < μ x) (hU : (G, U) ∈ groupChoices 𝒢)
    (hUc : (G', Uᶜ) ∈ groupChoices 𝒢) {γ : ℝ}
    (margin : HasGroupMargin D₀ (groupMass μ) (groupLaw μ llm) 𝒢 (G, U) γ) : γ ≤ 0 := by
  have tie := margin (G', Uᶜ) hUc (G.compl_ne hU.2)
  rw [groupGap_compl symm hμ hU.2 hUc.2] at tie
  linarith

/-- Every grouping in `Set.univ` that offers `U` comes with one that offers `Uᶜ`. -/
theorem Grouping.exists_compl_choice (G : Grouping X) (hU : U ∈ G.parts) :
    ∃ G' : Grouping X, (G', Uᶜ) ∈ groupChoices (Set.univ : Set (Grouping X)) :=
  ⟨splitGrouping U (G.nonempty_of_mem_parts hU) (G.compl_nonempty hU), Set.mem_univ _, by
    simp [splitGrouping_parts]⟩

variable [Fintype Y] {D : LawDivergence K} {H : Set (Characterization Y K)}

/-- **The complement of a solution is a solution.** Pool prompts, search every grouping and take a
symmetric divergence. If `(G, U)` with `Λ` solves the joint problem, then so does `Uᶜ` with the same
`Λ`, in some grouping. -/
theorem IsJointOptimum.exists_compl (symm : ∀ P Q, D P Q = D Q P) (hμ : ∀ x, 0 < μ x)
    {c : Grouping X × Finset X} {Λ : Characterization Y K}
    (opt : IsJointOptimum D (groupMass μ) (groupLaw μ llm) Set.univ H c Λ) :
    ∃ G', IsJointOptimum D (groupMass μ) (groupLaw μ llm) Set.univ H (G', c.2ᶜ) Λ := by
  obtain ⟨G', offered⟩ := c.1.exists_compl_choice opt.1.1.2
  refine ⟨G', ⟨offered, opt.1.2⟩, fun c' hc' Λ' hΛ' => (opt.2 c' hc' Λ' hΛ').trans_eq ?_⟩
  exact (groupGap_compl (D₀ := fun q r => D (behaviorLaw Λ q) (behaviorLaw Λ r))
    (fun _ _ => symm _ _) hμ opt.1.1.2 offered.2).symm

/-- **Over all groupings no single group is identified.** Pool prompts, search every grouping and
take a symmetric divergence. As soon as the joint problem has a solution, no group `U` is named by
every solution. So the hypothesis `unique` of `joint_search_names_unique_group` and of
`shared_search_names_unique_group` cannot hold there. -/
theorem not_names_unique_group_univ (symm : ∀ P Q, D P Q = D Q P) (hμ : ∀ x, 0 < μ x)
    {c : Grouping X × Finset X} {Λ : Characterization Y K}
    (opt : IsJointOptimum D (groupMass μ) (groupLaw μ llm) Set.univ H c Λ) (U : Finset X) :
    ¬ ∀ c' Λ', IsJointOptimum D (groupMass μ) (groupLaw μ llm) Set.univ H c' Λ' → c'.2 = U := by
  intro named
  obtain ⟨G', opt'⟩ := opt.exists_compl symm hμ
  exact c.1.compl_ne opt.1.1.2 ((named _ _ opt').trans (named _ _ opt).symm)

/-- **Over all groupings the joint problem never has a unique solution** in the sense of
`HasUniqueSolution`, when prompts are pooled and the divergence is symmetric. -/
theorem not_hasUniqueSolution_univ (symm : ∀ P Q, D P Q = D Q P) (hμ : ∀ x, 0 < μ x)
    (c : Grouping X × Finset X) (Λ : Characterization Y K) :
    ¬ HasUniqueSolution D (groupMass μ) (groupLaw μ llm) Set.univ H c Λ := fun unique =>
  not_names_unique_group_univ symm hμ unique.1 c.2 fun c' Λ' opt' => (unique.2 c' Λ' opt').1

omit [Fintype Y] in
/-- **One grouping with three or more groups offers no complementary pair.** The complement of a
group is the union of at least two groups. So a search over one such grouping can have a unique
group. -/
theorem Grouping.compl_notMem_parts (G : Grouping X) (three : 3 ≤ G.parts.card)
    (hU : U ∈ G.parts) : Uᶜ ∉ G.parts := fun hUc => by
  have pair : G.parts = {U, Uᶜ} := by
    refine Subset.antisymm (fun V hV => ?_) (insert_subset hU (singleton_subset_iff.2 hUc))
    obtain ⟨x, hx⟩ := G.nonempty_of_mem_parts hV
    by_cases inside : x ∈ U
    · exact mem_insert.2 (Or.inl (G.eq_of_mem_parts hV hU hx inside))
    · exact mem_insert_of_mem (mem_singleton.2
        (G.eq_of_mem_parts hV hUc hx (mem_compl.2 inside)))
  rw [pair, card_pair (G.compl_ne hU).symm] at three
  omega

end Obstruction

/-! ### The margin up to the complement -/

/-- The choice `c` has **margin `γ` up to the complement**: every choice that names neither the
group of `c` nor its complement has a gap at least `γ` below the gap of `c`. -/
def HasGroupMarginUpToCompl (D₀ : (Y → ℝ) → (Y → ℝ) → ℝ) (w : Finset X → ℝ)
    (p : Finset X → Y → ℝ) (𝒢 : Set (Grouping X)) (c : Grouping X × Finset X) (γ : ℝ) : Prop :=
  ∀ c' ∈ groupChoices 𝒢, c'.2 ≠ c.2 → c'.2 ≠ c.2ᶜ → groupGap D₀ w p c' + γ ≤ groupGap D₀ w p c

/-- The joint problem **has a unique solution up to the complement** when `(c, Λ)` is a solution,
and every solution names the group of `c` or its complement and splits the replies as `Λ` does. -/
def HasUniqueSolutionUpToCompl [Fintype Y] (D : LawDivergence K) (w : Finset X → ℝ)
    (p : Finset X → Y → ℝ) (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K))
    (c : Grouping X × Finset X) (Λ : Characterization Y K) : Prop :=
  IsJointOptimum D w p 𝒢 H c Λ ∧
    ∀ c' Λ', IsJointOptimum D w p 𝒢 H c' Λ' →
      (c'.2 = c.2 ∨ c'.2 = c.2ᶜ) ∧ SameDistinctions Λ Λ'

section UpToCompl

variable {D₀ : (Y → ℝ) → (Y → ℝ) → ℝ} {w : Finset X → ℝ} {p : Finset X → Y → ℝ}
  {𝒢 : Set (Grouping X)} {c c' : Grouping X × Finset X} {γ : ℝ}

/-- A margin is a margin up to the complement. -/
theorem HasGroupMargin.upToCompl (margin : HasGroupMargin D₀ w p 𝒢 c γ) :
    HasGroupMarginUpToCompl D₀ w p 𝒢 c γ := fun c' hc' ne _ => margin c' hc' ne

/-- **A positive margin up to the complement leaves two possible best groups.** -/
theorem IsGroupOptimum.eq_or_compl_of_margin (hγ : 0 < γ) (hc : c ∈ groupChoices 𝒢)
    (margin : HasGroupMarginUpToCompl D₀ w p 𝒢 c γ) (opt : IsGroupOptimum D₀ w p 𝒢 c') :
    c'.2 = c.2 ∨ c'.2 = c.2ᶜ := by
  by_contra neither
  push Not at neither
  linarith [margin c' opt.1 neither.1 neither.2, opt.2 c hc]

/-- **A positive margin up to the complement exists exactly when every best group is `U` or `Uᶜ`.**
Here `U` is the group of the best choice `c`. The proof is short. There are finitely many choices,
so one of the choices that name neither `U` nor `Uᶜ` comes closest to the best gap. Its distance
from the best gap is the margin. -/
theorem exists_groupMarginUpToCompl_iff (opt : IsGroupOptimum D₀ w p 𝒢 c) :
    (∃ γ > 0, HasGroupMarginUpToCompl D₀ w p 𝒢 c γ) ↔
      ∀ c', IsGroupOptimum D₀ w p 𝒢 c' → c'.2 = c.2 ∨ c'.2 = c.2ᶜ := by
  constructor
  · rintro ⟨γ, hγ, margin⟩ c' opt'
    exact opt'.eq_or_compl_of_margin hγ opt.1 margin
  · intro unique
    let others : Set (Grouping X × Finset X) :=
      {c' ∈ groupChoices 𝒢 | c'.2 ≠ c.2 ∧ c'.2 ≠ c.2ᶜ}
    have below : ∀ c' ∈ others, groupGap D₀ w p c' < groupGap D₀ w p c := fun c' hc' =>
      (opt.2 c' hc'.1).lt_of_ne fun tie =>
        (unique c' ⟨hc'.1, fun c'' hc'' => (opt.2 c'' hc'').trans_eq tie.symm⟩).elim hc'.2.1 hc'.2.2
    rcases others.eq_empty_or_nonempty with none | some
    · exact ⟨1, one_pos, fun c' hc' ne ne' =>
        absurd (show c' ∈ others from ⟨hc', ne, ne'⟩) (none ▸ id)⟩
    · obtain ⟨second, mem, best⟩ :=
        Set.exists_max_image others (groupGap D₀ w p) others.toFinite some
      exact ⟨groupGap D₀ w p c - groupGap D₀ w p second, sub_pos.2 (below second mem),
        fun c' hc' ne ne' => by linarith [best c' ⟨hc', ne, ne'⟩]⟩

variable [Fintype Y] {H : Set (Characterization Y K)}

/-- **The rich case.** When `Λ₀` is one-to-one, a margin up to the complement between reply laws is
a joint margin over every group other than `U` and `Uᶜ`. -/
theorem HasGroupMarginUpToCompl.hasJointMargin
    (margin : HasGroupMarginUpToCompl totalVariationDist w p 𝒢 c γ) (model : IsGroupModel w p)
    {Λ₀ : Characterization Y K} (inj : Function.Injective Λ₀.score) :
    HasJointMargin lawTV w p 𝒢 H {c.2, c.2ᶜ} c Λ₀ γ := fun c' hc' outside Λ _ => by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at outside
  have below := jointObjective_le_groupGap model dataProcessing_tv hc' trivial Λ
  have reach : jointObjective lawTV w p c Λ₀ = groupGap totalVariationDist w p c :=
    lossless_tv Λ₀ _ _ inj
  linarith [margin c' hc' outside.1 outside.2]

/-- **The report names `U` or its complement.** Suppose every solution of the joint problem names
`U` or `Uᶜ`. Then every reported triple does so with probability tending to one. This is
`joint_search_names_unique_group` up to the complement, and it also applies to all groupings. -/
theorem joint_search_names_group_or_compl [DecidableEq Y] (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty)
    (model : IsGroupModel w p) {U : Finset X}
    (named : ∀ c Λ, IsJointOptimum lawTV w p 𝒢 H c Λ → c.2 = U ∨ c.2 = Uᶜ) :
    Tendsto (fun n => roundProb (jointRoundLaw w p 𝒢) n fun zs => ∀ c Λ, IsReported H zs c Λ →
      c.val.2 = U ∨ c.val.2 = Uᶜ) atTop (𝓝 1) :=
  joint_search_names_tendsto h𝒢 hH model (names := {U, Uᶜ}) named

/-- **The error of naming the wrong split, at every `n`.** Let `(c₀, Λ₀)` have the joint margin
`γ ≥ 0` over every group other than `U` and `Uᶜ`, with `U` the group of `c₀`. Suppose every member
of `H` gives at most `m` score vectors. Then some reported triple names neither `U` nor `Uᶜ` with
probability at most `N L 2^(m + 1) exp(-n γ² / 8)`, with `N` choices of a group and `L` splits of
the replies. -/
theorem joint_search_wrong_split_le [DecidableEq Y] (model : IsGroupModel w p)
    {c₀ : Grouping X × Finset X} (hc₀ : c₀ ∈ groupChoices 𝒢) {Λ₀ : Characterization Y K}
    (mem : Λ₀ ∈ H) {m : ℕ} (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) (hγ : 0 ≤ γ)
    (margin : HasJointMargin lawTV w p 𝒢 H {c₀.2, c₀.2ᶜ} c₀ Λ₀ γ) (n : ℕ) :
    roundProb (jointRoundLaw w p 𝒢) n
        (fun zs => ∃ c Λ, (c.val.2 ≠ c₀.2 ∧ c.val.2 ≠ c₀.2ᶜ) ∧ IsReported H zs c Λ) ≤
      Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ (m + 1) *
        Real.exp (-(n * (γ ^ 2 / 8))) := by
  have bound := joint_search_outside_le model hc₀ mem scores hγ margin n
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using bound

/-- **The shared sample names `U` or its complement.** This is `shared_search_names_unique_group` up
to the complement. Every round draws one reply for every prompt. -/
theorem shared_search_names_group_or_compl [DecidableEq Y] (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty)
    (w : Finset X → ℝ) (μ : X → ℝ) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    {U : Finset X} (named : ∀ c Λ, IsJointOptimum lawTV w (groupLaw μ llm) 𝒢 H c Λ →
      c.2 = U ∨ c.2 = Uᶜ) :
    Tendsto (fun n => roundProb (cellLaw llm) n fun zs => ∀ c Λ,
      IsJointOptimum lawTV w (groupLaw μ (sharedLaws zs)) 𝒢 H c Λ → c.2 = U ∨ c.2 = Uᶜ)
        atTop (𝓝 1) := by
  have rounds := cellLaw_isProbabilityVector hllm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (shared_search_consistent h𝒢 hH w μ hllm)
    tendsto_const_nhds
    (fun n => roundProb_mono rounds fun _ all c Λ opt => named _ _ (all c Λ opt))
    fun n => roundProb_le_one rounds _

end UpToCompl

/-! ### One treated set of prompts, every grouping, any `H` -/

section Treated

variable [Fintype Y] {μ : X → ℝ} {S U : Finset X} {q t : Y → ℝ} {H : Set (Characterization Y K)}

/-- **The joint objective of `U` under any `Λ`.** It is the difference of the treated shares inside
and outside `U`, times what `Λ` sees of the difference between `t` and `q`. -/
theorem jointObjective_treatPrompts (hμ : ∀ x, 0 < μ x) (G : Grouping X) (hU : U ∈ G.parts)
    (Λ : Characterization Y K) :
    jointObjective lawTV (groupMass μ) (groupLaw μ (treatPrompts S t q)) (G, U) Λ =
      |treatedShare μ S U - treatedShare μ S Uᶜ| *
        lawTV (behaviorLaw Λ t) (behaviorLaw Λ q) := by
  rw [jointObjective, restLaw_groupLaw _ hμ G hU, discoveryObjective]
  -- Both reply laws mix `t` and `q`, so they differ by the difference of the shares times `t - q`.
  refine lawTV_behaviorLaw_smul Λ fun y => ?_
  rw [groupLaw_treatPrompts hμ (G.nonempty_of_mem_parts hU),
    groupLaw_treatPrompts hμ (G.compl_nonempty hU)]
  ring

/-- **Every solution names the treated prompts or their complement, for every `H` that sees a
difference.** Pool prompts and search every grouping. The model gives the prompts of `S` the reply
law `t` and all others the law `q`. If some `Λ₁ ∈ H` sees a difference between `t` and `q`, every
joint solution names `S` or `Sᶜ`. -/
theorem names_treated_or_compl (hμ : ∀ x, 0 < μ x) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {Λ₁ : Characterization Y K} (mem : Λ₁ ∈ H)
    (sees : lawTV (behaviorLaw Λ₁ t) (behaviorLaw Λ₁ q) ≠ 0) {c : Grouping X × Finset X}
    {Λ : Characterization Y K} (opt : IsJointOptimum lawTV (groupMass μ)
      (groupLaw μ (treatPrompts S t q)) Set.univ H c Λ) : c.2 = S ∨ c.2 = Sᶜ := by
  obtain ⟨⟨⟨-, hU⟩, hΛ⟩, best⟩ := opt
  have offered : S ∈ (splitGrouping S hS hSc).parts := by simp [splitGrouping_parts]
  have top := fun Λ' hΛ' => best (splitGrouping S hS hSc, S) ⟨Set.mem_univ _, offered⟩ Λ' hΛ'
  simp only [jointObjective_treatPrompts hμ _ offered, jointObjective_treatPrompts hμ _ hU,
    treatedShare_self hμ hS, treatedShare_compl, sub_zero, abs_one, one_mul] at top
  -- The solution's own `Λ` sees a difference, since its objective is positive.
  have pos := ((lawTV_behaviorLaw_nonneg Λ₁ t q).lt_of_ne' sees).trans_le (top Λ₁ mem)
  have posΛ : 0 < lawTV (behaviorLaw Λ t) (behaviorLaw Λ q) :=
    (lawTV_behaviorLaw_nonneg Λ t q).lt_of_ne' fun zero => by
      rw [zero, mul_zero] at pos
      exact pos.false
  exact eq_or_eq_compl_of_treatedShare hμ (c.1.nonempty_of_mem_parts hU) (c.1.compl_nonempty hU)
    (le_of_mul_le_mul_right ((one_mul _).trans_le (top Λ hΛ)) posΛ)

omit [Fintype Y] in
/-- If `U` is not `S`, the treated share inside `U` exceeds the share outside by at most `1 - r`.
Here every prompt holds at least the share `r` of the total mass. Some prompt of `U` is untreated,
or some prompt outside `U` is treated. That prompt lowers the difference by at least `r`. -/
theorem treatedShare_sub_le (hμ : ∀ x, 0 < μ x) (hU : U.Nonempty) (hUc : Uᶜ.Nonempty) {r : ℝ}
    (least : ∀ x, r * groupMass μ univ ≤ μ x) (ne : U ≠ S) :
    treatedShare μ S U - treatedShare μ S Uᶜ ≤ 1 - r := by
  have inside := treatedShare_mem (S := S) hμ hU
  have outside := treatedShare_mem (S := S) hμ hUc
  -- One prompt of a set `V` holds at least the share `r` of the mass of `V`.
  have one : ∀ (V : Finset X) (x : X), V.Nonempty → r ≤ μ x / groupMass μ V := fun V x hV => by
    have total : 0 < groupMass μ univ := groupMass_pos hμ (hV.mono (subset_univ V))
    have part : groupMass μ V ≤ groupMass μ univ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ V) fun y _ _ => (hμ y).le
    rw [le_div_iff₀ (groupMass_pos hμ hV)]
    rcases le_total 0 r with pos | neg
    · exact (mul_le_mul_of_nonneg_left part pos).trans (least x)
    · exact (mul_nonpos_of_nonpos_of_nonneg neg (groupMass_pos hμ hV).le).trans (hμ x).le
  have some_differs : (∃ x ∈ U, x ∉ S) ∨ ∃ x ∈ S, x ∉ U := by
    by_contra none
    push Not at none
    exact ne (Subset.antisymm none.1 none.2)
  rcases some_differs with ⟨x, hxU, hxS⟩ | ⟨x, hxS, hxU⟩
  · -- An untreated prompt inside `U` lowers the share of `U`.
    have split : groupMass μ (U ∩ S) + μ x ≤ groupMass μ U := by
      have out : x ∉ U ∩ S := fun h => hxS (mem_inter.1 h).2
      rw [groupMass, add_comm, ← sum_insert out]
      exact sum_le_sum_of_subset_of_nonneg
        (insert_subset hxU inter_subset_left) fun y _ _ => (hμ y).le
    have mass := groupMass_pos hμ hU
    have share : treatedShare μ S U ≤ 1 - μ x / groupMass μ U := by
      rw [treatedShare, div_le_iff₀ mass, sub_mul, div_mul_cancel₀ _ mass.ne']
      linarith
    linarith [one U x hU, outside.1]
  · -- A treated prompt outside `U` raises the share of the rest.
    have part : μ x ≤ groupMass μ (Uᶜ ∩ S) :=
      single_le_sum (f := μ) (fun y _ => (hμ y).le) (mem_inter.2 ⟨mem_compl.2 hxU, hxS⟩)
    have share : μ x / groupMass μ Uᶜ ≤ treatedShare μ S Uᶜ :=
      div_le_div_of_nonneg_right part (groupMass_pos hμ hUc).le
    linarith [one Uᶜ x hUc, inside.2]

/-- **The joint margin of a treated set over all groupings.** Let `Λ₀` see the largest difference
between `t` and `q` in `H`. Suppose every prompt holds at least the share `r ≤ 1` of the total mass.
Then `S` has the joint margin `r TV(β^Λ₀_t, β^Λ₀_q)` over every group other than `S` and `Sᶜ`. With
equal prompt weights `r` is one over the number of prompts. -/
theorem jointMargin_treated (hμ : ∀ x, 0 < μ x) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {r : ℝ}
    (hr : r ≤ 1) (least : ∀ x, r * groupMass μ univ ≤ μ x) {Λ₀ : Characterization Y K}
    (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ t) (behaviorLaw Λ q) ≤
      lawTV (behaviorLaw Λ₀ t) (behaviorLaw Λ₀ q)) :
    HasJointMargin lawTV (groupMass μ) (groupLaw μ (treatPrompts S t q)) Set.univ H {S, Sᶜ}
      (splitGrouping S hS hSc, S) Λ₀ (r * lawTV (behaviorLaw Λ₀ t) (behaviorLaw Λ₀ q)) := by
  rintro ⟨G, U⟩ ⟨-, hU⟩ outside Λ hΛ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at outside
  have hU' := G.nonempty_of_mem_parts hU
  have hUc := G.compl_nonempty hU
  -- Bound the difference of the shares from above for `U`, and from below through `Uᶜ`.
  have up := treatedShare_sub_le hμ hU' hUc least outside.1
  have down := treatedShare_sub_le (S := S) (U := Uᶜ) hμ hUc (by rwa [compl_compl]) least
    fun h => outside.2 (by rw [← h, compl_compl])
  rw [compl_compl] at down
  have size : |treatedShare μ S U - treatedShare μ S Uᶜ| ≤ 1 - r :=
    abs_le.2 ⟨by linarith, up⟩
  rw [jointObjective_treatPrompts hμ G hU, jointObjective_treatPrompts hμ _
    (by simp [splitGrouping_parts]), treatedShare_self hμ hS, treatedShare_compl, sub_zero, abs_one,
    one_mul]
  have first := mul_le_mul size (most Λ hΛ) (lawTV_behaviorLaw_nonneg Λ t q) (by linarith)
  linarith

/-- **The error of the search over every grouping.** In the setting of `jointMargin_treated`, let
every member of `H` give at most `m` score vectors, let `t` and `q` be probability vectors, and let
`0 ≤ r ≤ 1`. Write `v` for the largest total variation that `H` sees. A **reported triple** is a
grouping, a group and a characterization that solve the joint problem for the sample. The
probability that some reported triple names neither `S` nor `Sᶜ` is at most
`N L 2^(m + 1) exp(-n (r v)² / 8)`. Here `L` counts the ways in which members of `H` split the
replies. The number `N` of choices counts every grouping of the prompts, so it grows very fast with
their number. -/
theorem fullSearch_wrong_split_le [DecidableEq Y] (hμ : ∀ x, 0 < μ x) (ht : IsProbabilityVector t)
    (hq : IsProbabilityVector q) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 1) (least : ∀ x, r * groupMass μ univ ≤ μ x) {Λ₀ : Characterization Y K}
    (mem : Λ₀ ∈ H) (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ t) (behaviorLaw Λ q) ≤
      lawTV (behaviorLaw Λ₀ t) (behaviorLaw Λ₀ q)) {m : ℕ}
    (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) (n : ℕ) :
    roundProb (jointRoundLaw (groupMass μ) (groupLaw μ (treatPrompts S t q)) Set.univ) n
        (fun zs => ∃ c Λ, (c.val.2 ≠ S ∧ c.val.2 ≠ Sᶜ) ∧ IsReported H zs c Λ) ≤
      Fintype.card (groupChoices (Set.univ : Set (Grouping X))) * Fintype.card (replySplits H) *
        2 ^ (m + 1) *
          Real.exp (-(n * ((r * lawTV (behaviorLaw Λ₀ t) (behaviorLaw Λ₀ q)) ^ 2 / 8))) :=
  joint_search_wrong_split_le (c₀ := (splitGrouping S hS hSc, S))
    (isGroupModel_groupMass hμ fun x => by unfold treatPrompts; split_ifs <;> assumption)
    ⟨Set.mem_univ _, by simp [splitGrouping_parts]⟩ mem scores
    (mul_nonneg hr0 (lawTV_behaviorLaw_nonneg _ _ _))
    (jointMargin_treated hμ hS hSc hr least most) n

/-- **With two replies the solution is unique up to the complement.** Pool prompts, search every
grouping and allow every characterization with at least one axis. The prompts of `S` have the law
`t` and all others the law `q`. Let there be exactly two replies and let `t ≠ q` have equal mass.
Then every joint solution names `S` or `Sᶜ`, and every optimal characterization tells the two
replies apart. So `HasUniqueSolutionUpToCompl` holds where `HasUniqueSolution` never does
(`not_hasUniqueSolution_univ`). -/
theorem treated_uniqueUpToCompl (hK : 0 < K) (two : Fintype.card Y = 2) (hμ : ∀ x, 0 < μ x)
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (mass : ∑ y, t y = ∑ y, q y) (differ : t ≠ q) :
    HasUniqueSolutionUpToCompl lawTV (groupMass μ) (groupLaw μ (treatPrompts S t q)) Set.univ
      (Set.univ : Set (Characterization Y K)) (splitGrouping S hS hSc, S) (injectiveAxes Y K) := by
  have offered : S ∈ (splitGrouping S hS hSc).parts := by simp [splitGrouping_parts]
  -- The one-to-one characterization sees the whole difference between `t` and `q`.
  have full : lawTV (behaviorLaw (injectiveAxes Y K) t) (behaviorLaw (injectiveAxes Y K) q) =
      totalVariationDist t q := lossless_tv _ _ _ (injectiveAxes_injective hK)
  have sees : lawTV (behaviorLaw (injectiveAxes Y K) t) (behaviorLaw (injectiveAxes Y K) q) ≠ 0 :=
    fun h => differ ((totalVariationDist_eq_zero_iff t q).1 (full.symm.trans h))
  have value : jointObjective lawTV (groupMass μ) (groupLaw μ (treatPrompts S t q))
      (splitGrouping S hS hSc, S) (injectiveAxes Y K) = totalVariationDist t q := by
    rw [jointObjective_treatPrompts hμ _ offered, treatedShare_self hμ hS, treatedShare_compl,
      sub_zero, abs_one, one_mul, full]
  refine ⟨⟨⟨⟨Set.mem_univ _, offered⟩, Set.mem_univ _⟩, ?_⟩, fun c' Λ' opt' =>
    ⟨names_treated_or_compl hμ hS hSc (Set.mem_univ _) sees opt', ?_⟩⟩
  · -- No choice exceeds `TV(t, q)`, since a difference of two shares is at most `1`.
    rintro ⟨G, U⟩ ⟨-, hU⟩ Λ -
    have inside := treatedShare_mem (S := S) hμ (G.nonempty_of_mem_parts hU)
    have outside := treatedShare_mem (S := S) hμ (G.compl_nonempty hU)
    rw [value, jointObjective_treatPrompts hμ G hU]
    refine (mul_le_of_le_one_left (lawTV_behaviorLaw_nonneg Λ t q) (abs_le.2 ⟨?_, ?_⟩)).trans
      (lawTV_behaviorLaw_le Λ t q)
    · linarith [inside.1, outside.2]
    · linarith [inside.2, outside.1]
  · -- An optimal `Λ'` sees a difference, and with two replies this fixes how it splits them.
    refine sameDistinctions_of_two_replies two mass sees fun blind => sees ?_
    have top := opt'.2 (splitGrouping S hS hSc, S) ⟨Set.mem_univ _, offered⟩ (injectiveAxes Y K)
      (Set.mem_univ _)
    rw [value, jointObjective_treatPrompts hμ c'.1 opt'.1.1.2, blind, mul_zero] at top
    exact full.trans (le_antisymm top (totalVariationDist_nonneg t q))

end Treated

/-! ### Which side is treated -/

omit [Fintype X] [DecidableEq X] in
/-- The reply law of a set of prompts depends only on the replies to those prompts. -/
theorem groupLaw_congr {μ : X → ℝ} {llm llm' : X → Y → ℝ} {U : Finset X}
    (same : ∀ x ∈ U, llm x = llm' x) : groupLaw μ llm U = groupLaw μ llm' U := by
  funext y
  rw [groupLaw_apply, groupLaw_apply, sum_congr rfl fun x hx => by rw [same x hx]]

/-- **The reference names the treated side.** The search over the target returns `S` or `Sᶜ`.
Suppose the target and the reference `ref` differ only on prompts of `S`, and the reply law of `S`
as a whole changed. Then the returned side is `S` exactly when its reply law differs between the two
models. When fine-tuning also shifts the untreated prompts, the hypothesis `kept` fails, and both
sides can move. -/
theorem treated_side_iff {μ : X → ℝ} {target ref : X → Y → ℝ} {S U : Finset X}
    (kept : ∀ x ∉ S, target x = ref x) (changed : groupLaw μ target S ≠ groupLaw μ ref S)
    (side : U = S ∨ U = Sᶜ) : groupLaw μ target U ≠ groupLaw μ ref U ↔ U = S := by
  rcases side with rfl | rfl
  · exact iff_of_true changed rfl
  · have same : groupLaw μ target Sᶜ = groupLaw μ ref Sᶜ :=
      groupLaw_congr fun x hx => kept x (mem_compl.1 hx)
    exact iff_of_false (not_not.2 same) fun h => changed (h ▸ same)

/-- **Sanity check.** Four equally weighted prompts. The target always gives `0` and `1` the first
reply and `2` and `3` the second one. The reference gives every prompt the second reply. Pool
prompts, search every grouping, and let `H` hold one yes/no question, whether the reply is the first
one.

* Every joint solution names `{0, 1}` or its complement, and `{0, 1}` has the joint margin `1/4`.
* No single group is named by every solution.
* The reply law of `{0, 1}` differs from its law in the reference. That of the complement does not.

So the hypotheses of the results above hold together. -/
theorem fullSearch_nondegenerate :
    let S : Finset (Fin 4) := {0, 1}
    let llm := treatPrompts S ![1, 0] (![0, 1] : Fin 2 → ℝ)
    let ref : Fin 4 → Fin 2 → ℝ := fun _ => ![0, 1]
    let H : Set (Characterization (Fin 2) 1) := {indicatorAxis 0}
    let solves := IsJointOptimum lawTV (groupMass fun _ => 1) (groupLaw (fun _ => 1) llm) Set.univ H
    (∃ c Λ, solves c Λ) ∧ (∀ c Λ, solves c Λ → c.2 = S ∨ c.2 = Sᶜ) ∧
      (∃ G, HasJointMargin lawTV (groupMass fun _ => 1) (groupLaw (fun _ => 1) llm) Set.univ H
        {S, Sᶜ} (G, S) (indicatorAxis 0) (1 / 4)) ∧
      (∀ U, ¬ ∀ c Λ, solves c Λ → c.2 = U) ∧
      groupLaw (fun _ => 1) llm S ≠ groupLaw (fun _ => 1) ref S ∧
      groupLaw (fun _ => 1) llm Sᶜ = groupLaw (fun _ => 1) ref Sᶜ := by
  intro S llm ref H solves
  have hμ : ∀ _ : Fin 4, (0 : ℝ) < 1 := fun _ => one_pos
  have hS : S.Nonempty := by decide
  have hSc : Sᶜ.Nonempty := by decide
  have sees : lawTV (behaviorLaw (indicatorAxis 0) ![1, 0])
      (behaviorLaw (indicatorAxis 0) (![0, 1] : Fin 2 → ℝ)) = 1 := by
    rw [lawTV_indicatorAxis 0 (by norm_num [Fin.sum_univ_two])]
    norm_num
  have exists_solution : ∃ c Λ, solves c Λ :=
    exists_jointOptimum_tv ⟨splitGrouping S hS hSc, Set.mem_univ _⟩ ⟨_, rfl⟩ _ _
  have changed : groupLaw (fun _ => 1) llm S ≠ groupLaw (fun _ => 1) ref S := fun h => by
    have own := congrFun h 0
    rw [groupLaw_treatPrompts hμ hS, treatedShare_self hμ hS] at own
    norm_num [groupLaw_apply, ref] at own
  refine ⟨exists_solution, fun c Λ opt => names_treated_or_compl hμ hS hSc rfl
    (by rw [sees]; norm_num) opt, ⟨splitGrouping S hS hSc, ?_⟩, fun U => ?_, changed,
    groupLaw_congr fun x hx => ite_eq_right (mem_compl.1 hx)⟩
  · have margin := jointMargin_treated (H := H) (t := ![1, 0]) (q := (![0, 1] : Fin 2 → ℝ)) hμ hS
      hSc (r := 1 / 4) (by norm_num) (fun _ => by norm_num [groupMass]) (Λ₀ := indicatorAxis 0)
      fun Λ hΛ => by rw [Set.mem_singleton_iff.1 hΛ]
    rwa [sees, mul_one] at margin
  · obtain ⟨c, Λ, opt⟩ := exists_solution
    exact not_names_unique_group_univ (fun P Q => by simp only [lawTV, abs_sub_comm]) hμ opt U

end LeanInterp.DifferentialTreatment
