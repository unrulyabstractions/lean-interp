import LeanInterp.DifferentialTreatment.JointDiscoverySharedRate
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryReduction

/-!
# Replies that the joint search needs: both sides (our addition)

`MinimaxDiscoveryReduction.lean` bounds from below the replies that any procedure needs to find the
best group. This file bounds from above the replies that one procedure uses, for the same task and
the same data. The procedure is the **plug-in search**. It replaces every reply law by the
frequencies of its replies and returns the group of some solution of Eq. 1 for these estimates
(`pluginGroup`). It does not know the two laws: `pluginGroup` is a function of the data, the
groupings and `H` alone. `PluginFindsBestGroup` says that this procedure succeeds. That is stronger
than `FindsBestGroup`, where the procedure may use the laws.

**One model.** There are `N` prompts of equal weight. Every prompt gets `n` independent replies.
Equivalently, there are `n` rounds, and each draws one reply to every prompt. All candidate groups
use the same replies. The treated prompts have the reply law `p` and the others `q`. The divergence
is total variation, and `Δ` is the largest `TV(β^Λ_p, β^Λ_q)` over `Λ ∈ H`. Let `m` bound the number
of score vectors of a member of `H`, and let `L` be the number of ways in which members of `H` split
the replies.

* **One treated prompt, finest grouping, `N ≥ 3`** (`oneTreated_two_sided`). The plug-in search
  finds the best group at error `δ` as soon as `N L 2^m exp(-n γ² / 4) ≤ δ`, with
  `γ = Δ (N - 2) / (N - 1)`. So `n` of order
  `(log N + log L + m + log(1/δ)) / Δ²` is enough. Every procedure, even one that knows `p` and `q`,
  needs `n ≥ ((1 - δ) log N - log 2) / D(p ‖ q)`.
* **All groupings** (`fullSearch_plugin`). The same search over every grouping finds the treated set
  or its complement, with margin `γ = Δ / N`.

The two sides agree in the growth with `log N`, for fixed laws and a fixed `H`. They differ in the
constants. The lower bound also has no term for `m` and `L`. A lower bound that grows with the
number of characterizations is in `MinimaxDiscoveryFamily.lean`.

## Main declarations

* `testMean_promptDataLaw_rounds`: replies per prompt and rounds are the same sample.
* `pluginGroup`, `PluginFindsBestGroup`, `PluginFindsBestGroup.findsBestGroup`,
  `findsBestGroup_of_plugin`, `eventually_findsBestGroup`, `findsBestGroup_of_margin`.
* `oneTreated_plugin`, `oneTreated_two_sided`, `fullSearch_plugin`.
* `twoSided_nondegenerate`, `fullSearch_nondegenerate_replies`: explicit numbers.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Filter Topology
open Consistency (roundProb roundProb_eq_probOf)
open UniformDiscovery (probOf_add_not)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {K : ℕ}
  {𝒢 : Set (Grouping X)} {H : Set (Characterization Y K)} {p q : Y → ℝ} {δ : ℝ} {n : ℕ}

/-! ### The plug-in search as a procedure -/

omit [DecidableEq Y] in
/-- **Replies per prompt and rounds are the same sample.** Let every prompt get `n` replies. The
chance of an event equals its chance after `n` rounds of one reply to every prompt. -/
theorem testMean_promptDataLaw_rounds (S : Finset X) (E : (Fin n → X → Y) → Prop)
    [DecidablePred fun D : X → Fin n → Y => E fun k x => D x k] :
    testMean (promptDataLaw p q n S) (fun D => if E fun k x => D x k then 1 else 0) =
      roundProb (cellLaw (treatPrompts S p q)) n E := by
  classical
  rw [roundProb_eq_probOf, probOf, testMean, ← (Equiv.piComm fun (_ : X) (_ : Fin n) => Y).sum_comp]
  refine sum_congr rfl fun D _ => ?_
  have weight : promptDataLaw p q n S D =
      iidLaw (cellLaw (treatPrompts S p q)) n fun k x => D x k := by
    simp only [promptDataLaw, iidLaw, cellLaw]
    exact prod_comm
  rw [weight]
  exact congrArg _ (if_congr Iff.rfl rfl rfl)

open Classical in
/-- The **plug-in search**: estimate every prompt's reply law by its frequencies, and return the
group of some solution of the joint problem for the estimates. -/
noncomputable def pluginGroup (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K))
    (D : X → Fin n → Y) : Finset X :=
  if h : ∃ c Λ, IsJointOptimum lawTV (groupMass fun _ => 1)
      (groupLaw (fun _ => 1) (sharedLaws fun k x => D x k)) 𝒢 H c Λ then h.choose.2 else ∅

/-- **The plug-in search finds the best group at error `δ`** from `n` replies per prompt, whichever
set `S` of the list `𝒮` is treated. The search reads the data only. The laws `p` and `q` enter
through the data that it reads and through the groups that count as best. -/
def PluginFindsBestGroup (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K))
    (𝒮 : Set (Finset X)) (p q : Y → ℝ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ S ∈ 𝒮, 1 - δ ≤ successProb (promptDataLaw p q n S) (pointRule (pluginGroup 𝒢 H))
    (IsBestGroupOf 𝒢 H p q S)

/-- If the plug-in search finds the best group, then some procedure does. -/
theorem PluginFindsBestGroup.findsBestGroup {𝒮 : Set (Finset X)}
    (finds : PluginFindsBestGroup 𝒢 H 𝒮 p q δ n) : FindsBestGroup 𝒢 H 𝒮 p q δ n :=
  ⟨_, pointRule_isDecisionRule _, finds⟩

/-- **From an error bound to a procedure.** Suppose that after `n` rounds, with probability at least
`1 - δ`, every solution for the estimates names a best group, whichever set in `𝒮` is treated. Then
the plug-in search finds the best group at error `δ` from `n` replies per prompt. -/
theorem findsBestGroup_of_plugin (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty)
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) {𝒮 : Set (Finset X)}
    (likely : ∀ S ∈ 𝒮, 1 - δ ≤ roundProb (cellLaw (treatPrompts S p q)) n fun zs => ∀ c Λ,
      IsJointOptimum lawTV (groupMass fun _ => 1) (groupLaw (fun _ => 1) (sharedLaws zs)) 𝒢 H c Λ →
        IsBestGroupOf 𝒢 H p q S c.2) : PluginFindsBestGroup 𝒢 H 𝒮 p q δ n := by
  classical
  refine fun S hS => (likely S hS).trans ?_
  rw [← testMean_promptDataLaw_rounds]
  refine sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_
    ((promptDataLaw_isProbabilityVector hp hq n S).1 D)
  beta_reduce
  split_ifs with all
  · have exists_solution := exists_jointOptimum_tv h𝒢 hH (groupMass fun _ => 1)
      (groupLaw (fun _ => 1) (sharedLaws fun k x => D x k))
    have best : IsBestGroupOf 𝒢 H p q S (pluginGroup 𝒢 H D) := by
      rw [pluginGroup, dite_eq_left exists_solution]
      exact all _ _ exists_solution.choose_spec.choose_spec
    refine le_trans (le_of_eq ?_) (single_le_sum
      (f := fun U => pointRule (pluginGroup 𝒢 H) D U)
      (fun U _ => (pointRule_isDecisionRule _ D).1 U) (mem_filter.2 ⟨mem_univ _, best⟩))
    simp only [pointRule, ite_true]
  · exact sum_nonneg fun U _ => (pointRule_isDecisionRule _ D).1 U

/-- **With enough replies the plug-in search finds the best group**, for every set of groupings,
every set of characterizations, every pair of laws and every error `δ > 0`. The number of replies
serves all treated sets at once. -/
theorem eventually_findsBestGroup (h𝒢 : 𝒢.Nonempty) (hH : H.Nonempty)
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (hδ : 0 < δ) (𝒮 : Set (Finset X)) :
    ∀ᶠ n in atTop, PluginFindsBestGroup 𝒢 H 𝒮 p q δ n := by
  classical
  have each : ∀ S : Finset X, ∀ᶠ n in atTop, 1 - δ ≤ roundProb (cellLaw (treatPrompts S p q)) n
      fun zs => ∀ c Λ, IsJointOptimum lawTV (groupMass fun _ => 1)
        (groupLaw (fun _ => 1) (sharedLaws zs)) 𝒢 H c Λ → IsJointOptimum lawTV
          (groupMass fun _ => 1) (groupLaw (fun _ => 1) (treatPrompts S p q)) 𝒢 H c Λ := fun S =>
    (shared_search_consistent h𝒢 hH (groupMass fun _ => 1) (fun _ => 1)
      (treatPrompts_isProbabilityVector hp hq S)).eventually_const_le (by linarith)
  filter_upwards [eventually_all.2 each] with n all
  refine findsBestGroup_of_plugin h𝒢 hH hp hq fun S _ => (all S).trans
    (Consistency.roundProb_mono (cellLaw_isProbabilityVector
      (treatPrompts_isProbabilityVector hp hq S)) fun zs right c Λ opt => ?_)
  exact ⟨c.1, Λ, right c Λ opt⟩

/-- **From a joint margin to a procedure.** Suppose that, whichever set `S ∈ 𝒮` is treated, some
choice with a member of `H` has the joint margin `γ ≥ 0` over all groups outside `names S`, and all
groups in `names S` are best. Let every member of `H` give at most `m` score vectors. If
`N L 2^m exp(-n γ² / 4) ≤ δ`, the plug-in search finds the best group at error `δ`. Here `N` is the
number of choices and `L` the number of splits that `H` makes. -/
theorem findsBestGroup_of_margin (h𝒢 : 𝒢.Nonempty) (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {𝒮 : Set (Finset X)} {Λ₀ : Characterization Y K} (mem : Λ₀ ∈ H)
    {m : ℕ} (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) {γ : ℝ} (hγ : 0 ≤ γ)
    {names : Finset X → Set (Finset X)}
    (margin : ∀ S ∈ 𝒮, ∃ c₀ ∈ groupChoices 𝒢, HasJointMargin lawTV (groupMass fun _ => 1)
      (groupLaw (fun _ => 1) (treatPrompts S p q)) 𝒢 H (names S) c₀ Λ₀ γ)
    (best : ∀ S ∈ 𝒮, ∀ U ∈ names S, IsBestGroupOf 𝒢 H p q S U)
    (enough : Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ m *
      Real.exp (-(n * (γ ^ 2 / 4))) ≤ δ) : PluginFindsBestGroup 𝒢 H 𝒮 p q δ n := by
  classical
  refine findsBestGroup_of_plugin h𝒢 ⟨Λ₀, mem⟩ hp hq fun S hS => ?_
  obtain ⟨c₀, hc₀, gap⟩ := margin S hS
  have rows := treatPrompts_isProbabilityVector hp hq S
  have rounds := cellLaw_isProbabilityVector rows
  have wrong := (shared_search_outside_le (fun _ hU => groupMass_pos (fun _ => one_pos) hU)
    (fun _ => one_pos) rows hc₀ mem scores hγ gap n).trans enough
  refine le_trans ?_ (Consistency.roundProb_mono rounds (E := fun zs =>
    ¬ ∃ c Λ, c.2 ∉ names S ∧ IsJointOptimum lawTV (groupMass fun _ => 1)
      (groupLaw (fun _ => 1) (sharedLaws zs)) 𝒢 H c Λ) fun zs none c Λ opt => ?_)
  · rw [roundProb_eq_probOf] at wrong ⊢
    linarith [probOf_add_not (iidLaw_isProbabilityVector rounds n) fun zs : Fin n → X → Y =>
      ∃ c Λ, c.2 ∉ names S ∧ IsJointOptimum lawTV (groupMass fun _ => 1)
        (groupLaw (fun _ => 1) (sharedLaws zs)) 𝒢 H c Λ]
  · push Not at none
    exact best S hS _ (by_contra fun outside => none c Λ outside opt)

/-! ### Both sides for one treated prompt -/

section OneTreated

omit [Fintype Y] [DecidableEq Y] in
/-- In the finest grouping each prompt holds the share `1 / (N - 1)` of the rest of another one. -/
theorem finest_share (two : 2 ≤ Fintype.card X) (c x : X) :
    groupMass (fun _ => 1) {c} / ∑ V ∈ (finestGrouping two).parts.erase {x},
      groupMass (fun _ : X => (1 : ℝ)) V = 1 / ((Fintype.card X : ℝ) - 1) := by
  rw [sum_finestGrouping_erase]
  have one : ∀ x : X, groupMass (fun _ => (1 : ℝ)) {x} = 1 := fun x => sum_singleton _ x
  rw [one, sum_congr rfl fun x' _ => one x', sum_const, card_erase_of_mem (mem_univ x), card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_pred (by omega)]

/-- **Replies that suffice for the plug-in search, one treated prompt.** There are `N ≥ 3` prompts,
each its own group, and one of them is treated. Let `Λ₀` see the largest difference `Δ` in `H`, and
let every member of `H` give at most `m` score vectors. If `N L 2^m exp(-n γ² / 4) ≤ δ` with
`γ = Δ (N - 2) / (N - 1)`, then the plug-in search finds the best group at error `δ` from `n`
replies per prompt. -/
theorem oneTreated_plugin (three : 3 ≤ Fintype.card X) (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {Λ₀ : Characterization Y K} (mem : Λ₀ ∈ H)
    (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) ≤
      lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q))
    {m : ℕ} (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) :
    let G := finestGrouping (by omega : 2 ≤ Fintype.card X)
    let γ := (1 - 1 / ((Fintype.card X : ℝ) - 1)) * lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q)
    Fintype.card X * Fintype.card (replySplits H) * 2 ^ m * Real.exp (-(n * (γ ^ 2 / 4))) ≤ δ →
      PluginFindsBestGroup {G} H (Set.range fun c : X => {c}) p q δ n := by
  intro G γ enough
  have positive : ∀ V ∈ G.parts, 0 < groupMass (fun _ : X => (1 : ℝ)) V :=
    fun V hV => groupMass_pos (fun _ => one_pos) (Finpartition.nonempty_of_mem_parts _ hV)
  have offered : ∀ c : X, {c} ∈ G.parts := fun c => mem_finestGrouping.2 ⟨c, rfl⟩
  have many : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast three
  have share : 0 ≤ 1 - 1 / ((Fintype.card X : ℝ) - 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  refine findsBestGroup_of_margin (Set.singleton_nonempty G) hp hq mem scores
    (mul_nonneg share (lawTV_behaviorLaw_nonneg Λ₀ p q)) (names := fun S => {S}) ?_ ?_
    (by rwa [card_groupChoices_finest])
  · rintro _ ⟨c, rfl⟩
    refine ⟨(G, {c}), ⟨rfl, offered c⟩, ?_⟩
    refine (jointMargin_odd positive (offered c) (fun U hU _ => ?_) most).congr (offered c)
      fun V hV => (groupLaw_treatPrompts_singleton _ c V hV).symm
    obtain ⟨x, rfl⟩ := mem_finestGrouping.1 hU
    exact (finest_share _ c x).le
  · rintro _ ⟨c, rfl⟩ U rfl
    exact isBestGroupOf_treated (by omega) mem most c

/-- **Replies for the joint search, from both sides.** There are `N ≥ 3` prompts, each its own
group, and one of them is treated. Its reply law is `p` and the others have `q > 0`. Let `Λ₀` see
the largest difference `Δ > 0` in `H`, and let every member of `H` give at most `m` score vectors.

* If `N L 2^m exp(-n γ² / 4) ≤ δ` with `γ = Δ (N - 2) / (N - 1)`, then the plug-in search finds the
  best group at error `δ` from `n` replies per prompt. It does not know `p` and `q`.
* If `n` replies per prompt find the best group at error `δ`, by any procedure, then
  `n D(p ‖ q) ≥ (1 - δ) log N - log 2`. -/
theorem oneTreated_two_sided (three : 3 ≤ Fintype.card X) (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hqos : ∀ y, 0 < q y) {Λ₀ : Characterization Y K} (mem : Λ₀ ∈ H)
    (sees : lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q) ≠ 0)
    (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) ≤
      lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q))
    {m : ℕ} (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) :
    let G := finestGrouping (by omega : 2 ≤ Fintype.card X)
    let γ := (1 - 1 / ((Fintype.card X : ℝ) - 1)) * lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q)
    (Fintype.card X * Fintype.card (replySplits H) * 2 ^ m * Real.exp (-(n * (γ ^ 2 / 4))) ≤ δ →
      PluginFindsBestGroup {G} H (Set.range fun c : X => {c}) p q δ n) ∧
    (FindsBestGroup {G} H (Set.range fun c : X => {c}) p q δ n →
      (1 - δ) * Real.log (Fintype.card X) - Real.log 2 ≤ n * klDiv p q) := by
  intro G γ
  exact ⟨oneTreated_plugin three hp hq mem most scores,
    fun finds => finds.fano three hp hq hqos mem sees⟩

end OneTreated

/-! ### Every grouping -/

/-- **Replies that suffice to search every grouping.** The treated set can be any set of prompts,
neither empty nor all of them. Let `Λ₀` see the largest difference `Δ` in `H`, and let every member
of `H` give at most `m` score vectors. If `C L 2^m exp(-n γ² / 4) ≤ δ` with `γ = Δ / N` and `C` the
number of choices of a grouping and a group, then the plug-in search finds a best group at error `δ`
from `n` replies per prompt. If `Δ > 0`, the best groups are the treated set and its complement
(`names_treated_or_compl`). -/
theorem fullSearch_plugin (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (two : 2 ≤ Fintype.card X) {Λ₀ : Characterization Y K} (mem : Λ₀ ∈ H)
    (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) ≤
      lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q))
    {m : ℕ} (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m)
    (enough : Fintype.card (groupChoices (Set.univ : Set (Grouping X))) *
      Fintype.card (replySplits H) * 2 ^ m * Real.exp (-(n * ((1 / (Fintype.card X : ℝ) *
        lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q)) ^ 2 / 4))) ≤ δ) :
    PluginFindsBestGroup Set.univ H {S : Finset X | S.Nonempty ∧ Sᶜ.Nonempty} p q δ n := by
  have N_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast (by omega : 0 < Fintype.card X)
  have N_one : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast (by omega : 1 ≤ Fintype.card X)
  refine findsBestGroup_of_margin ⟨finestGrouping two, Set.mem_univ _⟩ hp hq mem scores
    (mul_nonneg (by positivity) (lawTV_behaviorLaw_nonneg Λ₀ p q)) (names := fun S => {S, Sᶜ})
    ?_ ?_ enough
  · rintro S ⟨hS, hSc⟩
    refine ⟨(splitGrouping S hS hSc, S), ⟨Set.mem_univ _, by simp [splitGrouping_parts]⟩,
      jointMargin_treated (fun _ => one_pos) hS hSc ((div_le_one N_pos).2 N_one) (fun x => ?_) most⟩
    simp only [groupMass, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact (div_mul_cancel₀ _ N_pos.ne').le
  · rintro S ⟨hS, hSc⟩ U side
    have value : ∀ (G : Grouping X) (V : Finset X), V ∈ G.parts → ∀ Λ ∈ H,
        jointObjective lawTV (groupMass fun _ => 1) (groupLaw (fun _ => 1) (treatPrompts S p q))
          (G, V) Λ ≤ lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q) := fun G V hV Λ hΛ => by
      rw [jointObjective_treatPrompts (fun _ => one_pos) G hV]
      have inside := treatedShare_mem (S := S) (fun _ : X => one_pos) (G.nonempty_of_mem_parts hV)
      have outside := treatedShare_mem (S := S) (fun _ : X => one_pos) (G.compl_nonempty hV)
      refine (mul_le_of_le_one_left (lawTV_behaviorLaw_nonneg Λ p q) ?_).trans (most Λ hΛ)
      rw [abs_le]
      constructor <;> linarith [inside.1, inside.2, outside.1, outside.2]
    have member : U ∈ (splitGrouping S hS hSc).parts := by
      rw [splitGrouping_parts, mem_insert, mem_singleton]
      exact side.symm
    refine ⟨splitGrouping S hS hSc, Λ₀, ⟨⟨Set.mem_univ _, member⟩, mem⟩, ?_⟩
    rintro ⟨G, V⟩ ⟨-, hV⟩ Λ hΛ
    refine (value G V hV Λ hΛ).trans_eq ?_
    rw [jointObjective_treatPrompts (fun _ => one_pos) _ member]
    rcases side with rfl | rfl
    · rw [treatedShare_self (fun _ => one_pos) hS, treatedShare_compl]
      norm_num
    · rw [compl_compl, treatedShare_self (fun _ => one_pos) hS, treatedShare_compl]
      norm_num

/-! ### Explicit numbers -/

/-- The one question "is it the second reply?" sees the whole difference between the running laws.
-/
private theorem question_sees : lawTV (behaviorLaw (indicatorAxis (1 : Fin 2)) skewLaw)
    (behaviorLaw (indicatorAxis 1) evenLaw) = 1 / 4 := by
  rw [lawTV_indicatorAxis 1 (by norm_num [skewLaw, evenLaw, Fin.sum_univ_two])]
  norm_num [skewLaw, evenLaw]

/-- The question gives at most two score vectors. -/
private theorem question_scores : ∀ Λ ∈ ({indicatorAxis 1} : Set (Characterization (Fin 2) 1)),
    #(univ.image Λ.score) ≤ 2 := fun _ _ => card_image_le.trans (by simp)

/-- **Sanity check for one treated prompt.** Three prompts, treated law `(1/4, 3/4)`, untreated law
`(1/2, 1/2)`, and `H` holds one yes/no question. At error `1/10` the plug-in search finds the best
group from `1280` replies per prompt, and no procedure does it with fewer than `3`. -/
theorem twoSided_nondegenerate :
    let 𝒢 : Set (Grouping (Fin 3)) := {finestGrouping (by simp)}
    let H : Set (Characterization (Fin 2) 1) := {indicatorAxis 1}
    let 𝒮 : Set (Finset (Fin 3)) := Set.range fun c => {c}
    PluginFindsBestGroup 𝒢 H 𝒮 skewLaw evenLaw (1 / 10) 1280 ∧
      ∀ n, FindsBestGroup 𝒢 H 𝒮 skewLaw evenLaw (1 / 10) n → 3 ≤ n := by
  intro 𝒢 H 𝒮
  obtain ⟨probS, probE, posE, -, -⟩ := fano_nondegenerate
  have both := fun n : ℕ => oneTreated_two_sided (X := Fin 3) (H := H) (δ := 1 / 10) (n := n)
    (by simp) probS probE posE rfl (by rw [question_sees]; norm_num)
    (fun Λ hΛ => by rw [Set.mem_singleton_iff.1 hΛ]) question_scores
  refine ⟨(both 1280).1 ?_, fun n finds => ?_⟩
  · -- `12 e^{-5} ≤ 1/10`.
    have small : Real.exp (-5) ≤ 1 / 120 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5
      rw [← Real.exp_natCast_mul] at this
      norm_num at this ⊢
      linarith
    rw [card_replySplits_singleton, question_sees, Fintype.card_fin]
    norm_num
    linarith
  · have needed := (both n).2 finds
    rw [klDiv_example, Fintype.card_fin] at needed
    have log2 := Real.log_two_lt_d9
    have log2' := Real.log_two_gt_d9
    have log3 := Real.log_three_gt_d9
    have log3' := Real.log_three_lt_d9
    by_contra few
    have few' : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    push_cast at needed
    nlinarith

/-- **Sanity check for every grouping.** Twenty prompts, of which five are treated, with the same
laws and question. At error `1/10` the plug-in search finds the best group from some number of
replies per prompt, and no procedure does it with fewer than `12`. -/
theorem fullSearch_nondegenerate_replies :
    let H : Set (Characterization (Fin 2) 1) := {indicatorAxis 1}
    let 𝒮 : Set (Finset (Fin 20)) := {S | #S = 5}
    (∃ n, PluginFindsBestGroup Set.univ H 𝒮 skewLaw evenLaw (1 / 10) n) ∧
      ∀ n, FindsBestGroup Set.univ H 𝒮 skewLaw evenLaw (1 / 10) n → 12 ≤ n := by
  intro H 𝒮
  obtain ⟨probS, probE, posE, -, -⟩ := fano_nondegenerate
  refine ⟨(eventually_findsBestGroup ⟨finestGrouping (by simp), Set.mem_univ _⟩
    (Set.singleton_nonempty _) probS probE (by norm_num) 𝒮).exists, fun n finds => ?_⟩
  have needed := fullSearch_fano probS probE posE (Λ₁ := indicatorAxis 1) rfl
    (by rw [question_sees]; norm_num) (by norm_num : 1 ≤ 5) (by simp) finds
  rw [klDiv_example, Fintype.card_fin, show Nat.choose 20 5 = 15504 by decide] at needed
  -- `log 15504 ≥ 13 log 2`, since `2^13 = 8192`.
  have large : 13 * Real.log 2 ≤ Real.log 15504 := by
    have := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 13 ≤ 15504)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have log2 := Real.log_two_lt_d9
  have log2' := Real.log_two_gt_d9
  have log3 := Real.log_three_gt_d9
  have log3' := Real.log_three_lt_d9
  by_contra few
  have few' : (n : ℝ) ≤ 11 := by exact_mod_cast (by omega : n ≤ 11)
  push_cast at needed
  nlinarith

end LeanInterp.DifferentialTreatment
