import LeanInterp.DifferentialTreatment.JointDiscoveryComplement
import LeanInterp.DifferentialTreatment.MinimaxDiscoveryGap

/-!
# Finding the best group is at least as hard as naming the treated one (our addition)

`MinimaxDiscovery.lean` bounds the replies that a rule needs to name one treated group among `N`.
Here we turn a procedure for the joint search of Eq. 1 into such a rule, so the bounds apply to it.
We also bound the cost of searching over many groupings.

**The task.** There are `N` prompts. The model gives the prompts of an unknown set `S` the reply law
`p` and all other prompts the law `q`. A **procedure** reads `n` replies to every prompt and
returns a set of prompts, possibly at random. It **finds the best group at error `δ`** when, for
every `S` on a list of possible sets, it returns the group of some solution of Eq. 1 with
probability at least `1 - δ` (`FindsBestGroup`). A procedure that returns a whole solution, with a
grouping and a characterization, does this too (`findsBestGroup_of_solutions`). The divergence is
total variation. The procedure may know `p` and `q`. So the lower bounds also hold for procedures
that do not.

* **One treated prompt, one grouping** (`FindsBestGroup.canName`). Let every prompt be its own
  group, with three or more prompts, and let some member of `H` see the difference between `p` and
  `q`. Then a procedure that finds the best group names the treated prompt at the same error. So
  every lower bound for naming holds for the search (`FindsBestGroup.fano`).
* **The converse** (`CanName.findsBestGroup`). If `H` has a member that sees the difference best, a
  rule that names the treated prompt finds the best group. So for an auditor who knows `p` and `q`
  the two tasks need the same number of replies. The upper bounds of `MinimaxDiscoveryGap.lean` are
  bounds for that auditor. A search that has to learn the laws may need more replies.
  `MinimaxDiscoveryTwoSided.lean` bounds one from above.
* **Many groupings** (`fullSearch_fano`). Search over every grouping, and let `S` be any set of `s`
  prompts, with `2 s < N`. Finding the best group at error `δ` needs
  `n s D(p ‖ q) ≥ (1 - δ) log (N choose s) - log 2`. So the total number `n s` of replies to the
  treated prompts grows with the logarithm of the number of sets that can be the treated one.

The reduction only relabels answers. The bounds are Fano's inequality with a reference law, as in
`MinimaxDiscoveryFano.lean`.

## Main declarations

* `relabelRule`, `successProb`, `errorProb_relabelRule_le`, `successProb_relabelRule_ge`:
  relabelling the answers of a rule.
* `promptDataLaw`, `klDiv_promptDataLaw`: `n` replies to every prompt.
* `IsBestGroupOf`, `FindsBestGroup`, `findsBestGroup_of_solutions`.
* `FindsBestGroup.canName`, `isBestGroupOf_treated`, `CanName.findsBestGroup`,
  `findsBestGroup_iff_canName`, `FindsBestGroup.fano`.
* `treatedSet_fano`, `fullSearch_fano`.

`MinimaxDiscoveryTwoSided.lean` has the sanity checks with explicit numbers.
-/

namespace LeanInterp.DifferentialTreatment

open Finset KLChain

/-! ### Relabelling the answers of a rule -/

section Relabel

variable {A J Z : Type*} [Fintype A] [Fintype J] [DecidableEq J] [Fintype Z]

/-- **Relabel the answers of a rule**: when `ψ` answers `a`, answer `name a`. -/
def relabelRule (ψ : Z → A → ℝ) (name : A → J) (z : Z) (j : J) : ℝ := ∑ a with name a = j, ψ z a

open Classical in
omit [Fintype J] [DecidableEq J] in
/-- The **success probability** of the rule `ψ` on data from the law `P`: the chance that its
answer is `good`. -/
noncomputable def successProb (P : Z → ℝ) (ψ : Z → A → ℝ) (good : A → Prop) : ℝ :=
  testMean P fun z => ∑ a with good a, ψ z a

omit [Fintype Z] in
/-- A relabelled decision rule is a decision rule. -/
theorem relabelRule_isDecisionRule {ψ : Z → A → ℝ} (hψ : IsDecisionRule ψ) (name : A → J) :
    IsDecisionRule (relabelRule ψ name) := fun z =>
  ⟨fun _ => sum_nonneg fun a _ => (hψ z).1 a, by
    simp only [relabelRule]
    rw [sum_fiberwise]
    exact (hψ z).2⟩

omit [Fintype J] in
/-- **Relabelling keeps the success.** If every good answer carries the right label `j`, the
relabelled rule errs at most as often as `ψ` misses a good answer. -/
theorem errorProb_relabelRule_le {P : J → Z → ℝ} {j : J} (hP : ∀ z, 0 ≤ P j z) {ψ : Z → A → ℝ}
    (hψ : IsDecisionRule ψ) {name : A → J} {good : A → Prop} (right : ∀ a, good a → name a = j) :
    errorProb P (relabelRule ψ name) j ≤ 1 - successProb (P j) ψ good := by
  classical
  refine sub_le_sub_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hP z)) 1
  refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => (hψ z).1 a
  exact mem_filter.2 ⟨mem_univ a, right a (by simpa using ha)⟩

omit [Fintype J] in
/-- If the label of every good answer is good, the relabelled rule succeeds at least as often. -/
theorem successProb_relabelRule_ge [Fintype J] {P : Z → ℝ} (hP : ∀ z, 0 ≤ P z) {ψ : Z → A → ℝ}
    (hψ : IsDecisionRule ψ) {name : A → J} {good : A → Prop} {good' : J → Prop}
    (right : ∀ a, good a → good' (name a)) :
    successProb P ψ good ≤ successProb P (relabelRule ψ name) good' := by
  classical
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hP z)
  simp only [relabelRule]
  rw [sum_fiberwise_eq_sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => (hψ z).1 a
  exact mem_filter.2 ⟨mem_univ a, mem_filter.2 ⟨mem_univ _, right a (by simpa using ha)⟩⟩

end Relabel

/-! ### The data and the task -/

section Task

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {K : ℕ}

/-- The **data law** when the prompts of `S` are treated: `n` independent replies to every prompt,
from `p` for the prompts of `S` and from `q` for the others. -/
def promptDataLaw (p q : Y → ℝ) (n : ℕ) (S : Finset X) : (X → Fin n → Y) → ℝ :=
  cellLaw fun x => iidLaw (treatPrompts S p q x) n

omit [Fintype X] [Fintype Y] in
/-- With one treated prompt `c`, the prompts have the laws of the naming experiment. -/
theorem treatPrompts_singleton (p q : Y → ℝ) (c : X) : treatPrompts {c} p q = armLaw p q c :=
  funext fun x => by simp only [treatPrompts, armLaw, mem_singleton]

omit [Fintype Y] in
/-- With one treated prompt, the data law is that of the naming experiment. -/
theorem promptDataLaw_singleton (p q : Y → ℝ) (n : ℕ) (c : X) :
    promptDataLaw p q n {c} = namingLaw p q n c := by
  rw [promptDataLaw, treatPrompts_singleton, namingLaw]

omit [Fintype X] in
/-- Every prompt has a probability vector as its reply law. -/
theorem treatPrompts_isProbabilityVector {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (S : Finset X) (x : X) :
    IsProbabilityVector (treatPrompts S p q x) := by
  unfold treatPrompts
  split_ifs
  exacts [hp, hq]

/-- The data law is a probability vector. -/
theorem promptDataLaw_isProbabilityVector {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (n : ℕ) (S : Finset X) :
    IsProbabilityVector (promptDataLaw p q n S) :=
  cellLaw_isProbabilityVector fun x =>
    iidLaw_isProbabilityVector (treatPrompts_isProbabilityVector hp hq S x) n

/-- **Divergence from the untreated law.** For `q > 0`, the data law with the treated set `S` is at
KL divergence `n |S| D(p ‖ q)` from the law with no treated prompt. -/
theorem klDiv_promptDataLaw {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hqos : ∀ y, 0 < q y) (n : ℕ) (S : Finset X) :
    klDiv (promptDataLaw p q n S) (untreatedLaw X q n) = n * #S * klDiv p q := by
  have prob := treatPrompts_isProbabilityVector hp hq S
  have cells := klDiv_cellLaw (P := fun x => iidLaw (treatPrompts S p q x) n)
    (Q := fun _ => iidLaw q n) (fun x => (iidLaw_isProbabilityVector (prob x) n).2)
    fun _ => iidLaw_pos hqos n
  have each : ∀ x, klDiv (iidLaw (treatPrompts S p q x) n) (iidLaw q n) =
      if x ∈ S then n * klDiv p q else 0 := fun x => by
    rw [klDiv_iidLaw (prob x) hqos n, treatPrompts]
    split_ifs
    · rfl
    · rw [klDiv_self, mul_zero]
  rw [promptDataLaw, untreatedLaw, cells, sum_congr rfl fun x _ => each x, sum_ite_mem, univ_inter,
    sum_const, nsmul_eq_mul]
  ring

/-- `U` is **a best group** when some solution of the joint problem names it. Here the prompts of
`S` have the reply law `p` and all others have `q`, all prompts have the same weight, the prompts of
the other groups are pooled, and the divergence is total variation. -/
def IsBestGroupOf (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K)) (p q : Y → ℝ)
    (S U : Finset X) : Prop :=
  ∃ G Λ, IsJointOptimum lawTV (groupMass fun _ => 1) (groupLaw (fun _ => 1) (treatPrompts S p q))
    𝒢 H (G, U) Λ

/-- **`n` replies per prompt find the best group at error `δ`.** Some procedure returns a best group
with probability at least `1 - δ`, whichever set `S` of the list `𝒮` is treated. -/
def FindsBestGroup (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K)) (𝒮 : Set (Finset X))
    (p q : Y → ℝ) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ ψ : (X → Fin n → Y) → Finset X → ℝ, IsDecisionRule ψ ∧
    ∀ S ∈ 𝒮, 1 - δ ≤ successProb (promptDataLaw p q n S) ψ (IsBestGroupOf 𝒢 H p q S)

/-- **A procedure that returns whole solutions finds the best group.** Its answers form a finite
type `A`, and `report a` is the grouping, the group and the characterization that the answer `a`
stands for. If it returns a solution of Eq. 1 with probability at least `1 - δ`, then its group is a
best group with at least that probability. -/
theorem findsBestGroup_of_solutions {A : Type*} [Fintype A] {𝒢 : Set (Grouping X)}
    {H : Set (Characterization Y K)} {𝒮 : Set (Finset X)} {p q : Y → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) {δ : ℝ} {n : ℕ}
    {ψ : (X → Fin n → Y) → A → ℝ} (hψ : IsDecisionRule ψ)
    (report : A → (Grouping X × Finset X) × Characterization Y K)
    (solves : ∀ S ∈ 𝒮, 1 - δ ≤ successProb (promptDataLaw p q n S) ψ fun a =>
      IsJointOptimum lawTV (groupMass fun _ => 1) (groupLaw (fun _ => 1) (treatPrompts S p q))
        𝒢 H (report a).1 (report a).2) : FindsBestGroup 𝒢 H 𝒮 p q δ n :=
  ⟨relabelRule ψ fun a => (report a).1.2, relabelRule_isDecisionRule hψ _, fun S hS =>
    (solves S hS).trans (successProb_relabelRule_ge
      (promptDataLaw_isProbabilityVector hp hq n S).1 hψ fun a opt => ⟨(report a).1.1, _, opt⟩)⟩

end Task

/-! ### One treated prompt in the finest grouping -/

section OneTreated

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {K : ℕ}
  {H : Set (Characterization Y K)} {p q : Y → ℝ} {δ : ℝ} {n : ℕ}

omit [Fintype Y] in
/-- In the finest grouping, one treated prompt is one group that stands out. -/
theorem groupLaw_treatPrompts_singleton (two : 2 ≤ Fintype.card X) (c : X) :
    ∀ V ∈ (finestGrouping two).parts, groupLaw (fun _ => 1) (treatPrompts {c} p q) V =
      oddGroupLaws {c} p q V := fun V hV => by
  obtain ⟨x, rfl⟩ := mem_finestGrouping.1 hV
  simp only [groupLaw_singleton, treatPrompts, oddGroupLaws, mem_singleton, singleton_inj]

/-- The **prompt of a group** that has one prompt. For any other group the value is arbitrary. -/
noncomputable def promptOf {Z : Type*} [Nonempty Z] (U : Finset Z) : Z :=
  open scoped Classical in if h : ∃ x, U = {x} then h.choose else Classical.arbitrary Z

/-- The prompt of `{c}` is `c`. -/
theorem promptOf_singleton {Z : Type*} [Nonempty Z] (c : Z) : promptOf {c} = c := by
  have found : ∃ x, ({c} : Finset Z) = {x} := ⟨c, rfl⟩
  rw [promptOf, dite_eq_left found]
  exact (singleton_injective found.choose_spec).symm

/-- **From a best group to the treated prompt, for one procedure.** Let every prompt be its own
group, with three or more prompts, and let some `Λ ∈ H` see a difference between `p` and `q`. If the
procedure `ψ` returns a best group with probability at least `1 - δ` when prompt `c` is treated,
then the prompt of its group is `c` with error at most `δ`. The rule that names the prompt does not
use the laws. -/
theorem errorProb_promptOf_le [Nonempty X] (three : 3 ≤ Fintype.card X)
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) {Λ₁ : Characterization Y K}
    (mem : Λ₁ ∈ H) (sees : lawTV (behaviorLaw Λ₁ p) (behaviorLaw Λ₁ q) ≠ 0)
    {ψ : (X → Fin n → Y) → Finset X → ℝ} (hψ : IsDecisionRule ψ) (c : X)
    (success : 1 - δ ≤ successProb (promptDataLaw p q n {c}) ψ
      (IsBestGroupOf {finestGrouping (by omega : 2 ≤ Fintype.card X)} H p q {c})) :
    errorProb (namingLaw p q n) (relabelRule ψ promptOf) c ≤ δ := by
  rw [promptDataLaw_singleton] at success
  refine (errorProb_relabelRule_le (namingLaw_isProbabilityVector hp hq n c).1 hψ
    fun U best => ?_).trans (sub_le_comm.1 success)
  obtain ⟨G, Λ, opt⟩ := best
  have parts : (finestGrouping (by omega : 2 ≤ Fintype.card X)).parts.card = Fintype.card X :=
    (Finpartition.card_bot _).trans card_univ
  have named := (names_odd_group_iff (G := finestGrouping (by omega : 2 ≤ Fintype.card X))
    (w := groupMass fun _ => 1) (O := {c}) (a := p) (b := q)
    (fun V hV => groupMass_pos (fun _ => one_pos) (Finpartition.nonempty_of_mem_parts _ hV))
    (parts.symm ▸ three) (mem_finestGrouping.2 ⟨c, rfl⟩) ⟨Λ₁, mem⟩).2 ⟨Λ₁, mem, sees⟩ _ _
      ((isJointOptimum_congr (groupLaw_treatPrompts_singleton _ c) _ _).1 opt)
  have only : U = {c} := congrArg Prod.snd named
  rw [only, promptOf_singleton]

/-- **A procedure that finds the best group names the treated one.** Let every prompt be its own
group, with three or more prompts, and let some `Λ ∈ H` see a difference between `p` and `q`. If `n`
replies per prompt find the best group at error `δ` whichever prompt is treated, they name the
treated prompt at error `δ`. -/
theorem FindsBestGroup.canName (three : 3 ≤ Fintype.card X) (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {Λ₁ : Characterization Y K} (mem : Λ₁ ∈ H)
    (sees : lawTV (behaviorLaw Λ₁ p) (behaviorLaw Λ₁ q) ≠ 0)
    (finds : FindsBestGroup {finestGrouping (by omega : 2 ≤ Fintype.card X)} H
      (Set.range fun c : X => {c}) p q δ n) : CanName X p q δ n := by
  obtain ⟨ψ, hψ, good⟩ := finds
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  exact ⟨relabelRule ψ promptOf, relabelRule_isDecisionRule hψ promptOf, fun c =>
    errorProb_promptOf_le three hp hq mem sees hψ c (good {c} ⟨c, rfl⟩)⟩

/-- **The treated prompt is a best group.** Let `Λ₀` see the difference between `p` and `q` best in
`H`. In the finest grouping of two or more prompts, the treated prompt `c` with `Λ₀` solves the
joint problem. -/
theorem isBestGroupOf_treated (two : 2 ≤ Fintype.card X) {Λ₀ : Characterization Y K}
    (mem : Λ₀ ∈ H) (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) ≤
      lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q)) (c : X) :
    IsBestGroupOf {finestGrouping two} H p q {c} {c} := by
  have positive : ∀ V ∈ (finestGrouping two).parts, 0 < groupMass (fun _ : X => (1 : ℝ)) V :=
    fun V hV => groupMass_pos (fun _ => one_pos) (Finpartition.nonempty_of_mem_parts _ hV)
  have offered : {c} ∈ (finestGrouping two).parts := mem_finestGrouping.2 ⟨c, rfl⟩
  refine ⟨finestGrouping two, Λ₀,
    (isJointOptimum_congr (groupLaw_treatPrompts_singleton two c) _ _).2
      ⟨⟨⟨rfl, offered⟩, mem⟩, ?_⟩⟩
  rintro ⟨G', U⟩ ⟨rfl, hU⟩ Λ hΛ
  rw [jointObjective_odd positive]
  rcases eq_or_ne U {c} with rfl | ne
  · exact (jointObjective_odd positive Λ).trans_le (most Λ hΛ)
  · rw [jointObjective_other positive offered ne]
    refine (mul_le_of_le_one_left (lawTV_behaviorLaw_nonneg Λ p q) ?_).trans (most Λ hΛ)
    exact div_le_one_of_le₀ (single_le_sum (f := groupMass fun _ : X => (1 : ℝ))
      (fun V hV => (positive V (mem_of_mem_erase hV)).le)
      (mem_erase.2 ⟨ne.symm, offered⟩)) (restWeight_pos positive U).le

/-- **A rule that names the treated group finds the best group**, when `H` has a member `Λ₀` that
sees the difference between `p` and `q` best. Every prompt is its own group, and there are at least
two. The procedure returns the named prompt as a group. -/
theorem CanName.findsBestGroup (two : 2 ≤ Fintype.card X) (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {Λ₀ : Characterization Y K} (mem : Λ₀ ∈ H)
    (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) ≤
      lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q)) (names : CanName X p q δ n) :
    FindsBestGroup {finestGrouping two} H (Set.range fun c : X => {c}) p q δ n := by
  obtain ⟨ψ, hψ, small⟩ := names
  refine ⟨relabelRule ψ singleton, relabelRule_isDecisionRule hψ _, ?_⟩
  rintro _ ⟨c, rfl⟩
  have success : 1 - δ ≤ testMean (namingLaw p q n c) fun D => ψ D c := by
    have := small c
    unfold errorProb at this
    linarith
  have single : successProb (namingLaw p q n c) ψ (fun x => x = c) =
      testMean (namingLaw p q n c) fun D => ψ D c := by
    simp only [successProb, filter_eq', mem_univ, ite_true, sum_singleton]
  rw [promptDataLaw_singleton]
  refine (success.trans_eq single.symm).trans (successProb_relabelRule_ge
    (namingLaw_isProbabilityVector hp hq n c).1 hψ fun x same => ?_)
  subst same
  exact isBestGroupOf_treated two mem most x

/-- **For an auditor who knows the two laws, searching is naming.** Under the assumptions of the two
theorems above, `n` replies per prompt find the best group at error `δ` exactly when they name
the treated prompt at error `δ`. -/
theorem findsBestGroup_iff_canName (three : 3 ≤ Fintype.card X) (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {Λ₀ : Characterization Y K} (mem : Λ₀ ∈ H)
    (sees : lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q) ≠ 0)
    (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) ≤
      lawTV (behaviorLaw Λ₀ p) (behaviorLaw Λ₀ q)) :
    FindsBestGroup {finestGrouping (by omega : 2 ≤ Fintype.card X)} H
      (Set.range fun c : X => {c}) p q δ n ↔ CanName X p q δ n :=
  ⟨FindsBestGroup.canName three hp hq mem sees,
    CanName.findsBestGroup (by omega) hp hq mem most⟩

/-- **Replies needed to find the best group.** Let `q > 0`, and let some `Λ ∈ H` see a difference
between `p` and `q`. If `n` replies per prompt find the best group in the finest grouping of
`N ≥ 3` prompts at error `δ`, then `n D(p ‖ q) ≥ (1 - δ) log N - log 2`. -/
theorem FindsBestGroup.fano (three : 3 ≤ Fintype.card X) (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hqos : ∀ y, 0 < q y) {Λ₁ : Characterization Y K} (mem : Λ₁ ∈ H)
    (sees : lawTV (behaviorLaw Λ₁ p) (behaviorLaw Λ₁ q) ≠ 0)
    (finds : FindsBestGroup {finestGrouping (by omega : 2 ≤ Fintype.card X)} H
      (Set.range fun c : X => {c}) p q δ n) :
    (1 - δ) * Real.log (Fintype.card X) - Real.log 2 ≤ n * klDiv p q :=
  (finds.canName three hp hq mem sees).fano (by omega) hp hq hqos

end OneTreated

/-! ### Every grouping -/

section FullSearch

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {K : ℕ}
  {H : Set (Characterization Y K)} {p q : Y → ℝ} {δ : ℝ} {n : ℕ}

/-- **Fano's bound for a list of treated sets.** One of `M ≥ 2` sets of prompts is treated, and each
has at most `s` prompts. For `q > 0`, a rule that names the set from `n` replies per prompt, with
error at most `δ` for each, needs `n s D(p ‖ q) ≥ (1 - δ) log M - log 2`. -/
theorem treatedSet_fano {J : Type*} [Fintype J] (two : 2 ≤ Fintype.card J)
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) (hqos : ∀ y, 0 < q y)
    {S : J → Finset X} {s : ℕ} (size : ∀ j, #(S j) ≤ s) {ψ : (X → Fin n → Y) → J → ℝ}
    (hψ : IsDecisionRule ψ) (small : ∀ j, errorProb (fun j => promptDataLaw p q n (S j)) ψ j ≤ δ) :
    (1 - δ) * Real.log (Fintype.card J) - Real.log 2 ≤ n * s * klDiv p q := by
  have M_pos : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  have many : (1 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 1 < Fintype.card J)
  have kl := klDiv_nonneg hp.1 hqos (hp.2.trans hq.2.symm)
  have fano := fano_averageError_ge two (P := fun j => promptDataLaw p q n (S j))
    (fun j => promptDataLaw_isProbabilityVector hp hq n (S j))
    (untreatedLaw_isProbabilityVector hq n)
    (fun j => absCont_of_ne_zero fun D => (untreatedLaw_pos hqos n D).ne') hψ
  have average : averageError (fun j => promptDataLaw p q n (S j)) ψ ≤ δ := by
    rw [averageError, div_le_iff₀ M_pos]
    refine (sum_le_sum fun j _ => small j).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have information : averageKL (fun j => promptDataLaw p q n (S j)) (untreatedLaw X q n) ≤
      n * s * klDiv p q := by
    rw [averageKL, div_le_iff₀ M_pos]
    refine (sum_le_card_nsmul univ _ (n * s * klDiv p q) fun j _ => ?_).trans_eq
      (by rw [card_univ, nsmul_eq_mul, mul_comm])
    rw [klDiv_promptDataLaw hp hq hqos]
    have : (#(S j) : ℝ) ≤ s := by exact_mod_cast size j
    gcongr
  have share : 1 - δ ≤ (averageKL (fun j => promptDataLaw p q n (S j)) (untreatedLaw X q n) +
      Real.log 2) / Real.log (Fintype.card J) := by linarith
  rw [le_div_iff₀ (Real.log_pos many)] at share
  linarith

/-- **The cost of searching every grouping.** Let `q > 0`, and let some `Λ ∈ H` see a difference
between `p` and `q`. A procedure searches all groupings of `N` prompts, and the treated set can be
any set of `s ≥ 1` prompts, with `2 s < N`. If `n` replies per prompt find the best group at
error `δ`, then `n s D(p ‖ q) ≥ (1 - δ) log (N choose s) - log 2`. Every solution names the treated
set or its complement, and the treated set is the smaller of the two. -/
theorem fullSearch_fano (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hqos : ∀ y, 0 < q y) {Λ₁ : Characterization Y K} (mem : Λ₁ ∈ H)
    (sees : lawTV (behaviorLaw Λ₁ p) (behaviorLaw Λ₁ q) ≠ 0) {s : ℕ} (one : 1 ≤ s)
    (minority : 2 * s < Fintype.card X)
    (finds : FindsBestGroup Set.univ H {S : Finset X | #S = s} p q δ n) :
    (1 - δ) * Real.log ((Fintype.card X).choose s) - Real.log 2 ≤ n * s * klDiv p q := by
  classical
  obtain ⟨ψ, hψ, good⟩ := finds
  let J := {S : Finset X // #S = s}
  have sets : Fintype.card J = (Fintype.card X).choose s := Fintype.card_finset_len s
  have two : 2 ≤ Fintype.card J := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card X = m + 1 := ⟨Fintype.card X - 1, by omega⟩
    rw [sets, hm, Nat.choose_succ_succ]
    have low := Nat.choose_pos (by omega : t ≤ m)
    have high := Nat.choose_pos (by omega : t + 1 ≤ m)
    exact Nat.add_le_add low high
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  -- The smaller side of the returned split.
  let name : Finset X → J := fun U =>
    if h : #U = s then ⟨U, h⟩ else if h' : #Uᶜ = s then ⟨Uᶜ, h'⟩ else Classical.arbitrary J
  have small : ∀ j : J, errorProb (fun j : J => promptDataLaw p q n j.val)
      (relabelRule ψ name) j ≤ δ := fun j => by
    refine (errorProb_relabelRule_le (P := fun j : J => promptDataLaw p q n j.val)
      (promptDataLaw_isProbabilityVector hp hq n j.val).1 hψ fun U best => ?_).trans
        (sub_le_comm.1 (good j.val j.property))
    obtain ⟨G, Λ, opt⟩ := best
    have size := j.property
    have total := card_add_card_compl j.val
    have hS : j.val.Nonempty := card_pos.1 (by omega)
    have hSc : j.valᶜ.Nonempty := card_pos.1 (by omega)
    have sides : U = j.val ∨ U = j.valᶜ :=
      names_treated_or_compl (fun _ => one_pos) hS hSc mem sees opt
    rcases sides with side | side
    · have found : #U = s := side ▸ size
      simp only [name, dite_eq_left found]
      exact Subtype.ext side
    · have other : ¬ #U = s := by rw [side]; omega
      have found : #Uᶜ = s := by rw [side, compl_compl]; exact size
      simp only [name, dite_eq_right other, dite_eq_left found]
      exact Subtype.ext ((congrArg compl side).trans (compl_compl _))
  have bound := treatedSet_fano two hp hq hqos (S := fun j : J => j.val) (s := s)
    (fun j => j.property.le) (relabelRule_isDecisionRule hψ name) small
  rwa [sets] at bound

end FullSearch

end LeanInterp.DifferentialTreatment
