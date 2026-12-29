import LeanInterp.DifferentialTreatment.JointDiscoverySharedRate
import LeanInterp.DifferentialTreatment.JointDiscoveryIdentify

/-!
# Eq. 1 with a reference model names the treated group (CDT paper, Eqs. 1 and 4, our addition)

Eq. 1 compares a group with its rest in the target model alone. `JointDiscoveryIdentify.lean` shows
that its solution can name an untreated group when the groups already differ in a reference model.
Here we subtract the reference inside the objective.

* **The excess objective** (`excessObjective`). Take the difference between the behavior laws of the
  group and of its rest in the target. Subtract the same difference in the reference. The objective
  is half the sum of the absolute values (`excessObjective_eq`). It is the objective of Eq. 1 when
  the reference gives all groups the same reply law (`excessObjective_flat_reference`).
* **One treated group, any reference, any `H`** (`excess_names_treated_iff`). The target gives `O`
  new replies and moves the reply law of every other group by the same amount `shift`. With three or
  more groups, every solution names `O` exactly when some `Λ ∈ H` sees the treatment. What `Λ` sees
  is the total variation between the target's law of `O` and its reference law moved by `shift`. No
  member of `H` has to be one-to-one.
* **The margin** (`excessMargin_treated`). It is `1 - L` times the largest amount that `H` sees,
  with `L` the largest share of `O` in the rest of another group.
* **Samples** (`excess_search_outside_le`). Every round draws one reply of the target and one reply
  of the reference for every prompt. With a margin `γ`, some solution for the estimated laws names a
  wrong group with probability at most `N L 2^m exp(-n γ² / 8)`. The exponent is half that of
  `shared_search_outside_le`, because the replies of the reference are random too.

## Main declarations

* `excessObjective`, `excessObjective_eq`, `excessObjective_flat_reference`,
  `excessObjective_eq_of_sameDistinctions`.
* `IsExcessOptimum`, `HasExcessMargin`, `IsExcessOptimum.mem_names_of_margin`.
* `excessObjective_treated`, `excessObjective_untreated`, `excess_names_treated_iff`,
  `excessMargin_treated`.
* `excess_search_outside_le`, `excessLaws_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open Consistency (HasMargin IsBest empiricalLaw roundProb)
open UniformDiscovery (probOf_mono replyPoolLaw replyPoolLaw_isProbabilityVector viewTV
  viewTV_score)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {K : ℕ}

/-! ### The excess objective -/

/-- The **excess objective** of the choice `c = (G, U)` under `Λ`, for the group laws `pT` of the
target and `pB` of the reference. It is half the summed absolute values of the excess
`(β^T_U - β^T_¬U) - (β^B_U - β^B_¬U)` of the behavior laws (`excessObjective_eq`). We write it as a
total variation, with the two terms of each sign added up. -/
noncomputable def excessObjective (w : Finset X → ℝ) (pT pB : Finset X → Y → ℝ)
    (c : Grouping X × Finset X) (Λ : Characterization Y K) : ℝ :=
  discoveryObjective lawTV (pT c.2 + restLaw w pB c.1 c.2) (restLaw w pT c.1 c.2 + pB c.2) Λ

/-- The excess objective, spelled out over the score vectors of `Λ`. -/
theorem excessObjective_eq (w : Finset X → ℝ) (pT pB : Finset X → Y → ℝ)
    (c : Grouping X × Finset X) (Λ : Characterization Y K) :
    excessObjective w pT pB c Λ = (1 / 2) * ∑ z ∈ univ.image Λ.score,
      |(behaviorLaw Λ (pT c.2) z - behaviorLaw Λ (restLaw w pT c.1 c.2) z) -
        (behaviorLaw Λ (pB c.2) z - behaviorLaw Λ (restLaw w pB c.1 c.2) z)| := by
  rw [excessObjective, discoveryObjective, lawTV_behaviorLaw]
  congr 1
  refine sum_congr rfl fun z _ => congrArg _ ?_
  simp only [behaviorLaw, Pi.add_apply, sum_add_distrib]
  ring

/-- **With a reference that treats all groups alike, the excess objective is Eq. 1.** -/
theorem excessObjective_flat_reference {w : Finset X → ℝ} {G : Grouping X}
    (hw : ∀ V ∈ G.parts, 0 < w V) (pT : Finset X → Y → ℝ) (q : Y → ℝ) (U : Finset X)
    (Λ : Characterization Y K) :
    excessObjective w pT (fun _ => q) (G, U) Λ = jointObjective lawTV w pT (G, U) Λ := by
  have rest : restLaw w (fun _ => q) G U = q := by
    funext y
    rw [restLaw_apply, ← sum_mul, mul_div_cancel_left₀ _ (restWeight_pos hw U).ne']
  have same := lawTV_behaviorLaw_smul Λ (r := 1) (p := pT U + q) (q := restLaw w pT G U + q)
    (p' := pT U) (q' := restLaw w pT G U) fun y => by simp only [Pi.add_apply]; ring
  rw [excessObjective, rest, jointObjective, discoveryObjective, discoveryObjective, same, abs_one,
    one_mul]

/-- The excess objective depends only on which replies `Λ` tells apart. -/
theorem excessObjective_eq_of_sameDistinctions (w : Finset X → ℝ) (pT pB : Finset X → Y → ℝ)
    (c : Grouping X × Finset X) {Λ Λ' : Characterization Y K} (same : SameDistinctions Λ Λ') :
    excessObjective w pT pB c Λ' = excessObjective w pT pB c Λ :=
  lawTV_eq_of_sameDistinctions same _ _

/-- `(c, Λ)` is a **solution of Eq. 1 with a reference**: no allowed choice and no `Λ' ∈ H` has a
larger excess objective. -/
def IsExcessOptimum (w : Finset X → ℝ) (pT pB : Finset X → Y → ℝ) (𝒢 : Set (Grouping X))
    (H : Set (Characterization Y K)) (c : Grouping X × Finset X) (Λ : Characterization Y K) :
    Prop :=
  (c ∈ groupChoices 𝒢 ∧ Λ ∈ H) ∧ ∀ c' ∈ groupChoices 𝒢, ∀ Λ' ∈ H,
    excessObjective w pT pB c' Λ' ≤ excessObjective w pT pB c Λ

/-- The pair `(c₀, Λ₀)` has **excess margin** `γ`: a choice that names a group outside `names` has
an excess objective at least `γ` below that of `(c₀, Λ₀)`, under every `Λ ∈ H`. -/
def HasExcessMargin (w : Finset X → ℝ) (pT pB : Finset X → Y → ℝ) (𝒢 : Set (Grouping X))
    (H : Set (Characterization Y K)) (names : Set (Finset X)) (c₀ : Grouping X × Finset X)
    (Λ₀ : Characterization Y K) (γ : ℝ) : Prop :=
  ∀ c ∈ groupChoices 𝒢, c.2 ∉ names → ∀ Λ ∈ H,
    excessObjective w pT pB c Λ + γ ≤ excessObjective w pT pB c₀ Λ₀

/-- With a positive excess margin every solution names a group in `names`. -/
theorem IsExcessOptimum.mem_names_of_margin {w : Finset X → ℝ} {pT pB : Finset X → Y → ℝ}
    {𝒢 : Set (Grouping X)} {H : Set (Characterization Y K)} {names : Set (Finset X)}
    {c₀ c : Grouping X × Finset X} {Λ₀ Λ : Characterization Y K} {γ : ℝ} (hγ : 0 < γ)
    (hc₀ : c₀ ∈ groupChoices 𝒢) (hΛ₀ : Λ₀ ∈ H)
    (margin : HasExcessMargin w pT pB 𝒢 H names c₀ Λ₀ γ)
    (opt : IsExcessOptimum w pT pB 𝒢 H c Λ) : c.2 ∈ names := by
  by_contra outside
  linarith [margin c opt.1.1 outside Λ opt.1.2, opt.2 c₀ hc₀ Λ₀ hΛ₀]

/-! ### One treated group and any reference -/

section Treated

variable {w : Finset X → ℝ} {pT pB : Finset X → Y → ℝ} {G : Grouping X} {O U : Finset X}
  {shift : Y → ℝ} {H : Set (Characterization Y K)}

omit [Fintype Y] in
/-- The rest of the treated group moves by the common shift. -/
theorem restLaw_treated (hw : ∀ V ∈ G.parts, 0 < w V)
    (untreated : ∀ V ∈ G.parts, V ≠ O → pT V = pB V + shift) (y : Y) :
    restLaw w pT G O y = restLaw w pB G O y + shift y := by
  have total := (restWeight_pos hw O).ne'
  have each : ∀ V ∈ G.parts.erase O, w V * pT V y = w V * pB V y + w V * shift y := fun V hV => by
    rw [untreated V (mem_of_mem_erase hV) (ne_of_mem_erase hV), Pi.add_apply, mul_add]
  rw [restLaw_apply, restLaw_apply, sum_congr rfl each, sum_add_distrib, ← sum_mul]
  field_simp

omit [Fintype Y] in
/-- The rest of an untreated group moves by the common shift, plus the share of `O` times the
treatment. -/
theorem restLaw_untreated (hw : ∀ V ∈ G.parts, 0 < w V) (hO : O ∈ G.parts)
    (untreated : ∀ V ∈ G.parts, V ≠ O → pT V = pB V + shift) (ne : U ≠ O) (y : Y) :
    restLaw w pT G U y = restLaw w pB G U y + shift y +
      w O / (∑ V ∈ G.parts.erase U, w V) * (pT O y - (pB O y + shift y)) := by
  have total := (restWeight_pos hw U).ne'
  have mem : O ∈ G.parts.erase U := mem_erase.2 ⟨ne.symm, hO⟩
  have each : ∀ V ∈ G.parts.erase U, w V * pT V y = w V * pB V y + w V * shift y +
      if V = O then w O * (pT O y - (pB O y + shift y)) else 0 := fun V hV => by
    split_ifs with h
    · rw [h]
      ring
    · rw [untreated V (mem_of_mem_erase hV) h, Pi.add_apply]
      ring
  rw [restLaw_apply, restLaw_apply, sum_congr rfl each, sum_add_distrib, sum_add_distrib, ← sum_mul,
    sum_ite_eq', ite_eq_left mem]
  field_simp

/-- **The treated group shows the whole treatment that `Λ` sees**, whatever the reference is. -/
theorem excessObjective_treated (hw : ∀ V ∈ G.parts, 0 < w V)
    (untreated : ∀ V ∈ G.parts, V ≠ O → pT V = pB V + shift) (Λ : Characterization Y K) :
    excessObjective w pT pB (G, O) Λ =
      lawTV (behaviorLaw Λ (pT O)) (behaviorLaw Λ (pB O + shift)) := by
  rw [excessObjective, discoveryObjective, ← one_mul (lawTV (behaviorLaw Λ (pT O)) _), ← abs_one]
  refine lawTV_behaviorLaw_smul Λ fun y => ?_
  simp only [Pi.add_apply, restLaw_treated hw untreated y]
  ring

/-- **An untreated group shows a share of it**: the treated group's share of the weight of its
rest. -/
theorem excessObjective_untreated (hw : ∀ V ∈ G.parts, 0 < w V) (hO : O ∈ G.parts)
    (untreated : ∀ V ∈ G.parts, V ≠ O → pT V = pB V + shift) (hU : U ∈ G.parts) (ne : U ≠ O)
    (Λ : Characterization Y K) :
    excessObjective w pT pB (G, U) Λ = w O / (∑ V ∈ G.parts.erase U, w V) *
      lawTV (behaviorLaw Λ (pT O)) (behaviorLaw Λ (pB O + shift)) := by
  have share : 0 ≤ w O / ∑ V ∈ G.parts.erase U, w V :=
    (div_pos (hw O hO) (restWeight_pos hw U)).le
  rw [excessObjective, discoveryObjective, ← abs_of_nonneg share, ← abs_neg]
  refine lawTV_behaviorLaw_smul Λ fun y => ?_
  simp only [Pi.add_apply, restLaw_untreated hw hO untreated ne y, untreated U hU ne]
  ring

/-- **Identification with a reference model.** Fix a grouping with three or more groups of positive
weight. The reference `pB` is arbitrary. The target moves the reply law of every group except `O` by
the same amount `shift`, and gives `O` any law. Let `H` be any nonempty set of characterizations.
Then every solution of Eq. 1 with the reference names `O` if and only if some `Λ ∈ H` tells the
target's law of `O` from its reference law moved by `shift`. -/
theorem excess_names_treated_iff (hw : ∀ V ∈ G.parts, 0 < w V) (three : 3 ≤ G.parts.card)
    (hO : O ∈ G.parts) (untreated : ∀ V ∈ G.parts, V ≠ O → pT V = pB V + shift)
    (hH : H.Nonempty) :
    (∀ c Λ, IsExcessOptimum w pT pB {G} H c Λ → c = (G, O)) ↔
      ∃ Λ ∈ H, lawTV (behaviorLaw Λ (pT O)) (behaviorLaw Λ (pB O + shift)) ≠ 0 := by
  obtain ⟨V₀, hV₀⟩ := G.erase_nonempty O
  have key := best_iff_of_shares (S := {U | U ∈ G.parts}) hO
    ⟨V₀, mem_of_mem_erase hV₀, ne_of_mem_erase hV₀⟩ hH
    (f := fun U Λ => excessObjective w pT pB (G, U) Λ)
    (fun Λ => lawTV_behaviorLaw_nonneg Λ (pT O) (pB O + shift))
    (fun Λ => excessObjective_treated hw untreated Λ)
    (fun U hU ne Λ => excessObjective_untreated hw hO untreated hU ne Λ)
    fun U hU ne => oddShare_lt_one hw three hO hU ne
  rw [← key]
  constructor
  · intro named U hU Λ hΛ best
    refine congrArg Prod.snd (named (G, U) Λ ⟨⟨⟨rfl, hU⟩, hΛ⟩, ?_⟩)
    rintro ⟨G', V⟩ ⟨rfl, hV⟩ Λ' hΛ'
    exact best V hV Λ' hΛ'
  · rintro named ⟨G', U⟩ Λ ⟨⟨⟨rfl, hU⟩, hΛ⟩, best⟩
    rw [named U hU Λ hΛ fun V hV Λ' hΛ' => best (G', V) ⟨rfl, hV⟩ Λ' hΛ']

/-- **The excess margin of the treated group.** Let `Λ₀` see the most of the treatment in `H`, and
let `O` hold at most the share `L` of the rest of every other group. The margin is `1 - L` times
what `Λ₀` sees. For `N` groups of equal weight `1 - L` is `(N - 2) / (N - 1)`. -/
theorem excessMargin_treated (hw : ∀ V ∈ G.parts, 0 < w V) (hO : O ∈ G.parts)
    (untreated : ∀ V ∈ G.parts, V ≠ O → pT V = pB V + shift) {L : ℝ}
    (shares : ∀ U ∈ G.parts, U ≠ O → w O / (∑ V ∈ G.parts.erase U, w V) ≤ L)
    {Λ₀ : Characterization Y K}
    (most : ∀ Λ ∈ H, lawTV (behaviorLaw Λ (pT O)) (behaviorLaw Λ (pB O + shift)) ≤
      lawTV (behaviorLaw Λ₀ (pT O)) (behaviorLaw Λ₀ (pB O + shift))) :
    HasExcessMargin w pT pB {G} H {O} (G, O) Λ₀
      ((1 - L) * lawTV (behaviorLaw Λ₀ (pT O)) (behaviorLaw Λ₀ (pB O + shift))) := by
  rintro ⟨G', U⟩ ⟨rfl, hU⟩ outside Λ hΛ
  have ne : U ≠ O := outside
  rw [excessObjective_untreated hw hO untreated hU ne, excessObjective_treated hw untreated]
  have share : 0 ≤ w O / ∑ V ∈ G'.parts.erase U, w V :=
    (div_pos (hw O hO) (restWeight_pos hw U)).le
  have first := mul_le_mul_of_nonneg_left (most Λ hΛ) share
  have second := mul_le_mul_of_nonneg_right (shares U hU ne)
    (lawTV_behaviorLaw_nonneg Λ₀ (pT O) (pB O + shift))
  linarith

end Treated

/-! ### The search on samples of both models -/

section Sampled

variable {w : Finset X → ℝ} {μ : X → ℝ} {𝒢 : Set (Grouping X)} {H : Set (Characterization Y K)}

/-- The **weights of a choice on the prompts of both models**. The target's prompts have the weights
of `choiceWeight` and the reference's prompts have the opposite weights. -/
noncomputable def pairedWeight (w : Finset X → ℝ) (μ : X → ℝ) (c : Grouping X × Finset X)
    (b : X × Bool) : ℝ :=
  if b.2 then choiceWeight w μ c b.1 else -choiceWeight w μ c b.1

omit [Fintype Y] in
/-- The weights of a choice sum to zero over the prompts of both models. -/
theorem sum_pairedWeight (w : Finset X → ℝ) (μ : X → ℝ) (c : Grouping X × Finset X) :
    ∑ b, pairedWeight w μ c b = 0 := by
  simp [pairedWeight, Fintype.sum_prod_type]

/-- The squares of these weights sum to at most four, twice the bound for one model. -/
theorem sum_pairedWeight_sq_le {c : Grouping X × Finset X} (hw : ∀ V ∈ c.1.parts, 0 < w V)
    (hμ : ∀ x, 0 < μ x) (hc : c.2 ∈ c.1.parts) : ∑ b, pairedWeight w μ c b ^ 2 ≤ 4 := by
  have half := sum_choiceWeight_sq_le hw hμ hc
  have both : ∑ b, pairedWeight w μ c b ^ 2 = 2 * ∑ x, choiceWeight w μ c x ^ 2 := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool]
    simp only [pairedWeight, ite_true, Bool.false_eq_true, ite_false, neg_sq]
    ring
  linarith

/-- **The excess objective is the size of a contrast** of the prompt laws of both models. Here
`llm (x, true)` is the target's reply law at the prompt `x`, and `llm (x, false)` the reference's.
-/
theorem excessObjective_eq_contrastTV (llm : X × Bool → Y → ℝ) {c : Grouping X × Finset X}
    (hc : c.2 ∈ c.1.parts) (Λ : Characterization Y K) :
    excessObjective w (groupLaw μ fun x => llm (x, true)) (groupLaw μ fun x => llm (x, false)) c Λ =
      contrastTV Λ (pairedWeight w μ c) llm := by
  have split : ∀ y, contrastLaw (pairedWeight w μ c) llm y =
      contrastLaw (choiceWeight w μ c) (fun x => llm (x, true)) y -
        contrastLaw (choiceWeight w μ c) (fun x => llm (x, false)) y := fun y => by
    simp only [contrastLaw, pairedWeight, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
      Bool.false_eq_true, ite_false, neg_mul, sum_add_distrib, sum_neg_distrib, sub_eq_add_neg]
  rw [excessObjective, discoveryObjective, ← viewTV_score, contrastTV, viewTV, viewTV]
  congr 1
  refine sum_congr rfl fun z _ => congrArg _ (sum_congr rfl fun y _ => ?_)
  rw [split, contrastLaw_choiceWeight _ hc, contrastLaw_choiceWeight _ hc, Pi.zero_apply,
    Pi.add_apply, Pi.add_apply]
  ring

variable [DecidableEq Y]

/-- The **estimated prompt laws of one model**. A round holds one reply of the target (`true`) and
one of the reference (`false`) for every prompt. -/
noncomputable def pairedLaws {n : ℕ} (zs : Fin n → X × Bool → Y) (model : Bool) (x : X) : Y → ℝ :=
  empiricalLaw (fun z => z (x, model)) zs

/-- The estimated prompt laws are the empirical laws of the pool of replies. So the estimated excess
objective is the size of a contrast of these empirical laws. -/
theorem excessObjective_pairedLaws {n : ℕ} (ω : (X × Bool) × Fin n → Y)
    {c : Grouping X × Finset X} (hc : c.2 ∈ c.1.parts) (Λ : Characterization Y K) :
    excessObjective w (groupLaw μ (pairedLaws (fun k b => ω (b, k)) true))
        (groupLaw μ (pairedLaws (fun k b => ω (b, k)) false)) c Λ =
      contrastTV Λ (pairedWeight w μ c) (UniformDiscovery.empiricalLaw ω) :=
  excessObjective_eq_contrastTV (UniformDiscovery.empiricalLaw ω) hc Λ

/-- **The error of the search with a reference, at every `n`.** Every round draws one reply of the
target and one of the reference for every prompt, all independent. Let `(c₀, Λ₀)` have the excess
margin `γ ≥ 0`, and let every member of `H` give at most `m` score vectors. After `n` rounds some
solution for the estimated laws names a group outside `names` with probability at most
`N L 2^m exp(-n γ² / 8)`. Here `N` is the number of choices `(G, U)` and `L` is the number of splits
that `H` makes. -/
theorem excess_search_outside_le (hw : ∀ U, U.Nonempty → 0 < w U) (hμ : ∀ x, 0 < μ x)
    {llm : X × Bool → Y → ℝ} (hllm : ∀ b, IsProbabilityVector (llm b)) {names : Set (Finset X)}
    {c₀ : Grouping X × Finset X} (hc₀ : c₀ ∈ groupChoices 𝒢) {Λ₀ : Characterization Y K}
    (mem : Λ₀ ∈ H) {m : ℕ} (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) {γ : ℝ} (hγ : 0 ≤ γ)
    (margin : HasExcessMargin w (groupLaw μ fun x => llm (x, true))
      (groupLaw μ fun x => llm (x, false)) 𝒢 H names c₀ Λ₀ γ) (n : ℕ) :
    roundProb (cellLaw llm) n (fun zs => ∃ c Λ, c.2 ∉ names ∧
        IsExcessOptimum w (groupLaw μ (pairedLaws zs true)) (groupLaw μ (pairedLaws zs false))
          𝒢 H c Λ) ≤
      Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ m *
        Real.exp (-(n * (γ ^ 2 / 8))) := by
  classical
  have positive : ∀ G : Grouping X, ∀ V ∈ G.parts, 0 < w V := fun G V hV =>
    hw V (G.nonempty_of_mem_parts hV)
  obtain ⟨s₀, same₀⟩ := exists_splitMember mem
  have contrastMargin : HasMargin (fun e : groupChoices 𝒢 × replySplits H =>
      contrastTV (splitMember e.2) (pairedWeight w μ e.1.val) llm) {e | e.1.val.2 ∈ names} γ := by
    refine ⟨(⟨c₀, hc₀⟩, s₀), fun e outside => ?_⟩
    have lead := margin _ e.1.property outside _ (splitMember_mem e.2)
    rw [← excessObjective_eq_of_sameDistinctions w _ _ c₀ same₀] at lead
    rwa [excessObjective_eq_contrastTV llm e.1.property.2, excessObjective_eq_contrastTV llm hc₀.2]
      at lead
  have bound := contrast_search_outside_le (F := groupChoices 𝒢 × replySplits H) hllm
    (fun e => pairedWeight w μ e.1.val) (fun e => splitMember e.2)
    (fun e => sum_pairedWeight w μ e.1.val) (κ := 4) four_pos
    (fun e => sum_pairedWeight_sq_le (positive e.1.val.1) hμ e.1.property.2)
    (fun e => scores _ (splitMember_mem e.2)) (S := {e | e.1.val.2 ∈ names}) hγ contrastMargin n
  rw [Fintype.card_prod, Nat.cast_mul, show (2 : ℝ) * 4 = 8 by norm_num] at bound
  refine le_trans ?_ bound
  rw [roundProb_cellLaw]
  refine probOf_mono (replyPoolLaw_isProbabilityVector hllm n).1 ?_
  rintro ω ⟨c, Λ, outside, opt⟩
  obtain ⟨s, same⟩ := exists_splitMember opt.1.2
  refine ⟨(⟨c, opt.1.1⟩, s), outside, fun e => ?_⟩
  have best := (opt.2 _ e.1.property _ (splitMember_mem e.2)).trans
    (excessObjective_eq_of_sameDistinctions w _ _ c same).ge
  rw [excessObjective_pairedLaws ω e.1.property.2, excessObjective_pairedLaws ω opt.1.1.2] at best
  exact best

end Sampled

/-- **Sanity check: the reference repairs a wrong name.** Take the example of
`treating_one_group_makes_another_best`. Three groups of equal weight already differ in the
reference, and only group `2` is treated. The set `H` holds one yes/no question, whether the reply
is the first one.

* Every solution of Eq. 1 on the target alone names the untreated group `1`.
* Every solution of Eq. 1 with the reference names the treated group `2`.
* After `n` rounds of one reply per prompt and model, some solution for the estimated laws names
  another group with probability at most `12 exp(-n / 32)`. -/
theorem excessLaws_nondegenerate :
    let G := finestGrouping (X := Fin 3) (by simp)
    let H : Set (Characterization (Fin 2) 1) := {indicatorAxis 0}
    let llm : Fin 3 × Bool → Fin 2 → ℝ := fun b =>
      if b.2 then displacedTarget b.1 else displacedReference b.1
    (∀ c Λ, IsJointOptimum lawTV (fun _ => 1) (groupLaw (fun _ => 1) displacedTarget) {G} H c Λ →
        c = (G, {1})) ∧
      (∀ c Λ, IsExcessOptimum (fun _ => 1) (groupLaw (fun _ => 1) displacedTarget)
        (groupLaw (fun _ => 1) displacedReference) {G} H c Λ → c = (G, {2})) ∧
      ∀ n, roundProb (cellLaw llm) n (fun zs => ∃ c Λ, c.2 ∉ ({{2}} : Set (Finset (Fin 3))) ∧
          IsExcessOptimum (fun _ => 1) (groupLaw (fun _ => 1) (pairedLaws zs true))
            (groupLaw (fun _ => 1) (pairedLaws zs false)) {G} H c Λ) ≤
        12 * Real.exp (-(n / 32)) := by
  intro G H llm
  have positive : ∀ V ∈ G.parts, (0 : ℝ) < (fun _ => 1) V := fun _ _ => one_pos
  have mem : ∀ x : Fin 3, {x} ∈ G.parts := fun x => mem_finestGrouping.2 ⟨x, rfl⟩
  have card : G.parts.card = 3 := Finpartition.card_bot (univ : Finset (Fin 3))
  have sees : lawTV (behaviorLaw (indicatorAxis 0) ![1, 0])
      (behaviorLaw (indicatorAxis 0) (![0, 1] : Fin 2 → ℝ)) = 1 := by
    rw [lawTV_indicatorAxis 0 (by norm_num [Fin.sum_univ_two])]
    norm_num
  -- The target gives group `1` the second reply and the others the first.
  have odd : ∀ V ∈ G.parts, groupLaw (fun _ => 1) displacedTarget V =
      oddGroupLaws {1} ![0, 1] ![1, 0] V := fun V hV => by
    obtain ⟨x, rfl⟩ := mem_finestGrouping.1 hV
    simp only [groupLaw_singleton, displacedTarget, oddGroupLaws, singleton_inj]
  -- Only group `2` changes, from the second reply to the first.
  have untreated : ∀ V ∈ G.parts, V ≠ {2} → groupLaw (fun _ => 1) displacedTarget V =
      groupLaw (fun _ => 1) displacedReference V + 0 := fun V hV ne => by
    obtain ⟨x, rfl⟩ := mem_finestGrouping.1 hV
    rw [add_zero, groupLaw_singleton, groupLaw_singleton]
    fin_cases x
    exacts [rfl, rfl, absurd rfl ne]
  have seesTreatment : lawTV (behaviorLaw (indicatorAxis 0)
      (groupLaw (fun _ => 1) displacedTarget {2})) (behaviorLaw (indicatorAxis 0)
        (groupLaw (fun _ => 1) displacedReference {2} + 0)) = 1 := by
    rw [add_zero, groupLaw_singleton, groupLaw_singleton]
    exact sees
  refine ⟨fun c Λ opt => ?_, (excess_names_treated_iff positive card.ge (mem 2) untreated
    ⟨_, rfl⟩).2 ⟨_, rfl, by rw [seesTreatment]; exact one_ne_zero⟩, fun n => ?_⟩
  · refine (names_odd_group_iff positive card.ge (mem 1) ⟨_, rfl⟩).2 ⟨_, rfl, ?_⟩ c Λ
      ((isJointOptimum_congr odd c Λ).1 opt)
    rw [lawTV_indicatorAxis 0 (by norm_num [Fin.sum_univ_two])]
    norm_num
  · have margin := excessMargin_treated (H := H) (L := 1 / 2) positive (mem 2) untreated
      (fun U hU _ => by
        rw [sum_const, card_erase_of_mem hU, card]
        norm_num) (Λ₀ := indicatorAxis 0) fun Λ hΛ => by rw [Set.mem_singleton_iff.1 hΛ]
    rw [seesTreatment] at margin
    have rows : ∀ b, IsProbabilityVector (llm b) := fun b => by
      refine ⟨fun y => ?_, ?_⟩ <;> simp only [llm, displacedTarget, displacedReference] <;>
        split_ifs
      any_goals (fin_cases y <;> norm_num)
      all_goals norm_num [Fin.sum_univ_two]
    have bound := excess_search_outside_le (𝒢 := {G}) (H := H) (w := fun _ => 1) (μ := fun _ => 1)
      (llm := llm) (fun _ _ => one_pos) (fun _ => one_pos) rows (c₀ := (G, {2})) ⟨rfl, mem 2⟩ rfl
      (m := 2 ^ 1) (fun Λ hΛ => UniformDiscovery.card_scoreVectors_le Λ fun y j => by
        rw [Set.mem_singleton_iff.1 hΛ]
        by_cases h : y = 0 <;> simp [indicatorAxis, h]) (by norm_num) margin n
    have three : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
    rw [card_groupChoices_finest, card_replySplits_singleton, three] at bound
    refine bound.trans_eq ?_
    norm_num
    ring_nf

end LeanInterp.DifferentialTreatment
