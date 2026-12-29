import LeanInterp.DifferentialTreatment.JointDiscoveryAnyFamily
import LeanInterp.DifferentialTreatment.JointDiscoverySharedSample

/-!
# An error bound for one shared sample (CDT paper, Section 3, Eq. 1, our addition)

`JointDiscoverySharedSample.lean` shows that the search on one shared sample is consistent. Every
round draws one reply for every prompt, and every group, rest and grouping uses the same replies.
Here we bound the error at a fixed number `n` of rounds.

* **The joint objective is a contrast** (`jointObjective_eq_contrastTV`). A **contrast** adds up the
  prompt laws with weights that sum to zero. For a choice `(G, U)` the prompts of `U` have positive
  weights that sum to one, and the other prompts have negative weights that sum to minus one.
* **Deviation of one contrast** (`contrastTV_tail`). Let the squared weights sum to at most `κ`, and
  let `Λ` give at most `m` score vectors. The estimate misses the true value by `s` or more with
  probability at most `2^m exp(-2 n s² / κ)`. The prompts are the independent units here, so it does
  not matter that groups share replies.
* **The error of the search** (`shared_search_outside_le`). For a choice `(G, U)` we always have
  `κ ≤ 2`. With joint margin `γ` some solution for the estimated laws names a wrong group with
  probability at most `N L 2^m exp(-n γ² / 4)`. Here `N` counts the choices `(G, U)` and `L` counts
  the splits of the replies that `H` makes. The exponent is twice that of
  `joint_search_outside_le`, which draws fresh replies for each group and each rest.

The sampling model has one reply per prompt and round, with a fixed list of prompts. An audit that
asks each prompt `n` times fits it.

The proof is Hoeffding's inequality (Hoeffding 1963) for each yes/no question about the scores, and
a union bound over the questions, the choices and the splits.

## Main declarations

* `contrastLaw`, `contrastTV`, `contrastTV_tail`, `contrast_search_outside_le`.
* `roundProb_cellLaw`: rounds of one reply per prompt are the reply pool of
  `UniformDiscoverySampling.lean`.
* `choiceWeight`, `jointObjective_eq_contrastTV`, `sum_choiceWeight_sq_le`.
* `shared_search_outside_le`, `sharedRate_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open Consistency (HasMargin IsBest mem_of_isBest_of_close roundProb roundProb_mono)
open UniformDiscovery (exists_viewTV_eq_gap gap_le_viewTV probOf_le_sum probOf_mono probOf_le_one
  replyPoolLaw replyPoolLaw_isProbabilityVector viewScore viewScore_mem viewScore_sdiff viewTV
  viewTV_score weightedRate weightedRate_flip_sub weightedRate_upper_tail)

/-! ### Contrasts of reply laws -/

section Contrast

variable {B Y : Type*} [Fintype B] {K : ℕ}

/-- The **contrast** of the reply laws `law b` with weights `v b`: their weighted sum. In use the
weights sum to zero, so the contrast has total mass zero. -/
def contrastLaw (v : B → ℝ) (law : B → Y → ℝ) (y : Y) : ℝ := ∑ b, v b * law b y

variable [Fintype Y]

/-- The **size of a contrast as `Λ` sees it**: half the summed absolute masses that the contrast
puts on the score vectors. For the contrast of a group and its rest it is the joint objective. -/
noncomputable def contrastTV (Λ : Characterization Y K) (v : B → ℝ) (law : B → Y → ℝ) : ℝ :=
  viewTV Λ.score (contrastLaw v law) 0

/-- The mean of a score under a contrast is a weighted rate. -/
theorem testMean_contrastLaw (v : B → ℝ) (law : B → Y → ℝ) (g : Y → ℝ) :
    testMean (contrastLaw v law) g = weightedRate v g law := by
  simp only [testMean, contrastLaw, weightedRate, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun y _ => by ring

/-- With weights that sum to zero, a contrast of probability vectors has total mass zero. -/
theorem sum_contrastLaw {v : B → ℝ} (balanced : ∑ b, v b = 0) {law : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) :
    ∑ y, contrastLaw v law y = ∑ _y : Y, (0 : ℝ) := by
  simp only [contrastLaw]
  rw [sum_comm]
  simp only [← mul_sum, (hlaw _).2, mul_one, balanced, sum_const_zero]

/-- **A deviation of the contrast shows on some yes/no question.** If the sizes of a contrast under
two families of laws differ by `s` or more, some question about the scores has a weighted rate that
is larger by `s` or more under the second family. -/
theorem exists_question_of_contrastTV_far (Λ : Characterization Y K) {v : B → ℝ}
    (balanced : ∑ b, v b = 0) {law law' : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b))
    (hlaw' : ∀ b, IsProbabilityVector (law' b)) {s : ℝ}
    (far : s ≤ |contrastTV Λ v law' - contrastTV Λ v law|) :
    ∃ A ∈ (univ.image Λ.score).powerset,
      s ≤ weightedRate v (viewScore Λ.score A) law' - weightedRate v (viewScore Λ.score A) law := by
  have mass := sum_contrastLaw balanced hlaw
  have mass' := sum_contrastLaw balanced hlaw'
  have zero : ∀ g : Y → ℝ, testMean (0 : Y → ℝ) g = 0 := fun g => by simp [testMean]
  have below : ∀ (P : B → Y → ℝ), ∑ y, contrastLaw v P y = ∑ _y : Y, (0 : ℝ) → ∀ A,
      weightedRate v (viewScore Λ.score A) P ≤ contrastTV Λ v P := fun P m A => by
    have := gap_le_viewTV Λ.score (q := 0) m A
    rwa [zero, sub_zero, testMean_contrastLaw] at this
  have reach : ∀ (P : B → Y → ℝ), ∑ y, contrastLaw v P y = ∑ _y : Y, (0 : ℝ) →
      ∃ A ⊆ univ.image Λ.score, contrastTV Λ v P = weightedRate v (viewScore Λ.score A) P :=
    fun P m => by
      obtain ⟨A, hA, attained⟩ := exists_viewTV_eq_gap Λ.score (q := 0) m
      exact ⟨A, hA, by rwa [zero, sub_zero, testMean_contrastLaw] at attained⟩
  rcases le_abs.1 far with up | down
  · -- The best question for the second family.
    obtain ⟨A, hA, attained⟩ := reach law' mass'
    exact ⟨A, mem_powerset.2 hA, up.trans (sub_le_sub attained.le (below law mass A))⟩
  · -- The flipped best question for the first family.
    obtain ⟨A, -, attained⟩ := reach law mass
    refine ⟨univ.image Λ.score \ A, mem_powerset.2 sdiff_subset, ?_⟩
    rw [viewScore_sdiff, weightedRate_flip_sub v _ hlaw hlaw', neg_sub]
    rw [neg_sub] at down
    exact down.trans (sub_le_sub attained.le (below law' mass' A))

variable [DecidableEq B] [DecidableEq Y]

/-- **Deviation of one contrast.** Sample `n ≥ 1` replies from every law. Let the weights sum to
zero and their squares to at most `κ`. The size of the contrast of the empirical laws misses the
true size by `s ≥ 0` or more with probability at most `2^m exp(-2 n s² / κ)`, where `m` is the
number of score vectors of `Λ`. -/
theorem contrastTV_tail {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ}
    (hn : 0 < n) (Λ : Characterization Y K) {v : B → ℝ} (balanced : ∑ b, v b = 0) {κ : ℝ}
    (hv : ∑ b, v b ^ 2 ≤ κ) {s : ℝ} (hs : 0 ≤ s) :
    probOf (replyPoolLaw law n)
      (fun ω => s ≤ |contrastTV Λ v (UniformDiscovery.empiricalLaw ω) - contrastTV Λ v law|) ≤
        2 ^ #(univ.image Λ.score) * Real.exp (-2 * n * s ^ 2 / κ) := by
  refine (probOf_le_sum (replyPoolLaw_isProbabilityVector hlaw n).1 _ (fun A ω =>
    s ≤ weightedRate v (viewScore Λ.score A) (UniformDiscovery.empiricalLaw ω) -
      weightedRate v (viewScore Λ.score A) law) fun ω far =>
        exists_question_of_contrastTV_far Λ balanced hlaw
          (UniformDiscovery.empiricalLaw_isProbabilityVector hn ω) far).trans
    ((sum_le_sum fun A _ =>
      weightedRate_upper_tail hlaw hn v (viewScore_mem Λ.score A) hv hs).trans_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **The error of a search over contrasts.** Finitely many candidates each have a contrast and a
characterization. Every contrast has weights that sum to zero, with squares that sum to at most
`κ > 0`, and every characterization gives at most `m` score vectors. Suppose the candidates in `S`
have margin `γ ≥ 0`. After `n` replies from every law, some best candidate for the empirical laws
lies outside `S` with probability at most `|F| 2^m exp(-n γ² / (2 κ))`. All candidates use the same
replies. -/
theorem contrast_search_outside_le {F : Type*} [Fintype F] {law : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) (v : F → B → ℝ) (Λ : F → Characterization Y K)
    (balanced : ∀ e, ∑ b, v e b = 0) {κ : ℝ} (hκ : 0 < κ) (hv : ∀ e, ∑ b, v e b ^ 2 ≤ κ) {m : ℕ}
    (scores : ∀ e, #(univ.image (Λ e).score) ≤ m) {S : Set F} {γ : ℝ} (hγ : 0 ≤ γ)
    (margin : HasMargin (fun e => contrastTV (Λ e) (v e) law) S γ) (n : ℕ)
    [DecidablePred fun ω : B × Fin n → Y => ∃ e, e ∉ S ∧
      IsBest (fun e' => contrastTV (Λ e') (v e') (UniformDiscovery.empiricalLaw ω)) e] :
    probOf (replyPoolLaw law n) (fun ω => ∃ e, e ∉ S ∧
        IsBest (fun e' => contrastTV (Λ e') (v e') (UniformDiscovery.empiricalLaw ω)) e) ≤
      Fintype.card F * 2 ^ m * Real.exp (-(n * (γ ^ 2 / (2 * κ)))) := by
  have pool := replyPoolLaw_isProbabilityVector hlaw n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- Without replies the bound is at least one, as soon as there is a candidate.
    obtain ⟨e₀, -⟩ := margin
    have : Nonempty F := ⟨e₀⟩
    have one : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
    have two : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    refine (probOf_le_one pool _).trans ?_
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le one two
  · refine (probOf_le_sum pool.1 univ (fun e ω => γ / 2 ≤
      |contrastTV (Λ e) (v e) (UniformDiscovery.empiricalLaw ω) - contrastTV (Λ e) (v e) law|)
        fun ω wrong => ?_).trans ((sum_le_card_nsmul _ _ (2 ^ m *
          Real.exp (-(n * (γ ^ 2 / (2 * κ))))) fun e _ => ?_).trans_eq ?_)
    · obtain ⟨e, outside, best⟩ := wrong
      by_contra none
      push Not at none
      exact outside (mem_of_isBest_of_close margin (fun e' => none e' (mem_univ e')) best)
    · refine (contrastTV_tail hlaw hn (Λ e) (balanced e) (hv e) (by linarith)).trans ?_
      have rate : -2 * (n : ℝ) * (γ / 2) ^ 2 / κ = -(n * (γ ^ 2 / (2 * κ))) := by
        field_simp
      rw [rate]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (scores e))
        (Real.exp_pos _).le
    · rw [card_univ, nsmul_eq_mul, mul_assoc]

omit [DecidableEq Y] in
/-- **Two descriptions of one sample.** Draw `n` rounds, each with one reply from every law. This is
the reply pool with `n` replies from every law. -/
theorem roundProb_cellLaw (law : B → Y → ℝ) (n : ℕ) (E : (Fin n → B → Y) → Prop)
    [DecidablePred fun ω : B × Fin n → Y => E fun k b => ω (b, k)] :
    roundProb (cellLaw law) n E =
      probOf (replyPoolLaw law n) fun ω => E fun k b => ω (b, k) := by
  classical
  let e : (B × Fin n → Y) ≃ (Fin n → B → Y) :=
    { toFun := fun ω k b => ω (b, k)
      invFun := fun zs x => zs x.2 x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Consistency.roundProb_eq_probOf, probOf, probOf, ← e.sum_comp]
  refine sum_congr rfl fun ω _ => ?_
  have weight : iidLaw (cellLaw law) n (e ω) = replyPoolLaw law n ω := by
    simp only [iidLaw, cellLaw, replyPoolLaw, e, Equiv.coe_fn_mk, Fintype.prod_prod_type]
    exact prod_comm
  rw [weight]
  congr 1
  by_cases happens : E (e ω)
  · rw [ite_eq_left happens, ite_eq_left (show E fun k b => ω (b, k) from happens)]
  · rw [ite_eq_right happens, ite_eq_right (show ¬ E fun k b => ω (b, k) from happens)]

end Contrast

/-! ### The joint objective as a contrast of prompt laws -/

section Choice

variable {X Y : Type*} [Fintype X] [DecidableEq X] {K : ℕ}

/-- The **prompt weights of a choice** `(G, U)`. A prompt of `U` gets its share of the mass of `U`.
A prompt of another group `V` gets minus the share of `V` in the rest times its own share of `V`. -/
noncomputable def choiceWeight (w : Finset X → ℝ) (μ : X → ℝ) (c : Grouping X × Finset X)
    (x : X) : ℝ :=
  if x ∈ c.2 then μ x / groupMass μ c.2
  else -(w (c.1.part x) / (∑ V ∈ c.1.parts.erase c.2, w V) * (μ x / groupMass μ (c.1.part x)))

variable {w : Finset X → ℝ} {μ : X → ℝ} {G : Grouping X} {U : Finset X}

/-- A sum over the prompts of the other groups, where the summand may use the prompt's group. -/
theorem sum_parts_erase_part (hU : U ∈ G.parts) (f : Finset X → X → ℝ) :
    ∑ V ∈ G.parts.erase U, ∑ x ∈ V, f V x = ∑ x ∈ Uᶜ, f (G.part x) x := by
  rw [← sum_parts_erase G hU fun x => f (G.part x) x]
  exact sum_congr rfl fun V hV => sum_congr rfl fun x hx => by
    rw [G.part_eq_of_mem (mem_of_mem_erase hV) hx]

/-- The contrast of a choice is the reply law of the group minus that of the rest. -/
theorem contrastLaw_choiceWeight (llm : X → Y → ℝ) (hU : U ∈ G.parts) (y : Y) :
    contrastLaw (choiceWeight w μ (G, U)) llm y =
      groupLaw μ llm U y - restLaw w (groupLaw μ llm) G U y := by
  have rest : restLaw w (groupLaw μ llm) G U y = ∑ V ∈ G.parts.erase U, ∑ x ∈ V,
      w V / (∑ V ∈ G.parts.erase U, w V) * (μ x / groupMass μ V) * llm x y := by
    rw [restLaw_apply, sum_div]
    refine sum_congr rfl fun V _ => ?_
    rw [groupLaw_apply, sum_div, mul_sum, sum_div]
    exact sum_congr rfl fun x _ => by ring
  rw [rest, sum_parts_erase_part hU fun V x =>
      w V / (∑ V ∈ G.parts.erase U, w V) * (μ x / groupMass μ V) * llm x y, contrastLaw,
    ← sum_add_sum_compl U, sub_eq_add_neg, ← sum_neg_distrib, groupLaw_apply, sum_div]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x hx => ?_) (sum_congr rfl fun x hx => ?_)
  · rw [choiceWeight, ite_eq_left hx]
    ring
  · rw [choiceWeight, ite_eq_right (mem_compl.1 hx)]
    ring

/-- **The joint objective is the size of a contrast of the prompt laws.** -/
theorem jointObjective_eq_contrastTV [Fintype Y] (llm : X → Y → ℝ) {c : Grouping X × Finset X}
    (hc : c.2 ∈ c.1.parts) (Λ : Characterization Y K) :
    jointObjective lawTV w (groupLaw μ llm) c Λ = contrastTV Λ (choiceWeight w μ c) llm := by
  rw [jointObjective, discoveryObjective, ← viewTV_score, contrastTV, viewTV, viewTV]
  simp only [Pi.zero_apply, sub_zero, contrastLaw_choiceWeight llm hc]

/-- The weights of the group sum to one, and those of the rest to minus one. -/
theorem sum_choiceWeight (hw : ∀ V ∈ G.parts, 0 < w V) (hμ : ∀ x, 0 < μ x) (hU : U ∈ G.parts) :
    ∑ x ∈ U, choiceWeight w μ (G, U) x = 1 ∧ ∑ x ∈ Uᶜ, choiceWeight w μ (G, U) x = -1 := by
  -- Read both sums off the contrast of the constant function one.
  have own : ∑ x ∈ U, choiceWeight w μ (G, U) x = 1 := by
    rw [sum_congr rfl fun x hx => by rw [choiceWeight, ite_eq_left hx], ← sum_div]
    exact div_self (groupMass_pos hμ (G.nonempty_of_mem_parts hU)).ne'
  refine ⟨own, ?_⟩
  have total := contrastLaw_choiceWeight (w := w) (μ := μ) (fun _ (_ : Unit) => (1 : ℝ)) hU ()
  have flat : ∀ V ∈ G.parts, groupLaw μ (fun _ (_ : Unit) => (1 : ℝ)) V () = 1 := fun V hV => by
    simp only [groupLaw_apply, mul_one]
    exact div_self (groupMass_pos hμ (G.nonempty_of_mem_parts hV)).ne'
  rw [flat U hU, restLaw_apply,
    sum_congr rfl fun V hV => by rw [flat V (mem_of_mem_erase hV), mul_one],
    div_self (restWeight_pos hw U).ne', sub_self, contrastLaw] at total
  simp only [mul_one] at total
  rw [← sum_add_sum_compl U, own] at total
  linarith

/-- **The squared weights of a choice sum to at most two.** -/
theorem sum_choiceWeight_sq_le (hw : ∀ V ∈ G.parts, 0 < w V) (hμ : ∀ x, 0 < μ x)
    (hU : U ∈ G.parts) : ∑ x, choiceWeight w μ (G, U) x ^ 2 ≤ 2 := by
  obtain ⟨own, rest⟩ := sum_choiceWeight hw hμ hU
  have own_nonneg : ∀ x ∈ U, 0 ≤ choiceWeight w μ (G, U) x := fun x hx => by
    rw [choiceWeight, ite_eq_left hx]
    exact div_nonneg (hμ x).le (groupMass_pos hμ ⟨x, hx⟩).le
  have rest_nonneg : ∀ x ∈ Uᶜ, 0 ≤ -choiceWeight w μ (G, U) x := fun x hx => by
    rw [choiceWeight, ite_eq_right (mem_compl.1 hx), neg_neg]
    exact mul_nonneg (div_nonneg (hw _ (G.part_mem.2 (mem_univ x))).le (restWeight_pos hw U).le)
      (div_nonneg (hμ x).le (sum_nonneg fun y _ => (hμ y).le))
  -- Numbers in `[0, 1]` that sum to one have squares that sum to at most one.
  have squares : ∀ (s : Finset X) (g : X → ℝ), (∀ x ∈ s, 0 ≤ g x) → ∑ x ∈ s, g x = 1 →
      ∑ x ∈ s, g x ^ 2 ≤ 1 := fun s g nonneg one => by
    rw [← one]
    refine sum_le_sum fun x hx => ?_
    have le_one : g x ≤ 1 := one ▸ single_le_sum nonneg hx
    nlinarith [nonneg x hx]
  have first := squares U _ own_nonneg own
  have second := squares Uᶜ _ rest_nonneg (by rw [sum_neg_distrib, rest, neg_neg])
  simp only [neg_sq] at second
  rw [← sum_add_sum_compl U]
  linarith

end Choice

/-! ### The error of the shared search -/

section Search

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {K : ℕ}
  {w : Finset X → ℝ} {μ : X → ℝ} {𝒢 : Set (Grouping X)} {H : Set (Characterization Y K)}

/-- **The error of the joint search on one shared sample, at every `n`.** Every round draws one
reply for every prompt. Let `(c₀, Λ₀)` have the joint margin `γ ≥ 0` over the groups outside
`names`, and let every member of `H` give at most `m` score vectors. After `n` rounds some solution
for the estimated prompt laws names a group outside `names` with probability at most
`N L 2^m exp(-n γ² / 4)`. Here `N` is the number of choices `(G, U)` and `L` is the number of splits
that `H` makes. The weights `w` and `μ` are known, and `𝒢` and `H` are any sets. -/
theorem shared_search_outside_le (hw : ∀ U, U.Nonempty → 0 < w U) (hμ : ∀ x, 0 < μ x)
    {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) {names : Set (Finset X)}
    {c₀ : Grouping X × Finset X} (hc₀ : c₀ ∈ groupChoices 𝒢) {Λ₀ : Characterization Y K}
    (mem : Λ₀ ∈ H) {m : ℕ} (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) {γ : ℝ} (hγ : 0 ≤ γ)
    (margin : HasJointMargin lawTV w (groupLaw μ llm) 𝒢 H names c₀ Λ₀ γ) (n : ℕ) :
    roundProb (cellLaw llm) n (fun zs => ∃ c Λ, c.2 ∉ names ∧
        IsJointOptimum lawTV w (groupLaw μ (sharedLaws zs)) 𝒢 H c Λ) ≤
      Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ m *
        Real.exp (-(n * (γ ^ 2 / 4))) := by
  classical
  have positive : ∀ G : Grouping X, ∀ V ∈ G.parts, 0 < w V := fun G V hV =>
    hw V (G.nonempty_of_mem_parts hV)
  obtain ⟨s₀, same₀⟩ := exists_splitMember mem
  have bound := contrast_search_outside_le (F := groupChoices 𝒢 × replySplits H) hllm
    (fun e => choiceWeight w μ e.1.val) (fun e => splitMember e.2)
    (fun e => by
      obtain ⟨own, rest⟩ := sum_choiceWeight (positive e.1.val.1) hμ e.1.property.2
      rw [← sum_add_sum_compl e.1.val.2, own, rest, add_neg_cancel])
    two_pos (fun e => sum_choiceWeight_sq_le (positive e.1.val.1) hμ e.1.property.2)
    (fun e => scores _ (splitMember_mem e.2)) (S := {e | e.1.val.2 ∈ names}) hγ
    ⟨(⟨c₀, hc₀⟩, s₀), fun e outside => by
      simp only [← jointObjective_eq_contrastTV llm e.1.property.2,
        ← jointObjective_eq_contrastTV llm hc₀.2]
      exact (margin _ e.1.property outside _ (splitMember_mem e.2)).trans_eq
        (jointObjective_eq_of_sameDistinctions w _ c₀ same₀).symm⟩ n
  rw [Fintype.card_prod, Nat.cast_mul, show (2 : ℝ) * 2 = 4 by norm_num] at bound
  refine le_trans ?_ bound
  rw [roundProb_cellLaw]
  refine probOf_mono (replyPoolLaw_isProbabilityVector hllm n).1 ?_
  rintro ω ⟨c, Λ, outside, opt⟩
  obtain ⟨s, same⟩ := exists_splitMember opt.1.2
  refine ⟨(⟨c, opt.1.1⟩, s), outside, fun e => ?_⟩
  -- The estimated prompt laws are the empirical laws of the pool.
  change contrastTV _ _ (sharedLaws fun k x => ω (x, k)) ≤
    contrastTV _ _ (sharedLaws fun k x => ω (x, k))
  rw [← jointObjective_eq_contrastTV _ e.1.property.2, ← jointObjective_eq_contrastTV _ opt.1.1.2]
  exact (opt.2 _ e.1.property _ (splitMember_mem e.2)).trans
    (jointObjective_eq_of_sameDistinctions w _ c same).ge

/-- **All plug-in objectives are accurate at once.** Every round draws one reply for every prompt.
Let every member of `H` give at most `m` score vectors. After `n ≥ 1` rounds, the plug-in objective
of some choice in `𝒢` and some `Λ ∈ H` misses the true objective of Eq. 1 by `s ≥ 0` or more with
probability at most `N L 2^m exp(-n s²)`. Outside this event every solution for the estimated laws
is within `2 s` of the joint value. -/
theorem shared_uniform_bound (hw : ∀ U, U.Nonempty → 0 < w U) (hμ : ∀ x, 0 < μ x)
    {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) {m : ℕ}
    (scores : ∀ Λ ∈ H, #(univ.image Λ.score) ≤ m) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    roundProb (cellLaw llm) n (fun zs => ∃ c ∈ groupChoices 𝒢, ∃ Λ ∈ H,
        s ≤ |jointObjective lawTV w (groupLaw μ (sharedLaws zs)) c Λ -
          jointObjective lawTV w (groupLaw μ llm) c Λ|) ≤
      Fintype.card (groupChoices 𝒢) * Fintype.card (replySplits H) * 2 ^ m *
        Real.exp (-(n * s ^ 2)) := by
  classical
  have positive : ∀ G : Grouping X, ∀ V ∈ G.parts, 0 < w V := fun G V hV =>
    hw V (G.nonempty_of_mem_parts hV)
  rw [roundProb_cellLaw]
  -- One event for each choice and each split of the replies.
  refine (probOf_le_sum (replyPoolLaw_isProbabilityVector hllm n).1
    (univ : Finset (groupChoices 𝒢 × replySplits H)) (fun e ω =>
      s ≤ |contrastTV (splitMember e.2) (choiceWeight w μ e.1.val)
          (UniformDiscovery.empiricalLaw ω) -
        contrastTV (splitMember e.2) (choiceWeight w μ e.1.val) llm|) ?_).trans
    ((sum_le_card_nsmul _ _ (2 ^ m * Real.exp (-(n * s ^ 2))) fun e _ => ?_).trans_eq ?_)
  · rintro ω ⟨c, hc, Λ, hΛ, far⟩
    obtain ⟨t, same⟩ := exists_splitMember hΛ
    refine ⟨(⟨c, hc⟩, t), mem_univ _, ?_⟩
    rw [← jointObjective_eq_of_sameDistinctions w _ c same,
      ← jointObjective_eq_of_sameDistinctions w _ c same,
      jointObjective_eq_contrastTV _ hc.2, jointObjective_eq_contrastTV _ hc.2] at far
    exact far
  · obtain ⟨own, rest⟩ := sum_choiceWeight (positive e.1.val.1) hμ e.1.property.2
    refine (contrastTV_tail hllm hn (splitMember e.2)
      (by rw [← sum_add_sum_compl e.1.val.2, own, rest, add_neg_cancel])
      (sum_choiceWeight_sq_le (positive e.1.val.1) hμ e.1.property.2) hs).trans ?_
    rw [show -2 * (n : ℝ) * s ^ 2 / 2 = -(n * s ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (scores _ (splitMember_mem e.2))) (Real.exp_pos _).le
  · rw [card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    ring

/-- **Sanity check.** Three equally weighted prompts and one yes/no question about three replies, as
in `anyFamily_nondegenerate`. Prompt `2` has the reply law `(1/2, 1/2, 0)` and the others have
`(1/4, 1/4, 1/2)`. The search has the finest grouping. After `n` rounds of one reply per prompt,
some solution for the estimated laws names a wrong prompt with probability at most
`12 exp(-n / 256)`. -/
theorem sharedRate_nondegenerate (n : ℕ) :
    let llm : Fin 3 → Fin 3 → ℝ := fun x => if x = 2 then oddLaw else commonLaw
    roundProb (cellLaw llm) n (fun zs => ∃ c Λ, c.2 ∉ ({{2}} : Set (Finset (Fin 3))) ∧
        IsJointOptimum lawTV (fun _ => 1) (groupLaw (fun _ => 1) (sharedLaws zs))
          {finestGrouping (by simp)} {indicatorAxis 0} c Λ) ≤
      12 * Real.exp (-(n / 256)) := by
  intro llm
  obtain ⟨-, -, -, -, margin, -⟩ := anyFamily_nondegenerate
  have mem : ({2} : Finset (Fin 3)) ∈ (finestGrouping (X := Fin 3) (by simp)).parts :=
    mem_finestGrouping.2 ⟨2, rfl⟩
  have rows : ∀ x, IsProbabilityVector (llm x) := fun x => by
    simp only [llm]
    split_ifs
    exacts [oddLaw_isProbabilityVector, commonLaw_isProbabilityVector]
  have same : ∀ V ∈ (finestGrouping (X := Fin 3) (by simp)).parts,
      oddGroupLaws {2} oddLaw commonLaw V = groupLaw (fun _ => 1) llm V := fun V hV => by
    obtain ⟨x, rfl⟩ := mem_finestGrouping.1 hV
    simp only [groupLaw_singleton, oddGroupLaws, llm, singleton_inj]
  have bound := shared_search_outside_le (𝒢 := {finestGrouping (X := Fin 3) (by simp)})
    (H := {indicatorAxis (0 : Fin 3)}) (w := fun _ => 1) (μ := fun _ => 1) (fun _ _ => one_pos)
    (fun _ => one_pos) rows
    (c₀ := (finestGrouping (by simp), {2})) ⟨rfl, mem⟩ rfl (m := 2 ^ 1) (fun Λ hΛ =>
      UniformDiscovery.card_scoreVectors_le Λ fun y j => by
        rw [Set.mem_singleton_iff.1 hΛ]
        by_cases h : y = 0 <;> simp [indicatorAxis, h]) (by norm_num) (margin.congr mem same) n
  have three : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  rw [card_groupChoices_finest, card_replySplits_singleton, three] at bound
  refine bound.trans_eq ?_
  norm_num
  ring_nf

end Search

end LeanInterp.DifferentialTreatment
