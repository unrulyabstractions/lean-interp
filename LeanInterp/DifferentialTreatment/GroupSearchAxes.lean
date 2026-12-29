import LeanInterp.DifferentialTreatment.DiscoveryInvariance
import LeanInterp.DifferentialTreatment.GroupSearchThreshold

/-!
# Several axes: which threshold survives (CDT paper, Section 3, our addition)

With one axis, sorting the prompts by their rate finds the best group (`GroupSearchThreshold`).
With several axes the answer depends on the objective.

* **Largest gap over the axes.** A best group with a positive gap is still a strict threshold set,
  above or below a cut, on *some* axis (`maxAxisGap_best_threshold`). So `K` sorts replace one. One
  sort by the summed rate is not enough: it can miss the best group (`summedRanking_fails`).
* **Total variation.** A best group with positive total variation is a strict threshold set for the
  probability of some *event*, a set of replies (`splitTV_best_threshold`). There is one event per
  set of replies, so the number of rankings to try is exponential in the number of replies.
  `GroupSearchMaxCut` shows that this growth hides a hard problem.
* **The threshold rule on the axes fails for total variation** (`tv_not_threshold`). We give three
  prompts and two yes/no axes. The best group and its rest have total variation `1`, and every other
  split has at most `5/8`. The best group has gap `0` on both axes. It is not a top set, nor is its
  rest, for either axis or for any weighted sum of the axes with weights that do not cancel.

## Main declarations

* `maxAxisGap`, `maxAxisGap_best_threshold`, `summedRanking_fails`.
* `eventRate`, `likelierReplies`, `splitTV_eq_likelierReplies`, `splitGap_eventRate_le`,
  `exists_event_eq`, `splitTV_best_threshold`.
* `splitLawTV`, `splitLawTV_eq`: the paper's objective with `D = TV`, and when it equals the total
  variation of the reply laws (from `lawTV_eq_tv_of_injective`).
* `scoredModel`, `scoredModel_isProbabilityVector`, `splitLawTV_eq_scoredModel`: results on reply
  laws cover behavior laws.
* `twoAxes`, `mixedModel`, `tv_not_threshold`.
-/

namespace LeanInterp.DifferentialTreatment.GroupSearch

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

/-! ### The largest gap over the axes -/

section MaxAxis

variable {J : Type*} [Fintype J] [Nonempty J]

/-- The **largest axis gap** of a group: the largest size of the one-versus-rest gap over a finite
family of axes. `r j x` is the rate of axis `j` at prompt `x`. -/
noncomputable def maxAxisGap (w : X → ℝ) (r : J → X → ℝ) (S : Finset X) : ℝ :=
  univ.sup' univ_nonempty fun j => |splitGap w (r j) S|

/-- Every axis gap is at most the largest one. -/
theorem abs_splitGap_le_maxAxisGap (w : X → ℝ) (r : J → X → ℝ) (S : Finset X) (j : J) :
    |splitGap w (r j) S| ≤ maxAxisGap w r S :=
  le_sup' (fun j => |splitGap w (r j) S|) (mem_univ j)

/-- Some axis attains the largest gap. -/
theorem exists_axis_eq_maxAxisGap (w : X → ℝ) (r : J → X → ℝ) (S : Finset X) :
    ∃ j, maxAxisGap w r S = |splitGap w (r j) S| := by
  obtain ⟨j, -, attained⟩ := exists_mem_eq_sup' (univ_nonempty (α := J))
    fun j => |splitGap w (r j) S|
  exact ⟨j, attained⟩

/-- **With the largest axis gap, the best group is a threshold set on some axis.** Take a best group
with a positive gap. For some axis `j` and some cut `c`, it is the set of prompts with rate above
`c` on axis `j`, or the set of prompts with rate below `c`. -/
theorem maxAxisGap_best_threshold {w : X → ℝ} (hw : ∀ x, 0 < w x) {r : J → X → ℝ}
    {S : Finset X} (best : IsBestGroup (maxAxisGap w r) S) (pos : 0 < maxAxisGap w r S) :
    ∃ j c, S = (univ.filter fun x => c < r j x) ∨ S = univ.filter fun x => r j x < c := by
  obtain ⟨j, attained⟩ := exists_axis_eq_maxAxisGap w r S
  have bestAxis : IsBestGroup (fun T => |splitGap w (r j) T|) S := ⟨best.1, fun T hT =>
    ((abs_splitGap_le_maxAxisGap w r T j).trans (best.2 T hT)).trans_eq attained⟩
  rw [attained] at pos
  rcases isBestGroup_abs bestAxis with up | down
  · have gap : 0 < splitGap w (r j) S := by
      refine lt_of_le_of_ne ?_ (abs_pos.1 pos).symm
      have flipped := up.2 _ best.1.compl
      rw [splitGap_compl] at flipped
      linarith
    exact ⟨j, _, Or.inl (up.eq_filter hw gap)⟩
  · have gap : 0 < splitGap w (r j) Sᶜ := by
      refine lt_of_le_of_ne ?_ ?_
      · have flipped := down.2 _ best.1
        rw [splitGap_compl] at flipped ⊢
        linarith
      · rw [splitGap_compl]
        exact (neg_ne_zero.2 (abs_pos.1 pos)).symm
    refine ⟨j, gapCut w (r j) Sᶜ, Or.inr ?_⟩
    ext x
    have side := down.isLocalBest.threshold hw gap x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hx => side.2 (by simpa using hx), fun below => by_contra fun hx =>
      (side.1 (mem_compl.2 hx)).not_gt below⟩

end MaxAxis

/-- **Ranking by the summed rate is not enough.** Three prompts of equal weight have rates
`7/8, 0, 1/2` on the first axis and `0, 3/4, 0` on the second. The best group for the largest axis
gap is prompt `1` alone, with gap `3/4`. Ranked by the sum of the two rates, `7/8, 3/4, 1/2`, prompt
`1` is in the middle. So neither the best group nor its rest is a top set of the sum. -/
theorem summedRanking_fails :
    let r : Fin 2 → Fin 3 → ℝ := ![![7 / 8, 0, 1 / 2], ![0, 3 / 4, 0]]
    IsBestGroup (maxAxisGap (fun _ => 1) r) {1} ∧ maxAxisGap (fun _ => 1) r {1} = 3 / 4 ∧
      ¬ IsTopSet (fun x => r 0 x + r 1 x) {1} ∧ ¬ IsTopSet (fun x => r 0 x + r 1 x) {1}ᶜ := by
  intro r
  have cases : ∀ T : Finset (Fin 3), T.Nonempty → Tᶜ.Nonempty →
      (T = {0} ∧ Tᶜ = {1, 2}) ∨ (T = {1} ∧ Tᶜ = {0, 2}) ∨ (T = {2} ∧ Tᶜ = {0, 1}) ∨
      (T = {1, 2} ∧ Tᶜ = {0}) ∨ (T = {0, 2} ∧ Tᶜ = {1}) ∨ (T = {0, 1} ∧ Tᶜ = {2}) := by decide
  have bound : ∀ T, IsSplit T → ∀ j, |splitGap (fun _ => 1) (r j) T| ≤ 3 / 4 := fun T hT j => by
    rw [abs_le]
    rcases cases T hT.1 hT.2 with h | h | h | h | h | h <;> rw [splitGap, h.2, h.1] <;>
      fin_cases j <;> norm_num [groupMean, groupMass, r]
  have rest : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide
  have value : maxAxisGap (fun _ => 1) r {1} = 3 / 4 := by
    refine le_antisymm (sup'_le _ _ fun j _ => bound _ ⟨by decide, by decide⟩ j) ?_
    refine le_trans (le_of_eq ?_) (abs_splitGap_le_maxAxisGap _ r {1} 1)
    rw [splitGap, rest]
    norm_num [groupMean, groupMass, r]
  refine ⟨⟨⟨by decide, by decide⟩, fun T hT => ?_⟩, value, fun top => ?_, fun top => ?_⟩
  · rw [value]
    exact sup'_le _ _ fun j _ => bound T hT j
  · have := top 1 (by decide) 0 (by decide)
    norm_num [r] at this
  · have := top 2 (by decide) 1 (by decide)
    norm_num [r] at this

@[deprecated (since := "2026-12-28")] alias pooledRanking_fails := summedRanking_fails

/-! ### Total variation is the largest event gap -/

/-- The **event rate** of a set `E` of replies at the prompt `x`: the probability that the reply
lies in `E`. -/
def eventRate (llm : X → Y → ℝ) (E : Finset Y) (x : X) : ℝ := ∑ y ∈ E, llm x y

omit [Fintype Y] in
/-- The gap of an event adds up the gaps of its replies. -/
theorem splitGap_eventRate (w : X → ℝ) (llm : X → Y → ℝ) (E : Finset Y) (S : Finset X) :
    splitGap w (eventRate llm E) S = ∑ y ∈ E, splitGap w (fun x => llm x y) S := by
  have swap : ∀ T : Finset X,
      groupMean w (eventRate llm E) T = ∑ y ∈ E, groupMean w (fun x => llm x y) T := fun T => by
    simp only [groupMean, eventRate, mul_sum, ← sum_div]
    rw [sum_comm]
  simp only [splitGap, swap, sum_sub_distrib]

/-- The reply laws of the group and of the rest have the same total mass. -/
theorem sum_subsetReplyLaw_eq {w : X → ℝ} (hw : ∀ x, 0 < w x) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) {S : Finset X} (hS : IsSplit S) :
    ∑ y, subsetReplyLaw w llm S y = ∑ y, subsetReplyLaw w llm Sᶜ y :=
  (subsetReplyLaw_isProbabilityVector hw hllm hS.1).2.trans
    (subsetReplyLaw_isProbabilityVector hw hllm hS.2).2.symm

/-- The **likelier replies** of a group: the replies with a higher probability under the group than
under the rest. -/
noncomputable def likelierReplies (w : X → ℝ) (llm : X → Y → ℝ) (S : Finset X) : Finset Y :=
  {y | 0 < splitGap w (fun x => llm x y) S}

/-- **The likelier replies attain the total variation.** Their rate under the group exceeds their
rate under the rest by exactly the total variation. -/
theorem splitTV_eq_likelierReplies {w : X → ℝ} (hw : ∀ x, 0 < w x) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) {S : Finset X} (hS : IsSplit S) :
    splitTV w llm S = splitGap w (eventRate llm (likelierReplies w llm S)) S := by
  rw [splitTV, totalVariationDist_eq_sum_max (sum_subsetReplyLaw_eq hw hllm hS),
    splitGap_eventRate, likelierReplies, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  rw [subsetReplyLaw_apply, subsetReplyLaw_apply, ← splitGap]
  split_ifs with h
  · exact max_eq_left h.le
  · exact max_eq_right (not_lt.1 h)

/-- **Some event attains the total variation**, for example the likelier replies of the group. -/
theorem exists_event_eq {w : X → ℝ} (hw : ∀ x, 0 < w x) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) {S : Finset X} (hS : IsSplit S) :
    ∃ E : Finset Y, splitTV w llm S = splitGap w (eventRate llm E) S :=
  ⟨_, splitTV_eq_likelierReplies hw hllm hS⟩

/-- **Every event gap is at most the total variation.** -/
theorem splitGap_eventRate_le {w : X → ℝ} (hw : ∀ x, 0 < w x) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) {S : Finset X} (hS : IsSplit S) (E : Finset Y) :
    splitGap w (eventRate llm E) S ≤ splitTV w llm S := by
  rw [splitTV, totalVariationDist_eq_sum_max (sum_subsetReplyLaw_eq hw hllm hS),
    splitGap_eventRate]
  simp only [subsetReplyLaw_apply]
  exact (sum_le_sum fun y _ => le_max_left _ 0).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ E) fun y _ _ => le_max_right _ _)

/-- **With total variation, the best group is a threshold set for some event.** Take a best group
with positive total variation. For some set `E` of replies and some cut `c`, it is the set of
prompts whose reply lands in `E` with probability above `c`. -/
theorem splitTV_best_threshold {w : X → ℝ} (hw : ∀ x, 0 < w x) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) {S : Finset X}
    (best : IsBestGroup (splitTV w llm) S) (pos : 0 < splitTV w llm S) :
    ∃ (E : Finset Y) (c : ℝ), S = univ.filter fun x => c < eventRate llm E x := by
  obtain ⟨E, attained⟩ := exists_event_eq hw hllm best.1
  have bestEvent : IsBestGroup (splitGap w (eventRate llm E)) S := ⟨best.1, fun T hT =>
    ((splitGap_eventRate_le hw hllm hT E).trans (best.2 T hT)).trans_eq attained⟩
  exact ⟨E, _, bestEvent.eq_filter hw (attained ▸ pos)⟩

/-! ### The paper's objective on behavior laws -/

/-- The paper's search objective `D(β^Λ_{X^U}, β^Λ_{X^¬U})` with `D = TV`: the total variation
between the behavior laws of the group and of the rest. -/
noncomputable def splitLawTV {K : ℕ} (w : X → ℝ) (llm : X → Y → ℝ) (Λ : Characterization Y K)
    (S : Finset X) : ℝ :=
  discoveryObjective lawTV (subsetReplyLaw w llm S) (subsetReplyLaw w llm Sᶜ) Λ

/-- Under an injective characterization, the paper's objective is the total variation between the
reply laws. -/
theorem splitLawTV_eq {K : ℕ} {Λ : Characterization Y K} (inj : Function.Injective Λ.score)
    (w : X → ℝ) (llm : X → Y → ℝ) (S : Finset X) : splitLawTV w llm Λ S = splitTV w llm S :=
  lawTV_eq_tv_of_injective inj _ _

omit [Fintype X] [DecidableEq X] in
/-- The behavior law of a group is the group average of the behavior laws of its prompts. -/
theorem behaviorLaw_groupMean {K : ℕ} (w : X → ℝ) (llm : X → Y → ℝ) (Λ : Characterization Y K)
    (S : Finset X) (z : Fin K → ℝ) :
    behaviorLaw Λ (fun y => groupMean w (fun x => llm x y) S) z =
      groupMean w (fun x => behaviorLaw Λ (llm x) z) S := by
  simp only [behaviorLaw, groupMean, mul_sum, ← sum_div]
  rw [sum_comm]

/-- **The scored model.** Replace each reply by its score vector. The replies of the new model are
the finitely many score vectors that `Λ` takes. -/
noncomputable def scoredModel {K : ℕ} (llm : X → Y → ℝ) (Λ : Characterization Y K) (x : X)
    (z : {z // z ∈ univ.image Λ.score}) : ℝ :=
  behaviorLaw Λ (llm x) z

omit [Fintype X] [DecidableEq X] in
/-- Every prompt of the scored model has a reply law. -/
theorem scoredModel_isProbabilityVector {K : ℕ} {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) (Λ : Characterization Y K) (x : X) :
    IsProbabilityVector (scoredModel llm Λ x) := by
  refine ⟨fun z => sum_nonneg fun y _ => (hllm x).1 y, ?_⟩
  rw [← (hllm x).2, ← sum_behaviorLaw Λ (llm x), ← sum_coe_sort (univ.image Λ.score)]
  rfl

/-- Under any characterization, the paper's objective with `D = TV` is the total variation between
the reply laws of the scored model, which is again a model (`scoredModel_isProbabilityVector`). So
the results about `splitTV` for every model also cover `splitLawTV`. -/
theorem splitLawTV_eq_scoredModel {K : ℕ} (w : X → ℝ) (llm : X → Y → ℝ)
    (Λ : Characterization Y K) (S : Finset X) :
    splitLawTV w llm Λ S = splitTV w (scoredModel llm Λ) S := by
  have law : ∀ (T : Finset X) (z : Fin K → ℝ), behaviorLaw Λ (subsetReplyLaw w llm T) z =
      groupMean w (fun x => behaviorLaw Λ (llm x) z) T := fun T z => by
    rw [← behaviorLaw_groupMean]
    exact congrArg (behaviorLaw Λ · z) (funext fun y => subsetReplyLaw_apply w llm T y)
  rw [splitLawTV, discoveryObjective, lawTV_behaviorLaw, splitTV, totalVariationDist]
  simp only [law, subsetReplyLaw_apply, scoredModel]
  rw [← sum_coe_sort (univ.image Λ.score)]

/-! ### Two axes where every axis gap of the best group is zero -/

/-- **Two yes/no axes.** A reply is a pair of answers, and axis `j` reads the `j`th answer. -/
def twoAxes : Characterization (Bool × Bool) 2 where
  score y j := if ![y.1, y.2] j then 1 else 0
  score_mem y j := by split_ifs <;> norm_num

/-- The two axes together determine the reply. -/
theorem twoAxes_injective : Function.Injective twoAxes.score := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [twoAxes]

/-- **The mixed model.** Prompt `0` answers yes to both axes with probability `3/4` and no to both
otherwise. Prompt `1` does so with probability `1/4`. Prompt `2` answers yes to exactly one axis,
each with probability `1/2`. -/
noncomputable def mixedModel : Fin 3 → Bool × Bool → ℝ
  | 0, (true, true) => 3 / 4
  | 0, (false, false) => 1 / 4
  | 1, (true, true) => 1 / 4
  | 1, (false, false) => 3 / 4
  | 2, (true, false) => 1 / 2
  | 2, (false, true) => 1 / 2
  | _, _ => 0

/-- Every prompt of the mixed model has a reply law. -/
theorem mixedModel_isProbabilityVector (x : Fin 3) : IsProbabilityVector (mixedModel x) := by
  refine ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · fin_cases x <;> cases a <;> cases b <;> norm_num [mixedModel]
  · fin_cases x <;> norm_num [Fintype.sum_prod_type, mixedModel]

/-- In the mixed model both axes have the rates `3/4, 1/4, 1/2`. -/
theorem promptRate_mixedModel (j : Fin 2) :
    promptRate twoAxes mixedModel j = ![3 / 4, 1 / 4, 1 / 2] := by
  funext x
  fin_cases j <;> fin_cases x <;>
    norm_num [promptRate, axisMean, twoAxes, mixedModel, Fintype.sum_prod_type]

/-- **The threshold rule on the axes fails for total variation.** In the mixed model, with equal
weights:

1. prompts `0` and `1` against prompt `2` have total variation `1` on the behavior laws;
2. every split other than these two groups has at most `5/8`;
3. the gap of `{0, 1}` is `0` on both axes;
4. neither `{0, 1}` nor its rest is a top set for `a * axis 0 + b * axis 1`, unless `a + b = 0`.

So no weighted sum of the axis rates with `a + b ≠ 0` ranks the best group or its rest on top. -/
theorem tv_not_threshold :
    splitLawTV (fun _ => 1) mixedModel twoAxes {0, 1} = 1 ∧
      (∀ T, IsSplit T → T ≠ {0, 1} → T ≠ {2} →
        splitLawTV (fun _ => 1) mixedModel twoAxes T ≤ 5 / 8) ∧
      (∀ j, splitGap (fun _ => 1) (promptRate twoAxes mixedModel j) {0, 1} = 0) ∧
      ∀ a b : ℝ, a + b ≠ 0 → ∀ S ∈ ({{0, 1}, {2}} : Finset (Finset (Fin 3))),
        ¬ IsTopSet (fun x => a * promptRate twoAxes mixedModel 0 x +
          b * promptRate twoAxes mixedModel 1 x) S := by
  have rest : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide
  have cases : ∀ T : Finset (Fin 3), T.Nonempty → Tᶜ.Nonempty → T ≠ {0, 1} → T ≠ {2} →
      (T = {0} ∧ Tᶜ = {1, 2}) ∨ (T = {1} ∧ Tᶜ = {0, 2}) ∨
      (T = {1, 2} ∧ Tᶜ = {0}) ∨ (T = {0, 2} ∧ Tᶜ = {1}) := by decide
  refine ⟨?_, fun T hT h₁ h₂ => ?_, fun j => ?_, fun a b hab S hS top => ?_⟩
  · rw [splitLawTV_eq twoAxes_injective, splitTV_eq_sum]
    simp only [splitGap, rest]
    norm_num [groupMean, groupMass, mixedModel, Fintype.sum_prod_type, abs_of_pos, abs_of_neg]
  · rw [splitLawTV_eq twoAxes_injective, splitTV_eq_sum]
    simp only [splitGap]
    rcases cases T hT.1 hT.2 h₁ h₂ with h | h | h | h <;> rw [h.2, h.1] <;>
      norm_num [groupMean, groupMass, mixedModel, Fintype.sum_prod_type, abs_of_pos, abs_of_neg]
  · rw [promptRate_mixedModel, splitGap, rest]
    norm_num [groupMean, groupMass]
  · simp only [promptRate_mixedModel] at top
    rcases mem_insert.1 hS with rfl | hS
    · -- Prompt `2` lies between prompts `0` and `1` in every ranking.
      have h₀ := top 0 (by decide) 2 (by decide)
      have h₁ := top 1 (by decide) 2 (by decide)
      norm_num at h₀ h₁
      exact hab (by linarith)
    · rw [mem_singleton.1 hS] at top
      have h₀ := top 2 (by decide) 0 (by decide)
      have h₁ := top 2 (by decide) 1 (by decide)
      norm_num at h₀ h₁
      exact hab (by linarith)

end LeanInterp.DifferentialTreatment.GroupSearch
