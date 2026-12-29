import LeanInterp.DifferentialTreatment.UniformDiscoverySelection

/-!
# Finite-sample discovery III: total variation and its dimension price (our addition)

The previous files compare a group with its rest on one axis. Here the divergence is total
variation, which looks at a whole distribution. The auditor replaces both laws by empirical laws
and computes the **plug-in total variation**.

The **score vector** of a reply lists its scores on the `K` axes of a characterization. The
**behavior law** is the distribution of the score vector of a random reply. The **objective** of a
characterization is here the total variation between the behavior laws of the group and of its rest.
A **view** is any function of the reply. We use two views: the reply itself and its score vector.

Let a view have `m` possible outcomes. Then there are `2^m` yes/no questions about the outcome, and
total variation is the largest gap over these questions. The union bound over them puts `m log 2`
in the squared radius, where a single axis has `log 2`. We call the term `m log 2` the **dimension
price**.

* **One group** (`empiricalLaw_tv_tail`): the empirical law of `n` replies is `s` or more away
  from the true law in total variation with probability at most `2^|Y| exp(-2 n s²)`. This is the
  bound of Weissman, Ordentlich, Seroussi, Verdú and Weinberger (2003), with `2^|Y|` in place of
  their slightly smaller `2^|Y| - 2`.
* **A group against its rest** (`replyTV_tail`): the plug-in total variation misses by `s` or more
  with probability at most `2^|Y| exp(-n s²)`.
* **Behavior laws** (`uniform_behaviorTV_bound`): for a finite family of characterizations, each
  with at most `m` distinct score vectors, every plug-in objective lies within
  `√((m log 2 + log(|F| / δ)) / n)` of its population value. Here `m` counts score vectors, and the
  number of possible replies does not enter. With `K` yes/no axes there are at most `2^K` score
  vectors (`card_scoreVectors_le`).
* **The winner is nearly the best** (`behaviorTV_excess_risk`). No member of the family has an
  objective that exceeds the winner's by more than twice that radius.

`UniformDiscoveryPrice.lean` shows that no radius for the plug-in total variation between reply laws
can ignore the number of possible replies.

## Main declarations

* `viewScore`, `viewTV`, `exists_viewTV_eq_gap`, `gap_le_viewTV`: total variation as the largest
  yes/no gap.
* `Split.viewTV_tail`, `replyTV_tail`, `empiricalLaw_viewTV_tail`, `empiricalLaw_tv_tail`.
* `behaviorTV_nondegenerate`: a search with `400` replies per group that selects the informative
  characterization.
* `tvRadius`, `uniform_question_bound`, `uniform_viewTV_bound`, `uniform_behaviorTV_bound`,
  `behaviorTV_excess_risk`, `tvRadius_le_of_replies`, `card_scoreVectors_le`.
-/

namespace LeanInterp.DifferentialTreatment.UniformDiscovery

open Finset Real

/-! ### Total variation is the largest yes/no gap -/

section View

variable {Y Z : Type*} [Fintype Y] [DecidableEq Z]

/-- **A yes/no question about a view of the reply.** The view `φ` maps a reply to an outcome in
`Z`, such as its score vector. The question asks whether the outcome lies in the set `A`. -/
def viewScore (φ : Y → Z) (A : Finset Z) (y : Y) : ℝ := if φ y ∈ A then 1 else 0

omit [Fintype Y] in
/-- A yes/no question has values in `[0, 1]`. -/
theorem viewScore_mem (φ : Y → Z) (A : Finset Z) (y : Y) :
    viewScore φ A y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold viewScore
  split_ifs <;> norm_num

/-- The question for the complement set is the flipped question. -/
theorem viewScore_sdiff (φ : Y → Z) (A : Finset Z) :
    viewScore φ (univ.image φ \ A) = fun y => 1 - viewScore φ A y := by
  funext y
  unfold viewScore
  by_cases h : φ y ∈ A <;> simp [h]

/-- **Total variation seen through a view** `φ`: half the summed absolute differences between the
probabilities of the outcomes. With the identity view it is the total variation of the reply laws.
With `φ = Λ.score` it is the total variation of the behavior laws. -/
noncomputable def viewTV (φ : Y → Z) (p q : Y → ℝ) : ℝ :=
  (1 / 2) * ∑ z ∈ univ.image φ, |∑ y with φ y = z, (p y - q y)|

/-- With the identity view, `viewTV` is the total variation distance of the reply laws. -/
theorem viewTV_id [DecidableEq Y] (p q : Y → ℝ) : viewTV id p q = totalVariationDist p q := by
  simp [viewTV, totalVariationDist, filter_eq']

/-- With the view `Λ.score`, `viewTV` is the total variation of the behavior laws. -/
theorem viewTV_score {K : ℕ} (Λ : Characterization Y K) (p q : Y → ℝ) :
    viewTV Λ.score p q = lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) := by
  simp only [viewTV, lawTV_behaviorLaw, behaviorLaw, sum_sub_distrib]

/-- The gap of a yes/no question adds up the probability differences of the outcomes it accepts. -/
private theorem viewScore_gap (φ : Y → Z) (A : Finset Z) (p q : Y → ℝ) :
    testMean p (viewScore φ A) - testMean q (viewScore φ A) =
      ∑ z ∈ univ.image φ, if z ∈ A then ∑ y with φ y = z, (p y - q y) else 0 := by
  have fiber : ∀ z ∈ univ.image φ, (if z ∈ A then ∑ y with φ y = z, (p y - q y) else 0) =
      ∑ y with φ y = z, (p y - q y) * viewScore φ A y := fun z _ => by
    split_ifs with h
    · refine sum_congr rfl fun y hy => ?_
      rw [viewScore, (mem_filter.1 hy).2, ite_eq_left h, mul_one]
    · refine (sum_eq_zero fun y hy => ?_).symm
      rw [viewScore, (mem_filter.1 hy).2, ite_eq_right h, mul_zero]
  rw [sum_congr rfl fiber, sum_fiberwise_of_maps_to fun y _ => mem_image_of_mem _ (mem_univ y)]
  simp only [testMean, ← sum_sub_distrib, sub_mul]

/-- For laws of equal mass, total variation through a view sums the positive differences. -/
private theorem viewTV_eq_sum_max (φ : Y → Z) {p q : Y → ℝ} (mass : ∑ y, p y = ∑ y, q y) :
    viewTV φ p q = ∑ z ∈ univ.image φ, max (∑ y with φ y = z, (p y - q y)) 0 := by
  have zero : ∑ z ∈ univ.image φ, ∑ y with φ y = z, (p y - q y) = 0 := by
    rw [sum_fiberwise_of_maps_to fun y _ => mem_image_of_mem _ (mem_univ y), sum_sub_distrib,
      mass, sub_self]
  have split : ∀ a : ℝ, |a| = 2 * max a 0 - a := fun a => by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
  rw [viewTV]
  simp_rw [split, sum_sub_distrib (f := fun z => 2 * max (∑ y with φ y = z, (p y - q y)) 0), zero,
    ← mul_sum]
  ring

/-- **Every yes/no gap is at most the total variation**, for two laws of equal total mass. -/
theorem gap_le_viewTV (φ : Y → Z) {p q : Y → ℝ} (mass : ∑ y, p y = ∑ y, q y) (A : Finset Z) :
    testMean p (viewScore φ A) - testMean q (viewScore φ A) ≤ viewTV φ p q := by
  rw [viewScore_gap, viewTV_eq_sum_max φ mass]
  refine sum_le_sum fun z _ => ?_
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **Some yes/no question reaches total variation**: accept the outcomes that are more likely
under `p`. -/
theorem exists_viewTV_eq_gap (φ : Y → Z) {p q : Y → ℝ} (mass : ∑ y, p y = ∑ y, q y) :
    ∃ A ⊆ univ.image φ,
      viewTV φ p q = testMean p (viewScore φ A) - testMean q (viewScore φ A) := by
  refine ⟨{z ∈ univ.image φ | 0 < ∑ y with φ y = z, (p y - q y)}, filter_subset _ _, ?_⟩
  rw [viewScore_gap, viewTV_eq_sum_max φ mass]
  refine sum_congr rfl fun z hz => ?_
  simp only [mem_filter, hz, true_and]
  split_ifs with h
  · exact max_eq_left h.le
  · exact max_eq_right (not_lt.1 h)

end View

/-! ### Deviation of the plug-in total variation -/

variable {B Y Z : Type*} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [DecidableEq Z]
  {K : ℕ}

/-- **Total variation between a group and its rest**, seen through the view `φ`. Applied to
the empirical laws, it is the plug-in estimate. -/
noncomputable def Split.viewTV (S : Split B) (φ : Y → Z) (law : B → Y → ℝ) : ℝ :=
  UniformDiscovery.viewTV φ (law S.group) (equalRest S.grouping S.group law)

omit [Fintype B] [DecidableEq Y] in
/-- Flipping a score negates the deviation between two gaps. -/
private theorem Split.gap_flip_sub (S : Split B) (g : Y → ℝ) {law law' : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) (hlaw' : ∀ b, IsProbabilityVector (law' b)) :
    S.gap (fun y => 1 - g y) law' - S.gap (fun y => 1 - g y) law =
      -(S.gap g law' - S.gap g law) := by
  have flip : ∀ p : Y → ℝ, IsProbabilityVector p →
      testMean p (fun y => 1 - g y) = 1 - testMean p g := fun p hp => by
    simp only [testMean, mul_sub, mul_one, sum_sub_distrib, hp.2]
  simp only [Split.gap, flip _ (hlaw _), flip _ (hlaw' _),
    flip _ (S.equalRest_isProbabilityVector hlaw), flip _ (S.equalRest_isProbabilityVector hlaw')]
  ring

omit [Fintype B] [DecidableEq Y] in
/-- **A deviation of total variation is a deviation on some yes/no question.** If the total
variations of two families of laws differ by `s` or more, then some question about the view has a
gap that is larger by `s` or more under the second family. -/
theorem Split.exists_question_of_viewTV_far (S : Split B) (φ : Y → Z) {law law' : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) (hlaw' : ∀ b, IsProbabilityVector (law' b)) {s : ℝ}
    (far : s ≤ |S.viewTV φ law' - S.viewTV φ law|) :
    ∃ A ∈ (univ.image φ).powerset, s ≤ S.gap (viewScore φ A) law' - S.gap (viewScore φ A) law := by
  have mass : ∑ y, law S.group y = ∑ y, equalRest S.grouping S.group law y :=
    (hlaw _).2.trans (S.equalRest_isProbabilityVector hlaw).2.symm
  have mass' : ∑ y, law' S.group y = ∑ y, equalRest S.grouping S.group law' y :=
    (hlaw' _).2.trans (S.equalRest_isProbabilityVector hlaw').2.symm
  rcases le_abs.1 far with up | down
  · -- The best question for the second family.
    obtain ⟨A, hA, attained⟩ := exists_viewTV_eq_gap φ mass'
    refine ⟨A, mem_powerset.2 hA, up.trans (sub_le_sub attained.le ?_)⟩
    exact gap_le_viewTV φ mass A
  · -- The flipped best question for the first family.
    obtain ⟨A, -, attained⟩ := exists_viewTV_eq_gap φ mass
    refine ⟨univ.image φ \ A, mem_powerset.2 sdiff_subset, ?_⟩
    rw [viewScore_sdiff, S.gap_flip_sub _ hlaw hlaw', neg_sub]
    rw [neg_sub] at down
    exact down.trans (sub_le_sub attained.le (gap_le_viewTV φ mass' A))

/-- **Deviation of the plug-in total variation through a view.** With `n ≥ 1` replies per group,
the plug-in total variation between a group and its rest misses the population value by `s ≥ 0` or
more with probability at most `2^m exp(-n s²)`, where `m` is the number of outcomes of the view. -/
theorem Split.viewTV_tail (S : Split B) (φ : Y → Z) {law : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    probOf (replyPoolLaw law n) (fun ω => s ≤ |S.viewTV φ (empiricalLaw ω) - S.viewTV φ law|) ≤
      2 ^ #(univ.image φ) * Real.exp (-(n * s ^ 2)) := by
  have pool := (replyPoolLaw_isProbabilityVector hlaw n).1
  refine (probOf_le_sum pool _ (fun A ω =>
    s ≤ S.gap (viewScore φ A) (empiricalLaw ω) - S.gap (viewScore φ A) law) fun ω far =>
      S.exists_question_of_viewTV_far φ hlaw (empiricalLaw_isProbabilityVector hn ω) far).trans
        ((sum_le_sum fun A _ => S.gap_upper_tail_two hlaw hn (viewScore_mem φ A) hs).trans_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **Deviation of the plug-in total variation between reply laws.** On a reply alphabet of `|Y|`
elements, it misses the population value by `s ≥ 0` or more with probability at most
`2^|Y| exp(-n s²)`. -/
theorem replyTV_tail (S : Split B) {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b))
    {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    probOf (replyPoolLaw law n) (fun ω =>
      s ≤ |totalVariationDist (empiricalLaw ω S.group)
          (equalRest S.grouping S.group (empiricalLaw ω)) -
        totalVariationDist (law S.group) (equalRest S.grouping S.group law)|) ≤
      2 ^ Fintype.card Y * Real.exp (-(n * s ^ 2)) := by
  have tail := S.viewTV_tail (id : Y → Y) hlaw hn hs
  simpa only [Split.viewTV, viewTV_id, image_id, card_univ] using tail

/-- **The empirical law of one group, seen through a view.** After `n ≥ 1` replies the total
variation between the empirical law of a group and its reply law, seen through a view with `m`
outcomes, is `s ≥ 0` or more with probability at most `2^m exp(-2 n s²)`. The proof is a union bound
over the yes/no questions about the outcome, with Hoeffding's inequality for each. -/
theorem empiricalLaw_viewTV_tail (φ : Y → Z) {law : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ} (hn : 0 < n) (b : B) {s : ℝ} (hs : 0 ≤ s) :
    probOf (replyPoolLaw law n) (fun ω => s ≤ viewTV φ (empiricalLaw ω b) (law b)) ≤
      2 ^ #(univ.image φ) * Real.exp (-2 * n * s ^ 2) := by
  have pool := (replyPoolLaw_isProbabilityVector hlaw n).1
  -- The rate of a question under one group is a weighted rate with one weight `1`.
  set w : B → ℝ := fun b' => if b' = b then 1 else 0
  have rate : ∀ (A : Finset Z) (law' : B → Y → ℝ),
      weightedRate w (viewScore φ A) law' = testMean (law' b) (viewScore φ A) := fun A law' => by
    simp [weightedRate, w]
  refine (probOf_le_sum pool (univ.image φ).powerset (fun A ω =>
    s ≤ weightedRate w (viewScore φ A) (empiricalLaw ω) - weightedRate w (viewScore φ A) law)
      fun ω far => ?_).trans ((sum_le_sum fun A _ => weightedRate_upper_tail hlaw hn w
        (viewScore_mem φ A) (κ := 1) (by simp [w]) hs).trans_eq ?_)
  · obtain ⟨A, hA, attained⟩ := exists_viewTV_eq_gap φ
      ((empiricalLaw_isProbabilityVector hn ω b).2.trans (hlaw b).2.symm)
    refine ⟨A, mem_powerset.2 hA, ?_⟩
    rwa [rate, rate, ← attained]
  · rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, div_one]

/-- **The empirical law of one group is close to its reply law.** After `n ≥ 1` replies the two are
`s` or more apart in total variation with probability at most `2^|Y| exp(-2 n s²)`. This is a known
inequality. Weissman, Ordentlich, Seroussi, Verdú and Weinberger (2003) have the smaller constant
`2^|Y| - 2`. -/
theorem empiricalLaw_tv_tail {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ}
    (hn : 0 < n) (b : B) {s : ℝ} (hs : 0 ≤ s) :
    probOf (replyPoolLaw law n) (fun ω => s ≤ totalVariationDist (empiricalLaw ω b) (law b)) ≤
      2 ^ Fintype.card Y * Real.exp (-2 * n * s ^ 2) := by
  simpa only [viewTV_id, image_id, card_univ] using
    empiricalLaw_viewTV_tail (id : Y → Y) hlaw hn b hs

/-! ### Uniform bounds and the excess risk for total variation -/

/-- **The radius for total variation**, `√((m log 2 + log(M / δ)) / n)`, for `M` candidates whose
views have at most `m` outcomes. The term `m log 2` is the dimension price. -/
noncomputable def tvRadius (n M m : ℕ) (δ : ℝ) : ℝ :=
  √((m * Real.log 2 + Real.log (M / δ)) / n)

/-- **Uniform bound for all yes/no questions.** Take a finite family of splits and views, each view
with at most `m` outcomes. There are at most `|F| 2^m` yes/no questions about these views. Call a
sample **good** if the plug-in gap of every question is at most its population gap plus
`√((m log 2 + log(|F| / δ)) / n)`. If the event `E` holds on every good sample, then `E` has
probability at least `1 - δ`. -/
theorem uniform_question_bound {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ}
    (hn : 0 < n) {F : Type*} [Fintype F] (S : F → Split B) (φ : F → Y → Z) {m : ℕ}
    (outcomes : ∀ t, #(univ.image (φ t)) ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {E : (B × Fin n → Y) → Prop} [DecidablePred E]
    (implied : ∀ ω, (∀ t, ∀ A ∈ (univ.image (φ t)).powerset,
      (S t).gap (viewScore (φ t) A) (empiricalLaw ω) - (S t).gap (viewScore (φ t) A) law ≤
        tvRadius n (Fintype.card F) m δ) → E ω) :
    1 - δ ≤ probOf (replyPoolLaw law n) E := by
  have pool := replyPoolLaw_isProbabilityVector hlaw n
  refine one_sub_le_probOf pool ?_
  rcases le_total 1 δ with large | small
  · exact (probOf_le_one pool _).trans large
  set r := tvRadius n (Fintype.card F) m δ
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  -- One view: at most `2^m` questions, each with a one-sided Hoeffding bound.
  have view : ∀ t, ∑ A ∈ (univ.image (φ t)).powerset, probOf (replyPoolLaw law n) (fun ω =>
      r ≤ (S t).gap (viewScore (φ t) A) (empiricalLaw ω) - (S t).gap (viewScore (φ t) A) law) ≤
        2 ^ m * Real.exp (-(n * r ^ 2)) := fun t => by
    refine (sum_le_sum fun A _ =>
      (S t).gap_upper_tail_two hlaw hn (viewScore_mem (φ t) A) hr).trans ?_
    rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (outcomes t))
      (Real.exp_pos _).le
  -- All views: a union over the pairs of a view and a question.
  have union : probOf (replyPoolLaw law n) (fun ω => ¬E ω) ≤
      ∑ _t : F, 2 ^ m * Real.exp (-(n * r ^ 2)) := by
    refine (probOf_le_sum pool.1 (univ.sigma fun t => (univ.image (φ t)).powerset)
      (fun x ω => r ≤ (S x.1).gap (viewScore (φ x.1) x.2) (empiricalLaw ω) -
        (S x.1).gap (viewScore (φ x.1) x.2) law) fun ω fails => ?_).trans ?_
    · have some_far := mt (implied ω) fails
      push Not at some_far
      obtain ⟨t, A, hA, above⟩ := some_far
      exact ⟨⟨t, A⟩, mem_sigma.2 ⟨mem_univ t, hA⟩, above.le⟩
    · rw [sum_sigma]
      exact sum_le_sum fun t _ => view t
  refine union.trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card F) with empty | nonempty
  · rw [empty, Nat.cast_zero, zero_mul]
    exact hδ.le
  -- With this radius each view fails with probability at most `δ / |F|`.
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hM : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast nonempty
  have ratio : 1 ≤ Fintype.card F / δ := (one_le_div hδ).2 (small.trans hM)
  have square : n * r ^ 2 = m * Real.log 2 + Real.log (Fintype.card F / δ) := by
    have inside : 0 ≤ (m * Real.log 2 + Real.log (Fintype.card F / δ)) / n :=
      div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg one_le_two))
        (Real.log_nonneg ratio)) hn'.le
    rw [show r ^ 2 = _ from Real.sq_sqrt inside, mul_div_cancel₀ _ hn'.ne']
  rw [square, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_natCast_mul,
    Real.exp_log two_pos, Real.exp_log (by positivity), inv_div]
  apply le_of_eq
  field_simp

/-- **Uniform bound for total variation.** Take a finite family of splits and views, each view with
at most `m` outcomes. With probability at least `1 - δ`, every plug-in total variation lies within
`√((m log 2 + log(|F| / δ)) / n)` of its population value. -/
theorem uniform_viewTV_bound {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ}
    (hn : 0 < n) {F : Type*} [Fintype F] (S : F → Split B) (φ : F → Y → Z) {m : ℕ}
    (outcomes : ∀ t, #(univ.image (φ t)) ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t,
      |(S t).viewTV (φ t) (empiricalLaw ω) - (S t).viewTV (φ t) law| ≤
        tvRadius n (Fintype.card F) m δ) := by
  refine uniform_question_bound hlaw hn S φ outcomes hδ fun ω close t => ?_
  obtain ⟨A, hA, far⟩ := (S t).exists_question_of_viewTV_far (φ t) hlaw
    (empiricalLaw_isProbabilityVector hn ω) le_rfl
  exact far.trans (close t A hA)

/-- **Uniform bound for the discovery objective with total variation.** Take a finite family of
splits and characterizations, each characterization with at most `m` distinct score vectors. With
probability at least `1 - δ`, every plug-in total variation between the behavior laws of the group
and of its rest lies within `√((m log 2 + log(|F| / δ)) / n)` of its population value. -/
theorem uniform_behaviorTV_bound {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b))
    {n : ℕ} (hn : 0 < n) {F : Type*} [Fintype F] (S : F → Split B) (Λ : F → Characterization Y K)
    {m : ℕ} (vectors : ∀ t, #(univ.image (Λ t).score) ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t,
      |discoveryObjective lawTV (empiricalLaw ω (S t).group)
          (equalRest (S t).grouping (S t).group (empiricalLaw ω)) (Λ t) -
        discoveryObjective lawTV (law (S t).group)
          (equalRest (S t).grouping (S t).group law) (Λ t)| ≤
        tvRadius n (Fintype.card F) m δ) :=
  (uniform_viewTV_bound hlaw hn S (fun t => (Λ t).score) vectors hδ).trans
    (probOf_mono (replyPoolLaw_isProbabilityVector hlaw n).1 fun ω close t => by
      simpa only [Split.viewTV, viewTV_score, discoveryObjective] using close t)

/-- **Excess risk for total variation.** Let `best` select a split and a characterization with the
largest plug-in total variation. With probability at least `1 - δ`, no member of the family has a
population objective that exceeds the winner's by more than
`2 √((m log 2 + log(|F| / δ)) / n)`. -/
theorem behaviorTV_excess_risk {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b))
    {n : ℕ} (hn : 0 < n) {F : Type*} [Fintype F] (S : F → Split B) (Λ : F → Characterization Y K)
    {m : ℕ} (vectors : ∀ t, #(univ.image (Λ t).score) ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {best : (B × Fin n → Y) → F} (hbest : ∀ ω t,
      discoveryObjective lawTV (empiricalLaw ω (S t).group)
          (equalRest (S t).grouping (S t).group (empiricalLaw ω)) (Λ t) ≤
        discoveryObjective lawTV (empiricalLaw ω (S (best ω)).group)
          (equalRest (S (best ω)).grouping (S (best ω)).group (empiricalLaw ω)) (Λ (best ω))) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t,
      discoveryObjective lawTV (law (S t).group)
          (equalRest (S t).grouping (S t).group law) (Λ t) ≤
        discoveryObjective lawTV (law (S (best ω)).group)
          (equalRest (S (best ω)).grouping (S (best ω)).group law) (Λ (best ω)) +
          2 * tvRadius n (Fintype.card F) m δ) :=
  (uniform_behaviorTV_bound hlaw hn S Λ vectors hδ).trans
    (probOf_mono (replyPoolLaw_isProbabilityVector hlaw n).1 fun ω close t =>
      excess_risk_of_uniform close (hbest ω) t)

/-- **Replies needed for total variation.** If `m log 2 + log(M / δ) ≤ n ε²`, the radius is at most
`ε`. The number of replies grows linearly in the number `m` of outcomes. -/
theorem tvRadius_le_of_replies {ε δ : ℝ} {n M m : ℕ} (hn : 0 < n) (hε : 0 ≤ ε)
    (enough : m * Real.log 2 + Real.log (M / δ) ≤ n * ε ^ 2) : tvRadius n M m δ ≤ ε := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine Real.sqrt_le_iff.2 ⟨hε, ?_⟩
  rw [div_le_iff₀ hn']
  linarith

omit [DecidableEq Y] in
/-- **`K` yes/no axes have at most `2^K` score vectors.** So the dimension price of the behavior
law is at most `2^K log 2`. This does not depend on the number of possible replies. -/
theorem card_scoreVectors_le (Λ : Characterization Y K)
    (yesNo : ∀ y j, Λ.score y j = 0 ∨ Λ.score y j = 1) : #(univ.image Λ.score) ≤ 2 ^ K := by
  have inside : univ.image Λ.score ⊆ Fintype.piFinset fun _ : Fin K => ({0, 1} : Finset ℝ) := by
    intro z hz
    obtain ⟨y, -, rfl⟩ := mem_image.1 hz
    exact Fintype.mem_piFinset.2 fun j => by simpa using yesNo y j
  refine (card_le_card inside).trans_eq ?_
  simp [Fintype.card_piFinset]

/-! ### Sanity check: a search with total variation -/

/-- Two characterizations with one axis: a constant one, and the question whether the reply is
`1`. -/
def pairAxes : Fin 2 → Characterization (Fin 2) 1 :=
  ![⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩, secondReply]

/-- In the running example the constant characterization has objective `0`, and the question has
objective at least `1/4`. -/
theorem pairAxes_objective :
    discoveryObjective lawTV (pairLaw 1) (equalRest univ 1 pairLaw) (pairAxes 0) = 0 ∧
      1 / 4 ≤ discoveryObjective lawTV (pairLaw 1) (equalRest univ 1 pairLaw) (pairAxes 1) := by
  have probs := pairSplit.equalRest_isProbabilityVector pairLaw_isProbabilityVector
  have mass : ∑ y, pairLaw 1 y = ∑ y, equalRest univ 1 pairLaw y :=
    (pairLaw_isProbabilityVector 1).2.trans probs.2.symm
  refine ⟨?_, ?_⟩
  · have single : univ.image (pairAxes 0).score = {fun _ => 0} := by
      ext z
      simp [pairAxes, eq_comm]
    rw [discoveryObjective, ← viewTV_score, viewTV, single, sum_singleton]
    simp [pairAxes, mass]
  · refine le_trans ?_ (abs_axisMean_sub_le_lawTV (pairAxes 1) mass 0)
    exact pairFamily_gaps.2.ge.trans (le_abs_self _)

/-- **Sanity check for the excess risk of total variation.** The family pairs the split of the
running example with the two characterizations. Each has at most two score vectors. With `400`
replies per group, a best selection exists, and every best selection returns the informative
characterization with probability at least `9/10`. So all hypotheses of `behaviorTV_excess_risk`
hold in a case where the choice matters. -/
theorem behaviorTV_nondegenerate :
    let objective := fun (ω : Fin 2 × Fin 400 → Fin 2) (t : Fin 2) =>
      discoveryObjective lawTV (empiricalLaw ω 1) (equalRest univ 1 (empiricalLaw ω)) (pairAxes t)
    (∃ best : (Fin 2 × Fin 400 → Fin 2) → Fin 2, ∀ ω t, objective ω t ≤ objective ω (best ω)) ∧
      ∀ best : (Fin 2 × Fin 400 → Fin 2) → Fin 2, (∀ ω t, objective ω t ≤ objective ω (best ω)) →
        1 - 1 / 10 ≤ probOf (replyPoolLaw pairLaw 400) (fun ω => best ω = 1) := by
  intro objective
  refine ⟨⟨fun ω => (Finite.exists_max (objective ω)).choose, fun ω =>
    (Finite.exists_max (objective ω)).choose_spec⟩, fun best hbest => ?_⟩
  have vectors : ∀ t, #(univ.image (pairAxes t).score) ≤ 2 := fun t =>
    card_scoreVectors_le (pairAxes t) fun y j => by
      fin_cases t
      · exact Or.inl rfl
      · change (if y = 1 then (1 : ℝ) else 0) = 0 ∨ (if y = 1 then (1 : ℝ) else 0) = 1
        split_ifs <;> simp
  have risk := behaviorTV_excess_risk pairLaw_isProbabilityVector (n := 400) (by norm_num)
    (fun _ : Fin 2 => pairSplit) pairAxes vectors (δ := 1 / 10) (by norm_num) hbest
  have radius_lt : tvRadius 400 (Fintype.card (Fin 2)) 2 (1 / 10) < 1 / 8 := by
    have eighty : 2 * Real.log 2 + Real.log 20 = Real.log 40 + Real.log 2 := by
      rw [show (40 : ℝ) = 2 * 20 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
      ring
    rw [tvRadius, Real.sqrt_lt' (by norm_num), Fintype.card_fin]
    norm_num
    linarith [log_forty_lt, Real.log_two_lt_d9]
  refine risk.trans (probOf_mono
    (replyPoolLaw_isProbabilityVector pairLaw_isProbabilityVector 400).1 fun ω near => ?_)
  -- The constant characterization cannot win, because the winner has a positive objective.
  by_contra other
  have zero : best ω = 0 := by
    generalize best ω = b at other
    fin_cases b
    · rfl
    · exact absurd rfl other
  have lower := near 1
  rw [zero] at lower
  change discoveryObjective lawTV (pairLaw 1) (equalRest univ 1 pairLaw) (pairAxes 1) ≤
    discoveryObjective lawTV (pairLaw 1) (equalRest univ 1 pairLaw) (pairAxes 0) + _ at lower
  linarith [pairAxes_objective.1, pairAxes_objective.2]

end LeanInterp.DifferentialTreatment.UniformDiscovery
