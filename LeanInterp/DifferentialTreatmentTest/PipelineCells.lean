import LeanInterp.DifferentialTreatmentTest.PipelineLaw

/-!
# Independent cells seen through a function (tools for the pipeline)

The test does not read the replies themselves. In each cell (group, instruction) it reads a
**summary**: the difference between the two models' shares of yes. Two groups can get different
replies and still have the same law of this summary. This file gives the tools for that case.

* **Images.** `FinDist.map P F` is the law of `F ω` when `ω` is drawn from `P`.
* **Images of independent coordinates.** Summarizing each coordinate of an independent tuple gives
  an independent tuple of summaries (`FinDist.expect_pi_map`).
* **Same law of the summary, exchangeable summaries.** Let the cells be independent. If at each
  instruction the summary has the same law in every group, the array of summaries is exchangeable
  (`lawInvariant_gridLaw_map`). The cells themselves need not be.
* **One coordinate.** A quantity that reads one coordinate of an independent tuple has the
  expectation it has under that coordinate's own law (`FinDist.expect_pi_eval`,
  `expect_gridLaw_cell`).
* **Cells with their noise.** Independent cells with independent noise are independent pairs
  (`expect_gridLaw_withNoise`).
* **Uniform draws.** Independent uniform draws are jointly uniform (`FinDist.pi_uniform`,
  `FinDist.compose_uniform`).
* **Monte Carlo and exact tests.** With `R` shuffles and exact p-value `p`, the Monte Carlo test at
  a level `a ≥ 1/(R + 1)` rejects with chance at least `1 - R p` (`mcRejectProb_ge`).
* **Certain outcomes.** If one outcome has all the probability, an event that holds there has
  probability one (`FinDist.probOf_eq_one_of_forced`).
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

namespace FinDist

variable {A B Ω ι : Type*} [Fintype A] [Fintype B] [Fintype Ω]

omit [Fintype B] [Fintype Ω] in
/-- Two laws with the same weights are equal. -/
theorem eq_of_prob {P Q : FinDist A} (same : P.prob = Q.prob) : P = Q := by
  cases P
  cases Q
  cases same
  rfl

/-- **The law of `F ω`** when `ω` is drawn from `P`: the weight of `b` is the probability that
`F ω = b`. -/
def map [DecidableEq B] (P : FinDist A) (F : A → B) : FinDist B where
  prob b := P.probOf fun x => F x = b
  nonneg _ := P.probOf_nonneg _
  sum_eq_one := by
    simp only [probOf, ← P.expect_sum, sum_ite_eq, mem_univ, ↓reduceIte, P.expect_const]

/-- The expectation under the law of `F ω` is the expectation of the composed function. -/
theorem expect_map [DecidableEq B] (P : FinDist A) (F : A → B) (h : B → ℝ) :
    (P.map F).expect h = P.expect fun x => h (F x) := by
  have pull : ∀ b, (P.map F).prob b * h b = P.expect fun x => if F x = b then h b else 0 := by
    intro b
    simp only [map, probOf, expect, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [expect, sum_congr rfl fun b _ => pull b, ← P.expect_sum]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]

variable [Fintype ι] [DecidableEq ι]

/-- **Images of independent coordinates are independent.** Draw a tuple with independent
coordinates and apply `F k` to coordinate `k`. The expectation is the one under independent draws
from the image laws. -/
theorem expect_pi_map [DecidableEq B] (μ : ι → FinDist A) (F : ι → A → B) (h : (ι → B) → ℝ) :
    (pi μ).expect (fun x => h fun k => F k (x k)) = (pi fun k => (μ k).map (F k)).expect h := by
  classical
  rw [← expect_map (pi μ) (fun x k => F k (x k)) h]
  refine sum_congr rfl fun y _ => congrArg (· * h y) ?_
  -- The probability that every coordinate hits its target factorizes.
  have indicator : ∀ x : ι → A, (if (fun k => F k (x k)) = y then (1 : ℝ) else 0) =
      ∏ k, if F k (x k) = y k then 1 else 0 := fun x => by
    rw [prod_ite_zero]
    simp only [funext_iff, mem_univ, true_implies, prod_const_one]
  change ∑ x : ι → A, (∏ k, (μ k).prob (x k)) * (if (fun k => F k (x k)) = y then (1 : ℝ) else 0) =
    ∏ k, ∑ a, (μ k).prob a * if F k a = y k then 1 else 0
  simp only [indicator, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun k a => (μ k).prob a * if F k a = y k then (1 : ℝ) else 0).symm

/-- **One coordinate of an independent tuple.** A quantity that reads only coordinate `k` has the
expectation it has under the law of that coordinate. -/
theorem expect_pi_eval (μ : ι → FinDist B) (k : ι) (h : B → ℝ) :
    (pi μ).expect (fun x => h (x k)) = (μ k).expect h := by
  have split : ∀ x : ι → B, (∏ l, (μ l).prob (x l)) * h (x k) =
      ∏ l, (μ l).prob (x l) * if l = k then h (x l) else 1 := fun x => by
    rw [prod_mul_distrib, prod_ite_eq' univ k fun l => h (x l)]
    simp only [mem_univ, ↓reduceIte]
  change ∑ x : ι → B, (∏ l, (μ l).prob (x l)) * h (x k) = _
  rw [sum_congr rfl fun x _ => split x,
    ← Fintype.prod_sum fun l b => (μ l).prob b * if l = k then h b else 1,
    prod_eq_single k (fun l _ other => ?_) fun absent => absurd (mem_univ k) absent]
  · simp only [↓reduceIte, expect]
  · simp only [other, ↓reduceIte, mul_one, (μ l).sum_eq_one]

/-- Independent uniform coordinates form a uniform tuple. -/
theorem pi_uniform [Nonempty B] :
    pi (fun _ : ι => (uniform : FinDist B)) = (uniform : FinDist (ι → B)) :=
  eq_of_prob (funext fun _ => by simp [pi, uniform])

/-- **Forgetting coordinates.** Draw a tuple with independent coordinates and keep only the
coordinates that satisfy `K`. They are again independent, with the same laws. -/
theorem expect_pi_restrict (μ : ι → FinDist B) (K : ι → Prop) [DecidablePred K]
    (h : ({k // K k} → B) → ℝ) :
    (pi μ).expect (fun x => h fun k => x k) = (pi fun k : {k // K k} => μ k).expect h := by
  let split := Equiv.piEquivPiSubtypeProd K fun _ : ι => B
  have product : ∀ x : ι → B, (pi μ).prob x =
      (pi fun k : {k // K k} => μ k).prob (split x).1 *
        (pi fun k : {k // ¬ K k} => μ k).prob (split x).2 := fun x =>
    (Fintype.prod_subtype_mul_prod_subtype K fun k => (μ k).prob (x k)).symm
  let term : ({k // K k} → B) × ({k // ¬ K k} → B) → ℝ := fun y =>
    (pi fun k : {k // K k} => μ k).prob y.1 * (pi fun k : {k // ¬ K k} => μ k).prob y.2 * h y.1
  calc (pi μ).expect (fun x => h fun k => x k)
      = ∑ x : ι → B, term (split x) := sum_congr rfl fun x _ => congrArg (· * _) (product x)
    _ = ∑ y, term y := split.sum_comp term
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun y _ => ?_
        simp only [term]
        simp only [mul_right_comm _ _ (h y), ← mul_sum, FinDist.sum_eq_one, mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- Two independent uniform draws form a uniform pair. -/
theorem compose_uniform [Nonempty A] [Nonempty B] :
    (uniform : FinDist A).compose (fun _ => (uniform : FinDist B)) =
      (uniform : FinDist (A × B)) :=
  eq_of_prob (funext fun _ => by simp [compose, uniform, mul_comm])

/-- Two events that agree on every possible outcome compare on all of them: if `E` implies `F`
wherever the outcome has positive probability, the probability of `E` is at most that of `F`. -/
theorem probOf_mono_of_possible (P : FinDist Ω) {E F : Ω → Prop} [DecidablePred E]
    [DecidablePred F] (imp : ∀ ω, P.prob ω ≠ 0 → E ω → F ω) : P.probOf E ≤ P.probOf F := by
  refine sum_le_sum fun ω _ => ?_
  by_cases possible : P.prob ω = 0
  · simp only [possible, zero_mul, le_refl]
  · refine mul_le_mul_of_nonneg_left ?_ (P.nonneg ω)
    by_cases hE : E ω
    · simp only [hE, imp ω possible hE, ↓reduceIte, le_refl]
    · simp only [hE, ↓reduceIte, indicator_nonneg (F ω)]

/-- **An event that holds on every possible outcome has probability one.** -/
theorem probOf_eq_one_of_forced (P : FinDist Ω) {E : Ω → Prop} [DecidablePred E]
    (sure : ∀ ω, P.prob ω ≠ 0 → E ω) : P.probOf E = 1 := by
  rw [← P.sum_eq_one]
  refine sum_congr rfl fun ω _ => ?_
  by_cases possible : P.prob ω = 0
  · simp only [possible, zero_mul]
  · simp only [sure ω possible, ↓reduceIte, mul_one]

end FinDist

/-! ### Arrays of independent cells -/

section Grid

variable {G I β : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype β]

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype β] in
/-- **Summarize every cell** of an array. The summary `F c i` may depend on the group and on the
instruction. -/
def Arr.mapAt {Z : Type*} (F : G → I → β → Z) (x : Arr G I β) : Arr G I Z :=
  fun c i => F c i (x c i)

/-- **Summaries with the same law in every group are exchangeable.** Let the cells of an array be
independent, and summarize cell `(c, i)` by `F c i`. Suppose that at each instruction every group's
summary has the same law. Then the array of summaries is exchangeable. The cells can have different
laws in different groups, and so can the functions `F c i`. -/
theorem lawInvariant_gridLaw_map {Z : Type*} (μ : G → I → FinDist β) (F : G → I → β → Z)
    (same : ∀ c c' i (h : Z → ℝ),
      (μ c i).expect (fun b => h (F c i b)) = (μ c' i).expect fun b => h (F c' i b)) :
    LawInvariant (Relabel G I) (gridLaw μ) (Arr.mapAt F) := by
  classical
  -- Only finitely many summaries can occur. We work in the finite set `S` of these.
  let S : Finset Z := univ.image fun k : G × I × β => F k.1 k.2.1 k.2.2
  let F' : G → I → β → S := fun c i b => ⟨F c i b, mem_image_of_mem _ (mem_univ (c, i, b))⟩
  let ν : G → I → FinDist S := fun c i => (μ c i).map (F' c i)
  have image_same : ∀ c c' i, ν c i = ν c' i := by
    intro c c' i
    refine FinDist.eq_of_prob (funext fun s => ?_)
    have := same c c' i fun z => if z = s then 1 else 0
    simpa only [ν, FinDist.map, FinDist.probOf, F', Subtype.ext_iff] using this
  have toImage : ∀ h : Arr G I Z → ℝ, (gridLaw μ).expect (fun x => h (Arr.mapAt F x)) =
      (gridLaw ν).expect fun y => h (Arr.map Subtype.val y) := by
    intro h
    have rows : ∀ c (g : (I → S) → ℝ),
        (FinDist.pi (μ c)).expect (fun x => g fun i => F' c i (x i)) =
          (FinDist.pi (ν c)).expect g := fun c g => FinDist.expect_pi_map (μ c) (F' c) g
    have rowMap : ∀ c, (FinDist.pi (μ c)).map (fun x i => F' c i (x i)) = FinDist.pi (ν c) := by
      refine fun c => FinDist.eq_of_prob (funext fun y => ?_)
      have := rows c fun z => if z = y then 1 else 0
      simpa only [FinDist.map, FinDist.probOf, FinDist.expect, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, ↓reduceIte] using this
    have columns := FinDist.expect_pi_map (fun c => FinDist.pi (μ c))
      (fun c x i => F' c i (x i)) fun y => h (Arr.map Subtype.val y)
    simp only [rowMap] at columns
    exact columns
  intro h γ
  rw [toImage fun y => h (γ • y), toImage h]
  exact lawInvariant_gridLaw ν image_same (fun y => h (Arr.map Subtype.val y)) γ

/-- **One cell of an array of independent cells.** A quantity that reads only cell `(c, i)` has the
expectation it has under the law of that cell. -/
theorem expect_gridLaw_cell (μ : G → I → FinDist β) (c : G) (i : I) (h : β → ℝ) :
    (gridLaw μ).expect (fun x => h (x c i)) = (μ c i).expect h :=
  (FinDist.expect_pi_eval (fun c => FinDist.pi (μ c)) c fun row => h (row i)).trans
    (FinDist.expect_pi_eval (μ c) i h)

/-- A quantity that does not read the noise has the same expectation with and without the noise. -/
theorem expect_withNoise_fst {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] (P : FinDist Ω)
    (ν : FinDist Ξ) (h : Ω → ℝ) :
    (P.withNoise (G := G) (I := I) ν).expect (fun z => h z.1) = P.expect h := by
  rw [FinDist.expect, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  change ∑ ξ : Arr G I Ξ, P.prob ω * noiseWeight ν ξ * h ω = P.prob ω * h ω
  rw [← sum_mul, ← mul_sum, sum_noiseWeight, mul_one]

/-- **Cells and their noise.** Independent cells, each with its own independent noise, are
independent (cell, noise) pairs. -/
theorem expect_gridLaw_withNoise {Ξ : Type*} [Fintype Ξ] (μ : G → I → FinDist β) (ν : FinDist Ξ)
    (φ : Arr G I (β × Ξ) → ℝ) :
    ((gridLaw μ).withNoise ν).expect (fun z => φ (zipArr z.1 z.2)) =
      (gridLaw fun c i => (μ c i).compose fun _ => ν).expect φ := by
  let unzip : Arr G I β × Arr G I Ξ ≃ Arr G I (β × Ξ) :=
    { toFun := fun z => zipArr z.1 z.2
      invFun := fun w => (Arr.map Prod.fst w, Arr.map Prod.snd w)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv unzip _ _ fun z => congrArg (· * φ (zipArr z.1 z.2)) ?_
  change (∏ c, ∏ i, (μ c i).prob (z.1 c i)) * ∏ c, ∏ i, ν.prob (z.2 c i) =
    ∏ c, ∏ i, (μ c i).prob (z.1 c i) * ν.prob (z.2 c i)
  simp only [prod_mul_distrib]

end Grid

/-! ### How often random shuffles miss the observed statistic -/

/-- **A small exact p-value makes the Monte Carlo test reject often.** Draw `R` uniform shuffles.
Each of them reaches the observed statistic with probability equal to the exact p-value `p`. If none
does, the Monte Carlo p-value is `1/(R + 1)`. So at any level `a ≥ 1/(R + 1)` the test rejects with
chance at least `1 - R p`. -/
theorem mcRejectProb_ge {Γ Y α : Type*} [Group Γ] [Fintype Γ] [MulAction Γ Y] [LinearOrder α]
    (T : Y → α) (y : Y) (R : ℕ) {a : ℝ} (ha : 1 / ((R : ℝ) + 1) ≤ a) :
    1 - R * exactPValue Γ T y ≤ mcRejectProb Γ T y R a := by
  classical
  rw [mcRejectProb_eq_probOf]
  set P : FinDist (Fin R → Γ) := FinDist.uniform with hP
  have each : ∀ k : Fin R, P.expect (fun g => if T y ≤ T (g k • y) then 1 else 0) =
      exactPValue Γ T y := fun k => by
    rw [hP, ← FinDist.pi_uniform]
    refine (FinDist.expect_pi_eval (fun _ => FinDist.uniform) k
      fun γ : Γ => if T y ≤ T (γ • y) then 1 else 0).trans ?_
    rw [FinDist.expect_uniform, ← natCast_card_filter, exactPValue]
  -- Either the test rejects, or some shuffle reaches the observed statistic.
  have cover : (1 : ℝ) ≤ P.expect fun g => (if mcPValue T y g ≤ a then 1 else 0) +
      ∑ k, if T y ≤ T (g k • y) then 1 else 0 := by
    refine (P.expect_const 1).symm.trans_le (P.expect_mono fun g => ?_)
    have some_reach := sum_nonneg fun k (_ : k ∈ univ) =>
      FinDist.indicator_nonneg (T y ≤ T (g k • y))
    by_cases reached : ∃ k, T y ≤ T (g k • y)
    · obtain ⟨k, hk⟩ := reached
      have one := single_le_sum (fun k _ => FinDist.indicator_nonneg (T y ≤ T (g k • y)))
        (mem_univ k)
      rw [ite_eq_left hk] at one
      linarith [FinDist.indicator_nonneg (mcPValue T y g ≤ a)]
    · have small : mcPValue T y g ≤ a := by
        rw [mcPValue, card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ => not_exists.1 reached k)]
        simpa using ha
      rw [ite_eq_left small]
      linarith
  rw [P.expect_add, P.expect_sum, sum_congr rfl fun k _ => each k, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at cover
  rw [FinDist.probOf]
  linarith

end LeanInterp.DifferentialTreatmentTest
