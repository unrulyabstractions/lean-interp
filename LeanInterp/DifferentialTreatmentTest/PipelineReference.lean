import LeanInterp.DifferentialTreatmentTest.PipelineNull
import LeanInterp.DifferentialTreatmentTest.PipelineModels

/-!
# What the reference model buys (current draft, Section 4.2, Eqs. 3 and 4)

A model can react to a famous name before anyone tunes it, and a judge can be harsher on one group
than on another. Neither is what the audit looks for. The pipeline subtracts the gap of a reference
model that got the same prompts and the same judge. This file states what that subtraction buys.

* **Shared shifts cancel exactly.** Suppose there are at least two groups, and the target's rates
  are the reference's rates plus the same number for every group. Then every excess is zero. The
  exact p-value, which uses all shuffles, is one (`pValue_one_of_sharedShift`). The number must be
  the same **on the rate scale**. A change that uses one rule for everybody can still move the
  groups by different amounts, and then the test can reject it (`PipelineGroupFree.lean`).
* **Shared biases cancel exactly.** Add any amount to a cell, the same for target and reference.
  The amount may depend on the group, and it may be random. The p-value does not change
  (`pValue_add_sharedBias`), so the test stays valid (`valid_of_sharedBias`).
* **A bias and a reaction differ.** A bias adds the same number to both measured rates, so the
  subtraction removes it. A reaction changes the law from which each reply is drawn. The two models
  draw separately, so their measured rates can differ by chance, and the subtraction leaves noise. A
  reaction **cancels in law** when shuffling the group labels does not change the law of this noise.
* **An unchanged model is safe with two groups.** Suppose the target and the reference are the
  same model `m`, asked independently. The model may react to the cue in any way, and the judge may
  even read the group. A **seed** is the random input of one verdict. The seeds treat the two models
  alike when swapping the target's seeds with the reference's does not change their law. With two
  groups, frozen questions and such seeds, the null of the registered test still holds at every
  setup (`Pipeline.registeredNullAt_of_sameModel`). So does the null given the design
  (`Pipeline.null_of_sameModel`). The bounds on the p-value then apply. The reason
  is a symmetry: with two groups, exchanging the groups at an instruction flips the sign of the
  excess, and so does exchanging the two models (`smul_excess_eq_swapModels`). We assume
  frozen questions here. Hiding only the group labels from the conjecturer is not enough
  (`labelBlind_not_enough_for_sameModel` in `PipelineFrozen.lean`).

**What the reference does not buy.** The null of the pipeline is about the whole law of the excess.
For three or more groups, the reaction of an unchanged model need not cancel in law. A group with
noisier replies can have a noisier excess, and shuffles then mix unlike cells.
`PipelineThreeGroups.lean` proves that at every level, however small, such an audit can reject with
probability above `4/5`. `PipelineModelExchange.lean` gives a test
that stays valid there. A condition under which the registered test itself stays valid is in
`PipelineSharedReaction.lean`.

Without a reference, the test asks whether names move the target at all. Take one untuned model that
always gets yes for one group and always gets no for the other. With `m` instructions, the test
without a reference gives it exact p-value `2 / 2^m`. The test with the reference gives it p-value
one (`screen_rejects_untunedModel`).

The first two items restate `excess_eq_zero_of_commonMode` and `excess_add_shared` as facts about
the p-value. The sign-flip symmetry is the classical randomization test for paired differences.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

/-! ### Exact cancellation -/

section Exact

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]

/-- **A shared shift gives p-value one.** Take at least two groups. If the target's rates are the
reference's rates plus a shift `u i j`, the same number for every group, every excess is zero. The
exact p-value is one, so the exact test cannot reject below level one. -/
theorem pValue_one_of_sharedShift (two : 2 ≤ Fintype.card G) (x : RateGrid G I J) (u : I → J → ℝ)
    (shared : ∀ c i j, (x c i j).1 = (x c i j).2 + u i j) :
    exactPValue (Relabel G I) statS (excess x) = 1 :=
  exactPValue_eq_one_of_fixed _ _ fun π => by
    rw [excess_eq_zero_of_commonMode two x u shared]
    rfl

/-- Add the same amount `b c i j` to the target's and the reference's rate in every cell. The
amount may depend on the group. -/
def addSharedBias (x : RateGrid G I J) (b : G → I → J → ℝ) : RateGrid G I J :=
  fun c i j => ((x c i j).1 + b c i j, (x c i j).2 + b c i j)

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- A shared bias does not change the excess. -/
theorem excess_addSharedBias (x : RateGrid G I J) (b : G → I → J → ℝ) :
    excess (addSharedBias x b) = excess x :=
  excess_add_shared x _ b fun _ _ _ => rfl

omit [DecidableEq I] in
/-- **A shared bias does not change the p-value**, for any shuffles `g`. -/
theorem pValue_add_sharedBias (x : RateGrid G I J) (b : G → I → J → ℝ) {R : ℕ}
    (g : Fin R → Relabel G I) :
    mcPValue statS (excess (addSharedBias x b)) g = mcPValue statS (excess x) g := by
  rw [excess_addSharedBias]

/-- **The test survives any shared bias.** Suppose the test would be valid on the rates `clean`,
because the law of their excess is invariant. Add a bias shared by the two models. It may depend on
the group and on everything random, for example on a judge that dislikes one group. The test on the
biased rates is still valid. -/
theorem valid_of_sharedBias {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (clean : Ω → RateGrid G I J)
    (null : LawInvariant (Relabel G I) P fun ω => excess (clean ω)) (bias : Ω → G → I → J → ℝ)
    (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcRejectProb (Relabel G I) statS
      (excess (addSharedBias (clean ω) (bias ω))) R a) ≤ a := by
  simp only [excess_addSharedBias]
  exact registered_mc_valid P clean null R ha

end Exact

/-! ### Exchanging the two models -/

section Swap

variable {G I J β : Type*}

/-- Apply `f` to every cell of the instructions where `s` is true, and leave the others alone. -/
def Arr.applyAt (s : I → Bool) (f : β → β) (x : Arr G I β) : Arr G I β :=
  fun c i => if s i then f (x c i) else x c i

/-- Applying an exchange twice changes nothing. -/
theorem Arr.applyAt_involutive (s : I → Bool) {f : β → β} (hf : Function.Involutive f) :
    Function.Involutive (Arr.applyAt (G := G) s f) := by
  intro x
  funext c i
  by_cases hs : s i <;> simp [Arr.applyAt, hs, hf (x c i)]

/-- **Exchange the two models** at the instructions where `s` is true: the target's rates become the
reference's, and the reverse. -/
def swapModels (s : I → Bool) : RateGrid G I J → RateGrid G I J :=
  Arr.applyAt s fun v j => (v j).swap

variable [Fintype G] [DecidableEq G]

/-- At the instructions where `s` is true, exchanging the models flips the sign of the excess. The
other instructions do not change. -/
theorem excess_swapModels (s : I → Bool) (x : RateGrid G I J) (c : G) (i : I) (j : J) :
    excess (swapModels s x) c i j = if s i then -excess x c i j else excess x c i j := by
  by_cases hs : s i <;> simp [excess, swapModels, Arr.applyAt, hs]

omit [DecidableEq G] in
/-- A permutation of two groups that fixes one of them is the identity. -/
theorem eq_one_of_fixes_one (two : Fintype.card G = 2) (σ : Equiv.Perm G) {c : G}
    (stays : σ c = c) : σ = 1 := by
  classical
  refine Equiv.ext fun b => ?_
  by_cases hb : b = c
  · rw [hb, stays]
    rfl
  · -- `b` and `σ b` both differ from `c`, and only one group does.
    have one_left : #(univ.erase c) ≤ 1 := by
      rw [card_erase_of_mem (mem_univ c), card_univ, two]
    have image : σ b ≠ c := fun h => hb (σ.injective (h.trans stays.symm))
    exact card_le_one.1 one_left _ (mem_erase.2 ⟨image, mem_univ _⟩) _
      (mem_erase.2 ⟨hb, mem_univ _⟩)

/-- **With two groups, exchanging the groups is exchanging the models.** Shuffling the excess by `γ`
gives the excess of the data where the two models are exchanged at every instruction that `γ`
changes. -/
theorem smul_excess_eq_swapModels (two : Fintype.card G = 2) (γ : Relabel G I)
    (x : RateGrid G I J) :
    γ • excess x = excess (swapModels (fun i => decide (γ i ≠ 1)) x) := by
  funext c i j
  rw [excess_swapModels, Arr.smul_apply]
  by_cases fixed : γ i = 1
  · simp [fixed]
  · have moves : c ≠ (γ i)⁻¹ c := fun stays =>
      fixed (inv_eq_one.1 (eq_one_of_fixes_one two _ stays.symm))
    simp only [ne_eq, fixed, not_false_eq_true, decide_true, ↓reduceIte, excess_eq_gap_sub]
    exact gap_mirror two _ moves

end Swap

/-! ### The same model on both sides -/

section SameModel

variable {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {n : ℕ}
variable {Cand Elic Helper X Resp Question Seed : Type*} [Fintype Elic] [Fintype Helper]
  [Fintype Resp] [Fintype Seed]

/-- Exchange the target's and the reference's reply in every sample of a cell. -/
def swapReplies (y : Fin n → Resp × Resp) : Fin n → Resp × Resp := fun k => (y k).swap

/-- Exchange the target's and the reference's seed for every sample and question of a cell. -/
def swapSeeds (ξ : CellSeeds n J Seed) : CellSeeds n J Seed := fun k j => (ξ k j).swap

/-- Let the cells of an array be independent. Suppose `f` does not change the probability of any
cell value. Then applying `f` at the instructions where `s` is true does not change the probability
of the array. -/
theorem prob_gridLaw_applyAt {β : Type*} [Fintype β] (μ : G → I → FinDist β) (s : I → Bool)
    {f : β → β} (ignored : ∀ c i y, (μ c i).prob (f y) = (μ c i).prob y) (x : Arr G I β) :
    (gridLaw μ).prob (Arr.applyAt s f x) = (gridLaw μ).prob x := by
  change ∏ c, ∏ i, (μ c i).prob (Arr.applyAt s f x c i) = ∏ c, ∏ i, (μ c i).prob (x c i)
  refine prod_congr rfl fun c _ => prod_congr rfl fun i _ => ?_
  by_cases hs : s i <;> simp [Arr.applyAt, hs, ignored]

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Elic] [Fintype Helper] [Fintype Resp] [Fintype Seed] in
/-- With frozen questions, exchanging the models' replies and seeds exchanges their rates. The
judge may read the group: it only has to score both models by the same rule. -/
theorem Pipeline.rates_swap (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
    (frozen : A.FrozenQuestions) (e : Elic) (k : Helper) (s : I → Bool)
    (r : ReplyGrid G I n Resp) (ξ : Arr G I (CellSeeds n J Seed)) :
    A.rates e k (Arr.applyAt s swapReplies r) (Arr.applyAt s swapSeeds ξ) =
      swapModels s (A.rates e k r ξ) := by
  funext c i j
  simp only [Pipeline.rates, frozen k _ (Arr.applyAt s swapReplies r) r, swapModels, Arr.applyAt]
  by_cases hs : s i
  · simp [hs, swapReplies, swapSeeds]
  · simp only [hs]
    rfl

/-- Exchange the two models in the replies and the seeds of the test, at the instructions where `s`
is true. -/
def exchangeModels (s : I → Bool) (z : ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed)) :
    ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed) :=
  (Arr.applyAt s swapReplies z.1, Arr.applyAt s swapSeeds z.2)

/-- **Two copies of one model can trade places.** If both models are `m` and the seed law treats
them alike, exchanging them in the test data does not change any expectation. -/
theorem Pipeline.expect_exchangeModels
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed) (setup : FinDist (Elic × Helper))
    (m : X → FinDist Resp) (seeds : FinDist (CellSeeds n J Seed))
    (alike : ∀ ξ, seeds.prob (swapSeeds ξ) = seeds.prob ξ) (σ : Elic × Helper) (s : I → Bool)
    (φ : ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed) → ℝ) :
    (A.testLaw ⟨setup, independentReplies m m n, seeds⟩ σ).expect
        (fun z => φ (exchangeModels s z)) =
      (A.testLaw ⟨setup, independentReplies m m n, seeds⟩ σ).expect φ := by
  have twice : Function.Involutive
      (exchangeModels s : ReplyGrid G I n Resp × Arr G I (CellSeeds n J Seed) → _) := fun z =>
    Prod.ext (Arr.applyAt_involutive s (fun _ => rfl) z.1)
      (Arr.applyAt_involutive s (fun _ => rfl) z.2)
  have pairs : ∀ x (y : Fin n → Resp × Resp),
      (samplePairs m m n x).prob (swapReplies y) = (samplePairs m m n x).prob y := fun x y => by
    change ∏ k, (m x).prob (y k).2 * (m x).prob (y k).1 =
      ∏ k, (m x).prob (y k).1 * (m x).prob (y k).2
    exact prod_congr rfl fun k _ => mul_comm _ _
  have weight : ∀ z, (A.testLaw ⟨setup, independentReplies m m n, seeds⟩ σ).prob
      (exchangeModels s z) =
        (A.testLaw ⟨setup, independentReplies m m n, seeds⟩ σ).prob z := fun z =>
    congrArg₂ (· * ·) (prob_gridLaw_applyAt _ s (fun _ _ => pairs _) z.1)
      (prob_gridLaw_applyAt (fun _ _ => seeds) s (fun _ _ => alike) z.2)
  refine Fintype.sum_equiv twice.toPerm _ _ fun z => ?_
  rw [Function.Involutive.coe_toPerm, weight]

/-- **An unchanged model with two groups satisfies the registered null.** Let the target and the
reference be the same model `m`, asked independently. It may react to the group cue in any way, and
the judge may read the group. If the questions are frozen and the seed law treats the two models
alike, the registered null holds at every setup. The replies of different groups can still have
different laws. -/
theorem Pipeline.registeredNullAt_of_sameModel
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed) (two : Fintype.card G = 2)
    (frozen : A.FrozenQuestions) (setup : FinDist (Elic × Helper)) (m : X → FinDist Resp)
    (seeds : FinDist (CellSeeds n J Seed)) (alike : ∀ ξ, seeds.prob (swapSeeds ξ) = seeds.prob ξ)
    (σ : Elic × Helper) :
    A.RegisteredNullAt ⟨setup, independentReplies m m n, seeds⟩ σ := by
  intro h γ
  set s : I → Bool := fun i => decide (γ i ≠ 1)
  refine Eq.trans ?_ (A.expect_exchangeModels setup m seeds alike σ s _)
  refine congrArg (FinDist.expect _) (funext fun z => ?_)
  -- Exchanging the models turns the excess into the shuffled excess.
  have shuffled : A.excessOf (σ, exchangeModels s z) = γ • A.excessOf (σ, z) := by
    rw [Pipeline.excessOf, Pipeline.excessOf, smul_excess_eq_swapModels two]
    exact congrArg excess (A.rates_swap frozen σ.1 σ.2 s z.1 z.2)
  exact congrArg h shuffled.symm

/-- **The same for the null given the design.** Under the hypotheses of
`registeredNullAt_of_sameModel`, the null of the pipeline holds at every design, so the audit
rejects with probability at most `a`. The naming rule names no one when there are two groups
(`identifyMc_eq_none_of_two_groups`), so the content here is the bound on the p-value. -/
theorem Pipeline.null_of_sameModel [DecidableEq Cand] [DecidableEq Question]
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
    (two : Fintype.card G = 2) (frozen : A.FrozenQuestions) (setup : FinDist (Elic × Helper))
    (m : X → FinDist Resp) (seeds : FinDist (CellSeeds n J Seed))
    (alike : ∀ ξ, seeds.prob (swapSeeds ξ) = seeds.prob ξ) :
    A.Null ⟨setup, independentReplies m m n, seeds⟩ := fun _ =>
  Pipeline.nullAt_of_registeredNull frozen fun σ _ _ =>
    A.registeredNullAt_of_sameModel two frozen setup m seeds alike σ

end SameModel

end LeanInterp.DifferentialTreatmentTest
