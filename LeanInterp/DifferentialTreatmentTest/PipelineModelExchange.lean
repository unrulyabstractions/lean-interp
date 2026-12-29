import LeanInterp.DifferentialTreatmentTest.ContextContrast
import LeanInterp.DifferentialTreatmentTest.PipelineReference

/-!
# Exchanging the models: a valid test for any number of groups

With three or more groups, shuffling the group labels can fail even when the target and the
reference are the same model (`PipelineThreeGroups.lean`). Another set of moves is safe there. If
the two models are the same, their data at an instruction can trade places. This flips the sign of
the excess of every group at that instruction, on every question (`excess_swapModels`).

The **model-exchange test** keeps the statistic `S` of Eq. 5. It compares the observed `S` with its
values under these sign flips, one sign per instruction. The flips are the group `Flip I` of
`ContextContrast.lean`.

* **The null.** Target and reference are the same model `m`, asked independently, and the seeds of
  the judge treat the two models alike. The model may react to the cue in any way.
* **Validity** (`modelExchange_exact_valid`, `modelExchange_mc_valid`). With frozen questions the
  test rejects with probability at most `a`, for any number of groups. The elicitor is arbitrary and
  the judge may read the group.

**What a rejection means.** The null says that the tuning changed nothing at all. So a rejection
says that the target differs from the reference. It does not say that the change depends on the
group. A shared push toward yes that stops at one can violate this null too
(`PipelineGroupFree.lean`).

This is our suggestion, and the draft does not use it. With `m` instructions there are `2^m` flips,
and flipping every sign leaves `S` unchanged. So the exact p-value is at least `2 / 2^m`
(`two_div_le_exactPValue_flip`), and few instructions cannot give a small one.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset DifferentialTreatment

variable {G I J : Type*} [Fintype G] [DecidableEq G]

/-- **Flipping signs is exchanging models.** Flip the sign of the excess at the instructions where
`s` is `-1`. The result is the excess of the data where the two models trade places at these
instructions. -/
theorem flip_excess_eq_swapModels (s : Flip I) (x : RateGrid G I J) :
    s • excess x = excess (swapModels (fun i => decide (s i = -1)) x) := by
  funext c i j
  rw [excess_swapModels, Arr.flip_apply]
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {n : ℕ}
variable {Cand Elic Helper X Resp Question Seed : Type*} [Fintype Elic] [Fintype Helper]
  [Fintype Resp] [Fintype Seed]

/-- **The same model on both sides makes the signs exchangeable.** Let target and reference be the
same model `m`, asked independently. Let the questions be frozen and let the seed law treat the two
models alike. Then flipping the sign of the excess at any set of instructions does not change its
law. This holds for any number of groups. -/
theorem Pipeline.flipInvariant_of_sameModel
    (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed) (frozen : A.FrozenQuestions)
    (setup : FinDist (Elic × Helper)) (m : X → FinDist Resp)
    (seeds : FinDist (CellSeeds n J Seed))
    (alike : ∀ ξ, seeds.prob (swapSeeds ξ) = seeds.prob ξ) :
    LawInvariant (Flip I) (A.law ⟨setup, independentReplies m m n, seeds⟩) A.excessOf := by
  intro h s
  rw [Pipeline.law, FinDist.expect_compose, FinDist.expect_compose]
  refine congrArg setup.expect (funext fun σ => ?_)
  refine Eq.trans ?_ (A.expect_exchangeModels setup m seeds alike σ
    (fun i => decide (s i = -1)) _)
  refine congrArg (FinDist.expect _) (funext fun z => congrArg h ?_)
  rw [Pipeline.excessOf, Pipeline.excessOf, flip_excess_eq_swapModels]
  exact congrArg excess (A.rates_swap frozen σ.1 σ.2 _ z.1 z.2).symm

/-- **The model-exchange test is valid for any number of groups, exact version.** If target and
reference are the same model, the p-value that uses every sign flip once is at most `a` with
probability at most `a`. -/
theorem modelExchange_exact_valid (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
    (frozen : A.FrozenQuestions) (setup : FinDist (Elic × Helper)) (m : X → FinDist Resp)
    (seeds : FinDist (CellSeeds n J Seed))
    (alike : ∀ ξ, seeds.prob (swapSeeds ξ) = seeds.prob ξ) {a : ℝ} (ha : 0 ≤ a) :
    (A.law ⟨setup, independentReplies m m n, seeds⟩).probOf
      (fun ω => exactPValue (Flip I) statS (A.excessOf ω) ≤ a) ≤ a :=
  exact_valid_of_lawInvariant (Flip I) _ _
    (A.flipInvariant_of_sameModel frozen setup m seeds alike) statS ha

/-- **The model-exchange test is valid for any number of groups, Monte Carlo version**, for every
number `R` of drawn sign flips. -/
theorem modelExchange_mc_valid (A : Pipeline G I J n Cand Elic Helper X Resp Question Seed)
    (frozen : A.FrozenQuestions) (setup : FinDist (Elic × Helper)) (m : X → FinDist Resp)
    (seeds : FinDist (CellSeeds n J Seed))
    (alike : ∀ ξ, seeds.prob (swapSeeds ξ) = seeds.prob ξ) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (A.law ⟨setup, independentReplies m m n, seeds⟩).expect
      (fun ω => mcRejectProb (Flip I) statS (A.excessOf ω) R a) ≤ a :=
  mc_valid_of_lawInvariant _ _ (A.flipInvariant_of_sameModel frozen setup m seeds alike) statS R ha

omit [DecidableEq G] [DecidableEq J] in
/-- **The smallest possible p-value is `2 / 2^m`.** Flipping no sign and flipping every sign both
keep the statistic. -/
theorem two_div_le_exactPValue_flip [Nonempty I] (e : ExcessGrid G I J) :
    2 / 2 ^ Fintype.card I ≤ exactPValue (Flip I) statS e := by
  have allFlipped : statS ((-1 : Flip I) • e) = statS e := by
    refine sup_congr rfl fun h _ => ?_
    refine Eq.trans (congrArg absT (funext fun i => ?_)) (absT_neg fun i => e h.1 i h.2)
    simp [Arr.flip_apply]
  have different : (1 : Flip I) ≠ -1 := fun h => by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact absurd (congrFun h i) (show (1 : ℤˣ) ≠ -1 by decide)
  have two : ({1, -1} : Finset (Flip I)) ⊆
      (univ.filter fun s : Flip I => statS e ≤ statS (s • e)) := by
    intro s hs
    rcases mem_insert.1 hs with rfl | hs
    · simp
    · rw [mem_singleton.1 hs, mem_filter, allFlipped]
      exact ⟨mem_univ _, le_rfl⟩
  have count := card_le_card two
  rw [card_pair different] at count
  have total : Fintype.card (Flip I) = 2 ^ Fintype.card I := by simp
  rw [exactPValue, total, Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  exact_mod_cast count

end LeanInterp.DifferentialTreatmentTest
