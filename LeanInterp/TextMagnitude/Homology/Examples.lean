import LeanInterp.TextMagnitude.Homology.Degree1
import LeanInterp.TextMagnitude.Homology.Vanishing
import LeanInterp.TextMagnitude.ModelExamples

/-!
# Sanity checks for magnitude homology

The theorems of this folder have hypotheses such as `k ≥ 2` or `ℓ > 0`. Here we check that
they are about nonzero objects. We use the completely random model on two tokens
`A = Bool`, where each of `true`, `false` and `†` has probability `1/3`, with cutoff `N = 3`.

* `H_{1,ℓ}` is nonzero at `ℓ = d(⊥, ⊥true) = ln 3`: the pair `(⊥, ⊥true)` is a covering pair.
* `MC_{2,ℓ}` is nonzero at `ℓ = d(⊥, ⊥true true) = 2 ln 3`: the chain
  `⊥ < ⊥true < ⊥true true` is a generator. Yet `H_{2,ℓ} = 0`, by the vanishing theorem.
* `H_{0,0}` is nonzero: there are texts.
-/

namespace TextMagnitude

open scoped ENNReal NNReal

namespace HomologyExamples

open LanguageModel

/-- The completely random model on `Bool`. -/
noncomputable abbrev model : LanguageModel Bool := LanguageModel.uniform Bool

/-- The text `⊥` with cutoff `3`. -/
def bos : Text Bool 3 := Text.root (by norm_num)

/-- The text `⊥true`. -/
def bosT : Text Bool 3 := bos.extend (some true) rfl (by decide)

/-- The text `⊥true true`. -/
def bosTT : Text Bool 3 := bosT.extend (some true) rfl (by decide)

/-- `⊥true` is `⊥` followed by one symbol. -/
theorem bos_covBy_bosT : bos ⋖ bosT :=
  Text.covBy_iff_exists_extend.2 ⟨some true, rfl, by decide, rfl⟩

/-- `⊥true true` is `⊥true` followed by one symbol. -/
theorem bosT_covBy_bosTT : bosT ⋖ bosTT :=
  Text.covBy_iff_exists_extend.2 ⟨some true, rfl, by decide, rfl⟩

/-- Each step has probability `1/3`, so it has a finite distance. -/
theorem prob_bosT : model.prob bosT bos = 1 / 3 :=
  (model.prob_extend bos (some true) rfl (by decide)).trans (by rw [uniform_next]; norm_num)

/-- The second step also has probability `1/3`. -/
theorem prob_bosTT : model.prob bosTT bosT = 1 / 3 :=
  (model.prob_extend bosT (some true) rfl (by decide)).trans (by rw [uniform_next]; norm_num)

/-- The distance `d(⊥, ⊥true)` is finite. -/
theorem dist_bos_bosT_ne_top : model.dist bos bosT ≠ ⊤ :=
  model.dist_ne_top_iff.2 (by rw [prob_bosT]; norm_num)

/-- The distance `d(⊥, ⊥true true)` is finite: the probability is `1/9`. -/
theorem dist_bos_bosTT_ne_top : model.dist bos bosTT ≠ ⊤ := by
  refine model.dist_ne_top_iff.2 ?_
  rw [← model.prob_mul bos_covBy_bosT.le bosT_covBy_bosTT.le, prob_bosT, prob_bosTT]
  norm_num

/-- The length `ℓ₁ = d(⊥, ⊥true) = ln 3`. -/
noncomputable def lengthOne : ℝ≥0 := (model.dist bos bosT).toNNReal

/-- The length `ℓ₂ = d(⊥, ⊥true true) = 2 ln 3`. -/
noncomputable def lengthTwo : ℝ≥0 := (model.dist bos bosTT).toNNReal

/-- **`H_{1,ℓ₁}` is nonzero.** The pair `(⊥, ⊥true)` is a covering pair of length `ℓ₁`, so
the basis of `Degree1` is nonempty and the rank is positive. -/
theorem finrank_homology_one_pos : 0 < Module.finrank ℤ (model.Homology 3 1 lengthOne) := by
  rw [finrank_homology_one]
  have : Nonempty (model.CoveringPair 3 lengthOne) :=
    ⟨⟨(bos, bosT), bos_covBy_bosT, (ENNReal.coe_toNNReal dist_bos_bosT_ne_top).symm⟩⟩
  exact Nat.card_pos

/-- **`MC_{2,ℓ₂}` is nonzero.** The chain `⊥ < ⊥true < ⊥true true` is a generator of
degree `2` and length `ℓ₂`. -/
theorem nontrivial_chains_two : Nontrivial (model.Chains 3 2 lengthTwo) := by
  have hgen : model.IsGenerator 2 lengthTwo ![bos, bosT, bosTT] :=
    model.isGenerator_triple_iff.2 ⟨⟨bos_covBy_bosT.lt, bosT_covBy_bosTT.lt⟩,
      (ENNReal.coe_toNNReal dist_bos_bosTT_ne_top).symm⟩
  have : Nonempty (model.Generator 3 2 lengthTwo) := ⟨⟨_, hgen⟩⟩
  infer_instance

/-- **The vanishing theorem applies to a nonzero complex.** At `ℓ₂` the chain group of degree
`2` is nonzero, yet `H_{2,ℓ₂} = 0`. -/
theorem chains_two_nontrivial_homology_two_zero :
    Nontrivial (model.Chains 3 2 lengthTwo) ∧ Subsingleton (model.Homology 3 2 lengthTwo) :=
  ⟨nontrivial_chains_two, model.subsingleton_homology_of_two_le le_rfl _⟩

/-- **`H_{0,0}` is nonzero**: its rank is the number of texts, and `⊥` is one. -/
theorem finrank_homology_zero_zero_pos : 0 < Module.finrank ℤ (model.Homology 3 0 0) := by
  rw [finrank_homology_zero_zero]
  exact Fintype.card_pos_iff.2 ⟨bos⟩

end HomologyExamples

end TextMagnitude
