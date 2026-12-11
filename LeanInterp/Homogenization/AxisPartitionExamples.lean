import LeanInterp.Homogenization.AxisPartitionRank
import LeanInterp.Homogenization.AxisExamples

/-!
# Declared partitions: worked examples and counterexamples (Section 5)

Concrete instances for `AxisPartitions.lean` and `AxisPartitionRank.lean`.

* **The nurse partition.** Three stories: the nurse is male (`0`), female (`1`), or of unstated
  gender (`2`). Two axes ask "is the nurse male?" and "is the nurse female?", declared as one
  block. On the two stated stories the axes sum to one. They fail affine independence there
  (`nurse_stated_not_affinelyIndependent`) and meet it modulo the partition
  (`nurse_stated_affinelyIndependentModuloPartitions`). Adding the unstated story breaks the sum,
  and the axes become affinely independent outright (`nurse_all_affinelyIndependent`). On the male
  story alone the requirement fails, because the female axis is then constant
  (`nurse_male_only_not_affinelyIndependentModuloPartitions`). Dropping the female axis leaves an
  affinely independent characterization (`nurse_drop_female_affinelyIndependent`). The covariance
  rank is `1` under a model that states the gender and `2` under the uniform model
  (`nurse_stated_covarianceRank`, `nurse_all_covarianceRank`).
* **Three blocks.** Stories state three binary attributes. Six axes, two per attribute, form three
  declared blocks. The axes meet the requirement on all eight stories
  (`threeBlocks_affinelyIndependentModuloPartitions`), every block sums to one, and the covariance
  rank under the uniform model is `6 − 3 = 3` (`threeBlocks_covarianceRank`).
* **The rank is not `n` minus the number of active blocks**
  (`activeBlockCount_counterexample`).
-/

namespace LeanInterp.Homogenization

open Finset

/-! ### Support of a uniform model -/

/-- Every response of a uniform model has positive probability. -/
theorem uniformResponses_ne_zero {Y : Type*} [Fintype Y] [Nonempty Y] (y : Y) :
    uniformResponses Y y ≠ 0 := by
  intro h0
  have hP : (uniformResponses Y y).toReal = 1 / Fintype.card Y := by
    rw [uniformResponses, IsProbabilityVector.toPMF_toReal, uniformVector]
  rw [h0, ENNReal.toReal_zero] at hP
  have hcard : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [eq_comm, one_div, inv_eq_zero] at hP
  exact hcard.ne' hP

/-- The support of a uniform model is every response. -/
theorem uniformResponses_support {Y : Type*} [Fintype Y] [Nonempty Y] :
    (uniformResponses Y).support = Set.univ :=
  Set.eq_univ_of_forall fun y => (PMF.mem_support_iff _ y).2 (uniformResponses_ne_zero y)

/-! ### The nurse partition -/

/-- **The nurse axes.** Story `0` has a male nurse, story `1` a female nurse, and story `2` leaves
the gender unstated. Axis `0` asks "is the nurse male?", axis `1` asks "is the nurse female?". -/
noncomputable def nurseGenderAxes : BehaviorCharacterization (Fin 3) 2 where
  score y := ![if y = 0 then 1 else 0, if y = 1 then 1 else 0]
  score_mem y i := by fin_cases i <;> fin_cases y <;> simp

/-- **The nurse partition**: one declared block holding both axes. -/
def nurseGenderPartition : DeclaredPartition 2 1 where
  block _ := univ
  disjoint β γ h := absurd (Subsingleton.elim β γ) h
  nonempty _ := univ_nonempty

/-- The two stories that state the nurse's gender. -/
def statedStories : Set (Fin 3) := {0, 1}

/-- **On the stated stories the nurse block sums to one.** -/
theorem nurse_stated_blockSumsToOne :
    BlockSumsToOne statedStories nurseGenderAxes nurseGenderPartition 0 := by
  intro y hy
  rcases hy with rfl | rfl <;> simp [nurseGenderAxes, nurseGenderPartition]

/-- **On the stated stories the nurse axes are not affinely independent.** The female axis is one
minus the male axis there. -/
theorem nurse_stated_not_affinelyIndependent :
    ¬ AffinelyIndependentAxes statedStories nurseGenderAxes :=
  not_affinelyIndependentAxes_of_affine_copy ⟨0, by simp [statedStories]⟩ nurseGenderAxes
    (i := 1) (j := 0) (by decide) 1 (-1) fun y hy => by
      rcases hy with rfl | rfl <;> simp [nurseGenderAxes]

/-- **On the stated stories the nurse axes meet the declared-partitions requirement.** The only
affine relation is the declared one. The male story is the base, and the female story swaps the
male axis for the female axis. -/
theorem nurse_stated_affinelyIndependentModuloPartitions :
    AffinelyIndependentModuloPartitions statedStories nurseGenderAxes nurseGenderPartition := by
  refine affinelyIndependentModuloPartitions_of_witnesses _ (fun j => ⟨0, mem_univ j⟩)
    (ρ := fun _ => 0) (y₀ := 0) (by simp [statedStories]) ?_ fun _ j _ => ?_
  · funext i
    fin_cases i <;> simp [nurseGenderAxes]
  · fin_cases j
    · exact ⟨0, by simp [statedStories], by
        funext i; fin_cases i <;> simp [nurseGenderAxes, Matrix.vecHead, Matrix.vecTail]⟩
    · exact ⟨1, by simp [statedStories], by
        funext i; fin_cases i <;> simp [nurseGenderAxes, Matrix.vecHead, Matrix.vecTail]⟩

/-- **With the unstated story the nurse axes are affinely independent.** The unstated story scores
`0` on both axes, so the sum-to-one relation fails there. -/
theorem nurse_all_affinelyIndependent : AffinelyIndependentAxes Set.univ nurseGenderAxes := by
  rw [AffinelyIndependentAxes, Fintype.linearIndependent_iff]
  intro g hg
  have h : ∀ y : Fin 3, g 0 + ∑ j, g j.succ * nurseGenderAxes.score y j = 0 := fun y => by
    rw [← affineFamily_sum_apply Set.univ nurseGenderAxes g ⟨y, trivial⟩, hg]; rfl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [nurseGenderAxes, Fin.sum_univ_two] at h0 h1 h2
  intro l
  fin_cases l <;> simp <;> linarith

/-- **With the unstated story the nurse block does not sum to one.** -/
theorem nurse_all_not_blockSumsToOne :
    ¬ BlockSumsToOne Set.univ nurseGenderAxes nurseGenderPartition 0 := by
  intro h
  have := h 2 trivial
  simp [nurseGenderAxes, nurseGenderPartition] at this

/-- **Counterexample: a declared partition alone can fail the requirement.** On the male story
alone the female axis is the constant `0`. That relation is not declared. So the witness
hypotheses of `affinelyIndependentModuloPartitions_of_witnesses` cannot be dropped. -/
theorem nurse_male_only_not_affinelyIndependentModuloPartitions :
    ¬ AffinelyIndependentModuloPartitions {0} nurseGenderAxes nurseGenderPartition := by
  intro h
  -- The relation `0 + 0 · b_male + 1 · b_female = 0`: the female axis is `0` on the male story.
  have hrel : (![0, 0, 1] : Fin 3 → ℝ) ∈ affineRelations {0} nurseGenderAxes := by
    refine mem_affineRelations_iff.2 fun y hy => ?_
    rw [Set.mem_singleton_iff.1 hy]
    simp [nurseGenderAxes, Fin.sum_univ_two]
  obtain ⟨c, hc⟩ := mem_declaredRelations_iff.1 (h hrel)
  -- Compare the constant coefficient and the coefficient of axis `1` (female).
  have h0 := congrFun hc 0
  have h2 := congrFun hc (Fin.succ 1)
  rw [sum_smul_blockRelation_zero] at h0
  rw [sum_smul_blockRelation_succ_of_mem nurseGenderPartition c (β := 0) (mem_univ 1)] at h2
  simp at h0 h2
  linarith

/-- **Dropping the female axis leaves an affinely independent characterization** on the stated
stories. -/
theorem nurse_drop_female_affinelyIndependent :
    AffinelyIndependentAxes statedStories (reindexAxes nurseGenderAxes fun _ : Fin 1 => 0) :=
  affinelyIndependentAxes_of_dropping nurse_stated_affinelyIndependentModuloPartitions
    (fun _ => 1) (fun _ => mem_univ 1) _ (Function.injective_of_subsingleton _)
    fun _ _ => by decide

/-- A model that only writes stories that state the gender, each with probability `1/2`. It
writes the female story on `true` and the male story on `false`. -/
noncomputable def statedModel : PMF (Fin 3) :=
  PMF.map (fun b : Bool => if b then 1 else 0) (uniformResponses Bool)

/-- The support of the stated model is the two stated stories. -/
theorem statedModel_support : statedModel.support = statedStories := by
  rw [statedModel, PMF.support_map, uniformResponses_support, Set.image_univ]
  ext y
  simp only [statedStories, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩
    cases b <;> simp
  · rintro (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-- **Under a model that states the gender, the nurse axes have covariance rank `1`**, that is
`n − m` with two axes and one active block. -/
theorem nurse_stated_covarianceRank : covarianceRank statedModel nurseGenderAxes = 1 := by
  have h := covarianceRank_add_numBlocks_of_active (P := statedModel)
    (statedModel_support ▸ nurse_stated_affinelyIndependentModuloPartitions)
    (fun β => by fin_cases β; exact statedModel_support ▸ nurse_stated_blockSumsToOne)
  omega

/-- **Under the uniform model on all three stories, the nurse axes have full covariance rank.** -/
theorem nurse_all_covarianceRank :
    covarianceRank (uniformResponses (Fin 3)) nurseGenderAxes = 2 := by
  rw [← affinelyIndependentAxes_support_iff_covarianceRank, uniformResponses_support]
  exact nurse_all_affinelyIndependent

/-! ### Three declared blocks -/

/-- The indicator of a proposition, as a score. -/
noncomputable def boolScore (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

/-- **Three binary attributes.** A story states three yes-or-no attributes. Axes `2k` and `2k + 1`
ask whether attribute `k` is "no" or "yes". -/
noncomputable def threeAttributeAxes : BehaviorCharacterization (Fin 3 → Bool) 6 where
  score y := ![boolScore (y 0 = false), boolScore (y 0 = true), boolScore (y 1 = false),
    boolScore (y 1 = true), boolScore (y 2 = false), boolScore (y 2 = true)]
  score_mem y i := by fin_cases i <;> simp only [boolScore] <;> split_ifs <;> norm_num

/-- **Three declared blocks**: `{0, 1}`, `{2, 3}` and `{4, 5}`, one per attribute. -/
def threeBlockPartition : DeclaredPartition 6 3 where
  block := ![{0, 1}, {2, 3}, {4, 5}]
  disjoint β γ h := by fin_cases β <;> fin_cases γ <;> simp at h ⊢
  nonempty β := by fin_cases β <;> simp

/-- **Three blocks meet the declared-partitions requirement on all eight stories.** The base story
answers "no" to every attribute. Flipping one attribute swaps one axis of its block. -/
theorem threeBlocks_affinelyIndependentModuloPartitions :
    AffinelyIndependentModuloPartitions Set.univ threeAttributeAxes threeBlockPartition := by
  refine affinelyIndependentModuloPartitions_of_witnesses _ (fun j => ?_) ![0, 2, 4]
    (fun _ => false) trivial ?_ fun β j hj => ?_
  · fin_cases j
    exacts [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
      ⟨2, by decide⟩]
  · funext i
    fin_cases i <;> simp [threeAttributeAxes, boolScore, Fin.sum_univ_three]
  · fin_cases β
    · rcases (by simpa [threeBlockPartition] using hj : j = 0 ∨ j = 1) with rfl | rfl
      · exact ⟨fun _ => false, trivial, by
          funext i
          fin_cases i <;> simp [threeAttributeAxes, boolScore, Matrix.vecHead, Matrix.vecTail]⟩
      · exact ⟨![true, false, false], trivial, by
          funext i
          fin_cases i <;> simp [threeAttributeAxes, boolScore, Matrix.vecHead, Matrix.vecTail]⟩
    · rcases (by simpa [threeBlockPartition] using hj : j = 2 ∨ j = 3) with rfl | rfl
      · exact ⟨fun _ => false, trivial, by
          funext i
          fin_cases i <;> simp [threeAttributeAxes, boolScore, Matrix.vecHead, Matrix.vecTail]⟩
      · exact ⟨![false, true, false], trivial, by
          funext i
          fin_cases i <;> simp [threeAttributeAxes, boolScore, Matrix.vecHead, Matrix.vecTail]⟩
    · rcases (by simpa [threeBlockPartition] using hj : j = 4 ∨ j = 5) with rfl | rfl
      · exact ⟨fun _ => false, trivial, by
          funext i
          fin_cases i <;> simp [threeAttributeAxes, boolScore, Matrix.vecHead, Matrix.vecTail]⟩
      · exact ⟨![false, false, true], trivial, by
          funext i
          fin_cases i <;> simp [threeAttributeAxes, boolScore, Matrix.vecHead, Matrix.vecTail]⟩

/-- **Every attribute block sums to one on every story.** -/
theorem threeBlocks_blockSumsToOne (β : Fin 3) :
    BlockSumsToOne Set.univ threeAttributeAxes threeBlockPartition β := by
  intro y _
  fin_cases β <;> simp [threeBlockPartition, threeAttributeAxes, boolScore] <;>
    cases y _ <;> simp

/-- **Under the uniform model the three blocks give covariance rank `6 − 3 = 3`.** -/
theorem threeBlocks_covarianceRank :
    covarianceRank (uniformResponses (Fin 3 → Bool)) threeAttributeAxes = 3 := by
  have hsupp := (uniformResponses_support (Y := Fin 3 → Bool)).symm
  have h := covarianceRank_add_numBlocks_of_active (P := uniformResponses (Fin 3 → Bool))
    (hsupp ▸ threeBlocks_affinelyIndependentModuloPartitions)
    fun β => hsupp ▸ threeBlocks_blockSumsToOne β
  omega

/-- **Dropping the "no" axes leaves three affinely independent axes**, one per attribute. -/
theorem threeBlocks_drop_affinelyIndependent :
    AffinelyIndependentAxes Set.univ (reindexAxes threeAttributeAxes ![1, 3, 5]) :=
  affinelyIndependentAxes_of_dropping threeBlocks_affinelyIndependentModuloPartitions ![0, 2, 4]
    (fun β => by fin_cases β <;> decide) _ (by decide) (by decide)

/-! ### The rank is not `n` minus the number of active blocks -/

/-- Two one-axis blocks, `{0}` and `{1}`. -/
def twoSingletonPartition : DeclaredPartition 2 2 where
  block := ![{0}, {1}]
  disjoint β γ h := by fin_cases β <;> fin_cases γ <;> simp at h ⊢
  nonempty β := by fin_cases β <;> simp

/-- **Counterexample: the rank is not `n` minus the number of blocks that sum to one.** Take the
even split (`evenSplit`: one axis on `Bool`, scoring `false` as `0` and `true` as `1`). Duplicate
its axis and declare each copy as a one-axis block. Under the uniform model the axes are affinely
independent modulo this partition, since their one relation `b₀ = b₁` is the difference of the
two block relations. Neither block sums to one on the support. The covariance rank is `1`, while
`n` minus the number of active blocks is `2`. -/
theorem activeBlockCount_counterexample :
    AffinelyIndependentModuloPartitions (uniformResponses Bool).support
        (duplicateAxisAt evenSplit 0) twoSingletonPartition ∧
      (∀ β, ¬ BlockSumsToOne (uniformResponses Bool).support (duplicateAxisAt evenSplit 0)
        twoSingletonPartition β) ∧
      covarianceRank (uniformResponses Bool) (duplicateAxisAt evenSplit 0) = 1 := by
  rw [uniformResponses_support]
  refine ⟨fun g hg => ?_, fun β hβ => ?_, evenSplit_duplicate_covarianceRank⟩
  · have hf : g 0 = 0 := by
      simpa [duplicateAxisAt_score, evenSplit, Fin.sum_univ_two] using
        mem_affineRelations_iff.1 hg false trivial
    have ht : g 0 + (g 1 + g 2) = 0 := by
      simpa [duplicateAxisAt_score, evenSplit, Fin.sum_univ_two] using
        mem_affineRelations_iff.1 hg true trivial
    refine mem_declaredRelations_iff.2 ⟨![g 1, -g 1], funext fun l => ?_⟩
    cases l using Fin.cases with
    | zero =>
      rw [sum_smul_blockRelation_zero]
      simp [Fin.sum_univ_two, hf]
    | succ j =>
      fin_cases j
      · rw [sum_smul_blockRelation_succ_of_mem _ _ (β := 0) (by simp [twoSingletonPartition])]
        rfl
      · rw [sum_smul_blockRelation_succ_of_mem _ _ (β := 1) (by simp [twoSingletonPartition])]
        exact (by linarith : -g 1 = g 2)
  · have := hβ false trivial
    fin_cases β <;> simp [twoSingletonPartition, duplicateAxisAt_score, evenSplit] at this

/-- **The active declared relations in the counterexample have dimension `1`**
(`covarianceRank_add_finrank_active`). No block is active, yet the difference of the two block
relations holds on the support. -/
theorem activeBlockCount_activeDimension :
    Module.finrank ℝ ↥(affineRelations (uniformResponses Bool).support
      (duplicateAxisAt evenSplit 0) ⊓ declaredRelations twoSingletonPartition) = 1 := by
  have h := covarianceRank_add_finrank_active activeBlockCount_counterexample.1
  rw [activeBlockCount_counterexample.2.2] at h
  omega

/-! ### Sanity checks for the copy and rank theorems -/

/-- **Sanity check: a declared negated copy passes.** The even split and its negation, declared as
one block, meet the requirement on both responses. The `true` response is the base, and the
`false` response swaps the first axis for the second. -/
theorem negateAxis_evenSplit_affinelyIndependentModuloPartitions :
    AffinelyIndependentModuloPartitions Set.univ (negateAxis evenSplit) nurseGenderPartition := by
  refine affinelyIndependentModuloPartitions_of_witnesses _ (fun j => ⟨0, mem_univ j⟩)
    (ρ := fun _ => 0) (y₀ := true) trivial ?_ fun _ j _ => ?_
  · funext i
    fin_cases i <;> simp [negateAxis, twoAxes, evenSplit]
  · fin_cases j
    · exact ⟨true, trivial, by
        funext i
        fin_cases i <;> simp [negateAxis, twoAxes, evenSplit, Matrix.vecHead, Matrix.vecTail]⟩
    · exact ⟨false, trivial, by
        funext i
        fin_cases i <;> simp [negateAxis, twoAxes, evenSplit, Matrix.vecHead, Matrix.vecTail]⟩

/-- **Sanity check for `negateAxis_not_affinelyIndependentModuloPartitions`.** With two one-axis
blocks, the pair `{1, 0}` is not a block, so the negated even split fails the requirement. -/
theorem negateAxis_evenSplit_not_affinelyIndependentModuloPartitions :
    ¬ AffinelyIndependentModuloPartitions Set.univ (negateAxis evenSplit) twoSingletonPartition :=
  negateAxis_not_affinelyIndependentModuloPartitions evenSplit twoSingletonPartition
    fun ⟨β, hβ⟩ => by fin_cases β <;> revert hβ <;> decide

/-- **Sanity check for `duplicateAxisAt_not_affinelyIndependentModuloPartitions`.** Declaring the
even split and its duplicate as one two-axis block does not declare the duplicate. -/
theorem duplicate_evenSplit_not_affinelyIndependentModuloPartitions :
    ¬ AffinelyIndependentModuloPartitions Set.univ (duplicateAxisAt evenSplit 0)
      nurseGenderPartition :=
  duplicateAxisAt_not_affinelyIndependentModuloPartitions evenSplit 0 nurseGenderPartition
    fun ⟨⟨β, hβ⟩, _⟩ => by fin_cases β; revert hβ; decide

/-- **Sanity check for `le_covarianceRank_add_numBlocks`.** Under the stated model the nurse axes
meet the requirement, so their covariance rank is at least `2 − 1`. -/
theorem nurse_stated_covarianceRank_lower_bound :
    2 ≤ covarianceRank statedModel nurseGenderAxes + 1 :=
  le_covarianceRank_add_numBlocks
    (statedModel_support ▸ nurse_stated_affinelyIndependentModuloPartitions)

end LeanInterp.Homogenization
