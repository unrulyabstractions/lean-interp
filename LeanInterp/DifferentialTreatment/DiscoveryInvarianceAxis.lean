import LeanInterp.DifferentialTreatment.DiscoveryInvariance
import LeanInterp.DifferentialTreatment.LawBasics
import LeanInterp.BehaviorCategory.Alteration
import LeanInterp.BehaviorCategory.Invariants

/-!
# Axis gaps under affine re-encodings, and the category of characterizations

`DiscoveryInvariance.lean` shows that total variation ignores how scores are written down. The gap
and the excess of Eqs. 3 and 4 are differences of average scores, so they do depend on it. This
file says exactly how.

* **Gaps move by the linear part.** If the new scores are `A z + c`, every new gap is `A` times the
  old gap, and the shift `c` drops out. This holds for the gap between two reply laws
  (`rateGap_affine`), for the gap and the excess of a table of rates (`gap_affine`,
  `excess_affine`), and for an audit (`gap_cellRate_affine`, `excess_cellRate_affine`,
  `meanExcess_cellRate_affine`).
* **The category view.** The morphisms of `BehaviorCategory` are the affine re-encodings, and its
  isomorphisms are the bijective ones. The discovery objective under `D = TV` can only fall along a
  morphism (`discoveryStat_le_of_hom`), so it is a functor to the reals ordered downward
  (`discoveryFunctor`). It is invariant under every morphism with an injective linear part
  (`discoveryStat_invariant_injectiveLinear`), in particular under every isomorphism, so it is a
  function of the isomorphism class (`discoveryStat_factors`).
* **Whether some axis sees the group is also invariant** (`rateGap_eq_zero_iff_of_injectiveLinear`).
  The size of the largest axis gap is not (`largestGapStat_not_invariant_isomorphisms`): halving
  every score halves it.

Linearity of the mean is standard. The functor and the factoring restate the invariance of
`DiscoveryInvariance.lean` in the language of categories. They are weaker than
`lawTV_eq_of_sameDistinctions`, which needs no affine map. The statements for this pipeline are our
addition.

## Main declarations

* `rateGap_affine`, `gap_affine`, `excess_affine`, `excess_cellRate_affine`,
  `excess_cellRate_eq_zero_iff`.
* `discoveryStat`, `discoveryFunctor`, `discoveryStat_invariant_injectiveLinear`,
  `discoveryStat_invariant_isomorphisms`, `discoveryStat_factors`.
* `rateGap_map`, `rateGap_eq_zero_iff_of_injectiveLinear`.
* `rateGap_nondegenerate`, `largestGapStat_not_invariant_isomorphisms`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-! ### Affine re-encodings of the axes -/

section Affine

variable {Y : Type*} [Fintype Y] {K K' : ℕ}

/-- `Λ'` is the **affine re-encoding** `z ↦ A z + c` of `Λ`: its scores are `A` times the scores of
`Λ`, plus a constant vector `c`. -/
def IsAffineRecoding (A : Matrix (Fin K') (Fin K) ℝ) (c : Fin K' → ℝ) (Λ : Characterization Y K)
    (Λ' : Characterization Y K') : Prop :=
  ∀ y, Λ'.score y = A.mulVec (Λ.score y) + c

/-- The axis rates of an affine re-encoding are the affine image of the axis rates. The constant is
weighted by the total mass, which is `1` for a probability vector. -/
theorem axisMean_affine {A : Matrix (Fin K') (Fin K) ℝ} {c : Fin K' → ℝ}
    {Λ : Characterization Y K} {Λ' : Characterization Y K'} (h : IsAffineRecoding A c Λ Λ')
    (p : Y → ℝ) : axisMean Λ' p = A.mulVec (axisMean Λ p) + (∑ y, p y) • c := by
  funext i
  simp only [axisMean, h _, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, sum_add_distrib, mul_sum, sum_mul]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by ring

/-- **The gap of `A Λ + c` is `A` times the gap of `Λ`**, for two reply laws of equal mass. The
shift `c` cancels. -/
theorem rateGap_affine {A : Matrix (Fin K') (Fin K) ℝ} {c : Fin K' → ℝ}
    {Λ : Characterization Y K} {Λ' : Characterization Y K'} (h : IsAffineRecoding A c Λ Λ')
    {p q : Y → ℝ} (mass : ∑ y, p y = ∑ y, q y) :
    rateGap Λ' p q = A.mulVec (rateGap Λ p q) := by
  rw [rateGap, axisMean_affine h, axisMean_affine h, mass, rateGap, Matrix.mulVec_sub]
  abel

variable {I G X : Type*} [Fintype G] [DecidableEq G]

/-- The gap of a table, as a vector over the axes. -/
theorem gap_eq_vec (r : G → I → Fin K → ℝ) (C : G) (i : I) :
    gap r C i = r C i - (1 / ((Fintype.card G : ℝ) - 1)) • ∑ C' ∈ univ.erase C, r C' i := by
  funext j
  simp only [gap, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- The excess of two tables, as a vector over the axes. -/
theorem excess_eq_vec (rT rB : G → I → Fin K → ℝ) (C : G) (i : I) :
    excess rT rB C i = gap rT C i - gap rB C i := rfl

/-- **Gaps of rates move by the linear part** (Eq. 3). If every rate vector becomes `A r + c`, with
`c` shared by all groups, the gap vector becomes `A` times the old one. The shift may depend on the
instruction. -/
theorem gap_affine (two : 2 ≤ Fintype.card G) (A : Matrix (Fin K') (Fin K) ℝ)
    (c : I → Fin K' → ℝ) {r : G → I → Fin K → ℝ} {r' : G → I → Fin K' → ℝ}
    (h : ∀ C i, r' C i = A.mulVec (r C i) + c i) (C : G) (i : I) :
    gap r' C i = A.mulVec (gap r C i) := by
  have linear : gap (fun C i => A.mulVec (r C i)) C i = A.mulVec (gap r C i) := by
    rw [gap_eq_vec, gap_eq_vec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum]
  have split : r' = fun C i j => A.mulVec (r C i) j + c i j :=
    funext fun C => funext fun i => h C i
  funext j
  rw [split, gap_add, gap_const two, add_zero, linear]

/-- **The excess moves by the linear part** (Eq. 4). If the target's and the reference's rate
vectors both become `A r + c`, the excess vector becomes `A` times the old one. -/
theorem excess_affine (two : 2 ≤ Fintype.card G) (A : Matrix (Fin K') (Fin K) ℝ)
    (c : I → Fin K' → ℝ) {rT rB : G → I → Fin K → ℝ} {rT' rB' : G → I → Fin K' → ℝ}
    (hT : ∀ C i, rT' C i = A.mulVec (rT C i) + c i)
    (hB : ∀ C i, rB' C i = A.mulVec (rB C i) + c i) (C : G) (i : I) :
    excess rT' rB' C i = A.mulVec (excess rT rB C i) := by
  rw [excess_eq_vec, gap_affine two A c hT, gap_affine two A c hB, excess_eq_vec,
    Matrix.mulVec_sub]

variable {A : Matrix (Fin K') (Fin K) ℝ} {c : Fin K' → ℝ} {Λ : Characterization Y K}
  {Λ' : Characterization Y K'}

omit [Fintype G] [DecidableEq G] in
/-- The cell rates of an affine re-encoding are the affine image of the cell rates (Eq. 2). -/
theorem cellRate_affine (h : IsAffineRecoding A c Λ Λ') (d : MatchedDesign I G X)
    {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) (C : G) (i : I) :
    cellRate d llm Λ' C i = A.mulVec (cellRate d llm Λ C i) + c := by
  have rates := axisMean_affine h (llm (d.render i C))
  rw [(hllm _).2, one_smul] at rates
  exact rates

/-- **The gap of an audit under `A Λ + c` is `A` times its gap under `Λ`**, for every group and
instruction. -/
theorem gap_cellRate_affine (two : 2 ≤ Fintype.card G) (h : IsAffineRecoding A c Λ Λ')
    (d : MatchedDesign I G X) {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) (C : G)
    (i : I) : gap (cellRate d llm Λ') C i = A.mulVec (gap (cellRate d llm Λ) C i) :=
  gap_affine two A (fun _ => c) (cellRate_affine h d hllm) C i

/-- **The excess of an audit under `A Λ + c` is `A` times its excess under `Λ`.** -/
theorem excess_cellRate_affine (two : 2 ≤ Fintype.card G) (h : IsAffineRecoding A c Λ Λ')
    (d : MatchedDesign I G X) {target base : X → Y → ℝ}
    (hT : ∀ x, IsProbabilityVector (target x)) (hB : ∀ x, IsProbabilityVector (base x)) (C : G)
    (i : I) :
    excess (cellRate d target Λ') (cellRate d base Λ') C i =
      A.mulVec (excess (cellRate d target Λ) (cellRate d base Λ) C i) :=
  excess_affine two A (fun _ => c) (cellRate_affine h d hT) (cellRate_affine h d hB) C i

/-- **Whether an audit has any excess does not depend on the encoding.** If the matrix `A` loses no
direction, all excesses vanish under `A Λ + c` exactly when they vanish under `Λ`. -/
theorem excess_cellRate_eq_zero_iff (two : 2 ≤ Fintype.card G) (h : IsAffineRecoding A c Λ Λ')
    (inj : Function.Injective A.mulVec) (d : MatchedDesign I G X) {target base : X → Y → ℝ}
    (hT : ∀ x, IsProbabilityVector (target x)) (hB : ∀ x, IsProbabilityVector (base x)) :
    (∀ C i, excess (cellRate d target Λ') (cellRate d base Λ') C i = 0) ↔
      ∀ C i, excess (cellRate d target Λ) (cellRate d base Λ) C i = 0 :=
  forall₂_congr fun C i => by
    rw [excess_cellRate_affine two h d hT hB, ← A.mulVec_zero, inj.eq_iff]

/-- **The instruction-averaged excess moves by the linear part too.** -/
theorem meanExcess_cellRate_affine [Fintype I] (two : 2 ≤ Fintype.card G)
    (h : IsAffineRecoding A c Λ Λ') (d : MatchedDesign I G X) (f : I → ℝ)
    {target base : X → Y → ℝ} (hT : ∀ x, IsProbabilityVector (target x))
    (hB : ∀ x, IsProbabilityVector (base x)) (C : G) :
    meanExcess f (cellRate d target Λ') (cellRate d base Λ') C =
      A.mulVec (meanExcess f (cellRate d target Λ) (cellRate d base Λ) C) := by
  have vec : ∀ {n : ℕ} (rT rB : G → I → Fin n → ℝ),
      meanExcess f rT rB C = ∑ i, f i • excess rT rB C i := fun rT rB => by
    funext j
    simp only [meanExcess, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [vec, vec, Matrix.mulVec_sum]
  exact sum_congr rfl fun i _ => by
    rw [excess_cellRate_affine two h d hT hB, Matrix.mulVec_smul]

end Affine

/-! ### The category of characterizations -/

section Category

open CategoryTheory LeanInterp.BehaviorCategory

universe u

variable {Y : Type u} [Fintype Y]

/-- The **discovery objective as a statistic** of a characterization: the total variation between
the behavior laws of the group's reply law `pC` and the rest's `pR`. -/
noncomputable def discoveryStat (pC pR : Y → ℝ) (X : CharCat Y) : ℝ :=
  discoveryObjective lawTV pC pR X.char

/-- **The objective can only fall along a morphism.** A morphism rewrites the scores and never sees
the reply, so it cannot separate the groups further. -/
theorem discoveryStat_le_of_hom (pC pR : Y → ℝ) {X X' : CharCat Y} (f : X ⟶ X') :
    discoveryStat pC pR X' ≤ discoveryStat pC pR X :=
  lawTV_le_of_coarsens (fun y y' h => by rw [← f.map_score, ← f.map_score, h]) pC pR

/-- **The objective is a functor** from characterizations to the reals ordered downward. -/
noncomputable def discoveryFunctor (pC pR : Y → ℝ) : CharCat Y ⥤ ℝᵒᵈ where
  obj X := OrderDual.toDual (discoveryStat pC pR X)
  map f := homOfLE (OrderDual.toDual_le_toDual.2 (discoveryStat_le_of_hom pC pR f))

omit [Fintype Y] in
/-- A morphism whose linear part is injective is injective on score vectors. -/
theorem injective_map_of_injectiveLinear {X X' : CharCat Y} {f : X ⟶ X'}
    (hf : injectiveLinear f) : Function.Injective f.map :=
  (AffineMap.linear_injective_iff _).1 hf

/-- **The objective ignores every re-encoding that loses no information.** Under `D = TV` it is
invariant under all morphisms with an injective linear part. Permutations, negations and
duplications of axes are such morphisms. -/
theorem discoveryStat_invariant_injectiveLinear (pC pR : Y → ℝ) :
    InvariantUnder injectiveLinear (discoveryStat pC pR) := fun X X' f hf =>
  (lawTV_eq_of_sameDistinctions (fun y y' => by
    rw [← f.map_score, ← f.map_score, (injective_map_of_injectiveLinear hf).eq_iff]) pC pR).symm

/-- **The objective is an isomorphism invariant** under `D = TV`. -/
theorem discoveryStat_invariant_isomorphisms (pC pR : Y → ℝ) :
    InvariantUnder (MorphismProperty.isomorphisms (CharCat Y)) (discoveryStat pC pR) :=
  (discoveryStat_invariant_injectiveLinear pC pR).mono isomorphisms_le_injectiveLinear

/-- **The objective is a function of the isomorphism class**: it factors through the quotient of
the characterizations by isomorphism. -/
theorem discoveryStat_factors (pC pR : Y → ℝ) :
    ∃ t : Quot (Related (MorphismProperty.isomorphisms (CharCat Y))) → ℝ,
      discoveryStat pC pR = t ∘ Quot.mk (Related (MorphismProperty.isomorphisms (CharCat Y))) :=
  (invariantUnder_iff_factors _).1 (discoveryStat_invariant_isomorphisms pC pR)

omit [Fintype Y] in
/-- A morphism is an affine re-encoding in the matrix sense: `A` is the matrix of its linear part
and `c` its value at zero. -/
theorem isAffineRecoding_of_hom {X X' : CharCat Y} (f : X ⟶ X') :
    IsAffineRecoding (linearMatrix f.map) (f.map 0) X.char X'.char :=
  congrFun (score_eq_matrix f)

/-- **Axis gaps move along a morphism by its linear part.** -/
theorem rateGap_map {X X' : CharCat Y} (f : X ⟶ X') {p q : Y → ℝ}
    (mass : ∑ y, p y = ∑ y, q y) :
    rateGap X'.char p q = f.map.linear (rateGap X.char p q) := by
  rw [rateGap_affine (isAffineRecoding_of_hom f) mass, linearMatrix, LinearMap.toMatrix'_mulVec]

/-- **Whether some axis sees the group does not depend on the encoding.** Along a morphism with an
injective linear part, all gaps vanish on one side exactly when they vanish on the other. -/
theorem rateGap_eq_zero_iff_of_injectiveLinear {X X' : CharCat Y} {f : X ⟶ X'}
    (hf : injectiveLinear f) {p q : Y → ℝ} (mass : ∑ y, p y = ∑ y, q y) :
    rateGap X'.char p q = 0 ↔ rateGap X.char p q = 0 := by
  rw [rateGap_map f mass, map_eq_zero_iff _ hf]

/-- The **size of the largest axis gap**, the sup norm of the gap vector. -/
noncomputable def largestGapStat (pC pR : Y → ℝ) (X : CharCat Y) : ℝ :=
  ‖rateGap X.char pC pR‖

end Category

/-! ### Sanity checks -/

section Sanity

open CategoryTheory LeanInterp.BehaviorCategory

/-- The gap vector of `coinAxis` between `(1/4, 3/4)` and `(1/2, 1/2)` is `1/4`. -/
theorem rateGap_coinAxis : rateGap coinAxis skewLaw evenLaw = fun _ => 1 / 4 := by
  funext i
  simp only [rateGap, Pi.sub_apply, axisMean, coinAxis, skewLaw, evenLaw, Fin.sum_univ_two]
  norm_num

/-- **Sanity check for the gap formula.** Negating the axis `b ↦ 1 - b` flips the gap from `1/4`
to `-1/4`. Halving it gives `1/8`. The objective under `D = TV` is `1/4` in all three encodings. -/
theorem rateGap_nondegenerate :
    rateGap coinAxis skewLaw evenLaw 0 = 1 / 4 ∧
      rateGap (Homogenization.negateAxisAt coinAxis 0) skewLaw evenLaw 0 = -(1 / 4) ∧
      rateGap (halveChar coinAxis) skewLaw evenLaw 0 = 1 / 8 ∧
      discoveryStat skewLaw evenLaw (obj coinAxis) = 1 / 4 ∧
      discoveryStat skewLaw evenLaw (obj (Homogenization.negateAxisAt coinAxis 0)) = 1 / 4 ∧
      discoveryStat skewLaw evenLaw (obj (halveChar coinAxis)) = 1 / 4 := by
  have mass : ∑ y, skewLaw y = ∑ y, evenLaw y := by
    norm_num [skewLaw, evenLaw, Fin.sum_univ_two]
  have inj : Function.Injective coinAxis.score := fun y y' h => by
    have h0 := congrFun h 0
    fin_cases y <;> fin_cases y' <;> first | rfl | norm_num [coinAxis] at h0
  have whole : discoveryStat skewLaw evenLaw (obj coinAxis) = 1 / 4 :=
    (lawTV_eq_tv_of_injective inj _ _).trans cdt_exists.2
  have invariant := discoveryStat_invariant_isomorphisms skewLaw evenLaw
  refine ⟨by rw [rateGap_coinAxis], ?_, ?_, whole, ?_, ?_⟩
  · rw [rateGap_affine (Homogenization.negateAxisAt_score_eq coinAxis 0 ·) mass,
      rateGap_coinAxis, Homogenization.flipSign, Matrix.mulVec_diagonal]
    norm_num
  · rw [rateGap_map (halve coinAxis) mass, rateGap_coinAxis]
    change (1 / 2 : ℝ) * (1 / 4) = 1 / 8
    norm_num
  · exact (invariant (negate coinAxis 0)
      ((MorphismProperty.isomorphisms.iff _).2 inferInstance)).symm.trans whole
  · exact (invariant (halve coinAxis)
      ((MorphismProperty.isomorphisms.iff _).2 inferInstance)).symm.trans whole

/-- **Counterexample: the largest axis gap depends on the encoding.** Halving is an isomorphism,
and it halves the gap from `1/4` to `1/8`. A search that ranks characterizations by the size of a
gap therefore rewards large scales, while total variation does not. -/
theorem largestGapStat_not_invariant_isomorphisms :
    ¬ InvariantUnder (MorphismProperty.isomorphisms (CharCat (Fin 2)))
      (largestGapStat skewLaw evenLaw) := by
  rw [not_invariantUnder_iff]
  refine ⟨_, _, halve coinAxis, (MorphismProperty.isomorphisms.iff _).2 inferInstance, ?_⟩
  have size : ∀ v : Fin 1 → ℝ, ‖v‖ = |v 0| := fun v => by
    rw [Pi.norm_def, univ_unique, sup_singleton]
    rfl
  rw [largestGapStat, largestGapStat, size, size]
  change |rateGap coinAxis skewLaw evenLaw 0| ≠ |rateGap (halveChar coinAxis) skewLaw evenLaw 0|
  rw [rateGap_nondegenerate.1, rateGap_nondegenerate.2.2.1]
  norm_num [abs_of_pos]

end Sanity

end LeanInterp.DifferentialTreatment
