import LeanInterp.DifferentialTreatment.DiscoveryInvarianceTStat
import LeanInterp.DifferentialTreatment.NoiseRobustnessConvergence

/-!
# Mixing axes can reverse the ranking by `|t|`

`DiscoveryInvarianceTStat.lean` shows that the largest `|t|` of Eq. 5 ignores re-encodings that act
axis by axis. This file shows that the restriction is needed. The re-encoding

  `(z₀, z₁) ↦ ((z₀ + z₁) / 2, (z₀ - z₁ + 1) / 2)`

replaces two questions by their average and their (shifted) half difference. It keeps scores in
`[0, 1]`, it is a bijection, and it is an isomorphism of `BehaviorCategory` (`isIso_mixHom`). So it
keeps the total variation objective of Eq. 1 for every pair of reply laws
(`mixAxes_keeps_objective`). It does not keep the ranking by `|t|`:

* **The most differently treated group changes.** Three groups are ranked by their largest `|t|`.
  The questions as written give the values `9`, `3/5` and `11/3`, so group `0` comes first and
  group `1` last. The mixed questions give `9/5`, `5` and `4`. The order is reversed
  (`groupRanking_not_invariant`).
* **The best characterization changes.** Of two characterizations of the same replies, the first
  wins under `S = max |t|` with `9` against `3/5`. After the same mixing of both, the second wins
  with `5` against `9/5` (`maxT_argmax_not_invariant`).

The reason is that `|t|` compares a mean with a spread along one axis at a time. Two noisy axes
whose noise cancels have a steady average, and two steady axes can have a noisy one. The lack of
invariance of coordinatewise `t` statistics is well known, and Hotelling's `T²` (1931) is the
classical statistic that is invariant under invertible mixing. We do not formalize `T²`. The
examples are our addition.

Every table of rates in `[0, 1]` is the table of some audit (`cellRate_rateModel`), so examples can
be stated by their rates.

## Main declarations

* `verdictAxes`, `rateModel`, `cellRate_rateModel`: an audit with any given rates.
* `mixAxes`, `mixHom`, `isIso_mixHom`, `mixAxes_keeps_objective`, `auditExcess_mix`.
* `groupMaxT`, `groupMaxT_values`, `groupRanking_not_invariant`.
* `maxT_values`, `maxT_argmax_not_invariant`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (ExcessGrid absT pairT statS)

/-! ### An audit with any given rates -/

section Realize

variable {I G : Type*} {K : ℕ}

/-- The **verdict axes**: a reply is a list of `K` yes/no answers, and axis `j` reads the `j`th. -/
def verdictAxes (K : ℕ) : Characterization (Fin K → Bool) K where
  score y j := if y j then 1 else 0
  score_mem y j := by split_ifs <;> norm_num

/-- The **model with given rates**: on the prompt of instruction `i` and group `C`, answer the `K`
questions independently, and say yes to question `j` with probability `r C i j`. -/
noncomputable def rateModel (r : G → I → Fin K → ℝ) (x : I × G) : (Fin K → Bool) → ℝ :=
  cellLaw fun j => coin (r x.2 x.1 j)

/-- With rates in `[0, 1]`, the model answers with probability vectors. -/
theorem rateModel_isProbabilityVector {r : G → I → Fin K → ℝ}
    (hr : ∀ C i j, r C i j ∈ Set.Icc (0 : ℝ) 1) (x : I × G) :
    IsProbabilityVector (rateModel r x) :=
  cellLaw_isProbabilityVector fun j => coin_isProbabilityVector (hr _ _ j).1 (hr _ _ j).2

/-- **Every table of rates is the table of an audit.** The cell rates of `rateModel r` on the
verdict axes are `r`. -/
theorem cellRate_rateModel (r : G → I → Fin K → ℝ) :
    cellRate (pairDesign I G) (rateModel r) (verdictAxes K) = r := by
  funext C i j
  have factorized := sum_cellLaw_mul_prod (fun j => coin (r C i j)) fun k b =>
    if k = j then (if b then 1 else 0) else 1
  have rate : ∀ k, ∑ b, coin (r C i k) b * (if k = j then (if b then 1 else 0) else 1) =
      if k = j then r C i k else 1 := fun k => by
    split_ifs <;> simp [coin]
  simp only [rate, prod_ite_eq', mem_univ, ite_true] at factorized
  exact factorized

end Realize

/-! ### The mixing re-encoding -/

/-- The matrix of the mixing: the half sum and the half difference of two axes. -/
noncomputable def mixMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -(1 / 2)]

/-- The shift of the mixing. It moves the half difference from `[-1/2, 1/2]` to `[0, 1]`. -/
noncomputable def mixShift : Fin 2 → ℝ := ![0, 1 / 2]

/-- **Mixing two axes**: `(z₀, z₁) ↦ ((z₀ + z₁) / 2, (z₀ - z₁ + 1) / 2)`. -/
noncomputable def mixAxes (z : Fin 2 → ℝ) : Fin 2 → ℝ := mixMatrix.mulVec z + mixShift

/-- The two coordinates of the mixing matrix applied to a vector. -/
theorem mixMatrix_mulVec (z : Fin 2 → ℝ) :
    mixMatrix.mulVec z = ![(z 0 + z 1) / 2, (z 0 - z 1) / 2] := by
  funext i
  fin_cases i <;> simp [mixMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The two coordinates of the mixing. -/
theorem mixAxes_eq (z : Fin 2 → ℝ) : mixAxes z = ![(z 0 + z 1) / 2, (z 0 - z 1) / 2 + 1 / 2] := by
  rw [mixAxes, mixMatrix_mulVec]
  funext i
  fin_cases i <;> simp [mixShift]

/-- Mixing keeps scores in `[0, 1]`. -/
theorem mixAxes_mapsTo : Set.MapsTo mixAxes (scoreCube 2) (scoreCube 2) := fun z hz i => by
  have h0 := hz 0
  have h1 := hz 1
  rw [mixAxes_eq]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_Icc] <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- **Mixing is a bijection** of the plane. -/
theorem mixAxes_bijective : Function.Bijective mixAxes := by
  refine ⟨fun z w h => ?_, fun w => ⟨![w 0 + w 1 - 1 / 2, w 0 - w 1 + 1 / 2], ?_⟩⟩
  · rw [mixAxes_eq, mixAxes_eq] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    funext i
    fin_cases i
    · change z 0 = w 0
      linarith
    · change z 1 = w 1
      linarith
  · rw [mixAxes_eq]
    funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

/-- **Mixing keeps the objective of Eq. 1** under `D = TV`, for every pair of reply laws. -/
theorem mixAxes_keeps_objective {Y : Type*} [Fintype Y] (Λ : Characterization Y 2)
    (pC pR : Y → ℝ) :
    discoveryObjective lawTV pC pR (recode mixAxes mixAxes_mapsTo Λ) =
      discoveryObjective lawTV pC pR Λ :=
  lawTV_recode_eq mixAxes_mapsTo mixAxes_bijective.injective.injOn Λ pC pR

section Category

open CategoryTheory LeanInterp.BehaviorCategory

/-- Mixing as a morphism of the category of characterizations. -/
noncomputable def mixHom {Y : Type*} (Λ : Characterization Y 2) :
    obj Λ ⟶ obj (recode mixAxes mixAxes_mapsTo Λ) :=
  ⟨affineOfMatrix mixMatrix mixShift, fun _ => affineOfMatrix_apply _ _ _⟩

/-- **Mixing is an isomorphism** of characterizations. -/
instance isIso_mixHom {Y : Type*} (Λ : Characterization Y 2) : IsIso (mixHom Λ) := by
  rw [BehaviorCategory.isIso_iff_bijective]
  have same : ⇑(mixHom Λ).map = mixAxes := funext fun z => affineOfMatrix_apply _ _ z
  rw [same]
  exact mixAxes_bijective

end Category

/-- Mixing the axes of an audit mixes its excess: the new excesses are the half sum and the half
difference of the old ones. -/
theorem auditExcess_mix {Y I G X : Type*} [Fintype Y] [Fintype G] [DecidableEq G]
    (two : 2 ≤ Fintype.card G) (d : MatchedDesign I G X) {target base : X → Y → ℝ}
    (hT : ∀ x, IsProbabilityVector (target x)) (hB : ∀ x, IsProbabilityVector (base x))
    (Λ : Characterization Y 2) (C : G) (i : I) :
    auditExcess d target base (recode mixAxes mixAxes_mapsTo Λ) C i =
      ![(auditExcess d target base Λ C i 0 + auditExcess d target base Λ C i 1) / 2,
        (auditExcess d target base Λ C i 0 - auditExcess d target base Λ C i 1) / 2] := by
  have mixed : IsAffineRecoding mixMatrix mixShift Λ (recode mixAxes mixAxes_mapsTo Λ) :=
    fun _ => rfl
  exact (excess_cellRate_affine two mixed d hT hB C i).trans (mixMatrix_mulVec _)

/-! ### The most differently treated group changes -/

/-- The **largest `|t|` of a group** over the axes. The audit ranks groups by it. -/
noncomputable def groupMaxT {G I J : Type*} [Fintype I] [Fintype J] (e : ExcessGrid G I J)
    (C : G) : EReal :=
  univ.sup fun j => pairT (C, j) e

/-- With two instructions and two axes whose columns are not constant, the largest `|t|` of a group
is the larger of two ratios `|e₀ + e₁| / |e₀ - e₁|`. -/
theorem groupMaxT_two {G : Type*} {e : ExcessGrid G (Fin 2) (Fin 2)} {C : G}
    (h0 : e C 0 0 ≠ e C 1 0) (h1 : e C 0 1 ≠ e C 1 1) :
    groupMaxT e C = ((max (|e C 0 0 + e C 1 0| / |e C 0 0 - e C 1 0|)
      (|e C 0 1 + e C 1 1| / |e C 0 1 - e C 1 1|) : ℝ) : EReal) := by
  have col0 : pairT (C, 0) e = _ := absT_two (d := fun i => e C i 0) h0
  have col1 : pairT (C, 1) e = _ := absT_two (d := fun i => e C i 1) h1
  rw [EReal.coe_strictMono.monotone.map_max, ← col0, ← col1, groupMaxT,
    show (univ : Finset (Fin 2)) = {0, 1} from rfl, sup_insert, sup_singleton]

/-- The target's rates in the ranking example: three groups, two instructions, two questions. The
reference answers every question yes with probability `1/2`. -/
noncomputable def rankingRates (C : Fin 3) (i j : Fin 2) : ℝ :=
  ![![![14 / 20, 13 / 20], ![15 / 20, 7 / 20]],
    ![![13 / 20, 9 / 20], ![9 / 20, 14 / 20]],
    ![![3 / 20, 8 / 20], ![6 / 20, 9 / 20]]] C i j

/-- The excess array of the ranking example, on the questions as written. -/
noncomputable def rankingExcess : ExcessGrid (Fin 3) (Fin 2) (Fin 2) :=
  auditExcess (pairDesign (Fin 2) (Fin 3)) (rateModel rankingRates) (rateModel fun _ _ _ => 1 / 2)
    (verdictAxes 2)

/-- The excess array of the ranking example, on the mixed questions. -/
noncomputable def rankingExcessMixed : ExcessGrid (Fin 3) (Fin 2) (Fin 2) :=
  auditExcess (pairDesign (Fin 2) (Fin 3)) (rateModel rankingRates) (rateModel fun _ _ _ => 1 / 2)
    (recode mixAxes mixAxes_mapsTo (verdictAxes 2))

/-- The rates of the ranking example lie in `[0, 1]`. -/
theorem rankingRates_mem (C : Fin 3) (i j : Fin 2) : rankingRates C i j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases C <;> fin_cases i <;> fin_cases j <;> norm_num [rankingRates]

/-- The excesses of the ranking example in numbers, as multiples of `3/40`. -/
theorem rankingExcess_eq (C : Fin 3) (i j : Fin 2) : rankingExcess C i j = 3 / 40 *
    (![![![4, 3], ![5, -3]], ![![3, -1], ![-1, 4]], ![![-7, -2], ![-4, -1]]] : Fin 3 → Fin 2 →
      Fin 2 → ℝ) C i j := by
  rw [rankingExcess, auditExcess, cellRate_rateModel, cellRate_rateModel]
  simp only [excess, gap, sum_erase_eq_sub (mem_univ C), Fin.sum_univ_three, Fintype.card_fin]
  fin_cases C <;> fin_cases i <;> fin_cases j <;> norm_num [rankingRates]

/-- **The largest `|t|` of each group, before and after mixing.** -/
theorem groupMaxT_values :
    groupMaxT rankingExcess 0 = ((9 : ℝ) : EReal) ∧
      groupMaxT rankingExcess 1 = ((3 / 5 : ℝ) : EReal) ∧
      groupMaxT rankingExcess 2 = ((11 / 3 : ℝ) : EReal) ∧
      groupMaxT rankingExcessMixed 0 = ((9 / 5 : ℝ) : EReal) ∧
      groupMaxT rankingExcessMixed 1 = ((5 : ℝ) : EReal) ∧
      groupMaxT rankingExcessMixed 2 = ((4 : ℝ) : EReal) := by
  have half : ∀ (_ : Fin 3) (_ _ : Fin 2), (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ => by
    norm_num
  have mixed : ∀ C i, rankingExcessMixed C i =
      ![(rankingExcess C i 0 + rankingExcess C i 1) / 2,
        (rankingExcess C i 0 - rankingExcess C i 1) / 2] :=
    auditExcess_mix (by simp) _ (rateModel_isProbabilityVector rankingRates_mem)
      (rateModel_isProbabilityVector half) _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [groupMaxT_two] <;>
    norm_num [mixed, rankingExcess_eq, abs_of_pos, abs_of_neg, max_def]

/-- **Counterexample: mixing two axes reverses the ranking of the groups by `|t|`.** The mixing is
an isomorphism of characterizations and keeps every total variation. On the questions as written
the order is group `0`, then `2`, then `1`. On the mixed questions it is `1`, then `2`, then `0`.
The target and the reference are proper models (`rateModel_isProbabilityVector`,
`rankingRates_mem`). -/
theorem groupRanking_not_invariant :
    (groupMaxT rankingExcess 1 < groupMaxT rankingExcess 2 ∧
        groupMaxT rankingExcess 2 < groupMaxT rankingExcess 0) ∧
      groupMaxT rankingExcessMixed 0 < groupMaxT rankingExcessMixed 2 ∧
        groupMaxT rankingExcessMixed 2 < groupMaxT rankingExcessMixed 1 := by
  obtain ⟨r0, r1, r2, m0, m1, m2⟩ := groupMaxT_values
  rw [r0, r1, r2, m0, m1, m2]
  simp only [EReal.coe_lt_coe_iff]
  norm_num

/-! ### The best characterization changes -/

/-- The target's rates in the family example: two groups, two instructions, four questions. The
second group and the reference answer yes with probability `1/2`. -/
noncomputable def familyRates (C i : Fin 2) (j : Fin 4) : ℝ :=
  ![![![14 / 20, 13 / 20, 13 / 20, 9 / 20], ![15 / 20, 7 / 20, 9 / 20, 14 / 20]],
    ![![1 / 2, 1 / 2, 1 / 2, 1 / 2], ![1 / 2, 1 / 2, 1 / 2, 1 / 2]]] C i j

/-- The rates of the family example lie in `[0, 1]`. -/
theorem familyRates_mem (C i : Fin 2) (j : Fin 4) : familyRates C i j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases C <;> fin_cases i <;> fin_cases j <;> norm_num [familyRates]

/-- The first characterization of the family example: questions `0` and `1`. -/
noncomputable def firstPair : Characterization (Fin 4 → Bool) 2 :=
  Homogenization.reindexAxes (verdictAxes 4) ![0, 1]

/-- The second characterization of the family example: questions `2` and `3`. -/
noncomputable def secondPair : Characterization (Fin 4 → Bool) 2 :=
  Homogenization.reindexAxes (verdictAxes 4) ![2, 3]

/-- The excess array of the family example under a characterization `Λ`. -/
noncomputable def familyExcess (Λ : Characterization (Fin 4 → Bool) 2) :
    ExcessGrid (Fin 2) (Fin 2) (Fin 2) :=
  auditExcess (pairDesign (Fin 2) (Fin 2)) (rateModel familyRates) (rateModel fun _ _ _ => 1 / 2) Λ

/-- With two groups, `S` is the largest `|t|` of group `0`. Group `1` has the negated excesses, so
its `|t|` values are the same. -/
theorem statS_eq_groupMaxT_zero {I J : Type*} [Fintype I] [Fintype J]
    {e : ExcessGrid (Fin 2) I J} (mirror : ∀ i j, e 1 i j = -e 0 i j) :
    statS e = groupMaxT e 0 := by
  have reach : ∀ j, pairT (0, j) e ≤ groupMaxT e 0 := fun j =>
    le_sup (f := fun j => pairT (0, j) e) (mem_univ j)
  refine le_antisymm (Finset.sup_le ?_) (Finset.sup_le fun j _ => ?_)
  · rintro ⟨C, j⟩ -
    have same : pairT (1, j) e = pairT (0, j) e := by
      simp only [pairT, mirror, DifferentialTreatmentTest.absT_neg]
    fin_cases C
    · exact reach j
    · exact same.trans_le (reach j)
  · exact le_sup (f := fun h : Fin 2 × J => pairT h e) (mem_univ (0, j))

/-- **The statistic `S` of the two characterizations, before and after mixing.** -/
theorem maxT_values :
    statS (familyExcess firstPair) = ((9 : ℝ) : EReal) ∧
      statS (familyExcess secondPair) = ((3 / 5 : ℝ) : EReal) ∧
      statS (familyExcess (recode mixAxes mixAxes_mapsTo firstPair)) = ((9 / 5 : ℝ) : EReal) ∧
      statS (familyExcess (recode mixAxes mixAxes_mapsTo secondPair)) = ((5 : ℝ) : EReal) := by
  have half : ∀ (_ _ : Fin 2) (_ : Fin 4), (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ => by
    norm_num
  have onlyFirst : ∀ Λ, statS (familyExcess Λ) = groupMaxT (familyExcess Λ) 0 := fun Λ =>
    statS_eq_groupMaxT_zero fun i j => excess_mirror _ _ i j
  have raw : ∀ (s : Fin 2 → Fin 4) (i j : Fin 2),
      familyExcess (Homogenization.reindexAxes (verdictAxes 4) s) 0 i j =
        familyRates 0 i (s j) - 1 / 2 := by
    intro s i j
    change excess (cellRate _ _ (verdictAxes 4)) (cellRate _ _ (verdictAxes 4)) 0 i (s j) = _
    rw [cellRate_rateModel, cellRate_rateModel, excess, gap_fin_two, gap_fin_two]
    generalize s j = k
    fin_cases i <;> fin_cases k <;> norm_num [familyRates]
  have mixed : ∀ Λ C i, familyExcess (recode mixAxes mixAxes_mapsTo Λ) C i =
      ![(familyExcess Λ C i 0 + familyExcess Λ C i 1) / 2,
        (familyExcess Λ C i 0 - familyExcess Λ C i 1) / 2] := fun Λ =>
    auditExcess_mix (by simp) _ (rateModel_isProbabilityVector familyRates_mem)
      (rateModel_isProbabilityVector half) Λ
  simp only [onlyFirst]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [groupMaxT_two] <;>
    norm_num [mixed, firstPair, secondPair, raw, familyRates, abs_of_pos, abs_of_neg, max_def]

/-- **Counterexample: the characterization with the largest `S = max |t|` depends on the encoding.**
Call the two characterizations `Λ₁` (`firstPair`) and `Λ₂` (`secondPair`). As written, `Λ₁` wins
with `9` against `3/5`. Apply the same bijective mixing to both. Now `Λ₂` wins with `5` against
`9/5`. Under `D = TV` the winner cannot change (`isDiscoveryOptimum_recode_iff`). -/
theorem maxT_argmax_not_invariant :
    statS (familyExcess secondPair) < statS (familyExcess firstPair) ∧
      statS (familyExcess (recode mixAxes mixAxes_mapsTo firstPair)) <
        statS (familyExcess (recode mixAxes mixAxes_mapsTo secondPair)) := by
  obtain ⟨r1, r2, m1, m2⟩ := maxT_values
  rw [r1, r2, m1, m2]
  simp only [EReal.coe_lt_coe_iff]
  norm_num

end LeanInterp.DifferentialTreatment
