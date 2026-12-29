import LeanInterp.DifferentialTreatment.DiscoveryInvarianceAxis
import LeanInterp.DifferentialTreatmentTest.Registered

/-!
# The standardized excess under re-encodings that act axis by axis

Eq. 5 divides the mean excess `d̄` of an axis by its standard error `s / √m`. This file shows which
re-encodings keep that number.

* **Scale does not matter.** Multiplying a column of excesses by `a > 0` keeps the signed `t`
  (`signedT_mul_of_pos`). A negative factor flips its sign (`signedT_neg`, `signedT_mul_of_neg`).
  So `|t|` survives every nonzero factor (`absT_mul`).
* **The registered test ignores axiswise re-encodings.** Rescale each axis by its own nonzero
  factor, shift it by its own constant, permute the axes or duplicate some. The statistic `S` and
  its permutation p-value stay the same (`statS_auditExcess_axiswise`,
  `exactPValue_auditExcess_axiswise`, `statS_reindexGrid`, `exactPValue_reindexGrid`).
* **Rewording a question as its opposite** flips the signed `t` of that axis and touches no other
  axis (`signedT_auditExcess_negateAxis`).

`DiscoveryInvarianceMixing.lean` shows that the axis-by-axis restriction is needed: a re-encoding
that mixes axes can reverse the ranking by `|t|`.

The scale invariance of the `t` statistic is standard (Lehmann and Romano, *Testing Statistical
Hypotheses*). The consequences for the audit are our addition.

## Main declarations

* `signedT`, `signedT_mul_of_pos`, `signedT_neg`, `signedT_mul_of_neg`, `absT_eq_max`, `absT_mul`.
* `rescaleAxes`, `reindexGrid`, `statS_rescaleAxes`, `statS_reindexGrid`,
  `exactPValue_rescaleAxes`, `exactPValue_reindexGrid`.
* `auditExcess`, `auditExcess_eq_registered`, `excess_mirror`, `statS_auditExcess_axiswise`,
  `exactPValue_auditExcess_axiswise`, `signedT_auditExcess_negateAxis`.
* `absT_two`, `signedT_two`, `signedT_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (Relabel ExcessGrid colMean colSD absT pairT statS maxOver
  exactPValue)

/-! ### One column -/

section Column

variable {I : Type*} [Fintype I]

/-- The **signed standardized excess** `t = d̄ / (s / √m)` of Eq. 5, in the extended reals. A column
with zero spread gets `+∞`, `-∞` or `0`, by the sign of its mean. -/
noncomputable def signedT (d : I → ℝ) : EReal :=
  if colSD d = 0 then (if colMean d = 0 then 0 else if 0 < colMean d then ⊤ else ⊥)
  else ((colMean d / (colSD d / √(Fintype.card I)) : ℝ) : EReal)

/-- The mean of a rescaled column is the rescaled mean. -/
theorem colMean_mul (a : ℝ) (d : I → ℝ) : colMean (fun i => a * d i) = a * colMean d := by
  rw [colMean, colMean, ← mul_sum, mul_div_assoc]

/-- The standard deviation of a column rescaled by `a` is `|a|` times the old one. -/
theorem colSD_mul (a : ℝ) (d : I → ℝ) : colSD (fun i => a * d i) = |a| * colSD d := by
  have squares : ∑ i, (a * d i - a * colMean d) ^ 2 = a ^ 2 * ∑ i, (d i - colMean d) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [colSD, colMean_mul, squares, mul_div_assoc, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs,
    colSD]

/-- **A positive rescaling keeps the signed `t`.** Mean and standard error scale together. -/
theorem signedT_mul_of_pos {a : ℝ} (ha : 0 < a) (d : I → ℝ) :
    signedT (fun i => a * d i) = signedT d := by
  have ratio : a * colMean d / (a * colSD d / √(Fintype.card I)) =
      colMean d / (colSD d / √(Fintype.card I)) := by
    rw [mul_div_assoc a (colSD d), mul_div_mul_left _ _ ha.ne']
  simp only [signedT, colMean_mul, colSD_mul, abs_of_pos ha, mul_eq_zero, ha.ne', false_or,
    mul_pos_iff_of_pos_left ha, ratio]

/-- **Negating a column flips the sign of its `t`.** -/
theorem signedT_neg (d : I → ℝ) : signedT (fun i => -d i) = -signedT d := by
  have mean : colMean (fun i => -d i) = -colMean d := by
    simpa only [neg_one_mul] using colMean_mul (-1) d
  have spread : colSD (fun i => -d i) = colSD d := by
    simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using colSD_mul (-1) d
  rw [signedT, signedT, mean, spread]
  by_cases hs : colSD d = 0
  · rcases lt_trichotomy (colMean d) 0 with hm | hm | hm
    · simp [hs, hm, hm.ne, hm.not_gt]
    · simp [hs, hm]
    · simp [hs, hm, hm.ne', hm.not_gt]
  · simp only [hs, ite_false, neg_div, EReal.coe_neg]

/-- A negative rescaling flips the sign of `t` and keeps its size. -/
theorem signedT_mul_of_neg {a : ℝ} (ha : a < 0) (d : I → ℝ) :
    signedT (fun i => a * d i) = -signedT d := by
  have flip := signedT_neg fun i => -a * d i
  rw [signedT_mul_of_pos (neg_pos.2 ha)] at flip
  simpa only [neg_mul, neg_neg] using flip

/-- **The registered `|t|` is the size of the signed `t`**, written as the larger of `t` and
`-t`. -/
theorem absT_eq_max (d : I → ℝ) : absT d = max (signedT d) (-signedT d) := by
  rw [absT, signedT]
  by_cases hs : colSD d = 0
  · rcases lt_trichotomy (colMean d) 0 with hm | hm | hm
    · simp [hs, hm.ne, hm.not_gt]
    · simp [hs, hm]
    · simp [hs, hm, hm.ne']
  · have se : 0 ≤ colSD d / √(Fintype.card I) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simp only [hs, ite_false]
    rw [← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_max, ← abs_eq_max_neg, abs_div,
      abs_of_nonneg se]

/-- **`|t|` ignores every nonzero rescaling.** -/
theorem absT_mul {a : ℝ} (ha : a ≠ 0) (d : I → ℝ) : absT (fun i => a * d i) = absT d := by
  rw [absT_eq_max, absT_eq_max]
  rcases ha.lt_or_gt with neg | pos
  · rw [signedT_mul_of_neg neg, neg_neg, max_comm]
  · rw [signedT_mul_of_pos pos]

end Column

/-! ### The whole array -/

section Grid

variable {G I J J' : Type*}

/-- **Rescale the axes**: multiply the excesses of axis `j` by its own factor `a j`. -/
def rescaleAxes (a : J → ℝ) (e : ExcessGrid G I J) : ExcessGrid G I J := fun c i j => a j * e c i j

/-- **Reindex the axes**: the new axis `j'` reads the old axis `s j'`. A permutation `s` permutes
the axes. A surjection `s` may also list an axis several times. -/
def reindexGrid (s : J' → J) (e : ExcessGrid G I J) : ExcessGrid G I J' := fun c i j => e c i (s j)

variable [Fintype G] [Fintype I] [Fintype J] [Fintype J']

/-- **`S` ignores a nonzero rescaling of each axis.** -/
theorem statS_rescaleAxes {a : J → ℝ} (ha : ∀ j, a j ≠ 0) (e : ExcessGrid G I J) :
    statS (rescaleAxes a e) = statS e :=
  sup_congr rfl fun h _ => absT_mul (ha h.2) fun i => e h.1 i h.2

/-- **`S` ignores the order of the axes and repeated axes.** -/
theorem statS_reindexGrid {s : J' → J} (hs : Function.Surjective s) (e : ExcessGrid G I J) :
    statS (reindexGrid s e) = statS e := by
  refine le_antisymm (Finset.sup_le fun h _ => ?_) (Finset.sup_le fun h _ => ?_)
  · change pairT (h.1, s h.2) e ≤ statS e
    exact le_sup (f := fun h : G × J => pairT h e) (mem_univ (h.1, s h.2))
  · obtain ⟨j', hj'⟩ := hs h.2
    have same : pairT h e = pairT (h.1, j') (reindexGrid s e) := by
      simp only [pairT, reindexGrid, hj']
    rw [same]
    exact le_sup (f := fun h : G × J' => pairT h (reindexGrid s e)) (mem_univ (h.1, j'))

variable [DecidableEq G] [DecidableEq I]

/-- **The permutation p-value ignores a nonzero rescaling of each axis.** -/
theorem exactPValue_rescaleAxes {a : J → ℝ} (ha : ∀ j, a j ≠ 0) (e : ExcessGrid G I J) :
    exactPValue (Relabel G I) statS (rescaleAxes a e) = exactPValue (Relabel G I) statS e := by
  have commute : ∀ π : Relabel G I, π • rescaleAxes a e = rescaleAxes a (π • e) := fun _ => rfl
  simp only [exactPValue, commute, statS_rescaleAxes ha]

/-- **The permutation p-value ignores the order of the axes and repeated axes.** -/
theorem exactPValue_reindexGrid {s : J' → J} (hs : Function.Surjective s)
    (e : ExcessGrid G I J) :
    exactPValue (Relabel G I) statS (reindexGrid s e) = exactPValue (Relabel G I) statS e := by
  have commute : ∀ π : Relabel G I, π • reindexGrid s e = reindexGrid s (π • e) := fun _ => rfl
  simp only [exactPValue, commute, statS_reindexGrid hs]

end Grid

/-! ### The audit -/

section Audit

variable {Y : Type*} [Fintype Y] {K : ℕ} {I G X : Type*} [Fintype G] [DecidableEq G]

/-- The **excess array of an audit**: the excess of Eq. 4 between the target's and the reference's
cell rates, for every group, instruction and axis. -/
noncomputable def auditExcess (d : MatchedDesign I G X) (target base : X → Y → ℝ)
    (Λ : Characterization Y K) : ExcessGrid G I (Fin K) :=
  fun C i j => excess (cellRate d target Λ) (cellRate d base Λ) C i j

/-- The excess array of an audit is the array that the registered test of
`DifferentialTreatmentTest` reads, computed from the pairs of cell rates. -/
theorem auditExcess_eq_registered (d : MatchedDesign I G X) (target base : X → Y → ℝ)
    (Λ : Characterization Y K) :
    auditExcess d target base Λ = DifferentialTreatmentTest.excess fun C i j =>
      (cellRate d target Λ C i j, cellRate d base Λ C i j) := by
  funext C i j
  simp only [auditExcess, excess, gap, DifferentialTreatmentTest.excess,
    DifferentialTreatmentTest.gap]
  ring

/-- **With two groups, the two excesses are opposite.** -/
theorem excess_mirror (rT rB : Fin 2 → I → Fin K → ℝ) (i : I) (j : Fin K) :
    excess rT rB 1 i j = -excess rT rB 0 i j := by
  have rest0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have rest1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [excess, gap, rest0, rest1, sum_singleton, Fintype.card_fin]
  norm_num
  ring

/-- `Λ'` re-encodes `Λ` **axis by axis**: its axis `j` is `a j` times the axis `j` of `Λ`, plus a
constant `c j`. -/
def IsAxiswiseRecoding (a c : Fin K → ℝ) (Λ Λ' : Characterization Y K) : Prop :=
  ∀ y j, Λ'.score y j = a j * Λ.score y j + c j

omit [Fintype Y] in
/-- An axiswise re-encoding is the affine re-encoding with a diagonal matrix. -/
theorem IsAxiswiseRecoding.isAffineRecoding {a c : Fin K → ℝ} {Λ Λ' : Characterization Y K}
    (h : IsAxiswiseRecoding a c Λ Λ') : IsAffineRecoding (Matrix.diagonal a) c Λ Λ' := fun y =>
  funext fun j => by rw [Pi.add_apply, Matrix.mulVec_diagonal, h y j]

variable (two : 2 ≤ Fintype.card G) (d : MatchedDesign I G X) {target base : X → Y → ℝ}
  (hT : ∀ x, IsProbabilityVector (target x)) (hB : ∀ x, IsProbabilityVector (base x))
include two hT hB

/-- An axiswise re-encoding rescales the excess array. The constants `c j` cancel. -/
theorem auditExcess_axiswise {a c : Fin K → ℝ} {Λ Λ' : Characterization Y K}
    (h : IsAxiswiseRecoding a c Λ Λ') :
    auditExcess d target base Λ' = rescaleAxes a (auditExcess d target base Λ) := by
  funext C i j
  simp only [auditExcess, rescaleAxes]
  rw [excess_cellRate_affine two h.isAffineRecoding d hT hB, Matrix.mulVec_diagonal]

variable [Fintype I]

/-- **The registered statistic ignores axiswise re-encodings.** If each axis is rescaled by its own
nonzero factor and shifted by its own constant, `S` stays the same. -/
theorem statS_auditExcess_axiswise {a c : Fin K → ℝ} (ha : ∀ j, a j ≠ 0)
    {Λ Λ' : Characterization Y K} (h : IsAxiswiseRecoding a c Λ Λ') :
    statS (auditExcess d target base Λ') = statS (auditExcess d target base Λ) := by
  rw [auditExcess_axiswise two d hT hB h, statS_rescaleAxes ha]

/-- **The permutation p-value ignores axiswise re-encodings.** -/
theorem exactPValue_auditExcess_axiswise [DecidableEq I] {a c : Fin K → ℝ} (ha : ∀ j, a j ≠ 0)
    {Λ Λ' : Characterization Y K} (h : IsAxiswiseRecoding a c Λ Λ') :
    exactPValue (Relabel G I) statS (auditExcess d target base Λ') =
      exactPValue (Relabel G I) statS (auditExcess d target base Λ) := by
  rw [auditExcess_axiswise two d hT hB h, exactPValue_rescaleAxes ha]

/-- **Asking the opposite question flips one sign.** Negating axis `k`, `b ↦ 1 - b`, flips the
signed `t` of every group on axis `k` and keeps it on every other axis. -/
theorem signedT_auditExcess_negateAxis (Λ : Characterization Y K) (k : Fin K) (C : G)
    (j : Fin K) :
    signedT (fun i => auditExcess d target base (Homogenization.negateAxisAt Λ k) C i j) =
      if j = k then -signedT (fun i => auditExcess d target base Λ C i j)
      else signedT fun i => auditExcess d target base Λ C i j := by
  have h : IsAxiswiseRecoding (fun j => if j = k then -1 else 1) (Pi.single k 1) Λ
      (Homogenization.negateAxisAt Λ k) := fun y j => by
    rw [Homogenization.negateAxisAt_score_eq, Homogenization.flipSign, Pi.add_apply,
      Matrix.mulVec_diagonal]
  rw [auditExcess_axiswise two d hT hB h]
  simp only [rescaleAxes]
  split_ifs with hj
  · simp only [neg_one_mul]
    exact signedT_neg _
  · simp only [one_mul]

end Audit

/-! ### Two instructions, in closed form -/

/-- With two instructions, the mean of a column is the midpoint and its spread is `|d₀ - d₁| / √2`,
so the standard error is `|d₀ - d₁| / 2`. -/
theorem colSD_two (d : Fin 2 → ℝ) :
    colMean d = (d 0 + d 1) / 2 ∧ colSD d / √(Fintype.card (Fin 2)) = |d 0 - d 1| / 2 := by
  have mean : colMean d = (d 0 + d 1) / 2 := by simp [colMean, Fin.sum_univ_two]
  refine ⟨mean, ?_⟩
  have squares : (∑ i, (d i - colMean d) ^ 2) / ((Fintype.card (Fin 2) : ℝ) - 1) =
      (d 0 - d 1) ^ 2 / 2 := by
    rw [mean, Fin.sum_univ_two, Fintype.card_fin]
    push_cast
    ring
  rw [colSD, squares, ← Real.sqrt_div' _ (Nat.cast_nonneg _), Fintype.card_fin,
    show (d 0 - d 1) ^ 2 / 2 / ((2 : ℕ) : ℝ) = ((d 0 - d 1) / 2) ^ 2 by push_cast; ring,
    Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]

/-- With two instructions and unequal excesses `d₀ ≠ d₁`, `t = (d₀ + d₁) / |d₀ - d₁|`. -/
theorem signedT_two {d : Fin 2 → ℝ} (h : d 0 ≠ d 1) :
    signedT d = (((d 0 + d 1) / |d 0 - d 1| : ℝ) : EReal) := by
  obtain ⟨mean, se⟩ := colSD_two d
  have pos : 0 < |d 0 - d 1| := abs_pos.2 (sub_ne_zero.2 h)
  have spread : colSD d ≠ 0 := fun zero => by
    rw [zero, zero_div] at se
    linarith
  rw [signedT, ite_eq_right spread, se, mean, div_div_div_cancel_right₀ two_ne_zero]

/-- With two instructions and unequal excesses `d₀ ≠ d₁`, `|t| = |d₀ + d₁| / |d₀ - d₁|`. -/
theorem absT_two {d : Fin 2 → ℝ} (h : d 0 ≠ d 1) :
    absT d = ((|d 0 + d 1| / |d 0 - d 1| : ℝ) : EReal) := by
  rw [absT_eq_max, signedT_two h, ← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_max,
    ← abs_eq_max_neg, abs_div, abs_abs]

/-- **Sanity check.** The column `(1/10, 3/10)` has `t = 2`. Halving it keeps `t = 2`, and negating
it gives `-2`. Its `|t|` is `2` throughout. -/
theorem signedT_nondegenerate :
    signedT ![1 / 10, 3 / 10] = ((2 : ℝ) : EReal) ∧
      signedT (fun i => 1 / 2 * (![1 / 10, 3 / 10] : Fin 2 → ℝ) i) = ((2 : ℝ) : EReal) ∧
      signedT (fun i => -(![1 / 10, 3 / 10] : Fin 2 → ℝ) i) = ((-2 : ℝ) : EReal) ∧
      absT (fun i => -(![1 / 10, 3 / 10] : Fin 2 → ℝ) i) = ((2 : ℝ) : EReal) := by
  have base : signedT ![1 / 10, 3 / 10] = ((2 : ℝ) : EReal) := by
    rw [signedT_two (by norm_num)]
    norm_num [abs_of_neg]
  refine ⟨base, (signedT_mul_of_pos (by norm_num) _).trans base, ?_, ?_⟩
  · rw [signedT_neg, base, EReal.coe_neg]
  · rw [DifferentialTreatmentTest.absT_neg, absT_two (by norm_num)]
    norm_num [abs_of_neg]

end LeanInterp.DifferentialTreatment
