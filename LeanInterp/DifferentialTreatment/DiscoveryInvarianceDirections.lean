import LeanInterp.DifferentialTreatment.DiscoveryInvarianceMixing

/-!
# A statistic that mixing the axes does not change (our addition)

`DiscoveryInvarianceMixing.lean` shows that mixing two axes can reverse the ranking of the groups by
their largest `|t|`, because `|t|` looks at one axis at a time. Here we look at all weighted sums of
the axes at once. A **direction** is a vector `a` with one weight per axis. The **direction
statistic** of a group is the largest `|t|` of the weighted sums `∑ⱼ aⱼ eⱼ` over all directions `a`
(`directionStat`).

* **Mixing never raises it, and invertible mixing keeps it** (`directionStat_mixGrid_le`,
  `directionStat_mixGrid`). A direction for the mixed axes is a direction for the original ones. So
  the ranking of the groups, the largest value over the groups and its permutation p-value stay the
  same (`directionS_mixGrid`, `exactPValue_directionS_mixGrid`). For an audit this covers every
  affine re-encoding with an invertible matrix (`directionStat_auditExcess_affine`).
* **It is at least the largest `|t|` of an axis** (`groupStat_le_directionStat`).
* **It needs more instructions than axes** (`directionStat_eq_top`). If the excess vectors of a
  group on the different instructions are linearly independent, some direction gives the same
  nonzero excess on every instruction. The statistic is then infinite. Excess vectors can be
  independent only when there are at most as many instructions as axes. The two-by-two example of
  the mixing file is of this kind.

For more instructions than axes, and excess vectors with an invertible sample covariance, the square
of this statistic is **Hotelling's `T²`** (Hotelling 1931; the reading as a largest `t` is the
union-intersection principle of Roy 1953). We do not prove that link. The permutation test is valid
for every statistic, this one included (`DifferentialTreatmentTest.exact_valid_of_lawInvariant`).

## Main declarations

* `alongDirection`, `directionStat`, `directionS`, `mixGrid`.
* `directionStat_mixGrid_le`, `directionStat_mixGrid`, `directionS_mixGrid`,
  `exactPValue_directionS_mixGrid`, `directionStat_auditExcess_affine`.
* `groupStat_le_directionStat`, `directionStat_eq_top`.
* `directionStat_nondegenerate`: three instructions, two axes, values `2` and `4`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (Relabel ExcessGrid absT absT_const_of_ne absT_zero colMean colSD
  exactPValue groupStat pairT)

section Grid

variable {G I J J' : Type*} [Fintype I] [Fintype J] [Fintype J']

/-- The excess of group `C` **along a direction** `a`: the weighted sum of its excesses over the
axes, one number per instruction. -/
def alongDirection (a : J → ℝ) (e : ExcessGrid G I J) (C : G) (i : I) : ℝ := ∑ j, a j * e C i j

/-- The **direction statistic** of a group: the largest `|t|` over all directions. -/
noncomputable def directionStat (e : ExcessGrid G I J) (C : G) : EReal :=
  ⨆ a : J → ℝ, absT (alongDirection a e C)

/-- The largest direction statistic over the groups. -/
noncomputable def directionS (e : ExcessGrid G I J) : EReal := ⨆ C, directionStat e C

/-- **Mixing the axes** by a matrix: new axis `j'` is the weighted sum of the old axes with the
weights in row `j'`. -/
def mixGrid (A : Matrix J' J ℝ) (e : ExcessGrid G I J) : ExcessGrid G I J' :=
  fun C i => A.mulVec (e C i)

omit [Fintype I] in
/-- A direction for the mixed axes is a direction for the original axes. -/
theorem alongDirection_mixGrid (A : Matrix J' J ℝ) (a : J' → ℝ) (e : ExcessGrid G I J) (C : G) :
    alongDirection a (mixGrid A e) C = alongDirection (Matrix.vecMul a A) e C :=
  funext fun i => Matrix.dotProduct_mulVec a A (e C i)

/-- **Mixing never raises the direction statistic.** -/
theorem directionStat_mixGrid_le (A : Matrix J' J ℝ) (e : ExcessGrid G I J) (C : G) :
    directionStat (mixGrid A e) C ≤ directionStat e C :=
  iSup_le fun a => alongDirection_mixGrid A a e C ▸
    le_iSup (fun a => absT (alongDirection a e C)) (Matrix.vecMul a A)

/-- **Mixing that can be undone keeps the direction statistic.** The matrix `B` undoes the mixing
`A`. The new axes may be more numerous than the old ones. -/
theorem directionStat_mixGrid [DecidableEq J] {A : Matrix J' J ℝ} {B : Matrix J J' ℝ}
    (undo : B * A = 1) (e : ExcessGrid G I J) (C : G) :
    directionStat (mixGrid A e) C = directionStat e C := by
  refine (directionStat_mixGrid_le A e C).antisymm ?_
  have back : mixGrid B (mixGrid A e) = e := funext fun C => funext fun i => by
    rw [mixGrid, mixGrid, Matrix.mulVec_mulVec, undo, Matrix.one_mulVec]
  conv_lhs => rw [← back]
  exact directionStat_mixGrid_le B _ C

/-- The largest direction statistic over the groups does not change either. -/
theorem directionS_mixGrid [DecidableEq J] {A : Matrix J' J ℝ} {B : Matrix J J' ℝ}
    (undo : B * A = 1) (e : ExcessGrid G I J) : directionS (mixGrid A e) = directionS e :=
  iSup_congr fun C => directionStat_mixGrid undo e C

/-- **The permutation p-value of the direction statistic ignores such a mixing.** -/
theorem exactPValue_directionS_mixGrid [Fintype G] [DecidableEq G] [DecidableEq I] [DecidableEq J]
    {A : Matrix J' J ℝ} {B : Matrix J J' ℝ} (undo : B * A = 1) (e : ExcessGrid G I J) :
    exactPValue (Relabel G I) directionS (mixGrid A e) =
      exactPValue (Relabel G I) directionS e := by
  have commute : ∀ π : Relabel G I, π • mixGrid A e = mixGrid A (π • e) := fun _ => rfl
  simp only [exactPValue, commute, directionS_mixGrid undo]

/-- **The direction statistic is at least the largest `|t|` over the axes.** -/
theorem groupStat_le_directionStat (e : ExcessGrid G I J) (C : G) :
    groupStat e C ≤ directionStat e C := by
  classical
  refine Finset.sup_le fun j _ => ?_
  have axis : alongDirection (Pi.single j 1) e C = fun i => e C i j :=
    funext fun i => by simp [alongDirection, Pi.single_apply]
  rw [pairT, ← axis]
  exact le_iSup (fun a => absT (alongDirection a e C)) (Pi.single j 1)

/-- **With independent excess vectors the statistic is infinite.** Suppose the excess vectors of
group `C` on the instructions are linearly independent, which needs at least as many axes as
instructions. Then some direction has excess `1` on every instruction, and its `|t|` is `⊤`. -/
theorem directionStat_eq_top [Nonempty I] (e : ExcessGrid G I J) (C : G)
    (independent : LinearIndependent ℝ (e C)) : directionStat e C = ⊤ := by
  classical
  -- A linear map that sends every excess vector to `1`.
  obtain ⟨f, hf⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination ℝ fun _ : I => (1 : ℝ)) ∘ₗ independent.repr)
  have one : ∀ i, f (e C i) = 1 := fun i => by
    let v : Submodule.span ℝ (Set.range (e C)) := ⟨e C i, Submodule.subset_span ⟨i, rfl⟩⟩
    have at_i := LinearMap.congr_fun hf v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, independent.repr_eq_single i v rfl,
      Finsupp.linearCombination_single, smul_eq_mul, mul_one] at at_i
    exact at_i
  refine top_unique (le_trans (le_of_eq ?_)
    (le_iSup (fun a => absT (alongDirection a e C)) fun j => f (Pi.single j 1)))
  have constant : alongDirection (fun j => f (Pi.single j 1)) e C = fun _ => 1 := funext fun i => by
    refine Eq.trans ?_ (one i)
    refine Eq.trans ?_ (LinearMap.pi_apply_eq_sum_univ f (e C i)).symm
    refine sum_congr rfl fun j _ => (mul_comm _ _).trans (congrArg (e C i j * f ·) ?_)
    funext k
    simp [Pi.single_apply, eq_comm]
  rw [constant, absT_const_of_ne one_ne_zero]

end Grid

/-! ### The audit -/

/-- **The direction statistic of an audit ignores affine re-encodings with an invertible matrix.**
Let `Λ' = A Λ + c`, and let `B` undo `A`. Then every group has the same direction statistic under
`Λ'` as under `Λ`. The mixing that reverses the ranking by `|t|` is of this kind. -/
theorem directionStat_auditExcess_affine {Y I G X : Type*} [Fintype Y] [Fintype I] [Fintype G]
    [DecidableEq G] (two : 2 ≤ Fintype.card G) (d : MatchedDesign I G X) {target base : X → Y → ℝ}
    (hT : ∀ x, IsProbabilityVector (target x)) (hB : ∀ x, IsProbabilityVector (base x))
    {K K' : ℕ} {A : Matrix (Fin K') (Fin K) ℝ} {c : Fin K' → ℝ} {Λ : Characterization Y K}
    {Λ' : Characterization Y K'} (affine : IsAffineRecoding A c Λ Λ')
    {B : Matrix (Fin K) (Fin K') ℝ} (undo : B * A = 1) (C : G) :
    directionStat (auditExcess d target base Λ') C =
      directionStat (auditExcess d target base Λ) C := by
  have mixed : auditExcess d target base Λ' = mixGrid A (auditExcess d target base Λ) :=
    funext fun C => funext fun i => excess_cellRate_affine two affine d hT hB C i
  rw [mixed, directionStat_mixGrid undo]

/-! ### Sanity check -/

/-- The excess array of the sanity check: one group, three instructions with the excess vectors
`(1, 0)`, `(0, 1)` and `(1, 1)`. -/
def cornerExcess : ExcessGrid Unit (Fin 3) (Fin 2) := fun _ i => ![![1, 0], ![0, 1], ![1, 1]] i

/-- **Sanity check: a finite value above both axes.** Three instructions, two axes, and excess
vectors `(1, 0)`, `(0, 1)` and `(1, 1)`. Each axis has `|t| = 2`. Along the direction `(1, 1)` the
value is `4`, and no direction has more. -/
theorem directionStat_nondegenerate :
    groupStat cornerExcess () = (2 : ℝ) ∧ directionStat cornerExcess () = (4 : ℝ) := by
  -- Mean and spread of the weighted sum `(x, y, x + y)`.
  have mean : ∀ x y : ℝ, colMean ![x, y, x + y] = 2 * (x + y) / 3 := fun x y => by
    simp only [colMean, Fin.sum_univ_three, Fintype.card_fin, Matrix.cons_val]
    push_cast
    ring
  have spread : ∀ x y : ℝ, colSD ![x, y, x + y] = √((x ^ 2 - x * y + y ^ 2) / 3) := fun x y => by
    rw [colSD, mean]
    simp only [Fin.sum_univ_three, Fintype.card_fin, Matrix.cons_val]
    congr 1
    push_cast
    ring
  have value : ∀ x y : ℝ, 0 < x ^ 2 - x * y + y ^ 2 → absT ![x, y, x + y] =
      ((2 * |x + y| / √(x ^ 2 - x * y + y ^ 2) : ℝ) : EReal) := fun x y pos => by
    have root := Real.sqrt_pos.2 (div_pos pos three_pos)
    have three : (0 : ℝ) < √3 := Real.sqrt_pos.2 three_pos
    have square : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt three_pos.le
    have size : ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 := by simp
    rw [absT, spread, mean, ite_eq_right root.ne', size]
    congr 1
    rw [Real.sqrt_div pos.le, div_div, square, abs_div, abs_mul, abs_two,
      abs_of_pos (three_pos : (0 : ℝ) < 3), div_div_div_cancel_right₀ three_ne_zero]
  have along : ∀ a : Fin 2 → ℝ, alongDirection a cornerExcess () = ![a 0, a 1, a 0 + a 1] :=
    fun a => funext fun i => by
      fin_cases i <;> simp [alongDirection, cornerExcess, Fin.sum_univ_two]
  have axes : ∀ j, pairT ((), j) cornerExcess = ((2 : ℝ) : EReal) := fun j => by
    fin_cases j
    · exact (congrArg absT (funext fun i => by fin_cases i <;> simp [cornerExcess])).trans
        ((value 1 0 (by norm_num)).trans (by norm_num))
    · exact (congrArg absT (funext fun i => by fin_cases i <;> simp [cornerExcess])).trans
        ((value 0 1 (by norm_num)).trans (by norm_num))
  refine ⟨?_, le_antisymm (iSup_le fun a => ?_) ?_⟩
  · rw [groupStat, sup_congr rfl fun j _ => axes j, sup_const univ_nonempty]
  · -- `4 (x + y)² ≤ 16 (x² - x y + y²)` is `12 (x - y)² ≥ 0`.
    rw [along]
    by_cases zero : a 0 ^ 2 - a 0 * a 1 + a 1 ^ 2 = 0
    · have first : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 0 - 2 * a 1)]
      have second : a 1 = 0 := by nlinarith [sq_nonneg (a 1), sq_nonneg (a 1 - 2 * a 0)]
      have still : (![a 0, a 1, a 0 + a 1] : Fin 3 → ℝ) = fun _ => 0 := funext fun i => by
        fin_cases i <;> simp [first, second]
      rw [still, absT_zero]
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 4)
    · have pos : 0 < a 0 ^ 2 - a 0 * a 1 + a 1 ^ 2 := lt_of_le_of_ne
        (by nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 + a 1)]) (Ne.symm zero)
      rw [value _ _ pos, EReal.coe_le_coe_iff, div_le_iff₀ (Real.sqrt_pos.2 pos)]
      have key : |a 0 + a 1| ≤ √(4 * (a 0 ^ 2 - a 0 * a 1 + a 1 ^ 2)) :=
        Real.abs_le_sqrt (by nlinarith [sq_nonneg (a 0 - a 1)])
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq two_pos.le] at key
      linarith
  · refine le_trans (le_of_eq ?_) (le_iSup (fun a => absT (alongDirection a cornerExcess ())) 1)
    rw [along]
    exact ((value 1 1 (by norm_num)).trans (by norm_num [abs_of_pos])).symm

end LeanInterp.DifferentialTreatment
