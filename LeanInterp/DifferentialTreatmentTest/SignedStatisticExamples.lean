import LeanInterp.DifferentialTreatmentTest.IdentifiedGroupExamples

/-!
# Worked examples for the signed test

We reuse the contest audit of `IdentifiedGroupExamples.lean` with one steady axis and three groups.
Every predicted sign is `−1`: the prediction says that a group loses on the axis.

* `signed_rejects_twoSided_does_not`: the signed test gets p-value `1/(R + 1)` and the two-sided
  test gets p-value `1`, on the same data and the same shuffles. So a signed rejection does not
  imply a two-sided one. The signed statistic attains `S` here, so the example also shows that the
  inequality of `signed_mcPValue_le_of_attains` can be strict.
  The draw is chosen by hand and is rare.
* `sanity_signedNull`: the null of the signed test holds with three groups, and the signed and the
  two-sided statistics differ.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-- A constant column has `t = +∞` when its value is positive. -/
theorem tStat_const_of_pos {I : Type*} [Fintype I] [Nonempty I] {v : ℝ} (hv : 0 < v) :
    tStat (fun _ : I => v) = ⊤ := by
  have hmean : colMean (fun _ : I => v) = v := by
    simp [colMean, sum_const, card_univ, nsmul_eq_mul]
  have hsd : colSD (fun _ : I => v) = 0 := by simp [colSD, hmean]
  simp [tStat, hmean, hsd, hv, hv.ne']

/-- The signed `t` of the three groups on a steady axis: `+∞`, `−1`, `−1`. -/
theorem tStat_steadyExcess (c : Fin 3) : tStat (steadyExcess c) = ![⊤, -1, -1] c := by
  fin_cases c
  · have hconst : steadyExcess 0 = fun _ => 3 / 4 := by
      funext i
      fin_cases i <;> rfl
    simpa [hconst] using tStat_const_of_pos (I := Fin 2) (v := 3 / 4) (by norm_num)
  · exact (tStat_fin_two (by norm_num [steadyExcess])).trans (by norm_num [steadyExcess])
  · exact (tStat_fin_two (by norm_num [steadyExcess])).trans (by norm_num [steadyExcess])

/-- With one steady axis and predicted sign `−1`, the signed statistic is at most `1`: group `0`
moves against the prediction, and the other two groups have `t = −1`. -/
theorem statSigned_neg_steady_le :
    statSigned (-1) (excess (contestRates fun _ : Unit => true)) ≤ 1 := by
  unfold statSigned maxOver
  refine Finset.sup_le ?_
  rintro ⟨c, j⟩ -
  rw [signedPairT_of_eq_neg_one rfl]
  simp only [excess_contestRates, ↓reduceIte]
  rw [tStat_steadyExcess]
  fin_cases c <;> simp

/-- The shuffle that rotates the three groups at the second instruction: group `0` receives the
rates of group `1`, group `1` those of group `2`, and group `2` those of group `0`. -/
def rotateSecond : Relabel (Fin 3) (Fin 2) := ![1, (finRotate 3)⁻¹]

/-- The **rotated audit**: the contest audit with one steady axis, relabelled by `rotateSecond`. Its
excesses are `3/4`, `0` for group `0`, then `−3/4`, `−3/4` for group `1`, and `0`, `3/4` for group
`2`. So group `1` loses the same amount at both instructions. -/
noncomputable def rotatedRates : RateGrid (Fin 3) (Fin 2) Unit :=
  rotateSecond • contestRates fun _ => true

/-- Undoing the rotation gives back the excess of the contest audit. -/
theorem rotateSecond_inv_smul_excess :
    rotateSecond⁻¹ • excess rotatedRates = excess (contestRates fun _ : Unit => true) := by
  rw [rotatedRates, excess_smul, inv_smul_smul]

/-- The excess of group `1` in the rotated audit is `−3/4` at both instructions. -/
theorem excess_rotatedRates_one (i : Fin 2) : excess rotatedRates 1 i () = -(3 / 4) := by
  rw [rotatedRates, excess_smul, Arr.smul_apply, excess_contestRates]
  have hrot : finRotate 3 1 = 2 := by decide
  fin_cases i <;> norm_num [rotateSecond, steadyExcess, hrot]

/-- With predicted sign `−1`, the signed statistic of the rotated audit is infinite. -/
theorem statSigned_rotatedRates : statSigned (-1) (excess rotatedRates) = ⊤ := by
  refine top_le_iff.1 (le_trans (le_of_eq ?_)
    (le_sup (f := fun h => signedPairT (-1) h (excess rotatedRates)) (mem_univ (1, ()))))
  simp only [signedPairT_of_eq_neg_one (σ := -1) (h := ((1 : Fin 3), ())) rfl,
    excess_rotatedRates_one]
  rw [tStat_neg, tStat_const_of_pos (by norm_num), neg_neg]

/-- **A signed rejection does not imply a two-sided rejection.** In the rotated audit one group
loses the same amount at both instructions, and the predicted sign is `−1`. Both statistics are
infinite. Every shuffle drawn is the one that undoes the rotation. After it, a different group gains
the same amount at both instructions. The two-sided statistic is again infinite, so the two-sided
p-value is `1`. The signed statistic falls to at most `1`, so the signed p-value is `1/(R + 1)`.

We chose this draw by hand. Uniform shuffles give it with probability `(1/36)^R`. The exact p-values
on the same data are `1/3` signed and `1/2` two-sided (we counted the 36 shuffles outside Lean), and
neither test rejects at a usual level. The theorem shows that the two p-values can differ. It does
not show that the signed test finds more in practice. -/
theorem signed_rejects_twoSided_does_not (R : ℕ) :
    let g : Fin R → Relabel (Fin 3) (Fin 2) := fun _ => rotateSecond⁻¹
    statSigned (-1) (excess rotatedRates) = statS (excess rotatedRates) ∧
      mcPValue (statSigned (-1)) (excess rotatedRates) g = 1 / ((R : ℝ) + 1) ∧
      mcPValue statS (excess rotatedRates) g = 1 := by
  intro g
  have hstat : statS (excess rotatedRates) = ⊤ :=
    top_le_iff.1 (statSigned_rotatedRates ▸ statSigned_le_statS (-1) (excess rotatedRates))
  have hshuffled : statS (excess (contestRates fun _ : Unit => true)) = ⊤ :=
    statS_contest (fun _ => true) (j := ()) rfl
  refine ⟨statSigned_rotatedRates.trans hstat.symm, ?_, ?_⟩
  · rw [mcPValue_const, rotateSecond_inv_smul_excess, statSigned_rotatedRates]
    refine ite_eq_right (not_le.2 (statSigned_neg_steady_le.trans_lt ?_))
    exact EReal.coe_lt_top 1
  · rw [mcPValue_const, rotateSecond_inv_smul_excess, hstat, hshuffled]
    exact ite_eq_left le_rfl

/-- **Sanity for the signed test.** With three groups, relabel the contest audit uniformly at
random. The null holds (`sanity_identifyNull`), and on the unshuffled outcome the signed statistic
for the sign `−1` is strictly below the two-sided one. So `signed_exact_valid` and `signed_mc_valid`
concern a test that differs from the main one. -/
theorem sanity_signedNull :
    LawInvariant (Relabel (Fin 3) (Fin 2))
        (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 2)))
        (fun π => excess (π • contestRates fun _ : Unit => true)) ∧
      statSigned (-1) (excess (contestRates fun _ : Unit => true)) <
        statS (excess (contestRates fun _ : Unit => true)) := by
  refine ⟨sanity_identifyNull _, statSigned_neg_steady_le.trans_lt ?_⟩
  rw [statS_contest (fun _ : Unit => true) (j := ()) rfl]
  exact EReal.coe_lt_top 1

end LeanInterp.DifferentialTreatmentTest
