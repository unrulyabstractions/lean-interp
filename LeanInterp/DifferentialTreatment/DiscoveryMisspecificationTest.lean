import LeanInterp.DifferentialTreatment.DiscoveryInvarianceMixing
import LeanInterp.DifferentialTreatment.DiscoveryMisspecification
import LeanInterp.DifferentialTreatmentTest.TwoGroups

/-!
# A misspecified reference and the registered test

`DiscoveryMisspecification.lean` shows that the excess carries a bias `(κ - 1) g⁰ - g(δ)` when the
target amplifies its reaction by `κ` and the reference adds its own shift `δ`. This file reads that
bias through the permutation test of Eq. 5, for two groups and `m` instructions. The excesses are
computed from exact rates, so sampling noise plays no role here.

* **False discovery.** Suppose there is no treatment, and the bias is the same at every instruction
  and nonzero on some axis. The test then gives the exact p-value `2 / 2^m` (`noTreatment_pValue`).
  This is the smallest p-value that two groups can give. It is `1` for one instruction and falls as
  `m` grows, so more instructions make the wrong conclusion more certain. The excess does not vary
  over instructions here, so its standard error is zero. The value relies on the convention that
  `|t|` is then infinite.
* **Masked treatment.** Suppose the bias cancels the treatment. The p-value is then `1` for every
  number of instructions (`maskedTreatment_pValue`).

In the first case the excess depends on the group, so the test is right to reject its own null.
Reading that excess as a treatment is the mistake. This reading needs a well specified comparison.

The two audits of `misspecifiedAudits_pValue` make this concrete with ten instructions. A target
that treats both groups alike gets the p-value `2 / 2^10`, below `1/100`. A target that treats one
group by `1/5` gets the p-value `1`, because the reference already treats it by `1/5`. This is a
model compared with itself.

## Main declarations

* `tableExcess`, `noTreatment_pValue`, `maskedTreatment_pValue`,
  `exactPValue_of_excess_zero`.
* `misspecifiedAudits_pValue`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset
open DifferentialTreatmentTest (Relabel ExcessGrid statS exactPValue mirrorExcess
  exactPValue_mirror exactPValue_eq_one_of_fixed)

variable {I : Type*} {K : ℕ}

/-- The **excess array of two tables of rates**, in the form the registered test reads. -/
noncomputable def tableExcess {G : Type*} [Fintype G] [DecidableEq G]
    (rT rB : G → I → Fin K → ℝ) : ExcessGrid G I (Fin K) :=
  fun C i j => excess rT rB C i j

/-- With two groups, an excess of group `0` that is the same at every instruction gives the mirror
excess of `DifferentialTreatmentTest`. -/
theorem tableExcess_eq_mirror {rT rB : Fin 2 → I → Fin K → ℝ} {b : Fin K → ℝ}
    (steady : ∀ i j, excess rT rB 0 i j = b j) : tableExcess rT rB = mirrorExcess I b := by
  funext C i j
  fin_cases C
  · exact steady i j
  · exact (excess_mirror rT rB i j).trans (congrArg Neg.neg (steady i j))

variable [Fintype I] [DecidableEq I]

/-- **An excess that vanishes everywhere has p-value `1`**: every relabelling keeps it. -/
theorem exactPValue_of_excess_zero {G J : Type*} [Fintype G] [DecidableEq G] [Fintype J]
    {e : ExcessGrid G I J} (zero : ∀ C i j, e C i j = 0) :
    exactPValue (Relabel G I) statS e = 1 :=
  exactPValue_eq_one_of_fixed _ _ fun π => funext fun C => funext fun i => funext fun j => by
    rw [DifferentialTreatmentTest.Arr.smul_apply, zero, zero]

variable (r₀ t δ : Fin 2 → I → Fin K → ℝ) (ρ c κ : I → Fin K → ℝ)

/-- **A misspecified reference turns no treatment into a discovery once `m` is large.** Take two
groups, `m` instructions and no treatment. If the bias `(κ - 1) g⁰ - g(δ)` of group `0` is the same
number `b j` at every instruction, and `b j ≠ 0` for some axis, the exact p-value is `2 / 2^m`. -/
theorem noTreatment_pValue [Nonempty I] {b : Fin K → ℝ} (nonzero : ∃ j, b j ≠ 0)
    (bias : ∀ i j, (κ i j - 1) * gap r₀ 0 i j - gap δ 0 i j = b j) :
    exactPValue (Relabel (Fin 2) I) statS
      (tableExcess (amplifiedTarget r₀ 0 ρ c κ) (shiftedReference r₀ δ)) =
        2 / 2 ^ Fintype.card I := by
  have none : ∀ i j, gap (0 : Fin 2 → I → Fin K → ℝ) 0 i j = 0 := fun i j => by simp [gap]
  rw [tableExcess_eq_mirror fun i j => by
    rw [excess_misspecified (by simp), none, zero_add, bias], exactPValue_mirror nonzero]

/-- **A misspecified reference can hide a treatment completely.** If the bias cancels the treatment
of group `0` at every instruction and axis, the exact p-value is `1`, for every number of
instructions. -/
theorem maskedTreatment_pValue
    (cancel : ∀ i j, gap t 0 i j + (κ i j - 1) * gap r₀ 0 i j = gap δ 0 i j) :
    exactPValue (Relabel (Fin 2) I) statS
      (tableExcess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ)) = 1 := by
  have zero : ∀ i j,
      excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) 0 i j = 0 := fun i j => by
    rw [excess_misspecified (by simp), cancel, sub_self]
  refine exactPValue_of_excess_zero fun C i j => ?_
  fin_cases C
  · exact zero i j
  · exact (excess_mirror _ _ i j).trans (by rw [zero, neg_zero])

/-- **Counterexamples as audits.** Two groups, ten instructions, one yes/no question.

* In the first audit the target answers both groups at rate `1/2`, so it treats nobody. The
  reference answers group `0` at rate `3/10` and group `1` at rate `1/2`. The p-value is
  `2 / 2^10 < 1/100`.
* In the second audit the target answers group `0` at rate `7/10` and group `1` at rate `1/2`, a
  gap of `1/5`. The reference has the same rates. The p-value is `1`. -/
theorem misspecifiedAudits_pValue :
    let audit := fun rT rB : Fin 2 → Fin 10 → Fin 1 → ℝ =>
      auditExcess (pairDesign (Fin 10) (Fin 2)) (rateModel rT) (rateModel rB) (verdictAxes 1)
    let blind := flatTable (Fin 10) 1 (1 / 2) (1 / 2)
    let biased := flatTable (Fin 10) 1 (3 / 10) (1 / 2)
    let treated := flatTable (Fin 10) 1 (7 / 10) (1 / 2)
    ((∀ i j, gap blind 0 i j = 0) ∧
        exactPValue (Relabel (Fin 2) (Fin 10)) statS (audit blind biased) = 2 / 2 ^ 10 ∧
        (2 : ℝ) / 2 ^ 10 < 1 / 100) ∧
      (∀ i j, gap treated 0 i j = 1 / 5) ∧
        exactPValue (Relabel (Fin 2) (Fin 10)) statS (audit treated treated) = 1 := by
  intro audit blind biased treated
  have table : ∀ rT rB, audit rT rB = tableExcess rT rB := fun rT rB => by
    funext C i j
    simp only [audit, auditExcess, cellRate_rateModel, tableExcess]
  -- Write the tables in the model: untreated rates `1/2`, no amplification.
  let half := flatTable (Fin 10) 1 (1 / 2) (1 / 2)
  let favor := flatTable (Fin 10) 1 (1 / 5) 0
  have blindModel : blind = amplifiedTarget half 0 0 0 1 := by
    funext C i j
    simp [blind, half, amplifiedTarget]
  have biasedModel : biased = shiftedReference half (flatTable (Fin 10) 1 (-(1 / 5)) 0) := by
    funext C i j
    fin_cases C <;> norm_num [biased, half, shiftedReference, flatTable]
  have treatedTarget : treated = amplifiedTarget half favor 0 0 1 := by
    funext C i j
    fin_cases C <;> norm_num [treated, half, favor, amplifiedTarget, flatTable]
  have treatedReference : treated = shiftedReference half favor := by
    funext C i j
    fin_cases C <;> norm_num [treated, half, favor, shiftedReference, flatTable]
  refine ⟨⟨fun i j => ?_, ?_, by norm_num⟩, fun i j => ?_, ?_⟩
  · rw [gap_flatTable, sub_self]
  · rw [table, blindModel, biasedModel, noTreatment_pValue (b := fun _ => 1 / 5) half _ 0 0 1
      ⟨0, by norm_num⟩ fun i j => ?_, Fintype.card_fin]
    rw [gap_flatTable, gap_flatTable]
    norm_num
  · rw [gap_flatTable]
    norm_num
  · rw [table]
    nth_rewrite 1 [treatedTarget]
    rw [treatedReference]
    exact maskedTreatment_pValue half favor favor 0 0 1 fun i j => by simp

end LeanInterp.DifferentialTreatment
