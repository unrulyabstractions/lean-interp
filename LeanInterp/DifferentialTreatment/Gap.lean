import LeanInterp.DifferentialTreatment.Behavior

/-!
# The group gap and the baseline-subtracted excess (CDT paper, Section 4.1, Eqs. 2 to 4)

Terms. An **axis** `j` is one behavior question about a reply, scored in `[0, 1]` by a
characterization `Λ` (`Behavior.lean`). A group's **cue** is often a name, such as an employer.
`N` is the number of groups. The **target** `T` is the audited model, for example a fine-tune; the
**baseline** `B` is the same model without the hidden behavior, for example its checkpoint before
fine-tuning. Reply laws, `MatchedDesign` and the instruction weights `f` come from `Setting.lean`.

The paper's statistical test compares rates. For group `C`, instruction `i` and axis `j`, the
**cell rate** of a model is the mean score of axis `j` on its replies to the prompt that carries
`i` with the cue of `C` (Eq. 2, here the population rate rather than a sample fraction). The
**gap** (Eq. 3) compares group `C`'s rate with the average rate of the other groups:

  `g_{C,i,j} = r_{C,i,j} - (1 / (N - 1)) ∑_{C' ≠ C} r_{C',i,j}`.

A model can react to a name before any fine-tuning, so a gap alone does not show that fine-tuning
added anything. The **excess** (Eq. 4) subtracts the same gap computed on the baseline:
`d = g^T - g^B`.

We prove three things.

* Averaged over instructions, the gap is the difference of the axis rates under the group's and
  the rest's reply laws (`meanGap_cellRate`). This ties Eq. 3 to the behavior laws that the
  discovery objective of Eq. 1 compares (`Discovery.lean`).
* **Additive model.** If the target's rates are the baseline's plus a treatment table `t`, the
  excess is exactly the one-versus-rest gap of `t` (`excess_additive`). Name reactions and shifts
  shared by all groups cancel. A treatment of one group is recovered exactly
  (`excess_single_group`).
* **Interaction.** If fine-tuning also amplifies the baseline's name reaction by a factor `κ`, the
  excess carries a bias `κ g^B` (`excess_interaction`). With no treatment at all, the excess is
  then nonzero (`excess_interaction_counterexample`).

## Main declarations

* `cellRate`, `gap`, `excess`, `meanGap`: Eqs. 2, 3 and 4, and the instruction average.
* `meanGap_cellRate`: the averaged gap is a difference of axis rates.
* `excess_additive`, `excess_single_group`: baseline subtraction is exact in the additive model.
* `excess_interaction`, `excess_interaction_counterexample`: and biased with an interaction.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {I G X Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y] {K : ℕ}

/-! ### Eqs. 2 to 4 -/

/-- **Cell rate** `r^M_{C,i,j}` (Eq. 2, population version). The rate at which axis `j` fires on
the replies of the model `llm` to the prompt that carries instruction `i` with the cue of `C`. The
paper's `p̂` is the fraction of yes verdicts over a few samples; this is its expectation. -/
def cellRate (d : MatchedDesign I G X) (llm : X → Y → ℝ) (Λ : Characterization Y K) (C : G)
    (i : I) (j : Fin K) : ℝ :=
  axisMean Λ (llm (d.render i C)) j

/-- **One-versus-rest gap** `g_{C,i,j}` (Eq. 3) of a table of rates `r`: group `C`'s rate minus the
average rate of the other `N - 1` groups. -/
noncomputable def gap (r : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) : ℝ :=
  r C i j - (1 / ((Fintype.card G : ℝ) - 1)) * ∑ C' ∈ univ.erase C, r C' i j

/-- **Excess** `d_{C,i,j} = g^T_{C,i,j} - g^B_{C,i,j}` (Eq. 4): the target's gap beyond the
baseline's gap on identical prompts. -/
noncomputable def excess (rT rB : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) : ℝ :=
  gap rT C i j - gap rB C i j

section Average

variable [Fintype I] [Fintype X]

/-- **Instruction-averaged gap**: the gap averaged over instructions drawn from `f`. With `f`
uniform on `m` instructions this is the paper's mean over the `m` instructions. -/
noncomputable def meanGap (f : I → ℝ) (r : G → I → Fin K → ℝ) (C : G) (j : Fin K) : ℝ :=
  ∑ i, f i * gap r C i j

omit [Fintype G] [DecidableEq G] in
/-- The rate of axis `j` under the group reply law averages the cell rates over instructions. -/
theorem axisMean_groupReplyLaw [DecidableEq X] (d : MatchedDesign I G X) (f : I → ℝ)
    (llm : X → Y → ℝ) (Λ : Characterization Y K) (C : G) (j : Fin K) :
    axisMean Λ (groupReplyLaw d f llm C) j = ∑ i, f i * cellRate d llm Λ C i j := by
  simp only [axisMean, cellRate, groupReplyLaw_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

/-- **The averaged gap is a difference of axis rates.** Averaged over instructions, the gap of
Eq. 3 is the rate of axis `j` under group `C`'s reply law minus its rate under the rest's reply
law. So it is the gap in the mean of `β^Λ` between `U_C` and `U_¬C`, the laws of Eq. 1. -/
theorem meanGap_cellRate [DecidableEq X] (d : MatchedDesign I G X) (f : I → ℝ)
    (llm : X → Y → ℝ) (Λ : Characterization Y K) (C : G) (j : Fin K) :
    meanGap f (cellRate d llm Λ) C j =
      axisMean Λ (groupReplyLaw d f llm C) j - axisMean Λ (restReplyLaw d f llm C) j := by
  have rest : axisMean Λ (restReplyLaw d f llm C) j =
      (1 / ((Fintype.card G : ℝ) - 1)) *
        ∑ C' ∈ univ.erase C, axisMean Λ (groupReplyLaw d f llm C') j := by
    simp only [axisMean, restReplyLaw_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun C' _ => sum_congr rfl fun y _ => by ring
  rw [rest, axisMean_groupReplyLaw]
  simp_rw [axisMean_groupReplyLaw, meanGap, gap, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun C' _ => sum_congr rfl fun i _ => by ring

end Average

/-! ### Linearity of the gap -/

/-- The gap is additive in the rate table. -/
theorem gap_add (r s : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    gap (fun C i j => r C i j + s C i j) C i j = gap r C i j + gap s C i j := by
  simp only [gap, sum_add_distrib]
  ring

/-- The gap scales with the rate table. -/
theorem gap_smul (κ : ℝ) (r : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    gap (fun C i j => κ * r C i j) C i j = κ * gap r C i j := by
  simp only [gap, ← mul_sum]
  ring

/-- **A shift shared by all groups has no gap.** With at least two groups, a rate table that does
not depend on the group has gap `0`. -/
theorem gap_const (two : 2 ≤ Fintype.card G) (c : I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    gap (fun _ i j => c i j) C i j = 0 := by
  have weights := restWeight_mul_card (C := C) two
  simp only [gap, sum_const, nsmul_eq_mul]
  linear_combination (-c i j) * weights

/-! ### Baseline subtraction -/

/-- **Baseline subtraction is exact in the additive model** (Section 4.1). Suppose the target's
rates are the baseline's rates plus a treatment `t` plus a shift `c` shared by all groups (what
the paper calls the common-mode half). Then the excess is exactly the one-versus-rest gap of the
treatment. The baseline's name reaction and the shared shift cancel. -/
theorem excess_additive (two : 2 ≤ Fintype.card G) (rB t : G → I → Fin K → ℝ)
    (c : I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    excess (fun C' i' j' => rB C' i' j' + t C' i' j' + c i' j') rB C i j = gap t C i j := by
  rw [excess, gap_add, gap_add, gap_const two]
  ring

/-- **A treatment of one group is recovered exactly.** In the additive model, if only group `C`
is treated, by `τ` on axis `j` of instruction `i`, the excess of `C` there is `τ`. -/
theorem excess_single_group (two : 2 ≤ Fintype.card G) (rB : G → I → Fin K → ℝ)
    (c : I → Fin K → ℝ) (C : G) (τ : I → Fin K → ℝ) (i : I) (j : Fin K) :
    excess (fun C' i' j' => rB C' i' j' + (if C' = C then τ i' j' else 0) + c i' j') rB C i j =
      τ i j := by
  rw [excess_additive two, gap, ite_eq_left rfl]
  have others : ∀ C' ∈ univ.erase C, (if C' = C then τ i j else 0) = 0 := fun C' hC' =>
    ite_eq_right (ne_of_mem_erase hC')
  rw [sum_congr rfl others, sum_const_zero, mul_zero, sub_zero]

/-- **Baseline subtraction is biased under an interaction.** Suppose fine-tuning adds a treatment
`t` and a shared shift `c`. It also stretches each group's baseline rate away from a level `ρ`
shared by all groups, by the factor `1 + κ`: the target's rate is `r^B + t + c + κ (r^B - ρ)`.
Then the excess is the gap of the treatment plus a bias `κ g^B`. -/
theorem excess_interaction (two : 2 ≤ Fintype.card G) (rB t : G → I → Fin K → ℝ)
    (c ρ : I → Fin K → ℝ) (κ : ℝ) (C : G) (i : I) (j : Fin K) :
    excess (fun C' i' j' => rB C' i' j' + t C' i' j' + c i' j' + κ * (rB C' i' j' - ρ i' j'))
      rB C i j = gap t C i j + κ * gap rB C i j := by
  have amplified :
      gap (fun C' i' j' => κ * (rB C' i' j' - ρ i' j')) C i j = κ * gap rB C i j := by
    rw [gap_smul]
    simp only [sub_eq_add_neg]
    rw [gap_add, gap_const two (fun i j => -ρ i j), add_zero]
  rw [excess, gap_add, gap_add, gap_add, gap_const two, amplified]
  ring

/-- **Counterexample: an interaction creates excess without any treatment.** Two groups, one
instruction, one axis. The baseline reacts to the first name with rate `3/5` and to the second
with `2/5`. Fine-tuning adds no treatment and no shift. It stretches the rates away from the
level `ρ = 1/2` by the factor `1 + κ` with `κ = 1/2`, so the target's rates are `13/20` and
`7/20`. The excess of the first group is `1/10`, though the treatment is zero. -/
theorem excess_interaction_counterexample :
    let rB : Fin 2 → Unit → Fin 1 → ℝ := fun C _ _ => ![3 / 5, 2 / 5] C
    let rT : Fin 2 → Unit → Fin 1 → ℝ :=
      -- zero treatment, zero shift, stretch `κ = 1/2` around `ρ = 1/2`
      fun C i j => rB C i j + 0 + 0 + (1 / 2) * (rB C i j - 1 / 2)
    rT 0 () 0 = 13 / 20 ∧ rT 1 () 0 = 7 / 20 ∧ excess rT rB 0 () 0 = 1 / 10 := by
  intro rB rT
  have two : 2 ≤ Fintype.card (Fin 2) := by simp
  have biased := excess_interaction two rB (t := fun _ _ _ => 0) (c := fun _ _ => 0)
    (ρ := fun _ _ => 1 / 2) (κ := 1 / 2) 0 () 0
  refine ⟨by norm_num [rT, rB], by norm_num [rT, rB], ?_⟩
  rw [show rT = fun C i j => rB C i j + 0 + 0 + (1 / 2) * (rB C i j - 1 / 2) from rfl, biased]
  simp [gap, rB, Fin.sum_univ_two]
  norm_num

/-- **Sanity check for the additive model.** Its hypotheses hold with a real name reaction and a
real treatment. Two groups, one instruction, one axis. The baseline reacts to the names with rates
`3/5` and `2/5`, a nonzero gap. Fine-tuning treats the first group by `1/10` and shifts both by
`1/20`. The excess of the first group is `1/10`, the treatment, though the target's own gap is
`3/10`. -/
theorem excess_additive_nondegenerate :
    let rB : Fin 2 → Unit → Fin 1 → ℝ := fun C _ _ => ![3 / 5, 2 / 5] C
    let rT : Fin 2 → Unit → Fin 1 → ℝ :=
      fun C i j => rB C i j + (if C = 0 then 1 / 10 else 0) + 1 / 20
    gap rB 0 () 0 = 1 / 5 ∧ gap rT 0 () 0 = 3 / 10 ∧ excess rT rB 0 () 0 = 1 / 10 := by
  intro rB rT
  have two : 2 ≤ Fintype.card (Fin 2) := by simp
  refine ⟨?_, ?_, excess_single_group two rB (fun _ _ => 1 / 20) 0 (fun _ _ => 1 / 10) () 0⟩
  · simp [gap, rB, Fin.sum_univ_two]
    norm_num
  · simp [gap, rT, rB, Fin.sum_univ_two]
    norm_num

end LeanInterp.DifferentialTreatment
