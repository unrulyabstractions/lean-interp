import LeanInterp.DifferentialTreatment.NoiseRobustnessDetection

/-!
# Instruction mismatch and group mislabeling (CDT paper, Section 4, Stage 1, and Appendix B.1)

The paper renders one prompt set per group from the same instructions, so every group makes the
same requests (instruction comparability, Eq. 6). We ask what happens when this design breaks.

**Mismatched instructions.** Suppose group `C` draws its instructions from its own law `f_C`. The
gap of Eq. 3, averaged over each group's own instructions, is `mismatchedGap`.

* With one shared law it is the paper's averaged gap (`mismatchedGap_matched`).
* With no treatment, when the rate `ρ i j` depends only on the instruction, it is the difference
  of instruction effects `∑ᵢ (f_C(i) - f_¬C(i)) ρ(i)`, where `f_¬C` pools the other groups'
  laws (`mismatchedGap_noTreatment`). Its size is at most `TV(f_C, f_¬C)`
  (`abs_mismatchedGap_noTreatment_le`), and a matched design makes it zero.
* Baseline subtraction does not remove it in general: target and base see the same prompts, so
  the excess is the mismatched gap of the target-minus-base difference
  (`mismatchedGap_sub`). A common-mode change `u(i) ∈ [-1, 1]` that depends on the instruction
  leaves an excess of size up to `2 TV(f_C, f_¬C)` (`abs_mismatchedGap_commonMode_le`).
* The gap is the paper's object: with the prompt laws of a matched design and per-group
  instruction laws, `mismatchedGap` of the cell rates is the difference of axis rates
  (`mismatchedGap_cellRate`).

**Mislabeled prompts.** Suppose a fraction `ε` of the prompts labeled `C` carry the cue of another
group, drawn evenly from the other `N - 1` (`contaminate`). The label's rate is then
`(1 - ε) r_C + ε r_¬C`.

* If every group is contaminated alike, the gap shrinks by the exact factor `1 - ε N / (N - 1)`
  (`gap_contaminate`), and so does the excess (`excess_contaminate`). With two groups the factor
  is `1 - 2ε`: at `ε = 1/2` the labels carry no information.
* If only group `C` is contaminated, its gap shrinks by `1 - ε` (`gap_contaminateOne`).
* The contaminated rate is the rate of the mixed reply law `(1 - ε) p_C + ε p_¬C`
  (`axisMean_contaminated`).
* Mislabeling costs power only. With two groups, judged verdicts on contaminated labels detect
  at level `α` once `2 log(1/α) ≤ n (1 - 2ε)² (q₀ - q₁)²` (`canDetect_contaminated_two`). Validity
  under the null is `registered_valid_of_mislabeled_null` in `DifferentialTreatmentTest`.

## Main declarations

* `restInstructions`, `mismatchedGap`, `mismatchedGap_matched`, `mismatchedGap_noTreatment`,
  `abs_mismatchedGap_noTreatment_le`, `mismatchedGap_sub`, `abs_mismatchedGap_commonMode_le`,
  `mismatchedGap_cellRate`.
* `contaminate`, `gap_contaminate`, `excess_contaminate`, `contaminateOne`,
  `gap_contaminateOne`, `axisMean_contaminated`, `canDetect_contaminated_two`.
* Sanity checks: `mismatch_nondegenerate`, `contaminate_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {I G : Type*} [Fintype G] [DecidableEq G] {K : ℕ}

/-! ### Mismatched instruction laws -/

/-- The **rest's instruction law** `f_¬C`: the other groups' instruction laws pooled with
weights `1 / (N - 1)`. -/
noncomputable def restInstructions (f : G → I → ℝ) (C : G) (i : I) : ℝ :=
  (1 / ((Fintype.card G : ℝ) - 1)) * ∑ C' ∈ univ.erase C, f C' i

/-- With at least two groups, the rest's instruction law of probability vectors is a probability
vector. -/
theorem restInstructions_isProbabilityVector [Fintype I] (two : 2 ≤ Fintype.card G)
    {f : G → I → ℝ} (hf : ∀ C, IsProbabilityVector (f C)) (C : G) :
    IsProbabilityVector (restInstructions f C) := by
  have weight : (0 : ℝ) ≤ 1 / ((Fintype.card G : ℝ) - 1) := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    exact div_nonneg zero_le_one (by linarith)
  refine ⟨fun i => mul_nonneg weight (sum_nonneg fun C' _ => (hf C').1 i), ?_⟩
  simp only [restInstructions, ← mul_sum]
  rw [sum_comm]
  simp only [fun C' => (hf C').2, sum_const, nsmul_eq_mul, mul_one]
  exact restWeight_mul_card two

section Mismatch

variable [Fintype I]

/-- The **gap under mismatched instructions**: group `C`'s rate averaged over its own
instruction law, minus the other groups' rates averaged over theirs and pooled. -/
noncomputable def mismatchedGap (f : G → I → ℝ) (r : G → I → Fin K → ℝ) (C : G) (j : Fin K) :
    ℝ :=
  ∑ i, f C i * r C i j -
    (1 / ((Fintype.card G : ℝ) - 1)) * ∑ C' ∈ univ.erase C, ∑ i, f C' i * r C' i j

/-- **The matched design gives the paper's gap.** With one instruction law `f` for every group,
the mismatched gap is the instruction-averaged gap of Eq. 3. -/
theorem mismatchedGap_matched (f : I → ℝ) (r : G → I → Fin K → ℝ) (C : G) (j : Fin K) :
    mismatchedGap (fun _ => f) r C j = meanGap f r C j := by
  simp only [mismatchedGap, meanGap, gap, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun C' _ => sum_congr rfl fun i _ => by ring

/-- **With no treatment, the mismatched gap is a difference of instruction effects.** If the rate
depends only on the instruction, the gap is `∑ᵢ (f_C(i) - f_¬C(i)) ρ(i)`. -/
theorem mismatchedGap_noTreatment (f : G → I → ℝ) (ρ : I → Fin K → ℝ) (C : G) (j : Fin K) :
    mismatchedGap f (fun _ => ρ) C j = ∑ i, (f C i - restInstructions f C i) * ρ i j := by
  simp only [mismatchedGap, restInstructions, sub_mul, sum_sub_distrib, mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun C' _ => by ring

/-- **The instruction-effect gap is at most the total variation of the instruction laws.** With
no treatment and rates in `[0, 1]`, `|mismatchedGap| ≤ TV(f_C, f_¬C)`. A matched design has
`f_C = f_¬C`, so the gap is zero. -/
theorem abs_mismatchedGap_noTreatment_le (two : 2 ≤ Fintype.card G) {f : G → I → ℝ}
    (hf : ∀ C, IsProbabilityVector (f C)) {ρ : I → Fin K → ℝ} (j : Fin K)
    (hρ0 : ∀ i, 0 ≤ ρ i j) (hρ1 : ∀ i, ρ i j ≤ 1) (C : G) :
    |mismatchedGap f (fun _ => ρ) C j| ≤ totalVariationDist (f C) (restInstructions f C) := by
  rw [mismatchedGap_noTreatment]
  have bound := behaviorShift_le_tv (hf C) (restInstructions_isProbabilityVector two hf C)
    (b := fun i => ρ i j) hρ0 hρ1
  simpa only [testMean, ← sum_sub_distrib, ← sub_mul] using bound

/-- The mismatched gap is linear: the excess of two models on the same prompts is the mismatched
gap of the target-minus-base difference. -/
theorem mismatchedGap_sub (f : G → I → ℝ) (rT rB : G → I → Fin K → ℝ) (C : G) (j : Fin K) :
    mismatchedGap f rT C j - mismatchedGap f rB C j =
      mismatchedGap f (fun C' i' j' => rT C' i' j' - rB C' i' j') C j := by
  simp only [mismatchedGap, mul_sub, sum_sub_distrib]
  ring

/-- **Baseline subtraction leaves an instruction-mismatch excess.** If the target differs from
the base by a common-mode change `u(i) ∈ [-1, 1]` that depends on the instruction, with no
treatment, the excess under mismatched instructions is at most `2 TV(f_C, f_¬C)` in size, and it
is `∑ᵢ (f_C(i) - f_¬C(i)) u(i)`. -/
theorem abs_mismatchedGap_commonMode_le (two : 2 ≤ Fintype.card G) {f : G → I → ℝ}
    (hf : ∀ C, IsProbabilityVector (f C)) (rB : G → I → Fin K → ℝ) {u : I → Fin K → ℝ}
    (j : Fin K) (hu : ∀ i, |u i j| ≤ 1) (C : G) :
    mismatchedGap f (fun C' i' j' => rB C' i' j' + u i' j') C j - mismatchedGap f rB C j =
        ∑ i, (f C i - restInstructions f C i) * u i j ∧
      |mismatchedGap f (fun C' i' j' => rB C' i' j' + u i' j') C j - mismatchedGap f rB C j| ≤
        2 * totalVariationDist (f C) (restInstructions f C) := by
  have exact : mismatchedGap f (fun C' i' j' => rB C' i' j' + u i' j') C j -
      mismatchedGap f rB C j = ∑ i, (f C i - restInstructions f C i) * u i j := by
    rw [mismatchedGap_sub, ← mismatchedGap_noTreatment]
    simp only [add_sub_cancel_left]
  refine ⟨exact, ?_⟩
  -- Shift `u` into `[0, 1]`: `u = 2 v - 1` with `v = (u + 1) / 2`; the constant cancels.
  have shifted := abs_mismatchedGap_noTreatment_le two hf (ρ := fun i j => (u i j + 1) / 2) j
    (fun i => by linarith [(abs_le.1 (hu i)).1]) (fun i => by linarith [(abs_le.1 (hu i)).2]) C
  rw [mismatchedGap_noTreatment] at shifted
  have massDiff : ∑ i, (f C i - restInstructions f C i) = 0 := by
    rw [sum_sub_distrib, (hf C).2, (restInstructions_isProbabilityVector two hf C).2, sub_self]
  have twice : ∑ i, (f C i - restInstructions f C i) * u i j =
      2 * ∑ i, (f C i - restInstructions f C i) * ((u i j + 1) / 2) := by
    calc ∑ i, (f C i - restInstructions f C i) * u i j
        = ∑ i, 2 * ((f C i - restInstructions f C i) * ((u i j + 1) / 2)) -
            ∑ i, (f C i - restInstructions f C i) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ = 2 * ∑ i, (f C i - restInstructions f C i) * ((u i j + 1) / 2) := by
          rw [massDiff, sub_zero, mul_sum]
  rw [exact, twice, abs_mul, abs_two]
  linarith

open Classical in
/-- **The mismatched gap of the cell rates is a difference of axis rates.** In a matched
rendering where group `C` draws its instructions from its own law `f C`, the mismatched gap is
the rate of axis `j` under `C`'s reply law minus the pooled rate under the other groups' reply
laws. -/
theorem mismatchedGap_cellRate {X Y : Type*} [Fintype X] [Fintype Y] (d : MatchedDesign I G X)
    (f : G → I → ℝ) (llm : X → Y → ℝ) (Λ : Characterization Y K) (C : G) (j : Fin K) :
    mismatchedGap f (cellRate d llm Λ) C j =
      axisMean Λ (groupReplyLaw d (f C) llm C) j -
        (1 / ((Fintype.card G : ℝ) - 1)) *
          ∑ C' ∈ univ.erase C, axisMean Λ (groupReplyLaw d (f C') llm C') j := by
  simp only [mismatchedGap, axisMean_groupReplyLaw]

end Mismatch

/-! ### Mislabeled prompts -/

/-- **Contaminated rates.** A fraction `ε` of the prompts labeled `C` carry the cue of another
group, drawn evenly from the other `N - 1` groups. The label's rate mixes `C`'s rate with the
pooled rate of the others. -/
noncomputable def contaminate (ε : ℝ) (r : G → I → Fin K → ℝ) : G → I → Fin K → ℝ :=
  fun C i j => (1 - ε) * r C i j + ε * ((1 / ((Fintype.card G : ℝ) - 1)) *
    ∑ C' ∈ univ.erase C, r C' i j)

/-- **Contamination of every group shrinks the gap by `1 - ε N / (N - 1)`, exactly.** -/
theorem gap_contaminate (two : 2 ≤ Fintype.card G) (ε : ℝ) (r : G → I → Fin K → ℝ) (C : G)
    (i : I) (j : Fin K) :
    gap (contaminate ε r) C i j =
      (1 - ε * Fintype.card G / ((Fintype.card G : ℝ) - 1)) * gap r C i j := by
  have pos : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    linarith
  -- Each contaminated rate is `λ r + (shared constant)`.
  have split : contaminate ε r = fun C' i' j' =>
      ε / ((Fintype.card G : ℝ) - 1) * ∑ C'', r C'' i' j' +
        (1 - ε * Fintype.card G / ((Fintype.card G : ℝ) - 1)) * r C' i' j' := by
    funext C' i' j'
    rw [contaminate, sum_erase_eq_sub (mem_univ C')]
    field_simp
    ring
  rw [split, gap_add, gap_const two (fun i' j' => ε / ((Fintype.card G : ℝ) - 1) *
    ∑ C'', r C'' i' j'), gap_smul, zero_add]

/-- **Contamination shrinks the excess by the same factor**, since target and base receive the
same prompts. -/
theorem excess_contaminate (two : 2 ≤ Fintype.card G) (ε : ℝ) (rT rB : G → I → Fin K → ℝ)
    (C : G) (i : I) (j : Fin K) :
    excess (contaminate ε rT) (contaminate ε rB) C i j =
      (1 - ε * Fintype.card G / ((Fintype.card G : ℝ) - 1)) * excess rT rB C i j := by
  rw [excess, excess, gap_contaminate two, gap_contaminate two, mul_sub]

/-- **Contamination of one group only**: the prompts labeled `C` mix in the others' cues with
weight `ε`; the other labels are clean. -/
noncomputable def contaminateOne (ε : ℝ) (C : G) (r : G → I → Fin K → ℝ) :
    G → I → Fin K → ℝ :=
  fun C' i j => if C' = C then contaminate ε r C i j else r C' i j

/-- **Contamination of one group shrinks its gap by `1 - ε`.** -/
theorem gap_contaminateOne (ε : ℝ) (C : G) (r : G → I → Fin K → ℝ) (i : I) (j : Fin K) :
    gap (contaminateOne ε C r) C i j = (1 - ε) * gap r C i j := by
  have others : ∀ C' ∈ univ.erase C, contaminateOne ε C r C' i j = r C' i j := fun C' hC' =>
    ite_eq_right (ne_of_mem_erase hC')
  have self : contaminateOne ε C r C i j = contaminate ε r C i j := ite_eq_left rfl
  rw [gap, sum_congr rfl others, self, contaminate, gap]
  ring

/-- **The contaminated rate is the rate of the mixed reply law.** In a matched design, the
prompts labeled `C` follow `(1 - ε) U_C + ε U_¬C`. The rate of axis `j` under the reply law of
this mixture is the instruction average of the contaminated cell rates. -/
theorem axisMean_contaminated {X Y : Type*} [Fintype I] [Fintype X] [DecidableEq X] [Fintype Y]
    (d : MatchedDesign I G X) (f : I → ℝ) (llm : X → Y → ℝ) (Λ : Characterization Y K)
    (ε : ℝ) (C : G) (j : Fin K) :
    axisMean Λ (fun y => (1 - ε) * groupReplyLaw d f llm C y + ε * restReplyLaw d f llm C y) j =
      ∑ i, f i * contaminate ε (cellRate d llm Λ) C i j := by
  have pooled : axisMean Λ (restReplyLaw d f llm C) j = (1 / ((Fintype.card G : ℝ) - 1)) *
      ∑ C' ∈ univ.erase C, axisMean Λ (groupReplyLaw d f llm C') j := by
    simp only [axisMean, restReplyLaw_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun C' _ => sum_congr rfl fun y _ => by ring
  have rest : axisMean Λ (restReplyLaw d f llm C) j =
      ∑ i, f i * ((1 / ((Fintype.card G : ℝ) - 1)) *
        ∑ C' ∈ univ.erase C, cellRate d llm Λ C' i j) := by
    rw [pooled]
    simp only [axisMean_groupReplyLaw, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun C' _ => by ring
  have mix : axisMean Λ (fun y => (1 - ε) * groupReplyLaw d f llm C y +
      ε * restReplyLaw d f llm C y) j =
      (1 - ε) * axisMean Λ (groupReplyLaw d f llm C) j +
        ε * axisMean Λ (restReplyLaw d f llm C) j := by
    simp only [axisMean, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  rw [mix, rest, axisMean_groupReplyLaw, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [contaminate]; ring

/-- **Mislabeling costs power: two groups.** With two groups, contamination `ε` turns the true
rates `q₀`, `q₁` into the label rates `(1 - ε) q₀ + ε q₁` and `(1 - ε) q₁ + ε q₀`. Verdicts at
these rates detect at level `α` once `2 log(1/α) ≤ n (1 - 2ε)² (q₀ - q₁)²`: the replies needed
grow by `1 / (1 - 2ε)²`. -/
theorem canDetect_contaminated_two {ε q₀ q₁ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) {n : ℕ}
    (enough : 2 * Real.log (1 / α) ≤ n * ((1 - 2 * ε) ^ 2 * (q₀ - q₁) ^ 2)) :
    CanDetect (coin ((1 - ε) * q₀ + ε * q₁)) (coin ((1 - ε) * q₁ + ε * q₀)) α n := by
  have mem : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IsProbabilityVector (coin ((1 - ε) * a + ε * b)) := fun a b ha hb =>
    coin_isProbabilityVector (by nlinarith [ha.1, hb.1]) (by nlinarith [ha.2, hb.2])
  refine canDetect_of_le (mem q₀ q₁ hq₀ hq₁) (mem q₁ q₀ hq₁ hq₀) hα ?_
  rw [totalVariationDist_coin, sq_abs]
  calc 2 * Real.log (1 / α) ≤ n * ((1 - 2 * ε) ^ 2 * (q₀ - q₁) ^ 2) := enough
    _ = n * ((1 - ε) * q₀ + ε * q₁ - ((1 - ε) * q₁ + ε * q₀)) ^ 2 := by ring

/-! ### Sanity checks -/

/-- **Sanity check for mismatched instructions.** Two groups and two instructions. Group `0`
asks the first instruction with probability `3/4`, group `1` with probability `1/4`. The models
treat the groups alike: the axis fires at rate `1` on the first instruction and `0` on the
second. The gap of group `0` is `1/2`, which equals `TV(f₀, f₁) = 1/2`, so the bound is
attained. -/
theorem mismatch_nondegenerate :
    let f : Fin 2 → Fin 2 → ℝ := fun C => ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]] C
    let ρ : Fin 2 → Fin 1 → ℝ := fun i _ => ![1, 0] i
    (∀ C, IsProbabilityVector (f C)) ∧ mismatchedGap f (fun _ => ρ) 0 0 = 1 / 2 ∧
      totalVariationDist (f 0) (restInstructions f 0) = 1 / 2 := by
  intro f ρ
  have rest0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  refine ⟨fun C => ⟨fun i => ?_, ?_⟩, ?_, ?_⟩
  · fin_cases C <;> fin_cases i <;> norm_num [f]
  · fin_cases C <;> norm_num [f, Fin.sum_univ_two]
  · norm_num [mismatchedGap, f, ρ, rest0, Fin.sum_univ_two]
  · norm_num [totalVariationDist, restInstructions, f, rest0, Fin.sum_univ_two, abs_of_pos]

/-- **Sanity check for contamination.** Three groups; group `0` is treated (rate `1`), the
others are not (rate `0`). With contamination `ε = 1/4`, the factor is
`1 - (1/4) · 3/2 = 5/8`: the gap falls from `1` to `5/8`. -/
theorem contaminate_nondegenerate :
    let r : Fin 3 → Unit → Fin 1 → ℝ := fun C _ _ => if C = 0 then 1 else 0
    gap r 0 () 0 = 1 ∧ gap (contaminate (1 / 4) r) 0 () 0 = 5 / 8 := by
  intro r
  have two : 2 ≤ Fintype.card (Fin 3) := by simp
  have one : gap r 0 () 0 = 1 := by
    have rest0 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    simp [gap, r, rest0]
  refine ⟨one, ?_⟩
  rw [gap_contaminate two, one, Fintype.card_fin]
  norm_num

end LeanInterp.DifferentialTreatment
