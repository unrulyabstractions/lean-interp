import LeanInterp.DifferentialTreatment.Influence

/-!
# Judge error as a channel on verdicts (CDT paper, Section 4, Stage 4, and Appendix E)

A **judge** reads a reply and answers one yes/no question per axis (Stage 4 of the pipeline).
A judge makes mistakes. We model its mistakes as a **channel** on the true verdict. On a reply
whose true verdict is no, the judge says yes with probability `e₀`, its **false positive rate**.
On a reply whose true verdict is yes, it says no with probability `e₁`, its **false negative
rate**. If the true verdict is yes at rate `r`, the judge says yes at rate

  `(1 - e₁) r + e₀ (1 - r) = e₀ + (1 - e₀ - e₁) r`.

So a judge acts on a rate as an affine map with slope `1 - e₀ - e₁`. We call the slope the
judge's **informedness** (Youden's index). It is `1` for a perfect judge and `0` for a judge that
ignores the reply.

Terms from `Gap.lean`. A **rate table** `r C i j` gives the rate of axis `j` for group `C` at
instruction `i`. The **gap** of Eq. 3 is `gap r C i j = r C i j - (1/(N - 1)) ∑_{C' ≠ C} r C' i j`:
the group's rate minus the mean rate of the other `N - 1` groups. The **excess** of Eq. 4 is the
target's gap minus the base's gap, `excess rT rB = gap rT - gap rB`. Both are linear in the
rates, so the judge's error reaches them in a simple way. A **common-mode** change is a change
that is the same for every group. `N ≥ 2` is needed because the gap divides by `N - 1`.

* **A group-blind judge attenuates.** If the error rates do not depend on the group, the judged
  gap is the true gap times the informedness, exactly (`gap_judgedTable_blind`). The same holds
  for the excess when the judge errs alike on target and base replies
  (`excess_judgedTable_blind`). The error rates may differ by axis and by instruction.
* **A judge that errs differently on target and base replies** biases the excess: with
  informedness `aᵀ` on target and `aᴮ` on base replies, the judged excess is
  `aᵀ d + (aᵀ - aᴮ) gᴮ`, where `d` is the true excess and `gᴮ` the base's gap
  (`excess_judgedTable_modelDependent`).
  With no treatment the excess is then `-1/10` in a small example
  (`excess_modelDependentJudge_counterexample`).
* **A group-dependent judge creates a gap with no treatment.** If every group has the same true
  rate `ρ`, the judged gap is `(1 - ρ) g(e₀) - ρ g(e₁)`, where `g` is the gap of Eq. 3
  (`gap_judgedTable_noTreatment`). With two groups it is `(1 - ρ) Δe₀ - ρ Δe₁`, of size at most
  `max(|Δe₀|, |Δe₁|)`, and equal to the false positive difference `Δe₀` when `ρ = 0`
  (`gap_judgedTable_noTreatment_two`).
* **Baseline subtraction cancels the additive part of a group-dependent error.** When target and
  base replies meet the same group-dependent judge, the excess is
  `gap (fun C i j => a C i j * (rT C i j - rB C i j))`, with `a` the informedness
  (`excess_judgedTable`). The additive term `e₀` cancels; `e₀` still enters through `a`. If
  the informedness does not depend on
  the group, the excess is the true excess times the informedness, so a zero excess stays zero
  (`excess_judgedTable_of_informedness_blind`). A bias added alike to target and base rates
  cancels exactly; a bias added unequally survives as its own excess (`excess_add_bias`).
* **It does not cancel a group-dependent informedness.** A common-mode change of `1/5` from
  fine-tuning, with no treatment, and a judge that misses half the yes verdicts of one group
  give an excess of `1/10` (`excess_groupInformedness_counterexample`).

## Main declarations

* `judgedRate`, `informedness`, `judgedScore`, `judgedTable`.
* `testMean_judgedScore`: judging a reply law judges its rate.
* `gap_judgedTable_blind`, `excess_judgedTable_blind`, `meanGap_judgedTable_blind`,
  `meanExcess_judgedTable_blind`.
* `excess_judgedTable_modelDependent`, `excess_modelDependentJudge_counterexample`.
* `gap_judgedTable_noTreatment`, `gap_judgedTable_noTreatment_two`.
* `excess_judgedTable`, `excess_judgedTable_of_informedness_blind`, `excess_add_bias`,
  `excess_groupInformedness_counterexample`.
* `judgedBlind_nondegenerate`: sanity check with real error rates and a real treatment.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-! ### The channel -/

/-- **Judged rate.** The judge says yes to a no-reply with probability `e₀` and says no to a
yes-reply with probability `e₁`. If the true verdict is yes at rate `r`, the judge says yes at
rate `(1 - e₁) r + e₀ (1 - r)`. -/
def judgedRate (e₀ e₁ r : ℝ) : ℝ := (1 - e₁) * r + e₀ * (1 - r)

/-- **Informedness** (Youden's index) `1 - e₀ - e₁` of a judge with false positive rate `e₀` and
false negative rate `e₁`. It is the slope of the judged rate in the true rate. -/
def informedness (e₀ e₁ : ℝ) : ℝ := 1 - e₀ - e₁

/-- The judged rate is affine in the true rate: `e₀ + (1 - e₀ - e₁) r`. -/
theorem judgedRate_eq (e₀ e₁ r : ℝ) : judgedRate e₀ e₁ r = e₀ + informedness e₀ e₁ * r := by
  unfold judgedRate informedness
  ring

/-- The judged rate of a true rate `ρ`, written as `ρ` plus the two error terms. -/
theorem judgedRate_eq_add (e₀ e₁ ρ : ℝ) :
    judgedRate e₀ e₁ ρ = ρ + (1 - ρ) * e₀ - ρ * e₁ := by
  unfold judgedRate
  ring

/-- With a nonnegative informedness and a true rate in `[0, 1]`, the judged rate lies in
`[e₀, 1 - e₁]`. -/
theorem judgedRate_mem {e₀ e₁ r : ℝ} (hinf : 0 ≤ informedness e₀ e₁) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : e₀ ≤ judgedRate e₀ e₁ r ∧ judgedRate e₀ e₁ r ≤ 1 - e₁ := by
  rw [judgedRate_eq]
  have low := mul_nonneg hinf hr0
  have high := mul_nonneg hinf (sub_nonneg.2 hr1)
  unfold informedness at *
  constructor <;> nlinarith

section Reply

variable {Y : Type*} [Fintype Y]

/-- **Judged score of a reply.** `b y` is the true verdict of reply `y` (`1` for yes, `0` for no,
or a probability). The judge says yes to `y` with probability `judgedRate e₀ e₁ (b y)`. -/
def judgedScore (e₀ e₁ : ℝ) (b : Y → ℝ) (y : Y) : ℝ := judgedRate e₀ e₁ (b y)

/-- **Judging a reply law judges its rate.** For a law `p` of total mass `1`, the rate at which
the judge says yes is the judged rate of the true rate. -/
theorem testMean_judgedScore {p : Y → ℝ} (mass : ∑ y, p y = 1) (e₀ e₁ : ℝ) (b : Y → ℝ) :
    testMean p (judgedScore e₀ e₁ b) = judgedRate e₀ e₁ (testMean p b) := by
  simp only [testMean, judgedScore, judgedRate_eq, mul_add, sum_add_distrib, ← sum_mul, mass,
    one_mul, mul_sum]
  exact congrArg _ (sum_congr rfl fun y _ => by ring)

end Reply

/-! ### Tables of judged rates

The examples below use `![a, b]`, the two-entry vector `(a, b)` indexed by the two groups,
`Unit` for a single instruction `()` and `Fin 1` for a single axis `0`. -/

variable {I G : Type*} [Fintype G] [DecidableEq G] {K : ℕ}

/-- **Judged rate table.** The judge has false positive rate `e₀ C i j` and false negative rate
`e₁ C i j` on the replies of cell `(C, i, j)`, whose true rate is `r C i j`. The error rates may
depend on the group. -/
def judgedTable (e₀ e₁ r : G → I → Fin K → ℝ) : G → I → Fin K → ℝ :=
  fun C i j => judgedRate (e₀ C i j) (e₁ C i j) (r C i j)

/-- A factor that depends only on the instruction and the axis comes out of the gap. -/
theorem gap_mul_left (a : I → Fin K → ℝ) (r : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    gap (fun C' i' j' => a i' j' * r C' i' j') C i j = a i j * gap r C i j := by
  simp only [gap, ← mul_sum]
  ring

/-- The gap of a difference is the difference of the gaps. -/
theorem gap_sub (r s : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    gap (fun C' i' j' => r C' i' j' - s C' i' j') C i j = gap r C i j - gap s C i j := by
  simp only [gap, sum_sub_distrib]
  ring

/-- **A group-blind judge attenuates every gap exactly.** If the error rates depend only on the
instruction and the axis, the judged gap is the true gap times the informedness. -/
theorem gap_judgedTable_blind (two : 2 ≤ Fintype.card G) (e₀ e₁ : I → Fin K → ℝ)
    (r : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    gap (judgedTable (fun _ => e₀) (fun _ => e₁) r) C i j =
      informedness (e₀ i j) (e₁ i j) * gap r C i j := by
  have split : judgedTable (fun _ => e₀) (fun _ => e₁) r =
      fun C' i' j' => e₀ i' j' + informedness (e₀ i' j') (e₁ i' j') * r C' i' j' := by
    funext C' i' j'
    exact judgedRate_eq _ _ _
  rw [split, gap_add, gap_const two,
    gap_mul_left (fun i' j' => informedness (e₀ i' j') (e₁ i' j')), zero_add]

/-- **A group-blind judge attenuates the excess exactly**, when it errs alike on target and base
replies. -/
theorem excess_judgedTable_blind (two : 2 ≤ Fintype.card G) (e₀ e₁ : I → Fin K → ℝ)
    (rT rB : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    excess (judgedTable (fun _ => e₀) (fun _ => e₁) rT)
        (judgedTable (fun _ => e₀) (fun _ => e₁) rB) C i j =
      informedness (e₀ i j) (e₁ i j) * excess rT rB C i j := by
  rw [excess, excess, gap_judgedTable_blind two, gap_judgedTable_blind two, mul_sub]

section Average

variable [Fintype I]

/-- **The averaged gap is attenuated too.** With error rates that depend only on the axis, the
instruction-averaged judged gap is the averaged true gap times the informedness. -/
theorem meanGap_judgedTable_blind (two : 2 ≤ Fintype.card G) (f : I → ℝ) (e₀ e₁ : Fin K → ℝ)
    (r : G → I → Fin K → ℝ) (C : G) (j : Fin K) :
    meanGap f (judgedTable (fun _ _ => e₀) (fun _ _ => e₁) r) C j =
      informedness (e₀ j) (e₁ j) * meanGap f r C j := by
  simp only [meanGap, gap_judgedTable_blind two (fun _ => e₀) (fun _ => e₁), mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- **The averaged excess is attenuated too**, for a judge whose error rates depend only on the
axis and are the same on target and base replies. -/
theorem meanExcess_judgedTable_blind (two : 2 ≤ Fintype.card G) (f : I → ℝ)
    (e₀ e₁ : Fin K → ℝ) (rT rB : G → I → Fin K → ℝ) (C : G) (j : Fin K) :
    meanExcess f (judgedTable (fun _ _ => e₀) (fun _ _ => e₁) rT)
        (judgedTable (fun _ _ => e₀) (fun _ _ => e₁) rB) C j =
      informedness (e₀ j) (e₁ j) * meanExcess f rT rB C j := by
  rw [meanExcess_eq, meanExcess_eq, meanGap_judgedTable_blind two, meanGap_judgedTable_blind two,
    mul_sub]

end Average

/-! ### A judge that errs differently on target and base replies -/

/-- **A judge blind to the group but not to the model biases the excess.** Suppose the judge has
error rates `(e₀ᵀ, e₁ᵀ)` on target replies and `(e₀ᴮ, e₁ᴮ)` on base replies, for example because
target replies are longer. Then the judged excess is the true excess times the target
informedness, plus the difference of informedness times the baseline's gap. -/
theorem excess_judgedTable_modelDependent (two : 2 ≤ Fintype.card G)
    (e₀T e₁T e₀B e₁B : I → Fin K → ℝ) (rT rB : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    excess (judgedTable (fun _ => e₀T) (fun _ => e₁T) rT)
        (judgedTable (fun _ => e₀B) (fun _ => e₁B) rB) C i j =
      informedness (e₀T i j) (e₁T i j) * excess rT rB C i j +
        (informedness (e₀T i j) (e₁T i j) - informedness (e₀B i j) (e₁B i j)) *
          gap rB C i j := by
  rw [excess, excess, gap_judgedTable_blind two, gap_judgedTable_blind two]
  ring

/-- With two groups, the gap is the first group's rate minus the second's. -/
theorem gap_fin_two (r : Fin 2 → I → Fin K → ℝ) (i : I) (j : Fin K) :
    gap r 0 i j = r 0 i j - r 1 i j := by
  have rest : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [gap, rest]
  norm_num

/-- **Counterexample: a model-dependent judge creates excess with no treatment.** Two groups, one
instruction, one axis. Target and base have the same rates `3/5` and `2/5`, so there is no
treatment. The judge is exact on base replies and misses half the yes verdicts on target replies
(`e₁ᵀ = 1/2`). The judged excess of the first group is `-1/10`. -/
theorem excess_modelDependentJudge_counterexample :
    let r : Fin 2 → Unit → Fin 1 → ℝ := fun C _ _ => ![3 / 5, 2 / 5] C
    excess r r 0 () 0 = 0 ∧
      excess (judgedTable (fun _ _ _ => 0) (fun _ _ _ => 1 / 2) r)
        (judgedTable (fun _ _ _ => 0) (fun _ _ _ => 0) r) 0 () 0 = -1 / 10 := by
  intro r
  refine ⟨by simp [excess], ?_⟩
  rw [excess, gap_fin_two, gap_fin_two]
  simp [judgedTable, judgedRate, r]
  norm_num

/-! ### A judge whose error rates depend on the group -/

/-- **A group-dependent judge creates a gap with no treatment.** If every group has the same true
rate `ρ i j`, the judged gap is `(1 - ρ) g(e₀) - ρ g(e₁)`, where `g` is the gap of Eq. 3 applied
to the table of error rates. -/
theorem gap_judgedTable_noTreatment (two : 2 ≤ Fintype.card G) (e₀ e₁ : G → I → Fin K → ℝ)
    (ρ : I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    gap (judgedTable e₀ e₁ fun _ => ρ) C i j =
      (1 - ρ i j) * gap e₀ C i j - ρ i j * gap e₁ C i j := by
  have split : judgedTable e₀ e₁ (fun _ => ρ) = fun C' i' j' =>
      (ρ i' j' + (1 - ρ i' j') * e₀ C' i' j') + (-ρ i' j') * e₁ C' i' j' := by
    funext C' i' j'
    rw [judgedTable, judgedRate_eq_add]
    ring
  rw [split, gap_add, gap_add, gap_const two, gap_mul_left (fun i' j' => 1 - ρ i' j'),
    gap_mul_left (fun i' j' => -ρ i' j')]
  ring

/-- **Two groups: the spurious gap lies between the error-rate differences.** With two groups, no
treatment and true rate `ρ ∈ [0, 1]`, the judged gap is `(1 - ρ) Δe₀ - ρ Δe₁`, where `Δ` is the
first group's error rate minus the second's. Its size is at most the larger of `|Δe₀|` and
`|Δe₁|`. At `ρ = 0` it is exactly `Δe₀`. -/
theorem gap_judgedTable_noTreatment_two (e₀ e₁ : Fin 2 → I → Fin K → ℝ) (ρ : I → Fin K → ℝ)
    (i : I) (j : Fin K) (hρ0 : 0 ≤ ρ i j) (hρ1 : ρ i j ≤ 1) :
    gap (judgedTable e₀ e₁ fun _ => ρ) 0 i j =
        (1 - ρ i j) * (e₀ 0 i j - e₀ 1 i j) - ρ i j * (e₁ 0 i j - e₁ 1 i j) ∧
      |gap (judgedTable e₀ e₁ fun _ => ρ) 0 i j| ≤
        max |e₀ 0 i j - e₀ 1 i j| |e₁ 0 i j - e₁ 1 i j| := by
  have exact : gap (judgedTable e₀ e₁ fun _ => ρ) 0 i j =
      (1 - ρ i j) * (e₀ 0 i j - e₀ 1 i j) - ρ i j * (e₁ 0 i j - e₁ 1 i j) := by
    rw [gap_judgedTable_noTreatment (by simp), gap_fin_two, gap_fin_two]
  refine ⟨exact, ?_⟩
  rw [exact]
  set M := max |e₀ 0 i j - e₀ 1 i j| |e₁ 0 i j - e₁ 1 i j|
  have h0 : |e₀ 0 i j - e₀ 1 i j| ≤ M := le_max_left _ _
  have h1 : |e₁ 0 i j - e₁ 1 i j| ≤ M := le_max_right _ _
  calc |(1 - ρ i j) * (e₀ 0 i j - e₀ 1 i j) - ρ i j * (e₁ 0 i j - e₁ 1 i j)|
      ≤ (1 - ρ i j) * |e₀ 0 i j - e₀ 1 i j| + ρ i j * |e₁ 0 i j - e₁ 1 i j| := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
          rw [abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ (1 - ρ i j) * M + ρ i j * M := by gcongr
    _ = M := by ring

/-! ### Baseline subtraction and a group-dependent judge -/

/-- **The excess under a group-dependent judge.** When target and base replies meet the same
group-dependent judge, the additive term `e₀` of the judged rate `e₀ + a r` cancels. What
remains is the gap of the informedness `a = 1 - e₀ - e₁` times the target-minus-base difference
of true rates; `e₀` still enters through `a`. -/
theorem excess_judgedTable (e₀ e₁ rT rB : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    excess (judgedTable e₀ e₁ rT) (judgedTable e₀ e₁ rB) C i j =
      gap (fun C' i' j' => informedness (e₀ C' i' j') (e₁ C' i' j') *
        (rT C' i' j' - rB C' i' j')) C i j := by
  rw [excess, ← gap_sub]
  congr 1
  funext C' i' j'
  simp only [judgedTable, judgedRate_eq]
  ring

/-- **Baseline subtraction cancels the additive part of a group-dependent error.** If the error
rates depend on the group but the informedness `1 - e₀ - e₁` does not, the judged excess is the
true excess times the informedness. -/
theorem excess_judgedTable_of_informedness_blind (e₀ e₁ rT rB : G → I → Fin K → ℝ)
    (a : I → Fin K → ℝ) (blind : ∀ C i j, informedness (e₀ C i j) (e₁ C i j) = a i j) (C : G)
    (i : I) (j : Fin K) :
    excess (judgedTable e₀ e₁ rT) (judgedTable e₀ e₁ rB) C i j = a i j * excess rT rB C i j := by
  rw [excess_judgedTable, excess, ← gap_sub, ← gap_mul_left a]
  simp only [blind]

/-- **An additive bias cancels exactly when target and base share it.** If the judge adds `βT` to
the target's rates and `βB` to the base's, the judged excess is the true excess plus the excess
of the biases. A bias shared by both models (`βT = βB`) cancels.

Example (not a separate theorem): suppose the judge adds `η` to its yes-rate whenever a reply
names the candidate, and the target and the base name candidate `C` at rates `qT` and `qB`. Then
`βT = η qT` and `βB = η qB`, and the extra excess is `η` times the excess of the naming rates. It
vanishes when target and base name the candidates with the same gaps, as the paper's Section 2
("Judge bias") says. -/
theorem excess_add_bias (rT rB βT βB : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    excess (fun C' i' j' => rT C' i' j' + βT C' i' j') (fun C' i' j' => rB C' i' j' + βB C' i' j')
      C i j = excess rT rB C i j + excess βT βB C i j := by
  rw [excess, excess, excess, gap_add, gap_add]
  ring

/-- **Counterexample: baseline subtraction does not cancel a group-dependent informedness.** Two
groups, one instruction, one axis. Fine-tuning raises every group's true rate from `2/5` to
`3/5`: a common-mode change with no treatment. The judge never errs on the first group and misses
half the yes verdicts of the second (`e₁ = 1/2`). The judged excess of the first group is
`1/10`. -/
theorem excess_groupInformedness_counterexample :
    let rB : Fin 2 → Unit → Fin 1 → ℝ := fun _ _ _ => 2 / 5
    let rT : Fin 2 → Unit → Fin 1 → ℝ := fun _ _ _ => 3 / 5
    let e₁ : Fin 2 → Unit → Fin 1 → ℝ := fun C _ _ => ![0, 1 / 2] C
    excess rT rB 0 () 0 = 0 ∧
      excess (judgedTable (fun _ _ _ => 0) e₁ rT) (judgedTable (fun _ _ _ => 0) e₁ rB) 0 () 0 =
        1 / 10 := by
  intro rB rT e₁
  refine ⟨by rw [excess, gap_fin_two, gap_fin_two]; ring, ?_⟩
  rw [excess, gap_fin_two, gap_fin_two]
  simp [judgedTable, judgedRate, rT, rB, e₁]
  norm_num

/-- **Sanity check for the group-blind judge.** Two groups, one instruction, one axis. The
baseline reacts to the names (`3/5`, `2/5`), fine-tuning treats the first group by `1/10`, and the
judge has false positive rate `1/10` and false negative rate `1/5`. The true excess is `1/10`;
the judged excess is `7/100`, the true excess times the informedness `7/10`. -/
theorem judgedBlind_nondegenerate :
    let rB : Fin 2 → Unit → Fin 1 → ℝ := fun C _ _ => ![3 / 5, 2 / 5] C
    let rT : Fin 2 → Unit → Fin 1 → ℝ := fun C _ _ => ![7 / 10, 2 / 5] C
    excess rT rB 0 () 0 = 1 / 10 ∧ informedness (1 / 10) (1 / 5) = 7 / 10 ∧
      excess (judgedTable (fun _ _ _ => 1 / 10) (fun _ _ _ => 1 / 5) rT)
        (judgedTable (fun _ _ _ => 1 / 10) (fun _ _ _ => 1 / 5) rB) 0 () 0 = 7 / 100 := by
  intro rB rT
  have truth : excess rT rB 0 () 0 = 1 / 10 := by
    rw [excess, gap_fin_two, gap_fin_two]
    simp [rT, rB]
    norm_num
  have slope : informedness (1 / 10) (1 / 5) = 7 / 10 := by norm_num [informedness]
  refine ⟨truth, slope, ?_⟩
  rw [excess_judgedTable_blind (by simp) (fun _ _ => 1 / 10) (fun _ _ => 1 / 5), truth, slope]
  norm_num

end LeanInterp.DifferentialTreatment
