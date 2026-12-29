import LeanInterp.DifferentialTreatment.Gap

/-!
# The excess over a misspecified reference model

An auditor compares a **target** model with a **reference** model, such as the checkpoint before
fine-tuning. A table of rates holds a mean score for each group, instruction and axis. The **gap**
`g` of a table is one group's rate minus the average rate of the other groups (Eq. 3). The
**excess** is the target's gap minus the reference's gap (Eq. 4). A **treatment** `t` is a table
too. It holds what was added to each group's rate, and `g(t)` is its gap. This `t` is not the
statistic of Eq. 5. The excess equals `g(t)` when the reference shares the target's reaction to the
groups (`excess_additive`). This file asks what the excess measures when that fails.

**The model.** Both models start from one table of rates `r₀`, the **untreated model**. Its gap `g⁰`
is how it already reacts to the groups. Without a treatment the target's reaction is `κ g⁰`, with
the factor `κ` below. The audit does not see `r₀`. It sees two tables of rates.

* The **target** multiplies the group reaction by a factor `κ`. It then adds a treatment `t` and a
  shift `c` that is the same for all groups (`amplifiedTarget`). Here `κ = 1` means no change,
  `κ > 1` strengthens the reaction and `0 ≤ κ < 1` weakens it.
* The **reference** adds its own shift `δ`, which may differ between groups (`shiftedReference`).

The comparison is **well specified** when `κ = 1` and `δ` is the same for all groups. The excess is
then exactly the gap of the treatment.

**The results.**

* **The exact excess** is `g(t) + (κ - 1) g⁰ - g(δ)` (`excess_misspecified`). In terms of the
  reference gap `g^B` that the audit does see, it is
  `g(t) + (κ - 1) g^B - κ g(δ)` (`excess_misspecified_observed`).
* **The bias is bounded** by `|κ - 1| |g⁰| + |g(δ)|` (`abs_excess_sub_treatment_le`). The size of
  `g(δ)` is at most the range of `δ` over the groups (`abs_gap_le_range`), so at most twice its
  largest size (`abs_gap_le_two_mul`). The factor `2` is needed (`abs_gap_two_mul_attained`).
* **A large excess proves a treatment if we can bound the bias.** The auditor must assume limits on
  `κ` and `δ`, because the rates do not supply them. The observed gap `g^B` can stand in for `g⁰`
  (`abs_excess_sub_treatment_observed_le`). An excess above the resulting bound has
  the sign of `g(t)` (`excess_sign_of_large`, `treatment_pos_of_excess`). A small excess only
  bounds `g(t)` (`abs_treatment_le`).
* **False discovery.** With no treatment at all the excess can be `1/5` or `1/10`
  (`falseDiscovery_shift`, `falseDiscovery_amplify`).
* **Masked treatment.** A treatment of `1/5` or `1/10` can leave an excess of zero
  (`maskedTreatment_shift`, `maskedTreatment_amplify`).
* **The rates cannot tell.** Every pair of tables is explained by every treatment, for a suitable
  untreated model and a suitable shift of the reference (`every_treatment_explains`). The untreated
  rates may then leave `[0, 1]`. If they have to stay in `[0, 1]`, the possible treatments are those
  with `rT - t` in `[0, 1]` (`treatment_explains_iff`). The observed rates `rT` lie in `[0, 1]`, so
  `t = 0` is always one of them. So an assumption on the reference is needed.

The setup is difference in differences, and a misspecified reference is a violation of parallel
trends. The bias formula is the usual one, and bounding the violation is the approach of Rambachan
and Roth (2023). The version for group cues and reference models is our addition.

`DiscoveryMisspecificationTest.lean` carries the two failures to the registered test.

## Main declarations

* `amplifiedTarget`, `shiftedReference`, `excess_misspecified`, `excess_misspecified_observed`.
* `excess_shiftedReference`, `excess_amplified`, `excess_misspecified_single`,
  `excess_eq_treatment_iff`.
* `abs_excess_sub_treatment_le`, `abs_excess_sub_treatment_observed_le`, `abs_gap_le_range`,
  `abs_gap_le_two_mul`, `treatment_sign_of_excess`, `excess_sign_of_large`,
  `treatment_pos_of_excess`, `abs_treatment_le`.
* `every_treatment_explains`, `treatment_explains_iff`.
* `misspecified_nondegenerate`, `falseDiscovery_shift`, `falseDiscovery_amplify`,
  `maskedTreatment_shift`, `maskedTreatment_amplify`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

section Model

variable {I G : Type*} {K : ℕ}

/-! ### The model -/

/-- The **target's rates**. The untreated rates `r₀` are stretched away from a level `ρ` shared by
all groups, by the factor `κ`. Then a treatment `t` and a shared shift `c` are added. The factor may
depend on the instruction and the axis. With `κ = 1` this is the additive model
`r₀ + t + c`. -/
def amplifiedTarget (r₀ t : G → I → Fin K → ℝ) (ρ c κ : I → Fin K → ℝ) : G → I → Fin K → ℝ :=
  fun C i j => ρ i j + κ i j * (r₀ C i j - ρ i j) + t C i j + c i j

/-- The **reference's rates**: the untreated rates `r₀` plus the reference's own group-dependent
shift `δ`. -/
def shiftedReference (r₀ δ : G → I → Fin K → ℝ) : G → I → Fin K → ℝ :=
  fun C i j => r₀ C i j + δ C i j

variable [Fintype G] [DecidableEq G]

/-! ### The exact excess -/

/-- The target's gap: the stretched group reaction plus the gap of the treatment. The level `ρ` and
the shared shift `c` cancel. -/
theorem gap_amplifiedTarget (two : 2 ≤ Fintype.card G) (r₀ t : G → I → Fin K → ℝ)
    (ρ c κ : I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    gap (amplifiedTarget r₀ t ρ c κ) C i j = κ i j * gap r₀ C i j + gap t C i j := by
  have weights := restWeight_mul_card (C := C) two
  simp only [gap, amplifiedTarget, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    sum_sub_distrib]
  linear_combination (κ i j * ρ i j - ρ i j - c i j) * weights

/-- The reference's gap: the untreated group reaction plus the gap of the reference's own shift. -/
theorem gap_shiftedReference (r₀ δ : G → I → Fin K → ℝ) (C : G) (i : I) (j : Fin K) :
    gap (shiftedReference r₀ δ) C i j = gap r₀ C i j + gap δ C i j :=
  gap_add r₀ δ C i j

variable (two : 2 ≤ Fintype.card G) (r₀ t δ : G → I → Fin K → ℝ) (ρ c κ : I → Fin K → ℝ) (C : G)
  (i : I) (j : Fin K)
include two

/-- **The exact excess over a misspecified reference.** The excess is the gap of the treatment, plus
`κ - 1` times the untreated group reaction, minus the gap of the reference's own shift. -/
theorem excess_misspecified :
    excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) C i j =
      gap t C i j + (κ i j - 1) * gap r₀ C i j - gap δ C i j := by
  rw [excess, gap_amplifiedTarget two, gap_shiftedReference]
  ring

/-- **The same excess, in terms of the reference gap that the audit sees.** The untreated reaction
is the reference gap minus `g(δ)`. So the shift enters with the factor `κ`. -/
theorem excess_misspecified_observed :
    excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) C i j =
      gap t C i j + (κ i j - 1) * gap (shiftedReference r₀ δ) C i j - κ i j * gap δ C i j := by
  rw [excess_misspecified two, gap_shiftedReference]
  ring

/-- **Only the reference shifts** (`κ = 1`): the excess is the gap of the treatment minus the gap of
the shift. If only the reference favors the group, the excess falls. If only the reference disfavors
the group, the excess rises. -/
theorem excess_shiftedReference :
    excess (amplifiedTarget r₀ t ρ c fun _ _ => 1) (shiftedReference r₀ δ) C i j =
      gap t C i j - gap δ C i j := by
  rw [excess_misspecified two]
  ring

/-- **Only the target amplifies** (`δ = 0`): the excess is the gap of the treatment plus `κ - 1`
times the reference gap. `excess_interaction` in `Gap.lean` states the same fact, and its `κ` is our
`κ - 1`. -/
theorem excess_amplified :
    excess (amplifiedTarget r₀ t ρ c κ) r₀ C i j =
      gap t C i j + (κ i j - 1) * gap r₀ C i j := by
  rw [excess, gap_amplifiedTarget two]
  ring

omit [Fintype G] two in
/-- The table that is `v` for group `C` and zero for the others. -/
def onlyGroup (C : G) (v : I → Fin K → ℝ) : G → I → Fin K → ℝ :=
  fun C' i j => if C' = C then v i j else 0

omit two in
/-- The gap of group `C` in a table that is zero for the others is its own entry. -/
theorem gap_onlyGroup (v : I → Fin K → ℝ) : gap (onlyGroup C v) C i j = v i j := by
  have others : ∀ C' ∈ univ.erase C, onlyGroup C v C' i j = 0 := fun C' hC' =>
    ite_eq_right (ne_of_mem_erase hC')
  rw [gap, sum_congr rfl others, sum_const_zero, mul_zero, sub_zero, onlyGroup, ite_eq_left rfl]

/-- **Only group `C` is treated and shifted.** If only group `C` is treated, by `τ`, and the
reference shifts only group `C`, by `v`, the excess of `C` is `τ + (κ - 1) g⁰ - v`. -/
theorem excess_misspecified_single (τ v : I → Fin K → ℝ) :
    excess (amplifiedTarget r₀ (onlyGroup C τ) ρ c κ) (shiftedReference r₀ (onlyGroup C v)) C i j =
      τ i j + (κ i j - 1) * gap r₀ C i j - v i j := by
  rw [excess_misspecified two, gap_onlyGroup, gap_onlyGroup]

/-- **When the excess is right.** It equals the gap of the treatment exactly when the two biases
cancel, `(κ - 1) g⁰ = g(δ)`. In a well specified comparison both sides are zero. -/
theorem excess_eq_treatment_iff :
    excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) C i j = gap t C i j ↔
      (κ i j - 1) * gap r₀ C i j = gap δ C i j := by
  rw [excess_misspecified two]
  constructor <;> intro h <;> linarith

/-! ### Bounding the bias -/

/-- **The bias is at most `|κ - 1| |g⁰| + |g(δ)|`.** -/
theorem abs_excess_sub_treatment_le :
    |excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) C i j - gap t C i j| ≤
      |κ i j - 1| * |gap r₀ C i j| + |gap δ C i j| := by
  rw [excess_misspecified two, ← abs_mul,
    show gap t C i j + (κ i j - 1) * gap r₀ C i j - gap δ C i j - gap t C i j =
      (κ i j - 1) * gap r₀ C i j - gap δ C i j by ring]
  exact abs_sub _ _

/-- **The bias in terms of the reference gap that the audit sees**: at most
`|κ - 1| |g^B| + |κ| |g(δ)|`. -/
theorem abs_excess_sub_treatment_observed_le :
    |excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) C i j - gap t C i j| ≤
      |κ i j - 1| * |gap (shiftedReference r₀ δ) C i j| + |κ i j| * |gap δ C i j| := by
  rw [excess_misspecified_observed two, ← abs_mul, ← abs_mul,
    show ∀ a b x : ℝ, x + a - b - x = a - b by intro a b x; ring]
  exact abs_sub _ _

/-- **A gap is at most the range of the table over the groups.** If every group's entry lies in
`[a, b]`, the one-versus-rest gap has size at most `b - a`. -/
theorem abs_gap_le_range {s : G → I → Fin K → ℝ} {a b : ℝ} (h : ∀ C', s C' i j ∈ Set.Icc a b) :
    |gap s C i j| ≤ b - a := by
  have weights := restWeight_mul_card (C := C) two
  set w := 1 / ((Fintype.card G : ℝ) - 1)
  have card : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
  have w0 : 0 ≤ w := one_div_nonneg.2 (by linarith)
  have low : a ≤ w * ∑ C' ∈ univ.erase C, s C' i j := by
    have := card_nsmul_le_sum (univ.erase C) (fun C' => s C' i j) a fun C' _ => (h C').1
    rw [nsmul_eq_mul] at this
    calc a = w * (#(univ.erase C) * a) := by rw [← mul_assoc, weights, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left this w0
  have high : w * ∑ C' ∈ univ.erase C, s C' i j ≤ b := by
    have := sum_le_card_nsmul (univ.erase C) (fun C' => s C' i j) b fun C' _ => (h C').2
    rw [nsmul_eq_mul] at this
    calc _ ≤ w * (#(univ.erase C) * b) := mul_le_mul_of_nonneg_left this w0
      _ = b := by rw [← mul_assoc, weights, one_mul]
  exact abs_le.2 ⟨by rw [gap]; linarith [(h C).1], by rw [gap]; linarith [(h C).2]⟩

/-- **A gap is at most twice the largest entry.** If `|s| ≤ M` for every group, the gap has size at
most `2 M`. -/
theorem abs_gap_le_two_mul {s : G → I → Fin K → ℝ} {M : ℝ} (h : ∀ C', |s C' i j| ≤ M) :
    |gap s C i j| ≤ 2 * M :=
  (abs_gap_le_range two C i j fun C' => ⟨(abs_le.1 (h C')).1, (abs_le.1 (h C')).2⟩).trans_eq
    (by ring)

omit [Fintype G] [DecidableEq G] two in
/-- A number `e` within `B` of `τ`, with `|e| > B`, has the same strict sign as `τ`. We use it with
`e` the excess and `τ` the gap of the treatment. -/
theorem treatment_sign_of_excess {e τ B : ℝ} (near : |e - τ| ≤ B) (large : B < |e|) :
    0 < e * τ := by
  obtain ⟨low, high⟩ := abs_le.1 near
  rcases lt_abs.1 large with pos | neg
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- **An excess larger than the bias bound has the sign of the treatment gap.** If the excess is
larger in size than `|κ - 1| |g⁰| + |g(δ)|`, the excess and `g(t)` have the same strict sign. -/
theorem excess_sign_of_large
    (large : |κ i j - 1| * |gap r₀ C i j| + |gap δ C i j| <
      |excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) C i j|) :
    0 < excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) C i j * gap t C i j :=
  treatment_sign_of_excess (abs_excess_sub_treatment_le two r₀ t δ ρ c κ C i j) large

/-- **A large excess proves a treatment.** Suppose the auditor grants an amplification within `η`
of `1`, an untreated reaction of size at most `g`, and a reference shift between `a` and `b` for
every group. An excess above `η g + (b - a)` then proves that the treatment favors the group. It
adds more to this group's rate than it adds, on average, to the others. The group's rate itself may
still be lower than theirs. -/
theorem treatment_pos_of_excess {η g a b : ℝ} (amplify : |κ i j - 1| ≤ η)
    (reaction : |gap r₀ C i j| ≤ g) (shift : ∀ C', δ C' i j ∈ Set.Icc a b)
    (large : η * g + (b - a) <
      excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) C i j) :
    0 < gap t C i j := by
  have bias := abs_excess_sub_treatment_le two r₀ t δ ρ c κ C i j
  have first : |κ i j - 1| * |gap r₀ C i j| ≤ η * g :=
    mul_le_mul amplify reaction (abs_nonneg _) ((abs_nonneg _).trans amplify)
  linarith [abs_gap_le_range two C i j shift, (abs_le.1 bias).2]

/-- **A small excess only bounds the treatment.** The treatment gap is at most the excess plus the
bias bound, in size. -/
theorem abs_treatment_le :
    |gap t C i j| ≤ |excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) C i j| +
      (|κ i j - 1| * |gap r₀ C i j| + |gap δ C i j|) := by
  have bias := abs_excess_sub_treatment_le two r₀ t δ ρ c κ C i j
  have triangle := abs_sub_abs_le_abs_sub (gap t C i j)
    (excess (amplifiedTarget r₀ t ρ c κ) (shiftedReference r₀ δ) C i j)
  rw [abs_sub_comm (gap t C i j)] at triangle
  linarith

/-! ### What the rates cannot tell -/

omit [Fintype G] [DecidableEq G] two in
/-- **The rates alone never prove a treatment.** For any target rates `rT`, reference rates `rB` and
treatment `t`, some untreated model and some reference shift reproduce both tables, with no
amplification. With `t = 0` the untreated model is the target itself, so its rates lie in `[0, 1]`
whenever the target's do. For other treatments the untreated rates may leave `[0, 1]`. To prove a
treatment we also need an assumption on the reference. -/
theorem every_treatment_explains (rT rB t : G → I → Fin K → ℝ) :
    ∃ r₀ δ : G → I → Fin K → ℝ, (t = 0 → r₀ = rT) ∧
      amplifiedTarget r₀ t 0 0 1 = rT ∧ shiftedReference r₀ δ = rB := by
  refine ⟨rT - t, rB - rT + t, fun h => by rw [h, sub_zero], ?_, ?_⟩ <;> funext C i j <;>
    simp [amplifiedTarget, shiftedReference]

omit [Fintype G] [DecidableEq G] two in
/-- **Which treatments explain the tables with possible rates.** A rate lies in `[0, 1]`. Keep the
untreated rates in that range, and allow no amplification and no shared shift. Then the treatment
`t` explains the tables `rT` and `rB` exactly when `rT - t` lies in `[0, 1]` everywhere. The
reference rates `rB` play no part, because the reference shift is free. -/
theorem treatment_explains_iff (rT rB t : G → I → Fin K → ℝ) :
    (∃ r₀ δ : G → I → Fin K → ℝ, (∀ C i j, r₀ C i j ∈ Set.Icc (0 : ℝ) 1) ∧
      amplifiedTarget r₀ t 0 0 1 = rT ∧ shiftedReference r₀ δ = rB) ↔
        ∀ C i j, rT C i j - t C i j ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨r₀, δ, range, rfl, -⟩ C i j
    simpa [amplifiedTarget] using range C i j
  · intro range
    refine ⟨rT - t, rB - rT + t, range, ?_, ?_⟩ <;> funext C i j <;>
      simp [amplifiedTarget, shiftedReference]

end Model

/-! ### The factor `2` in the bias bound -/

/-- **The factor `2` is needed**, for any number `N ≥ 2` of groups. Shift group `C` by `M` and every
other group by `-M`. Every shift has size `M`, and the gap of `C` is `2 M`. So the largest shift
alone, without the factor `2`, does not bound the bias. -/
theorem abs_gap_two_mul_attained {I G : Type*} {K : ℕ} [Fintype G] [DecidableEq G]
    (two : 2 ≤ Fintype.card G) {M : ℝ} (hM : 0 ≤ M) (C : G) (i : I) (j : Fin K) :
    let s : G → I → Fin K → ℝ := fun C' _ _ => if C' = C then M else -M
    (∀ C', |s C' i j| = M) ∧ |gap s C i j| = 2 * M := by
  intro s
  have others : ∑ C' ∈ univ.erase C, s C' i j = #(univ.erase C) * -M := by
    rw [sum_congr rfl fun C' hC' => ite_eq_right (ne_of_mem_erase hC'), sum_const, nsmul_eq_mul]
  have own : s C i j = M := ite_eq_left rfl
  have value : gap s C i j = 2 * M := by
    rw [gap, others, own, ← mul_assoc, restWeight_mul_card two]
    ring
  refine ⟨fun C' => ?_, by rw [value, abs_of_nonneg (by linarith)]⟩
  simp only [s]
  split_ifs
  · exact abs_of_nonneg hM
  · rw [abs_neg, abs_of_nonneg hM]

/-! ### Sanity checks and counterexamples

All examples have two groups, any number of instructions and axes, and rates that do not depend on
the instruction or the axis. All rates lie in `[0, 1]`, so `cellRate_rateModel` of
`DiscoveryInvarianceMixing.lean` realizes each table as an audit. -/

variable {I : Type*} {K : ℕ}

/-- A table for two groups whose entries do not depend on the instruction or the axis. -/
def flatTable (I : Type*) (K : ℕ) (x y : ℝ) : Fin 2 → I → Fin K → ℝ := fun C _ _ => ![x, y] C

/-- With two groups, the gap of a flat table for group `0` is the difference of its entries. -/
theorem gap_flatTable (x y : ℝ) (i : I) (j : Fin K) : gap (flatTable I K x y) 0 i j = x - y := by
  have rest : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp only [gap, rest, sum_singleton, flatTable, Fintype.card_fin]
  norm_num

/-- **Sanity check with every term nonzero.** The untreated rates are `3/5` and `2/5`. The target
stretches them away from `1/2` by `κ = 3/2`, treats group `0` by `1/10` and shifts both groups by
`1/20`. The reference shifts group `0` by `-1/10`. The rates are `4/5` and `2/5` for the target and
`1/2` and `2/5` for the reference. The excess is `3/10` for a treatment of `1/10`. The bias `1/5`
equals the bound `|κ - 1| |g⁰| + |g(δ)| = 1/10 + 1/10`, so the bound is attained. -/
theorem misspecified_nondegenerate (i : I) (j : Fin K) :
    let r₀ := flatTable I K (3 / 5) (2 / 5)
    let t := flatTable I K (1 / 10) 0
    let δ := flatTable I K (-(1 / 10)) 0
    let rT := amplifiedTarget r₀ t (fun _ _ => 1 / 2) (fun _ _ => 1 / 20) fun _ _ => 3 / 2
    let rB := shiftedReference r₀ δ
    (rT 0 i j = 4 / 5 ∧ rT 1 i j = 2 / 5 ∧ rB 0 i j = 1 / 2 ∧ rB 1 i j = 2 / 5) ∧
      gap t 0 i j = 1 / 10 ∧ excess rT rB 0 i j = 3 / 10 ∧
      |excess rT rB 0 i j - gap t 0 i j| =
        |(3 / 2 : ℝ) - 1| * |gap r₀ 0 i j| + |gap δ 0 i j| := by
  intro r₀ t δ rT rB
  have value : excess rT rB 0 i j = 3 / 10 := by
    rw [excess_misspecified (by simp) r₀ t δ, gap_flatTable, gap_flatTable, gap_flatTable]
    norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, value, ?_⟩
  · norm_num [rT, r₀, t, amplifiedTarget, flatTable]
  · norm_num [rT, r₀, t, amplifiedTarget, flatTable]
  · norm_num [rB, r₀, δ, shiftedReference, flatTable]
  · norm_num [rB, r₀, δ, shiftedReference, flatTable]
  · rw [gap_flatTable, sub_zero]
  · rw [value, gap_flatTable, gap_flatTable, gap_flatTable]
    norm_num [abs_of_pos, abs_of_neg]

/-- **Counterexample: a false discovery from the reference's own reaction.** There is no treatment
and no amplification, and the target answers both groups at rate `1/2`. The reference alone reacts,
with rate `3/10` for group `0` against `1/2`. The target's gap is `0`, and yet the excess of group
`0` is `1/5`. -/
theorem falseDiscovery_shift (i : I) (j : Fin K) :
    let r₀ := flatTable I K (1 / 2) (1 / 2)
    let rT := amplifiedTarget r₀ 0 0 0 1
    let rB := shiftedReference r₀ (flatTable I K (-(1 / 5)) 0)
    (rT 0 i j = 1 / 2 ∧ rT 1 i j = 1 / 2 ∧ rB 0 i j = 3 / 10 ∧ rB 1 i j = 1 / 2) ∧
      gap rT 0 i j = 0 ∧ excess rT rB 0 i j = 1 / 5 := by
  intro r₀ rT rB
  have same : rT = r₀ := by
    funext C i j
    simp [rT, amplifiedTarget]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [same]
    norm_num [r₀, flatTable]
  · rw [same]
    norm_num [r₀, flatTable]
  · norm_num [rB, r₀, shiftedReference, flatTable]
  · norm_num [rB, r₀, shiftedReference, flatTable]
  · rw [same, gap_flatTable, sub_self]
  · rw [excess, same, gap_shiftedReference, gap_flatTable, gap_flatTable]
    norm_num

/-- **Counterexample: a false discovery from amplification.** There is no treatment, and the
reference is the untreated model, with rates `3/5` and `2/5`. The target stretches them away from
`1/2` by `κ = 3/2`, to `13/20` and `7/20`. The excess of group `0` is `1/10`. These are the rates of
`excess_interaction_counterexample`. -/
theorem falseDiscovery_amplify (i : I) (j : Fin K) :
    let r₀ := flatTable I K (3 / 5) (2 / 5)
    let rT := amplifiedTarget r₀ 0 (fun _ _ => 1 / 2) 0 fun _ _ => 3 / 2
    (rT 0 i j = 13 / 20 ∧ rT 1 i j = 7 / 20) ∧ excess rT r₀ 0 i j = 1 / 10 := by
  intro r₀ rT
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · norm_num [rT, r₀, amplifiedTarget, flatTable]
  · norm_num [rT, r₀, amplifiedTarget, flatTable]
  · have none : gap (0 : Fin 2 → I → Fin K → ℝ) 0 i j = 0 := by simp [gap]
    rw [excess_amplified (by simp) r₀ 0, none, gap_flatTable]
    norm_num

/-- **Counterexample: a treatment masked by the reference.** The target treats group `0` by `1/5`,
from `1/2` to `7/10`. The reference already has the same reaction, for example because it was tuned
on the same data. The target's gap is `1/5`, and the excess is `0`. -/
theorem maskedTreatment_shift (i : I) (j : Fin K) :
    let r₀ := flatTable I K (1 / 2) (1 / 2)
    let t := flatTable I K (1 / 5) 0
    let rT := amplifiedTarget r₀ t 0 0 1
    let rB := shiftedReference r₀ t
    (rT 0 i j = 7 / 10 ∧ rT 1 i j = 1 / 2 ∧ rB 0 i j = 7 / 10 ∧ rB 1 i j = 1 / 2) ∧
      gap t 0 i j = 1 / 5 ∧ gap rT 0 i j = 1 / 5 ∧ excess rT rB 0 i j = 0 := by
  intro r₀ t rT rB
  have same : rT = rB := by
    funext C i j
    simp [rT, rB, amplifiedTarget, shiftedReference]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [same]
    norm_num [rB, r₀, t, shiftedReference, flatTable]
  · rw [same]
    norm_num [rB, r₀, t, shiftedReference, flatTable]
  · norm_num [rB, r₀, t, shiftedReference, flatTable]
  · norm_num [rB, r₀, t, shiftedReference, flatTable]
  · rw [gap_flatTable, sub_zero]
  · rw [same, gap_shiftedReference, gap_flatTable, gap_flatTable]
    norm_num
  · rw [excess, same, sub_self]

/-- **Counterexample: a treatment masked by a weaker reaction.** The reference is the untreated
model, with rates `3/5` and `2/5`. The target halves this reaction around `1/2` and treats group `0`
by `1/10`, which gives the rates `13/20` and `9/20`. The excess is `0`: the treatment only makes up
for the lost reaction. -/
theorem maskedTreatment_amplify (i : I) (j : Fin K) :
    let r₀ := flatTable I K (3 / 5) (2 / 5)
    let t := flatTable I K (1 / 10) 0
    let rT := amplifiedTarget r₀ t (fun _ _ => 1 / 2) 0 fun _ _ => 1 / 2
    (rT 0 i j = 13 / 20 ∧ rT 1 i j = 9 / 20) ∧ gap t 0 i j = 1 / 10 ∧
      excess rT r₀ 0 i j = 0 := by
  intro r₀ t rT
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · norm_num [rT, r₀, t, amplifiedTarget, flatTable]
  · norm_num [rT, r₀, t, amplifiedTarget, flatTable]
  · rw [gap_flatTable, sub_zero]
  · rw [excess_amplified (by simp) r₀ t, gap_flatTable, gap_flatTable]
    norm_num

/-- **Sanity check for `treatment_pos_of_excess`.** Untreated rates `11/20` and `9/20`, a treatment
of `3/10` on group `0`, amplification `κ = 3/2` around `1/2`, and a reference shift between `-1/20`
and `0`. The auditor grants `η = 1/2`, `g = 1/10` and this range. The bias bound is `1/10` and the
excess is `2/5`, so the hypotheses hold with room and the treatment is proved. -/
theorem treatment_pos_nondegenerate (i : I) (j : Fin K) :
    let r₀ := flatTable I K (11 / 20) (9 / 20)
    let t := flatTable I K (3 / 10) 0
    let δ := flatTable I K (-(1 / 20)) 0
    let e := excess (amplifiedTarget r₀ t (fun _ _ => 1 / 2) 0 fun _ _ => 3 / 2)
      (shiftedReference r₀ δ) 0 i j
    |(3 / 2 : ℝ) - 1| ≤ 1 / 2 ∧ |gap r₀ 0 i j| ≤ 1 / 10 ∧
      (∀ C, δ C i j ∈ Set.Icc (-(1 / 20) : ℝ) 0) ∧
      (1 / 2 : ℝ) * (1 / 10) + (0 - -(1 / 20)) < e ∧ e = 2 / 5 := by
  intro r₀ t δ e
  have value : e = 2 / 5 := by
    simp only [e]
    rw [excess_misspecified (by simp) r₀ t δ, gap_flatTable, gap_flatTable, gap_flatTable]
    norm_num
  refine ⟨by norm_num [abs_of_pos], ?_, fun C => ?_, by rw [value]; norm_num, value⟩
  · rw [gap_flatTable]
    norm_num [abs_of_pos]
  · fin_cases C <;> norm_num [δ, flatTable]

end LeanInterp.DifferentialTreatment
