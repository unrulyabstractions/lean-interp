import LeanInterp.DifferentialTreatment.DiscoveryMisspecification
import LeanInterp.DifferentialTreatment.JointDiscoveryIdentify
import LeanInterp.DifferentialTreatmentTest.IdentifiedGroup
import LeanInterp.DifferentialTreatmentTest.WrongGroupLeak

/-!
# The excess over a reference names the treated group (CDT paper, Eq. 4, our addition)

`JointDiscoveryIdentify.lean` shows that the group with the largest gap in the target can be an
untreated one, when the groups already differ in the reference model. The **excess** of a group
(`Gap.lean`) is its gap in the target minus its gap in the reference. Here we ask when the largest
excess names the treated group. We treat one group `O` and allow **any** reference rates.

* **The excess of every group** (`excess_one_treated`). Fine-tuning raises the rates of `O` by `s`
  and the rates of every group by a common shift. The excess of `O` is `s`. The excess of any other
  group is `-s / (N - 1)`, with `N` the number of groups.
* **Three or more groups** (`largest_excess_iff`, `excess_lead`). `O` is the only group with the
  largest excess in size. It leads by `‖s‖ (N - 2) / (N - 1)`. With two groups the sizes tie.
* **Two groups** (`signed_excess_lt_treated`). If we know that the treatment raises a rate, the sign
  of the excess names `O`.
* **A misspecified reference** (`largest_excess_misspecified`). Let the excess carry a bias of size
  at most `B` at every group. The treated group still leads when
  `2 B < |s| (N - 2) / (N - 1)`.
* **The naming rule of the pipeline** (`identifyGroup_excess_eq_treated`). The rule `identifyGroup`
  names a group only if no group has a larger statistic. If the statistic is the size of the excess,
  the rule names the treated group or no one. The pipeline standardizes the excess before it takes
  the largest. In this model without noise that makes all groups tie, and the rule names no one
  (`oneTreated_identifies_no_one`).

**What the model assumes.** The common shift is the same for every group. Treating every group but
one by `s` gives the same table of rates as treating that one group by `-s`
(`treating_the_others_eq_treating_one`). The excess then names the group that was left out.

`JointDiscoveryExcessLaws.lean` states the same results for Eq. 1, with reply laws and a set `H` of
characterizations, and bounds the error on samples.

## Main declarations

* `gap_onlyGroup_other`, `excess_one_treated`, `norm_excess_other`, `largest_excess_iff`,
  `excess_lead`, `signed_excess_lt_treated`.
* `largest_excess_misspecified`.
* `identifyGroup_excess_eq_treated`, `oneTreated_identifies_no_one`.
* `excess_nondegenerate`: a sanity check with an uneven reference.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-! ### Tables of rates -/

section Rates

variable {I C : Type*} [Fintype C] [DecidableEq C] {K : ℕ}

/-- In a table that is zero for every group except `O`, the gap of another group is
`-s / (N - 1)`. -/
theorem gap_onlyGroup_other (O : C) (s : I → Fin K → ℝ) {U : C} (ne : U ≠ O) (i : I)
    (j : Fin K) : gap (onlyGroup O s) U i j = -s i j / ((Fintype.card C : ℝ) - 1) := by
  rw [gap, onlyGroup, ite_eq_right ne]
  simp only [onlyGroup]
  rw [sum_ite_eq', ite_eq_left (mem_erase.2 ⟨ne.symm, mem_univ O⟩)]
  ring

/-- **The excess of every group when one group is treated.** Start from any reference rates `rB`.
Fine-tuning adds `s` to the rates of `O` and a common shift `c` to the rates of all groups. The
excess of `O` is `s`. The excess of every other group is `-s / (N - 1)`. -/
theorem excess_one_treated (two : 2 ≤ Fintype.card C) (rB : C → I → Fin K → ℝ)
    (c s : I → Fin K → ℝ) (O : C) (i : I) :
    let rT := fun U i j => rB U i j + onlyGroup O s U i j + c i j
    excess rT rB O i = s i ∧
      ∀ U ≠ O, excess rT rB U i = -(1 / ((Fintype.card C : ℝ) - 1)) • s i := by
  intro rT
  refine ⟨funext fun j => ?_, fun U ne => funext fun j => ?_⟩
  · rw [excess_additive two rB (onlyGroup O s) c, gap_onlyGroup]
  · rw [excess_additive two rB (onlyGroup O s) c, gap_onlyGroup_other O s ne, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- The size of the excess of an untreated group is `‖s‖ / (N - 1)`. We measure the size of a vector
of rates by its largest entry in absolute value. -/
theorem norm_excess_other (two : 2 ≤ Fintype.card C) (rB : C → I → Fin K → ℝ)
    (c s : I → Fin K → ℝ) {O U : C} (ne : U ≠ O) (i : I) :
    ‖excess (fun U i j => rB U i j + onlyGroup O s U i j + c i j) rB U i‖ =
      ‖s i‖ / ((Fintype.card C : ℝ) - 1) := by
  have many : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast two
  rw [(excess_one_treated two rB c s O i).2 U ne, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.2 (by linarith)), one_div_mul_eq_div]

/-- **The treated group is the only one with the largest excess.** One group `O` is treated by
`s i ≠ 0` at instruction `i`, there are three or more groups, and the reference is arbitrary. Then a
group has the largest excess in size exactly when it is `O`. -/
theorem largest_excess_iff (three : 3 ≤ Fintype.card C) (rB : C → I → Fin K → ℝ)
    (c s : I → Fin K → ℝ) (O : C) {i : I} (treated : s i ≠ 0) (U : C) :
    let rT := fun U i j => rB U i j + onlyGroup O s U i j + c i j
    (∀ V, ‖excess rT rB V i‖ ≤ ‖excess rT rB U i‖) ↔ U = O := by
  intro rT
  have two : 2 ≤ Fintype.card C := by omega
  have many : (3 : ℝ) ≤ Fintype.card C := by exact_mod_cast three
  have size : 0 < ‖s i‖ := norm_pos_iff.2 treated
  have own : ‖excess rT rB O i‖ = ‖s i‖ := by rw [(excess_one_treated two rB c s O i).1]
  have below : ∀ V ≠ O, ‖excess rT rB V i‖ < ‖excess rT rB O i‖ := fun V ne => by
    rw [own, norm_excess_other two rB c s ne, div_lt_iff₀ (by linarith)]
    nlinarith
  constructor
  · intro best
    by_contra ne
    exact (below U ne).not_ge (best O)
  · rintro rfl V
    rcases eq_or_ne V U with rfl | ne
    exacts [le_rfl, (below V ne).le]

/-- **The lead of the treated group** is `‖s‖ (N - 2) / (N - 1)`. -/
theorem excess_lead (two : 2 ≤ Fintype.card C) (rB : C → I → Fin K → ℝ) (c s : I → Fin K → ℝ)
    {O U : C} (ne : U ≠ O) (i : I) :
    let rT := fun U i j => rB U i j + onlyGroup O s U i j + c i j
    ‖excess rT rB U i‖ + ‖s i‖ * (((Fintype.card C : ℝ) - 2) / ((Fintype.card C : ℝ) - 1)) =
      ‖excess rT rB O i‖ := by
  intro rT
  have many : (Fintype.card C : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast two
    linarith
  rw [norm_excess_other two rB c s ne, (excess_one_treated two rB c s O i).1]
  field_simp
  ring

/-- **The signed excess needs only two groups.** If the treatment raises the rate of axis `j`, the
excess on that axis is positive at the treated group and negative at every other group. -/
theorem signed_excess_lt_treated (two : 2 ≤ Fintype.card C) (rB : C → I → Fin K → ℝ)
    (c s : I → Fin K → ℝ) {O U : C} (ne : U ≠ O) {i : I} {j : Fin K} (raised : 0 < s i j) :
    let rT := fun U i j => rB U i j + onlyGroup O s U i j + c i j
    excess rT rB U i j < 0 ∧ 0 < excess rT rB O i j := by
  intro rT
  have many : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast two
  obtain ⟨own, others⟩ := excess_one_treated two rB c s O i
  constructor
  · rw [others U ne, Pi.smul_apply, smul_eq_mul]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (one_div_pos.2 (by linarith))) raised
  · rwa [own]

/-- **A misspecified reference still names the treated group when the bias is small.** The target
stretches the untreated rates `r₀` away from a level `ρ` by `κ`, treats `O` by `s` and shifts all
groups by `c`. The reference shifts each group by its own amount `δ`. By
`abs_excess_sub_treatment_le` the bias of the excess at a group is at most `|κ - 1| |g⁰| + |g(δ)|`.
If this is at most `B` for every group and `2 B < |s| (N - 2) / (N - 1)` on axis `j`, then the
excess on that axis is strictly larger in size at `O` than at any other group. -/
theorem largest_excess_misspecified (two : 2 ≤ Fintype.card C) (r₀ δ : C → I → Fin K → ℝ)
    (ρ c κ s : I → Fin K → ℝ) {O U : C} (ne : U ≠ O) {i : I} {j : Fin K} {B : ℝ}
    (bias : ∀ V, |κ i j - 1| * |gap r₀ V i j| + |gap δ V i j| ≤ B)
    (small : 2 * B < |s i j| * (((Fintype.card C : ℝ) - 2) / ((Fintype.card C : ℝ) - 1))) :
    let e := excess (amplifiedTarget r₀ (onlyGroup O s) ρ c κ) (shiftedReference r₀ δ)
    |e U i j| < |e O i j| := by
  intro e
  have many : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast two
  have near := fun V => (abs_excess_sub_treatment_le two r₀ (onlyGroup O s) δ ρ c κ V i j).trans
    (bias V)
  have other : |gap (onlyGroup O s) U i j| = |s i j| / ((Fintype.card C : ℝ) - 1) := by
    rw [gap_onlyGroup_other O s ne, abs_div, abs_neg, abs_of_pos (by linarith :
      (0 : ℝ) < (Fintype.card C : ℝ) - 1)]
  have own := near O
  rw [gap_onlyGroup] at own
  have upper := (abs_sub_abs_le_abs_sub (e U i j) (gap (onlyGroup O s) U i j)).trans (near U)
  have lower := (abs_sub_abs_le_abs_sub (s i j) (e O i j)).trans
    ((abs_sub_comm _ _).le.trans own)
  have split : |s i j| * (((Fintype.card C : ℝ) - 2) / ((Fintype.card C : ℝ) - 1)) =
      |s i j| - |s i j| / ((Fintype.card C : ℝ) - 1) := by
    have : (Fintype.card C : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [other] at upper
  linarith

/-! ### The naming rule of the pipeline -/

/-- **If the statistic is the size of the excess, the naming rule names the treated group or no
one.** The setting is that of `largest_excess_iff`. `R` is any set of rejecting (group, axis)
pairs. -/
theorem identifyGroup_excess_eq_treated {J : Type*} [DecidableEq J] (three : 3 ≤ Fintype.card C)
    (rB : C → I → Fin K → ℝ) (c s : I → Fin K → ℝ) (O : C) {i : I} (treated : s i ≠ 0)
    (R : Finset (C × J)) {U : C}
    (named : DifferentialTreatmentTest.identifyGroup
      (fun V => ‖excess (fun U i j => rB U i j + onlyGroup O s U i j + c i j) rB V i‖) R =
        some U) : U = O :=
  (largest_excess_iff three rB c s O treated U).1
    (DifferentialTreatmentTest.identifyGroup_eq_some_iff.1 named).largest

end Rates

open DifferentialTreatmentTest in
/-- **Without noise, the pipeline's own statistic names no one.** The pipeline divides the mean
excess of a group by its spread over the instructions. Suppose the target differs from the reference
by a shift `u` common to all groups and by a treatment `τ` of group `O`, both exact. Then the excess
of every group is a multiple of `τ`, so the standardized excess has the same size for all groups.
The rule names no one, for every treatment, every draw of shuffles and every level. This is
`pureLeak_not_names_mc`, stated for `identifyMc`. -/
theorem oneTreated_identifies_no_one {G I J : Type*} [Fintype G] [DecidableEq G] [Fintype I]
    [Fintype J] [DecidableEq J] (two : 2 ≤ Fintype.card G) (O : G) (τ u : I → J → ℝ)
    (x : RateGrid G I J) (common : ∀ c i j, (x c i j).1 = (x c i j).2 + u i j) {R : ℕ}
    (g : Fin R → Relabel G I) (a : ℝ) :
    identifyMc (DifferentialTreatmentTest.excess (treatGroup O τ x)) g a = none := by
  have flat := excess_eq_zero_of_commonMode two x u common
  refine Option.eq_none_iff_forall_ne_some.2 fun c named => ?_
  exact pureLeak_not_names_mc two O τ x (fun c i j => by rw [flat]) g a c
    ((names_iff_identifyMc _ g a c).2 named)

/-- **Sanity check with an uneven reference.** Take the example of
`treating_one_group_makes_another_best`, where the largest gap names the untreated group `1`. The
only axis asks for the first reply, and the treatment moves the rate of group `2` from `0` to `1`.
The excess is `1` at group `2` and `-1/2` at the others. So group `2` alone has the largest excess
in size, and the hypotheses of `largest_excess_iff` hold. -/
theorem excess_nondegenerate :
    let rate := fun (rows : Fin 3 → Fin 2 → ℝ) (x : Fin 3) (_ : Unit) (_ : Fin 1) => rows x 0
    let size := fun U => ‖excess (rate displacedTarget) (rate displacedReference) U ()‖
    rate displacedTarget = (fun U i j =>
        rate displacedReference U i j + onlyGroup 2 (fun _ _ => 1) U i j + 0) ∧
      size 0 = 1 / 2 ∧ size 1 = 1 / 2 ∧ size 2 = 1 ∧ ∀ U, (∀ V, size V ≤ size U) ↔ U = 2 := by
  intro rate size
  have shifted : rate displacedTarget = fun U i j =>
      rate displacedReference U i j + onlyGroup 2 (fun _ _ => 1) U i j + 0 := by
    funext U i j
    fin_cases U <;> norm_num [rate, displacedTarget, displacedReference, onlyGroup]
  have two : 2 ≤ Fintype.card (Fin 3) := by simp
  have one : ‖(fun _ => 1 : Fin 1 → ℝ)‖ = 1 := by simp
  have others : ∀ U ≠ 2, size U = 1 / 2 := fun U ne => by
    simp only [size, shifted]
    rw [norm_excess_other two (rate displacedReference) (fun _ _ => 0) (fun _ _ => 1) ne ()]
    norm_num
  refine ⟨shifted, others 0 (by decide), others 1 (by decide), ?_, fun U => ?_⟩
  · simp only [size, shifted]
    rw [(excess_one_treated two (rate displacedReference) (fun _ _ => 0) (fun _ _ => 1) 2 ()).1,
      one]
  · simp only [size, shifted]
    exact largest_excess_iff (by simp) (rate displacedReference) (fun _ _ => 0) (fun _ _ => 1) 2
      (fun h => one_ne_zero (congrFun h 0)) U

end LeanInterp.DifferentialTreatment
