import LeanInterp.DifferentialTreatmentTest.WrongGroupCounterexample

/-!
# Sanity instance for the bound on naming a wrong group (our addition)

`wrongName_exact_le_level` assumes that the pairs on the null axes satisfy the hypothesis of strong
control, and that the treated group leads the count on the other axes. This file gives a case where
both hold and the bound has content: a wrong name happens with positive probability, at most the
level.

The data has three groups, four instructions and four axes.

* **Axis `3` is treated.** Group `0` is treated there and is 25 times noisier than the other groups
  (`noisyTreatment`). The untreated groups carry the leak, and group `0` leads.
* **Axes `0`, `1` and `2` are null.** They carry the same rates. At each instruction one group,
  drawn uniformly at random, gets a high target rate (`dealtWorld`). No group is favored, so the
  null holds.

Sometimes one untreated group draws the high rate at all four instructions. It then has `|t| = ∞`
on the three null axes and rejects there. No other group rejects anywhere at level `1/20`, so the
pipeline names that group. This is an ordinary false alarm, and it has probability at least `2/81`.

## Main declarations

* `dealtWorld`, `partialNullData`, `excess_partialNullData`.
* `names_of_highAlways`: when the pipeline names an untreated group.
* `sanity_partialNull`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-! ### The data -/

/-- The target-minus-base rate of each slot at each instruction. Slot `0` is the high one, with the
same value `1/4` at every instruction. The other two vary. Each instruction's values sum to zero. -/
def slotTable : Fin 3 → Fin 4 → ℚ :=
  ![![1 / 4, 1 / 4, 1 / 4, 1 / 4], ![-7 / 64, -6 / 64, -5 / 64, -4 / 64],
    ![-9 / 64, -10 / 64, -11 / 64, -12 / 64]]

/-- The untreated world before its labels are shuffled: every base rate is `1/4`, and group `c` gets
the value of slot `c` on top of it. -/
noncomputable def dealtWorld : RateGrid (Fin 3) (Fin 4) (Fin 4) :=
  fun c i _ => (1 / 4 + (slotTable c i : ℝ), 1 / 4)

/-- **A partial null.** On axis `3` group `0` is treated, with unequal noise. On the other axes `π`
deals the slots to the groups, so no group is treated there. -/
noncomputable def partialNullData (π : Relabel (Fin 3) (Fin 4)) :
    RateGrid (Fin 3) (Fin 4) (Fin 4) :=
  fun c i j => if j = 3 then noisyTreatment c i 0 else (π • dealtWorld) c i j

/-- The excess of `noisyTreatment`, as a table. -/
def treatedTable : Fin 3 → Fin 4 → ℚ :=
  ![![49 / 100, 51 / 100, 0, 0], ![-49 / 200, -51 / 200, 3 / 200, -3 / 200],
    ![-49 / 200, -51 / 200, -3 / 200, 3 / 200]]

/-- `treatedTable` is the excess of `noisyTreatment`. -/
theorem excess_noisyTreatment (c : Fin 3) (i : Fin 4) :
    excess noisyTreatment c i 0 = treatedTable c i := by
  simp only [excess_eq_gap_sub, noisyTreatment, gap, sum_erase_eq_sub (mem_univ _),
    Fin.sum_univ_three, noiseRows, treatedTable]
  fin_cases c <;> fin_cases i <;> norm_num

/-- The excess is computed axis by axis. On axis `3` it is the excess of `noisyTreatment`. On the
other axes it is `3/2` times the value of the slot that the group was dealt. -/
theorem excess_partialNullData (π : Relabel (Fin 3) (Fin 4)) (c : Fin 3) (i : Fin 4)
    (j : Fin 4) : excess (partialNullData π) c i j =
      if j = 3 then (treatedTable c i : ℝ) else 3 / 2 * slotTable ((π i)⁻¹ c) i := by
  have hworld : ∀ k, excess dealtWorld k i j = 3 / 2 * slotTable k i := by
    intro k
    rw [excess_eq_gap_sub]
    simp only [dealtWorld, add_sub_cancel_left, gap, sum_erase_eq_sub (mem_univ k),
      Fin.sum_univ_three, slotTable]
    fin_cases k <;> fin_cases i <;> norm_num
  by_cases hj : j = 3
  · simp only [hj, ↓reduceIte, ← excess_noisyTreatment, excess, partialNullData]
  · have h : excess (partialNullData π) c i j = excess (π • dealtWorld) c i j := by
      simp only [excess, partialNullData, hj, ↓reduceIte]
    simp only [h, hj, ↓reduceIte, excess_smul, Arr.smul_apply, hworld]

/-! ### Constant columns -/

/-- Pick one slot at each instruction. The picked values are all equal only when the pick is the
high slot everywhere. -/
theorem slotTable_pick : ∀ f : Fin 4 → Fin 3,
    (∀ i i', slotTable (f i) i = slotTable (f i') i') → ∀ i, f i = 0 := by
  decide +kernel

/-- Pick one group at each instruction. On the treated axis the picked excesses are never all
equal. -/
theorem treatedTable_pick : ∀ f : Fin 4 → Fin 3,
    ¬ ∀ i i', treatedTable (f i) i = treatedTable (f i') i' := by
  decide +kernel

section HighAlways

variable {π : Relabel (Fin 3) (Fin 4)} {B : Fin 3}

/-- A group that draws the high slot at every instruction has `|t| = ∞` on every null axis. -/
theorem pairT_highAlways (hB : ∀ i, (π i)⁻¹ B = 0) {j : Fin 4} (hj : j ≠ 3) :
    pairT (B, j) (excess (partialNullData π)) = ⊤ := by
  have hcol : (fun i => excess (partialNullData π) B i j) = fun _ => (3 / 8 : ℝ) := by
    funext i
    simp only [excess_partialNullData, hj, ↓reduceIte, hB, slotTable]
    fin_cases i <;> norm_num
  rw [pairT, hcol]
  exact absT_const_of_ne (by norm_num)

/-- If a group `B` draws the high slot at every instruction, a relabelling reaches the statistic
`∞` only when it puts all of `B`'s cells into one column. -/
theorem aligned_of_max_eq_top (hB : ∀ i, (π i)⁻¹ B = 0) {σ : Relabel (Fin 3) (Fin 4)}
    (hσ : maxOver pairT univ (σ • excess (partialNullData π)) = ⊤) : σ ∈ alignedWith B := by
  rw [maxOver, Finset.sup_eq_top_iff] at hσ
  obtain ⟨⟨c', j⟩, -, htop⟩ := hσ
  have hconst := eq_of_colSD_eq_zero ((absT_eq_top_iff _).1 htop).1
  simp only [Arr.smul_apply, excess_partialNullData] at hconst
  by_cases hj : j = 3
  · simp only [hj, ↓reduceIte, Rat.cast_inj] at hconst
    exact absurd hconst (treatedTable_pick fun i => (σ i)⁻¹ c')
  · simp only [hj, ↓reduceIte, mul_eq_mul_left_iff, Rat.cast_inj] at hconst
    have hslot := slotTable_pick (fun i => (π i)⁻¹ ((σ i)⁻¹ c')) fun i i' =>
      (hconst i i').resolve_right (by norm_num)
    refine mem_filter.2 ⟨mem_univ _, c', fun i => (π i)⁻¹.injective ?_⟩
    exact (hslot i).trans (hB i).symm

/-- **A false alarm.** If an untreated group draws the high slot at every instruction, the exact
pipeline at level `1/20` names it. -/
theorem names_of_highAlways (hB : ∀ i, (π i)⁻¹ B = 0) :
    Names (rejectSetExact (excess (partialNullData π)) (1 / 20)) (excess (partialNullData π))
      B := by
  set e := excess (partialNullData π) with he
  have htop : ∀ j : Fin 4, j ≠ 3 → pairT (B, j) e = ⊤ := fun j hj => pairT_highAlways hB hj
  -- `B` rejects on the three null axes
  have hrej : ∀ j : Fin 4, j ≠ 3 → (B, j) ∈ rejectSetExact e (1 / 20) := by
    intro j hj
    have hsub : (univ.filter fun σ : Relabel (Fin 3) (Fin 4) =>
        pairT (B, j) e ≤ maxOver pairT univ (σ • e)) ⊆ alignedWith B := by
      intro σ hσ
      rw [mem_filter, htop j hj, top_le_iff] at hσ
      exact aligned_of_max_eq_top hB hσ.2
    have hcard : (#{σ : Relabel (Fin 3) (Fin 4) |
        pairT (B, j) e ≤ maxOver pairT univ (σ • e)} : ℝ) ≤ 48 := by
      exact_mod_cast (card_le_card hsub).trans_eq (card_alignedWith B)
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [adjExactP, card_relabel]
    push_cast
    linarith
  -- no other group rejects on any axis
  have hnone : ∀ c, c ≠ B → ∀ j, (c, j) ∉ rejectSetExact e (1 / 20) := by
    intro c hc j hmem
    have hsub : alignedWith c ∪ alignedWith B ⊆ univ.filter fun σ : Relabel (Fin 3) (Fin 4) =>
        pairT (c, j) e ≤ maxOver pairT univ (σ • e) := by
      intro σ hσ
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hσ with h | h
      · exact pairT_le_max_of_aligned h j
      · have hmax := pairT_le_max_of_aligned (e := e) h 0
        rw [htop 0 (by decide)] at hmax
        exact le_top.trans hmax
    have hcard : (90 : ℝ) ≤ #{σ : Relabel (Fin 3) (Fin 4) |
        pairT (c, j) e ≤ maxOver pairT univ (σ • e)} := by
      exact_mod_cast (card_alignedWith_union c B hc).symm.trans_le (card_le_card hsub)
    have hle := (mem_filter.1 hmem).2
    rw [adjExactP, card_relabel] at hle
    push_cast at hle
    linarith
  have hthree : 3 ≤ #(axesOf (rejectSetExact e (1 / 20)) B) := by
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ axesOf (rejectSetExact e (1 / 20)) B := by
      intro j hj
      refine (mem_axesOf _ _ _).2 (hrej j ?_)
      rintro rfl
      exact absurd hj (by decide)
    exact (by decide : 3 ≤ #({0, 1, 2} : Finset (Fin 4))).trans (card_le_card hsub)
  refine (names_iff_leader _ _ _).2
    ⟨⟨0, ?_⟩, (namesFromThree_eq_some_iff _ _).2 ⟨fun c hc => ?_, hthree⟩⟩
  · rw [htop 0 (by decide)]
    refine (top_le_iff.1 ?_).symm
    rw [← htop 0 (by decide)]
    exact le_sup (f := fun h => pairT h e) (mem_univ (B, 0))
  · have hempty : axesOf (rejectSetExact e (1 / 20)) c = ∅ :=
      eq_empty_of_forall_notMem fun j hj => hnone c hc j ((mem_axesOf _ _ _).1 hj)
    rw [hempty, card_empty]
    omega

end HighAlways

/-! ### The sanity theorem -/

set_option maxRecDepth 100000 in
/-- In `32` of the `1296` deals an untreated group draws the high slot at every instruction. -/
theorem card_highAlways :
    #{π : Relabel (Fin 3) (Fin 4) | ∃ B, B ≠ 0 ∧ ∀ i, (π i)⁻¹ B = 0} = 32 := by
  decide +kernel

open Classical in
/-- **Sanity for `wrongName_exact_le_level`.** In `partialNullData`, with `J0` the axes other than
`3`:

1. on `J0` the law of the excess is invariant under relabelling;
2. group `0` leads on axis `3` in every outcome;
3. the untreated group `1` has mean excess `−1/8` on axis `3`, which is the leak;
4. the exact pipeline at level `1/20` names an untreated group with probability at least `2/81`,
   and the theorem bounds this probability by `1/20`. -/
theorem sanity_partialNull :
    LawInvariant (Relabel (Fin 3) (Fin 4)) (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 4)))
        (fun π => axisSlice {3}ᶜ (excess (partialNullData π))) ∧
      (∀ π, LeadsOn (excess (partialNullData π)) 0 {3}) ∧
      (∀ π, colMean (fun i => excess (partialNullData π) 1 i 3) = -1 / 8) ∧
      2 / 81 ≤ (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 4))).probOf (fun π =>
        WrongName 0 (rejectSetExact (excess (partialNullData π)) (1 / 20))
          (excess (partialNullData π))) ∧
      (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 4))).probOf (fun π =>
        WrongName 0 (rejectSetExact (excess (partialNullData π)) (1 / 20))
          (excess (partialNullData π))) ≤ 1 / 20 := by
  have hnull : LawInvariant (Relabel (Fin 3) (Fin 4))
      (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 4)))
      (fun π => axisSlice {3}ᶜ (excess (partialNullData π))) := by
    have hslice : ∀ π : Relabel (Fin 3) (Fin 4), axisSlice {3}ᶜ (excess (partialNullData π)) =
        π • axisSlice {3}ᶜ (excess (partialNullData 1)) := by
      intro π
      funext c i j
      have hj : j.val ≠ 3 := fun h => mem_compl.1 j.property (mem_singleton.2 h)
      simp only [axisSlice, Arr.smul_apply, excess_partialNullData, hj, ↓reduceIte, Pi.one_apply,
        inv_one, Equiv.Perm.one_apply]
    rw [show (fun π => axisSlice {3}ᶜ (excess (partialNullData π))) =
      fun π => π • axisSlice {3}ᶜ (excess (partialNullData 1)) from funext hslice]
    exact lawInvariant_uniform_orbit _ _
  have htreated : ∀ π c i,
      excess (partialNullData π) c i 3 = excess noisyTreatment c i 0 := fun π c i => by
    rw [excess_partialNullData, excess_noisyTreatment]
    simp only [↓reduceIte]
  have hlead : ∀ π, LeadsOn (excess (partialNullData π)) 0 {3} := by
    intro π c hc j hj
    rw [mem_singleton] at hj
    subst hj
    simp only [pairT, htreated]
    exact sanity_uncorrelated.1 c hc 0 (mem_univ 0)
  refine ⟨hnull, hlead, fun π => ?_, ?_, ?_⟩
  · simp only [htreated]
    exact sanity_uncorrelated.2
  · have hsub : ∀ π : Relabel (Fin 3) (Fin 4), (∃ B, B ≠ 0 ∧ ∀ i, (π i)⁻¹ B = 0) →
        WrongName 0 (rejectSetExact (excess (partialNullData π)) (1 / 20))
          (excess (partialNullData π)) := by
      rintro π ⟨B, hB0, hB⟩
      exact ⟨B, hB0, names_of_highAlways hB⟩
    refine le_trans (le_of_eq ?_) (FinDist.probOf_mono _ hsub)
    rw [FinDist.probOf, FinDist.expect_uniform, ← natCast_card_filter, card_relabel]
    rw [show #{π : Relabel (Fin 3) (Fin 4) | ∃ B, B ≠ 0 ∧ ∀ i, (π i)⁻¹ B = 0} = 32 by
      convert card_highAlways]
    norm_num
  · refine wrongName_exact_le_level _ partialNullData 0 {3}ᶜ
      (nullBlockInvariant_axisPairs _ _ _ hnull) (fun π => ?_) (by norm_num)
    rw [compl_compl]
    exact countLeadsOn_of_leadsOn (hlead π)

end LeanInterp.DifferentialTreatmentTest
