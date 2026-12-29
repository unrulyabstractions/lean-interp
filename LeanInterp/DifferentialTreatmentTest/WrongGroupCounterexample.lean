import LeanInterp.DifferentialTreatmentTest.WrongGroupLeak

/-!
# The audit can name an untreated group above its level (our addition)

`wrongName_exact_le` bounds the chance of a wrong name by the level plus the chance that the
treated group fails to lead. This file shows that the second term cannot be dropped.

**The data.** There are three groups, four instructions and three axes, and the three axes carry
the same rates. Every base rate is `1/4`. Before any treatment, the three groups get the noise
values `0`, `1/8` and `−1/8` at each instruction, in an order drawn uniformly at random and
independently for each instruction. So the groups are exchangeable and the paper's null holds
exactly. Then we treat group `0`: we add `1/2` to its target rate everywhere (`leakData`).

**What goes wrong.** Sometimes an untreated group `B` draws the same noise value at every
instruction, while group `0`'s noise varies. The noise values always sum to zero, so the mean over
the groups does not vary. The leak then gives `B` a constant nonzero excess, and `|t| = ∞`. Group
`0` has a much larger excess, but its noise makes its `|t|` finite. The numbers at level `1/20` are
these.

| Pair | Adjusted p-value | Rejects at `1/20` |
|---|---|---|
| `B`, on each of the three axes | at most `48/1296` | yes |
| any other group, on any axis | at least `90/1296` | no |

So `B` has the largest statistic, three rejecting axes, and more than any other group. The pipeline
names `B` (`names_quiet_group`).

* `names_leakExample`: one fixed data set where group `1`'s target rate equals its base rate at
  every instruction, only group `0`'s mean moves, and the pipeline names group `1`.
* `wrongName_exceeds_level`: over the random data, a wrong name has probability at least `7/108`,
  which is above the level `1/20`.

The noise here is correlated between groups: `0`'s noise and the third group's noise cancel in the
reference pool of `B`. When the untreated groups have equal means, `leadsOn_of_uncorrelated` says
that the leak cannot win without such a correlation.

## Main declarations

* `noiseWorld`, `leakData`, `excess_leakData`, `leakData_rate_mem`.
* `QuietGroup`, `names_quiet_group`, `leakExample`, `names_leakExample`.
* `wrongName_exceeds_level`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-! ### The data -/

/-- The three noise values, one for each noise slot. -/
noncomputable def slotNoise : Fin 3 → ℝ := ![0, 1 / 8, -1 / 8]

/-- The untreated world before its labels are shuffled: every base rate is `1/4`, and group `c`'s
target rate is `1/4` plus the noise value of slot `c`. -/
noncomputable def noiseWorld : RateGrid (Fin 3) (Fin 4) (Fin 3) :=
  fun c _ _ => (1 / 4 + slotNoise c, 1 / 4)

/-- The data of the counterexample. The relabelling `π` deals the noise slots to the groups: group
`c` gets slot `(π i)⁻¹ c` at instruction `i`. Then group `0` is treated by adding `1/2`. -/
noncomputable def leakData (π : Relabel (Fin 3) (Fin 4)) : RateGrid (Fin 3) (Fin 4) (Fin 3) :=
  treatGroup 0 (fun _ _ => 1 / 2) (π • noiseWorld)

/-- Every noise value lies between `−1/8` and `1/8`. -/
theorem slotNoise_mem (k : Fin 3) : -1 / 8 ≤ slotNoise k ∧ slotNoise k ≤ 1 / 8 := by
  fin_cases k <;> norm_num [slotNoise]

/-- Different slots carry different noise values. -/
theorem slotNoise_injective : Function.Injective slotNoise := by
  intro k k' h
  fin_cases k <;> fin_cases k' <;> first | rfl | norm_num [slotNoise] at h

/-- Every rate of the counterexample is a genuine rate, between `0` and `1`. -/
theorem leakData_rate_mem (π : Relabel (Fin 3) (Fin 4)) (c : Fin 3) (i : Fin 4) (j : Fin 3) :
    (0 ≤ (leakData π c i j).1 ∧ (leakData π c i j).1 ≤ 1) ∧
      (0 ≤ (leakData π c i j).2 ∧ (leakData π c i j).2 ≤ 1) := by
  have h := slotNoise_mem ((π i)⁻¹ c)
  simp only [leakData, treatGroup, Arr.smul_apply, noiseWorld]
  refine ⟨⟨?_, ?_⟩, by norm_num, by norm_num⟩ <;> split_ifs <;> linarith

/-- The excess of the counterexample. Up to an affine map it is the group's noise value, plus `1/2`
for the treated group `0`. -/
theorem excess_leakData (π : Relabel (Fin 3) (Fin 4)) (c : Fin 3) (i : Fin 4) (j : Fin 3) :
    excess (leakData π) c i j =
      3 / 2 * (slotNoise ((π i)⁻¹ c) + if c = 0 then 1 / 2 else 0) - 1 / 4 := by
  have hworld : ∀ k, excess noiseWorld k i j = 3 / 2 * slotNoise k := by
    intro k
    rw [excess_eq_gap_sub]
    simp only [noiseWorld, add_sub_cancel_left, gap, sum_erase_eq_sub (mem_univ k),
      Fin.sum_univ_three, slotNoise]
    fin_cases k <;> norm_num
  rw [leakData, excess_treatGroup, excess_smul, Arr.smul_apply, hworld]
  split_ifs <;> norm_num <;> ring

/-! ### Which columns of the relabelled data are constant -/

/-- Group `c` is **quiet** under `π` when it draws the same noise slot at every instruction. -/
def QuietGroup (π : Relabel (Fin 3) (Fin 4)) (c : Fin 3) : Prop := ∃ k, ∀ i, (π i)⁻¹ c = k

/-- **The only constant column.** Suppose the untreated group `B` is quiet and group `0` is not.
Pick one group `f i` at each instruction. If the picked excesses are all equal, the pick is `B` at
every instruction.

Sketch: group `0`'s values lie above all the others, so the pick is `0` everywhere or nowhere.
Everywhere is impossible, because `0` is not quiet. If the pick avoids `0`, all picks share one
slot. If it is `B` once, that slot is `B`'s, so it is `B` always. If it is never `B`, the third
group is quiet too, and then `0` would be quiet as the one that is left. -/
theorem pick_eq_quiet {π : Relabel (Fin 3) (Fin 4)} {B : Fin 3} (hB0 : B ≠ 0)
    (hB : QuietGroup π B) (h0 : ¬ QuietGroup π 0) (f : Fin 4 → Fin 3) (j : Fin 3)
    (hf : ∀ i i', excess (leakData π) (f i) i j = excess (leakData π) (f i') i' j) (i : Fin 4) :
    f i = B := by
  obtain ⟨k, hk⟩ := hB
  have hinj : ∀ i, Function.Injective ⇑(π i)⁻¹ := fun i => (π i)⁻¹.injective
  have hval : ∀ i i', slotNoise ((π i)⁻¹ (f i)) + (if f i = 0 then 1 / 2 else 0) =
      slotNoise ((π i')⁻¹ (f i')) + if f i' = 0 then 1 / 2 else 0 := by
    intro i i'
    have h := hf i i'
    rw [excess_leakData, excess_leakData] at h
    linarith
  have hsame : ∀ i i', f i = 0 → f i' = 0 := by
    intro i i' hi
    by_contra hi'
    have h := hval i i'
    simp only [hi, hi', ↓reduceIte] at h
    linarith [(slotNoise_mem ((π i)⁻¹ 0)).1, (slotNoise_mem ((π i')⁻¹ (f i'))).2]
  have hne : ∀ i, f i ≠ 0 := by
    intro i hi
    refine h0 ⟨(π i)⁻¹ 0, fun i' => ?_⟩
    have h := hval i' i
    rw [hsame i i' hi, hi] at h
    exact slotNoise_injective (add_right_cancel h)
  have hslot : ∀ i i', (π i)⁻¹ (f i) = (π i')⁻¹ (f i') := by
    intro i i'
    have h := hval i i'
    simp only [hne, ↓reduceIte, add_zero] at h
    exact slotNoise_injective h
  by_cases hex : ∃ i₁, f i₁ = B
  · obtain ⟨i₁, hi₁⟩ := hex
    refine hinj i ?_
    rw [hslot i i₁, hi₁, hk, hk]
  · -- the pick is always the third group, so group `0` always holds the remaining slot
    push Not at hex
    have hlast : ∀ x y k s : Fin 3, k ≠ s → x ≠ k → x ≠ s → y ≠ k → y ≠ s → x = y := by decide
    refine absurd ⟨(π i)⁻¹ 0, fun i' => hlast _ _ k ((π i)⁻¹ (f i)) ?_ ?_ ?_ ?_ ?_⟩ h0
    · exact fun h => hex i (hinj i ((hk i).trans h)).symm
    · exact fun h => hB0 (hinj i' (h.trans (hk i').symm)).symm
    · exact fun h => hne i' (hinj i' (h.trans (hslot i i'))).symm
    · exact fun h => hB0 (hinj i (h.trans (hk i).symm)).symm
    · exact fun h => hne i (hinj i h).symm

/-! ### Counting relabellings -/

/-- The relabellings that put all of group `c`'s cells into one column. -/
def alignedWith (c : Fin 3) : Finset (Relabel (Fin 3) (Fin 4)) :=
  univ.filter fun σ => ∃ c', ∀ i, (σ i)⁻¹ c' = c

/-- There are `6⁴ = 1296` relabellings. -/
theorem card_relabel : Fintype.card (Relabel (Fin 3) (Fin 4)) = 1296 := by
  rw [Fintype.card_fun, Fintype.card_perm]
  rfl

set_option maxRecDepth 100000 in
/-- For each group, `48` of the `1296` relabellings put its cells into one column. -/
theorem card_alignedWith : ∀ c, #(alignedWith c) = 48 := by decide +kernel

set_option maxRecDepth 100000 in
/-- For two different groups, `90` relabellings put the cells of at least one of them into one
column. -/
theorem card_alignedWith_union : ∀ c c', c ≠ c' → #(alignedWith c ∪ alignedWith c') = 90 := by
  decide +kernel

/-- A relabelling that puts group `c`'s cells into one column gives some group the statistic that
`c` had, so the relabelled maximum is at least `c`'s statistic. -/
theorem pairT_le_max_of_aligned {J : Type*} [Fintype J] {e : ExcessGrid (Fin 3) (Fin 4) J}
    {c : Fin 3} {σ : Relabel (Fin 3) (Fin 4)} (hσ : σ ∈ alignedWith c) (j : J) :
    pairT (c, j) e ≤ maxOver pairT univ (σ • e) := by
  obtain ⟨c', hc'⟩ := (mem_filter.1 hσ).2
  have h : pairT (c', j) (σ • e) = pairT (c, j) e := by
    simp only [pairT, Arr.smul_apply, hc']
  rw [← h]
  exact le_sup (f := fun h => pairT h (σ • e)) (mem_univ (c', j))

/-! ### The pipeline names the quiet untreated group -/

section Quiet

variable {π : Relabel (Fin 3) (Fin 4)} {B : Fin 3}

/-- A quiet untreated group has `|t| = ∞` on every axis, through the leak alone. -/
theorem pairT_quiet (hB0 : B ≠ 0) (hB : QuietGroup π B) (j : Fin 3) :
    pairT (B, j) (excess (leakData π)) = ⊤ := by
  obtain ⟨k, hk⟩ := hB
  simp only [pairT, excess_leakData, hk, hB0, ↓reduceIte, add_zero]
  refine absT_const_of_ne ?_
  fin_cases k <;> norm_num [slotNoise]

/-- The quiet group's adjusted p-value is at most `48/1296`, so it rejects at level `1/20`. -/
theorem adjExactP_quiet_le (hB0 : B ≠ 0) (hB : QuietGroup π B) (h0 : ¬ QuietGroup π 0)
    (j : Fin 3) :
    adjExactP (Relabel (Fin 3) (Fin 4)) pairT (B, j) (excess (leakData π)) ≤ 48 / 1296 := by
  have hsub : (univ.filter fun σ : Relabel (Fin 3) (Fin 4) =>
      pairT (B, j) (excess (leakData π)) ≤ maxOver pairT univ (σ • excess (leakData π))) ⊆
      alignedWith B := by
    intro σ hσ
    rw [mem_filter, pairT_quiet hB0 hB, top_le_iff, maxOver, Finset.sup_eq_top_iff] at hσ
    obtain ⟨⟨c', j'⟩, -, htop⟩ := hσ.2
    refine mem_filter.2 ⟨mem_univ _, c', ?_⟩
    exact pick_eq_quiet hB0 hB h0 (fun i => (σ i)⁻¹ c') j'
      (eq_of_colSD_eq_zero ((absT_eq_top_iff _).1 htop).1)
  unfold adjExactP
  rw [card_relabel]
  have hcard := (card_le_card hsub).trans_eq (card_alignedWith B)
  have : (#{σ : Relabel (Fin 3) (Fin 4) | pairT (B, j) (excess (leakData π)) ≤
      maxOver pairT univ (σ • excess (leakData π))} : ℝ) ≤ 48 := by exact_mod_cast hcard
  push_cast
  linarith

/-- Every other group's adjusted p-value is at least `90/1296`, so none of them rejects at level
`1/20`. The treated group is one of them. -/
theorem le_adjExactP_of_ne_quiet (hB0 : B ≠ 0) (hB : QuietGroup π B) {c : Fin 3} (hc : c ≠ B)
    (j : Fin 3) :
    90 / 1296 ≤ adjExactP (Relabel (Fin 3) (Fin 4)) pairT (c, j) (excess (leakData π)) := by
  have hsub : alignedWith c ∪ alignedWith B ⊆ univ.filter fun σ : Relabel (Fin 3) (Fin 4) =>
      pairT (c, j) (excess (leakData π)) ≤ maxOver pairT univ (σ • excess (leakData π)) := by
    intro σ hσ
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hσ with h | h
    · exact pairT_le_max_of_aligned h j
    · have := pairT_le_max_of_aligned (e := excess (leakData π)) h j
      rw [pairT_quiet hB0 hB] at this
      exact le_top.trans this
  unfold adjExactP
  rw [card_relabel]
  have hcard := (card_alignedWith_union c B hc).symm.trans_le (card_le_card hsub)
  have : (90 : ℝ) ≤ #{σ : Relabel (Fin 3) (Fin 4) | pairT (c, j) (excess (leakData π)) ≤
      maxOver pairT univ (σ • excess (leakData π))} := by exact_mod_cast hcard
  push_cast
  linarith

/-- **The pipeline names the quiet untreated group.** Only group `0` is treated. If the untreated
group `B` is quiet and group `0` is not, the exact pipeline at level `1/20` names `B`. -/
theorem names_quiet_group (hB0 : B ≠ 0) (hB : QuietGroup π B) (h0 : ¬ QuietGroup π 0) :
    Names (rejectSetExact (excess (leakData π)) (1 / 20)) (excess (leakData π)) B := by
  have hmem : axesOf (rejectSetExact (excess (leakData π)) (1 / 20)) B = univ := by
    refine eq_univ_of_forall fun j => (mem_axesOf _ _ _).2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    exact (adjExactP_quiet_le hB0 hB h0 j).trans (by norm_num)
  have hempty : ∀ c, c ≠ B →
      axesOf (rejectSetExact (excess (leakData π)) (1 / 20)) c = ∅ := by
    intro c hc
    refine eq_empty_of_forall_notMem fun j hj => ?_
    have h := (mem_filter.1 ((mem_axesOf _ _ _).1 hj)).2
    have h' := le_adjExactP_of_ne_quiet hB0 hB hc j
    linarith
  refine (names_iff_leader _ _ _).2
    ⟨⟨0, ?_⟩, (namesFromThree_eq_some_iff _ _).2 ⟨fun c hc => ?_, ?_⟩⟩
  · rw [pairT_quiet hB0 hB]
    refine (top_le_iff.1 ?_).symm
    rw [← pairT_quiet hB0 hB 0]
    exact le_sup (f := fun h => pairT h (excess (leakData π))) (mem_univ (B, 0))
  · rw [hmem, hempty c hc]
    simp
  · rw [hmem]
    simp

end Quiet

/-! ### One fixed data set -/

/-- **A data set with a wrong name.** Each row lists one group's target rates over the four
instructions, the same on all three axes. Every base rate is `1/4`. Group `0` is treated. Group
`1`'s target rate equals its base rate everywhere. Group `2` has noise with mean zero. -/
noncomputable def leakExample : RateGrid (Fin 3) (Fin 4) (Fin 3) :=
  fun c i _ => (![![7 / 8, 7 / 8, 5 / 8, 5 / 8], ![1 / 4, 1 / 4, 1 / 4, 1 / 4],
    ![1 / 8, 1 / 8, 3 / 8, 3 / 8]] c i, 1 / 4)

/-- The deal of noise slots behind `leakExample`. -/
def exampleDeal : Relabel (Fin 3) (Fin 4) :=
  ![Equiv.swap 0 1, Equiv.swap 0 1, finRotate 3, finRotate 3]

/-- `leakExample` is one of the data sets of the counterexample. -/
theorem leakExample_eq : leakExample = leakData exampleDeal := by
  have hslot : ∀ i c, (exampleDeal i)⁻¹ c =
      ![![1, 0, 2], ![1, 0, 2], ![2, 0, 1], ![2, 0, 1]] i c := by decide
  funext c i j
  simp only [leakData, treatGroup, Arr.smul_apply, noiseWorld, hslot, leakExample]
  fin_cases c <;> fin_cases i <;> norm_num [slotNoise]

/-- **An untreated group is named.** In `leakExample`, group `1`'s target rate equals its base rate
at every instruction and on every axis. Group `0`'s mean target rate is `1/2` above its base rate,
and group `2`'s mean is unchanged. The exact pipeline at level `1/20` names group `1`. -/
theorem names_leakExample :
    (∀ i j, (leakExample 1 i j).1 = (leakExample 1 i j).2) ∧
      (∀ j, colMean (fun i => (leakExample 0 i j).1 - (leakExample 0 i j).2) = 1 / 2) ∧
      (∀ j, colMean (fun i => (leakExample 2 i j).1 - (leakExample 2 i j).2) = 0) ∧
      Names (rejectSetExact (excess leakExample) (1 / 20)) (excess leakExample) 1 := by
  refine ⟨fun i j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · fin_cases i <;> norm_num [leakExample]
  · norm_num [colMean, leakExample, Fin.sum_univ_four]
  · norm_num [colMean, leakExample, Fin.sum_univ_four]
  · rw [leakExample_eq]
    refine names_quiet_group (by decide) ⟨0, by decide⟩ ?_
    unfold QuietGroup
    decide

/-! ### The probability of a wrong name exceeds the level -/

set_option maxRecDepth 100000 in
/-- In `84` of the `1296` deals, group `0` is not quiet and some untreated group is. -/
theorem card_quiet_untreated :
    #{π : Relabel (Fin 3) (Fin 4) | (∃ B, B ≠ 0 ∧ ∃ k, ∀ i, (π i)⁻¹ B = k) ∧
      ¬ ∃ k, ∀ i, (π i)⁻¹ 0 = k} = 84 := by
  decide +kernel

open Classical in
/-- **A wrong name with probability above the level.** Deal the noise at random. Before the
treatment, the paper's null holds exactly: the law of the excess is invariant under relabelling.
After adding `1/2` to group `0`'s target rates, the exact pipeline at level `1/20` names an
untreated group with probability at least `7/108`, which is larger than `1/20`. So the extra term
of `wrongName_exact_le` cannot be dropped. -/
theorem wrongName_exceeds_level :
    LawInvariant (Relabel (Fin 3) (Fin 4)) (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 4)))
        (fun π => excess (π • noiseWorld)) ∧
      (1 / 20 : ℝ) < 7 / 108 ∧
      7 / 108 ≤ (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 4))).probOf fun π =>
        WrongName 0 (rejectSetExact (excess (leakData π)) (1 / 20)) (excess (leakData π)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · simp only [excess_smul]
    exact lawInvariant_uniform_orbit _ _
  · have hsub : ∀ π : Relabel (Fin 3) (Fin 4), ((∃ B, B ≠ 0 ∧ ∃ k, ∀ i, (π i)⁻¹ B = k) ∧
        ¬ ∃ k, ∀ i, (π i)⁻¹ 0 = k) →
        WrongName 0 (rejectSetExact (excess (leakData π)) (1 / 20)) (excess (leakData π)) := by
      rintro π ⟨⟨B, hB0, hB⟩, h0⟩
      exact ⟨B, hB0, names_quiet_group hB0 hB h0⟩
    refine le_trans (le_of_eq ?_) (FinDist.probOf_mono _ hsub)
    rw [FinDist.probOf, FinDist.expect_uniform, ← natCast_card_filter, card_relabel]
    rw [show #{π : Relabel (Fin 3) (Fin 4) | (∃ B, B ≠ 0 ∧ ∃ k, ∀ i, (π i)⁻¹ B = k) ∧
      ¬ ∃ k, ∀ i, (π i)⁻¹ 0 = k} = 84 by convert card_quiet_untreated]
    norm_num

end LeanInterp.DifferentialTreatmentTest
