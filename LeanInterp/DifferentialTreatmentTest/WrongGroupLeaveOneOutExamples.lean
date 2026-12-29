import LeanInterp.DifferentialTreatmentTest.WrongGroupLeaveOneOut

/-!
# Examples for the leave-one-out rule (our addition)

These examples show what the rule of `WrongGroupLeaveOneOut.lean` can and cannot do.

* **It can name where the registered rule cannot (`looNames_shift_iff`).** The **registered rule**
  here is `namesFromThree` applied to the max-T rejections. Under a constant shift of one of three
  groups the registered rule names no one, for the reason in `pureLeak_not_names`. With at least six
  instructions, the leave-one-out rule at level `1/20` names the treated group and no other.
* **Two treated groups break it (`looNames_two_treated`).** The rule then names all three groups.
* **The bound has content (`loo_wrong_sanity`).** With one treated group and random noise, the rule
  names a wrong group with probability between `1/32` and the level `1/20`.

A p-value does not change when we rename the groups (`exactPValue_renameGroups`). We use this to
compute the three tests of an example at once.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J : Type*} [DecidableEq G]
variable [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]

/-! ### Renaming the groups does not change the p-value -/

section Rename

variable {G' : Type*} [Fintype G'] [DecidableEq G']

/-- Read an array through a renaming `f` of the groups. -/
def renameGroups {β : Type*} (f : G' ≃ G) (e : Arr G I β) : Arr G' I β := fun c => e (f c)

omit [DecidableEq G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype G'] [DecidableEq G'] in
/-- Relabelling a renamed array is renaming a relabelled array. -/
theorem smul_renameGroups {β : Type*} (f : G' ≃ G) (e : Arr G I β) (π : Relabel G' I) :
    π • renameGroups f e = renameGroups f ((fun i => f.permCongr (π i) : Relabel G I) • e) := by
  funext c i
  simp only [renameGroups, Arr.smul_apply]
  congr 1
  rw [Equiv.Perm.eq_inv_iff_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact congrArg f (Equiv.apply_symm_apply (π i) c)

omit [DecidableEq G] [DecidableEq I] [DecidableEq G'] in
/-- Renaming the groups does not change the largest statistic. -/
theorem statS_renameGroups (f : G' ≃ G) (e : ExcessGrid G I J) :
    statS (renameGroups f e) = statS e := by
  have hpair : ∀ h : G' × J, pairT h (renameGroups f e) = pairT (f h.1, h.2) e := fun _ => rfl
  unfold statS maxOver
  refine le_antisymm (Finset.sup_le fun h _ => ?_) (Finset.sup_le fun h _ => ?_)
  · rw [hpair]
    exact le_sup (f := fun h => pairT h e) (mem_univ (f h.1, h.2))
  · have h' := le_sup (f := fun h => pairT h (renameGroups f e)) (mem_univ (f.symm h.1, h.2))
    rwa [hpair, Equiv.apply_symm_apply] at h'

/-- **Renaming the groups does not change the p-value.** -/
theorem exactPValue_renameGroups (f : G' ≃ G) (e : ExcessGrid G I J) :
    exactPValue (Relabel G' I) statS (renameGroups f e) =
      exactPValue (Relabel G I) statS e := by
  have hcard : Fintype.card (Relabel G' I) = Fintype.card (Relabel G I) :=
    Fintype.card_congr (Equiv.piCongrRight fun _ : I => f.permCongr)
  unfold exactPValue
  rw [hcard]
  congr 2
  refine card_equiv (Equiv.piCongrRight fun _ : I => f.permCongr) fun π => ?_
  simp only [mem_filter, mem_univ, true_and, smul_renameGroups, statS_renameGroups]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- The gap of a renamed group is the gap of the group it stands for. -/
theorem gap_renameGroups (f : G' ≃ G) (p : G → ℝ) (c : G') :
    gap (fun c' => p (f c')) c = gap p (f c) := by
  have hsum : ∑ c' ∈ univ.erase c, p (f c') = ∑ c' ∈ univ.erase (f c), p c' := by
    rw [sum_erase_eq_sub (mem_univ c), sum_erase_eq_sub (mem_univ (f c)), Equiv.sum_comp f p]
  rw [gap, gap, hsum, Fintype.card_congr f]

end Rename

/-! ### Three groups with constant shifts -/

omit [DecidableEq I] in
/-- **Three groups with constant shifts.** Every base rate is `1/4`, and group `c`'s target rate is
shifted by `δ c` at every instruction, on every axis. -/
noncomputable def shiftData (I J : Type*) (δ : Fin 3 → ℝ) : RateGrid (Fin 3) I J :=
  fun c _ _ => (1 / 4 + δ c, 1 / 4)

/-- **The leave-one-out p-value under constant shifts.** Drop group `C` from three groups. If the
two others have different shifts, the p-value is `2/2^m`. If their shifts agree, it is one. -/
theorem looPValue_shiftData [Nonempty I] [Nonempty J] (δ : Fin 3 → ℝ) (C : Fin 3) :
    looPValue C (shiftData I J δ) =
      if δ (C.succAbove 0) = δ (C.succAbove 1) then 1 else 2 / 2 ^ Fintype.card I := by
  set d := δ (C.succAbove 0) - δ (C.succAbove 1) with hd
  have hmirror : renameGroups (finSuccAboveEquiv C) (excess (dropGroup C (shiftData I J δ)))
      = mirrorExcess I fun _ : J => d := by
    funext c i j
    simp only [renameGroups, excess_eq_gap_sub, dropGroup, shiftData, add_sub_cancel_left]
    rw [← gap_renameGroups (finSuccAboveEquiv C) (fun c : {c // c ≠ C} => δ c) c]
    have h2 : (2 : ℝ) - 1 = 1 := by norm_num
    fin_cases c <;>
      simp [gap, mirrorExcess, sum_erase_eq_sub, Fin.sum_univ_two, finSuccAboveEquiv_apply, hd, h2]
  rw [looPValue, ← exactPValue_renameGroups (finSuccAboveEquiv C), hmirror]
  split_ifs with h
  · refine exactPValue_eq_one_of_fixed _ _ fun π => ?_
    funext c i j
    simp [mirrorExcess, hd, h]
  · obtain ⟨j⟩ := ‹Nonempty J›
    exact exactPValue_mirror ⟨j, sub_ne_zero.2 h⟩

/-- **The leave-one-out rule names the treated group, and only it.** Of three groups, only group `0`
is shifted, by `v ≠ 0` at every instruction. At any level between `2/2^m` and one, the
leave-one-out rule names group `0` and no other. The registered pipeline names no one. -/
theorem looNames_shift_iff [Nonempty I] [Nonempty J] [DecidableEq J] {v : ℝ} (hv : v ≠ 0) {a : ℝ}
    (ha : 2 / 2 ^ Fintype.card I ≤ a) (ha1 : a < 1) (B : Fin 3) :
    (LooNames a (shiftData I J ![v, 0, 0]) B ↔ B = 0) ∧
      ¬ Names (rejectSetExact (excess (shiftData I J ![v, 0, 0])) a)
        (excess (shiftData I J ![v, 0, 0])) B := by
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · by_contra hB
    have h0 := h 0 (Ne.symm hB)
    rw [looPValue_shiftData] at h0
    simp at h0
    linarith
  · rintro rfl C hC
    rw [looPValue_shiftData]
    fin_cases C
    · exact absurd rfl hC
    · simpa [Fin.succAbove, hv] using ha
    · simpa [Fin.succAbove, hv] using ha
  · have hx : shiftData I J ![v, 0, 0] =
        treatGroup 0 (fun _ _ => v) (shiftData I J fun _ => 0) := by
      funext c i j
      fin_cases c <;> simp [shiftData, treatGroup]
    rw [hx]
    refine pureLeak_not_names (by simp) 0 _ _ (fun c i j => ?_) a B
    rw [excess_eq_gap_sub]
    simp only [shiftData, add_sub_cancel_left]
    exact gap_const (by simp) 0 c

/-- **The same with numbers.** Three groups, six instructions, three axes, group `0` shifted by
`1/2`, level `1/20`. The leave-one-out rule names group `0` only. The registered pipeline names no
one. By `looPValue_shiftData`, the leave-one-out p-value is `1/32` when either untreated group is
dropped and `1` when group `0` is dropped. -/
theorem looNames_shift_example (B : Fin 3) :
    (LooNames (1 / 20) (shiftData (Fin 6) (Fin 3) ![1 / 2, 0, 0]) B ↔ B = 0) ∧
      ¬ Names (rejectSetExact (excess (shiftData (Fin 6) (Fin 3) ![1 / 2, 0, 0])) (1 / 20))
        (excess (shiftData (Fin 6) (Fin 3) ![1 / 2, 0, 0])) B :=
  looNames_shift_iff (by norm_num) (by norm_num) (by norm_num) B

/-- If three groups have three different constant shifts, every leave-one-out test has p-value
`2/2^m`. So at every level from `2/2^m` on, the leave-one-out rule names all three groups. -/
theorem looNames_of_injective_shift [Nonempty I] [Nonempty J] {δ : Fin 3 → ℝ}
    (hδ : Function.Injective δ) {a : ℝ} (ha : 2 / 2 ^ Fintype.card I ≤ a) (B : Fin 3) :
    LooNames a (shiftData I J δ) B := by
  intro C _
  have hne : δ (C.succAbove 0) ≠ δ (C.succAbove 1) := fun h =>
    absurd (Fin.succAbove_right_injective (hδ h)) (by decide)
  rw [looPValue_shiftData]
  simpa only [hne, ↓reduceIte] using ha

/-- **Two treated groups defeat the leave-one-out rule.** Of three groups, group `0` is shifted by
`1/2` and group `1` by `1/4`. Group `2` is untreated. With six instructions and level `1/20`, every
leave-one-out test rejects, so the rule names all three groups, the untreated one included. The
guarantee covers at most one treated group. -/
theorem looNames_two_treated (B : Fin 3) :
    LooNames (1 / 20) (shiftData (Fin 6) (Fin 3) ![1 / 2, 1 / 4, 0]) B := by
  refine looNames_of_injective_shift (fun c c' h => ?_) (by norm_num) B
  fin_cases c <;> fin_cases c' <;> first | rfl | norm_num at h

/-! ### Sanity: the bound has content -/

/-- The shifts of the sanity instance: `1/2` for the treated group `0`, and noise values `1/8` and
`−1/8` for the two untreated groups. -/
noncomputable def sanityShifts : Fin 3 → ℝ := ![1 / 2, 1 / 8, -1 / 8]

/-- **One treated group and random noise.** Group `0`'s target rate is `1/2` above its base rate at
each of six instructions. At each instruction `π` decides which untreated group gets the noise value
`1/8` and which gets `−1/8`. -/
noncomputable def looSanityData (π : Relabel {c : Fin 3 // c ≠ 0} (Fin 6)) :
    RateGrid (Fin 3) (Fin 6) (Fin 3) :=
  extendRelabel 0 π • shiftData (Fin 6) (Fin 3) sanityShifts

open Classical in
/-- **The leave-one-out bound has content.** Only group `0` is treated, and the noise is dealt to
the two untreated groups at random, separately for each instruction. The hypothesis of
`looNames_wrong_le` holds. When each untreated group happens to get the same noise value at all six
instructions, the rule names all three groups. So a wrong name has probability at least `1/32`, and
the theorem bounds it by the level `1/20`. -/
theorem loo_wrong_sanity :
    LawInvariant (Relabel {c : Fin 3 // c ≠ 0} (Fin 6))
        (FinDist.uniform : FinDist (Relabel {c : Fin 3 // c ≠ 0} (Fin 6)))
        (fun π => dropGroup 0 (looSanityData π)) ∧
      1 / 32 ≤ (FinDist.uniform : FinDist (Relabel {c : Fin 3 // c ≠ 0} (Fin 6))).probOf
        (fun π => LooWrongName 0 (1 / 20) (looSanityData π)) ∧
      (FinDist.uniform : FinDist (Relabel {c : Fin 3 // c ≠ 0} (Fin 6))).probOf
        (fun π => LooWrongName 0 (1 / 20) (looSanityData π)) ≤ 1 / 20 := by
  have hnull : LawInvariant (Relabel {c : Fin 3 // c ≠ 0} (Fin 6))
      (FinDist.uniform : FinDist (Relabel {c : Fin 3 // c ≠ 0} (Fin 6)))
      (fun π => dropGroup 0 (looSanityData π)) := by
    simp only [looSanityData, dropGroup_extendRelabel]
    exact lawInvariant_uniform_orbit _ _
  have hinj : Function.Injective sanityShifts := by
    intro c c' h
    fin_cases c <;> fin_cases c' <;> first | rfl | norm_num [sanityShifts] at h
  -- when the deal is the same at every instruction, the data is a constant shift again
  have hconst : ∀ π : Relabel {c : Fin 3 // c ≠ 0} (Fin 6), (∀ i i', π i = π i') →
      LooWrongName 0 (1 / 20) (looSanityData π) := by
    intro π hπ
    have hdata : looSanityData π = shiftData (Fin 6) (Fin 3)
        (sanityShifts ∘ ⇑(Equiv.Perm.ofSubtype (π 0))⁻¹) := by
      funext c i j
      simp only [looSanityData, Arr.smul_apply, extendRelabel, shiftData, hπ i 0,
        Function.comp_apply]
    refine ⟨1, by decide, ?_⟩
    rw [hdata]
    exact looNames_of_injective_shift (hinj.comp (Equiv.injective _)) (by norm_num) 1
  refine ⟨hnull, ?_, looNames_wrong_le _ looSanityData 0 hnull (by norm_num)⟩
  have hcard : #{π : Relabel {c : Fin 3 // c ≠ 0} (Fin 6) | ∀ i i', π i = π i'} = 2 := by
    convert card_constProfiles (I := Fin 6) (Γ₀ := Equiv.Perm {c : Fin 3 // c ≠ 0})
    rw [Fintype.card_perm]
    rfl
  refine le_trans (le_of_eq ?_) (FinDist.probOf_mono _ hconst)
  rw [FinDist.probOf, FinDist.expect_uniform, ← natCast_card_filter, hcard,
    card_relabel_without]
  norm_num [Nat.factorial]

end LeanInterp.DifferentialTreatmentTest
