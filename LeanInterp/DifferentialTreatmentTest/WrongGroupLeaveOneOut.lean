import LeanInterp.DifferentialTreatmentTest.WrongGroupCounterexample
import LeanInterp.DifferentialTreatmentTest.TwoGroups

/-!
# A check without the leak: drop each group in turn (our addition)

The leak exists because the treated group sits in the reference pool of every other group. This
file removes it. For each group `C`, drop `C` from the data and run the registered test on the
other `N − 1` groups, with gaps and shuffles among those groups only. Call this the test
**without `C`**. The **leave-one-out rule** names group `B` when the test without `C` rejects for
every `C ≠ B` (`LooNames`). In words: no other single group explains the difference.

* **No leak (`dropGroup_treatGroup_self`).** Once `A` is dropped, the data does not depend on how
  `A` was treated.
* **The guarantee (`looNames_wrong_le`, `looNames_wrong_mc_le`).** Suppose only `A` is treated.
  Precisely: shuffling the labels of the other groups, separately within each instruction, does not
  change the law of their data. We then call those groups **exchangeable within instructions**.
  Group `A`'s data is arbitrary. To name a wrong
  group, the rule needs the test without `A` to reject. That test is valid, so the chance is at
  most the level. No condition on the leak is needed, and the `N − 1` tests need no correction,
  because all of them must reject.
* **As a check on the registered rule (`confirmed_wrong_le`).** Report the registered name only when
  the leave-one-out rule agrees. With exact p-values, the chance of a wrong name is then at most the
  level. The bound has content: `loo_wrong_sanity` gives random data where the rule names a wrong
  group with probability between `1/32` and the level `1/20`.
* **It can name where the registered rule cannot (`looNames_shift_iff`).** The **registered rule**
  here is `namesFromThree` applied to the max-T rejections. Under a constant shift of one of three
  groups the registered rule names no one, for the reason in `pureLeak_not_names`. With at least six
  instructions, the leave-one-out rule at level `1/20` names the treated group and no other.

**What it costs.**

* **More tests.** There is one test per group, each with its own shuffles.
* **A coarser p-value.** The test without `C` shuffles `N − 1` labels, so its p-value is at least
  `1/((N − 1)!)^m` with `m` instructions (`level_ge_of_looNames`). The registered floor is
  `1/(N!)^m`. With two groups the rule never names anyone at a level below one
  (`not_looNames_of_card_two`). With three groups and four instructions the floor is `1/16`, so the
  rule never names anyone at level `1/20` (`not_looNames_three_four`). On the data of
  `wrongName_exceeds_level` it avoids the wrong name only by staying silent.
* **It covers at most one treated group.** With two treated groups, dropping one leaves the
  other. All tests can then reject, and the rule names every group, even an untreated one
  (`looNames_two_treated`).

Requiring every one of several tests to reject is the intersection-union principle (Berger 1982).

## Main declarations

* `dropGroup`, `looPValue`, `LooNames`, `LooNamesMc`, `ConfirmedNames`, `LooWrongName`,
  `ConfirmedWrongName`.
* `lawInvariant_dropGroup`, `looNames_wrong_le`, `looNames_wrong_mc_le`, `confirmed_wrong_le`.
* `level_ge_of_looNames`, `not_looNames_of_card_two`, `not_looNames_three_four`.
* `exactPValue_reindex`, `looPValue_shiftData`, `looNames_shift_iff`, `looNames_two_treated`,
  `loo_wrong_sanity`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J : Type*} [DecidableEq G]

/-! ### Dropping a group -/

/-- **Drop group `C`**: keep only the rates of the other groups. -/
def dropGroup (C : G) (x : RateGrid G I J) : RateGrid {c // c ≠ C} I J := fun c => x c

/-- **No leak.** Treating group `A` does not change the data without `A`. -/
theorem dropGroup_treatGroup_self (A : G) (τ : I → J → ℝ) (x : RateGrid G I J) :
    dropGroup A (treatGroup A τ x) = dropGroup A x := by
  funext c i j
  simp [dropGroup, treatGroup, c.property]

/-- Extend a relabelling of the groups other than `C` to all groups, leaving `C` in place. -/
def extendRelabel (C : G) (π : Relabel {c // c ≠ C} I) : Relabel G I :=
  fun i => Equiv.Perm.ofSubtype (π i)

/-- Relabelling the other groups and then dropping `C` is the same as dropping `C` first. -/
theorem dropGroup_extendRelabel (C : G) (π : Relabel {c // c ≠ C} I) (x : RateGrid G I J) :
    dropGroup C (extendRelabel C π • x) = π • dropGroup C x := by
  funext c i
  simp only [dropGroup, Arr.smul_apply, extendRelabel, ← map_inv, Equiv.Perm.ofSubtype_apply_coe]

omit [DecidableEq G] in
/-- If all groups are exchangeable within instructions, so are the groups other than `C`. -/
theorem lawInvariant_dropGroup {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (C : G) (h : LawInvariant (Relabel G I) P data) :
    LawInvariant (Relabel {c // c ≠ C} I) P fun ω => dropGroup C (data ω) := by
  classical
  intro φ π
  have := h (fun x => φ (dropGroup C x)) (extendRelabel C π)
  simpa only [dropGroup_extendRelabel] using this

/-! ### The rule and its guarantee -/

variable [Fintype G] [Fintype I] [DecidableEq I] [Fintype J]

/-- The exact p-value of the registered test **without `C`**: gaps, statistic and shuffles all use
only the other groups. -/
noncomputable def looPValue (C : G) (x : RateGrid G I J) : ℝ :=
  exactPValue (Relabel {c // c ≠ C} I) statS (excess (dropGroup C x))

/-- **The leave-one-out rule** names `B` at level `a` when the test without `C` rejects for every
other group `C`. -/
def LooNames (a : ℝ) (x : RateGrid G I J) (B : G) : Prop := ∀ C, C ≠ B → looPValue C x ≤ a

/-- The leave-one-out rule with Monte Carlo p-values. The test without `C` uses its own `R`
shuffles `g C`. -/
def LooNamesMc (a : ℝ) (x : RateGrid G I J) {R : ℕ}
    (g : ∀ C : G, Fin R → Relabel {c // c ≠ C} I) (B : G) : Prop :=
  ∀ C, C ≠ B → mcPValue statS (excess (dropGroup C x)) (g C) ≤ a

/-- **The confirmed name**: the registered pipeline names `B`, and the leave-one-out rule agrees.
Both use exact p-values. -/
def ConfirmedNames [DecidableEq J] (a : ℝ) (x : RateGrid G I J) (B : G) : Prop :=
  Names (rejectSetExact (excess x) a) (excess x) B ∧ LooNames a x B

/-- **The error of the leave-one-out rule.** The rule names some group other than `A`. This is an
error when `A` is the only treated group. -/
def LooWrongName (A : G) (a : ℝ) (x : RateGrid G I J) : Prop := ∃ B, B ≠ A ∧ LooNames a x B

/-- **The error of the confirmed name.** The name of some group other than `A` is confirmed. This is
an error when `A` is the only treated group. -/
def ConfirmedWrongName [DecidableEq J] (A : G) (a : ℝ) (x : RateGrid G I J) : Prop :=
  ∃ B, B ≠ A ∧ ConfirmedNames a x B

open Classical in
/-- **At most the level, with no condition on the leak.** Suppose that shuffling the labels of the
groups other than `A`, separately within each instruction, does not change the law of their data.
Group `A`'s data is arbitrary, and so is its link with the other
groups' data. Then the leave-one-out rule names a group other than `A` with probability at most
`a`. -/
theorem looNames_wrong_le {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (A : G) (hnull : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => dropGroup A (data ω)) {a : ℝ}
    (ha : 0 ≤ a) : P.probOf (fun ω => LooWrongName A a (data ω)) ≤ a := by
  refine (P.probOf_mono fun ω h => ?_).trans
    (registered_exact_valid P _ (lawInvariant_excess P _ hnull) ha)
  obtain ⟨B, hBA, hB⟩ := h
  exact hB A hBA.symm

open Classical in
/-- **The confirmed name is wrong with probability at most the level**, under the hypothesis of
`looNames_wrong_le`. Both tests use exact p-values. No condition on the leak is needed. -/
theorem confirmed_wrong_le [DecidableEq J] {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (A : G)
    (hnull : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => dropGroup A (data ω)) {a : ℝ}
    (ha : 0 ≤ a) : P.probOf (fun ω => ConfirmedWrongName A a (data ω)) ≤ a := by
  refine (P.probOf_mono fun ω h => ?_).trans (looNames_wrong_le P data A hnull ha)
  obtain ⟨B, hBA, hB⟩ := h
  exact ⟨B, hBA, hB.2⟩

omit [Fintype G] [Fintype I] [DecidableEq I] [Fintype J] in
/-- Averaging a function of one coordinate over a product gives its average over that
coordinate. -/
theorem average_coordinate [Fintype G] {β : G → Type*} [∀ c, Fintype (β c)] [∀ c, Nonempty (β c)]
    (A : G) (F : β A → ℝ) :
    (∑ g : ∀ c, β c, F (g A)) / Fintype.card (∀ c, β c) = (∑ b, F b) / Fintype.card (β A) := by
  classical
  have hrest : (Fintype.card (∀ c : {c // c ≠ A}, β c) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_equiv (Equiv.piSplitAt A β) (fun g => F (g A)) (fun p => F p.1) fun _ => rfl,
    Fintype.card_congr (Equiv.piSplitAt A β), Fintype.sum_prod_type, Fintype.card_prod]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  push_cast
  field_simp

open Classical in
/-- **At most the level, with random shuffles.** The Monte Carlo version of `looNames_wrong_le`:
every leave-one-out test draws its own `R` uniform shuffles, independently of the others. Over the
data and all the draws, a wrong name has chance at most `a`. -/
theorem looNames_wrong_mc_le {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (A : G)
    (hnull : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => dropGroup A (data ω)) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    P.expect (fun ω => (∑ g : ∀ C : G, Fin R → Relabel {c // c ≠ C} I,
      if ∃ B, B ≠ A ∧ LooNamesMc a (data ω) g B then (1 : ℝ) else 0) /
        Fintype.card (∀ C : G, Fin R → Relabel {c // c ≠ C} I)) ≤ a := by
  refine (P.expect_mono fun ω => ?_).trans
    (registered_mc_valid P _ (lawInvariant_excess P _ hnull) R ha)
  -- a wrong name makes the test without `A` reject, and that test reads only its own draws
  calc _ ≤ (∑ g : ∀ C : G, Fin R → Relabel {c // c ≠ C} I,
        if mcPValue statS (excess (dropGroup A (data ω))) (g A) ≤ a then (1 : ℝ) else 0) /
          Fintype.card (∀ C : G, Fin R → Relabel {c // c ≠ C} I) := by
        refine div_le_div_of_nonneg_right (sum_le_sum fun g _ => ?_) (Nat.cast_nonneg _)
        by_cases h : ∃ B, B ≠ A ∧ LooNamesMc a (data ω) g B
        · obtain ⟨B, hBA, hB⟩ := h
          have hrej := hB A hBA.symm
          simp only [hrej, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [h, ↓reduceIte]
          split_ifs <;> norm_num
    _ = _ := by
        rw [average_coordinate (β := fun C : G => Fin R → Relabel {c // c ≠ C} I) A fun g =>
          if mcPValue statS (excess (dropGroup A (data ω))) g ≤ a then (1 : ℝ) else 0]
        simp only [mcRejectProb, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-! ### What the rule costs -/

omit [Fintype J] in
/-- There are `((N − 1)!)^m` relabellings of the groups other than `C`. -/
theorem card_relabel_without (C : G) :
    Fintype.card (Relabel {c // c ≠ C} I) = (Fintype.card G - 1).factorial ^ Fintype.card I := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- **The floor of the level.** With at least two groups, the leave-one-out rule can name a group
only at a level of at least `1/((N − 1)!)^m`. -/
theorem level_ge_of_looNames (hN : 2 ≤ Fintype.card G) {a : ℝ} {x : RateGrid G I J} {B : G}
    (h : LooNames a x B) :
    1 / ((Fintype.card G - 1).factorial ^ Fintype.card I : ℝ) ≤ a := by
  obtain ⟨C, hC⟩ := Fintype.exists_ne_of_one_lt_card (by omega) B
  refine le_trans (le_of_eq ?_) ((exactPValue_ge _ _ _).trans (h C hC))
  rw [card_relabel_without]
  push_cast
  rfl

/-- **With two groups the rule names no one**, at any level below one. Dropping one group leaves
nothing to compare. -/
theorem not_looNames_of_card_two (hN : Fintype.card G = 2) {a : ℝ} (ha : a < 1)
    (x : RateGrid G I J) (B : G) : ¬ LooNames a x B := by
  intro h
  have := level_ge_of_looNames (by omega) h
  norm_num [hN] at this
  linarith

/-- **Too few instructions silence the rule.** With three groups and four instructions the floor of
the level is `1/16`. So at level `1/20` the leave-one-out rule names no one, on any data. On the
data of `wrongName_exceeds_level` the rule makes no error only because it never speaks. -/
theorem not_looNames_three_four (x : RateGrid (Fin 3) (Fin 4) J) (B : Fin 3) :
    ¬ LooNames (1 / 20) x B := by
  intro h
  have := level_ge_of_looNames (by simp) h
  norm_num [Nat.factorial] at this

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
