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
* **The guarantee (`looNames_wrong_le_of_excess`, `looNames_wrong_mc_le_of_excess`).** Suppose only
  `A` is treated. Precisely: drop `A`, and shuffle the labels of the other groups within each
  instruction. This does not change the law of the **excess** among these groups. It is the null of
  the registered test for them, so both models may react to the cue in a shared way. Group `A`'s
  data is arbitrary. To name a wrong group, the rule needs the test without `A` to reject. That test
  is valid, so the chance is at most the level. No condition on the leak is needed, and the `N − 1`
  tests need no correction, because all of them must reject.
* **On its own the rule is not careful.** Several groups can pass it at once. Under the null the
  test without `A` still rejects with chance up to the level, so the rule can name an untreated
  group about as often as the level allows (`loo_wrong_sanity` in
  `WrongGroupLeaveOneOutExamples.lean`).
* **The confirmed name (`confirmed_wrong_le_of_excess`, `confirmed_wrong_mc_le_of_excess`).** Report
  the registered name only when the leave-one-out rule agrees. At most one group is confirmed
  (`ConfirmedNames.unique`), and the chance of a wrong name is at most the level. We recommend
  this form over the leave-one-out rule alone.

**What it costs.**

* **More tests.** There is one test per group, each with its own shuffles.
* **A coarser p-value.** The test without `C` shuffles `N − 1` labels, so its p-value is at least
  `1/((N − 1)!)^m` with `m` instructions (`level_ge_of_looNames`). The registered floor is
  `1/(N!)^m`. With two groups the rule never names anyone at a level below one
  (`not_looNames_of_card_two`). With three groups and four instructions the floor is `1/16`, so the
  rule never names anyone at level `1/20` (`not_looNames_three_four`). On the data of
  `wrongName_exceeds_level` it avoids the wrong name only by staying silent.
* **It covers at most one treated group.** With two treated groups, dropping one leaves the other.
  All tests can then reject, and the rule names every group, even an untreated one
  (`looNames_two_treated` in the examples file). The hypothesis of the guarantee fails in this case.
  An auditor cannot read from the data how many groups are treated. `WrongGroupSeparated.lean` has a
  check that allows several.

Requiring every one of several tests to reject is the intersection-union principle (Berger 1982).

## Main declarations

* `dropGroup`, `looPValue`, `LooNames`, `LooNamesMc`, `ConfirmedNames`, `LooWrongName`,
  `ConfirmedWrongName`.
* `lawInvariant_dropGroup`, `looNames_wrong_le_of_excess`, `looNames_wrong_mc_le_of_excess`,
  `confirmed_wrong_le_of_excess`, `confirmed_wrong_mc_le_of_excess`.
* `looNames_wrong_le`, `looNames_wrong_mc_le`, `confirmed_wrong_le`: the same under a stronger
  hypothesis on the rates.
* `level_ge_of_looNames`, `not_looNames_of_card_two`, `not_looNames_three_four`.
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

/-- The leave-one-out check can confirm at most one registered name. -/
theorem ConfirmedNames.unique [DecidableEq J] {a : ℝ} {x : RateGrid G I J} {B B' : G}
    (h : ConfirmedNames a x B) (h' : ConfirmedNames a x B') : B = B' :=
  Names.unique h.1 h'.1

open Classical in
/-- **At most the level, with no condition on the leak.** Drop group `A`. Suppose that shuffling the
labels of the other groups, separately within each instruction, does not change the law of the
excess among them. Group `A`'s data is arbitrary, and so is its link with the other groups' data.
Then the leave-one-out rule names a group other than `A` with probability at most `a`. -/
theorem looNames_wrong_le_of_excess {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (A : G)
    (hnull : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => excess (dropGroup A (data ω)))
    {a : ℝ} (ha : 0 ≤ a) : P.probOf (fun ω => LooWrongName A a (data ω)) ≤ a := by
  refine (P.probOf_mono fun ω h => ?_).trans (registered_exact_valid P _ hnull ha)
  obtain ⟨B, hBA, hB⟩ := h
  exact hB A hBA.symm

open Classical in
/-- **At most the level, when the rates themselves are exchangeable.** The special case of
`looNames_wrong_le_of_excess` in which shuffling the labels of the groups other than `A` does not
change the law of their **rates**. This rules out two models that react to the cue, even in the same
way. -/
theorem looNames_wrong_le {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (A : G) (hnull : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => dropGroup A (data ω)) {a : ℝ}
    (ha : 0 ≤ a) : P.probOf (fun ω => LooWrongName A a (data ω)) ≤ a :=
  looNames_wrong_le_of_excess P data A (lawInvariant_excess P _ hnull) ha

open Classical in
/-- **The confirmed name is wrong with probability at most the level**, under the hypothesis of
`looNames_wrong_le_of_excess`. Both tests use exact p-values. No condition on the leak is needed. -/
theorem confirmed_wrong_le_of_excess [DecidableEq J] {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (A : G)
    (hnull : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => excess (dropGroup A (data ω)))
    {a : ℝ} (ha : 0 ≤ a) : P.probOf (fun ω => ConfirmedWrongName A a (data ω)) ≤ a := by
  refine (P.probOf_mono fun ω h => ?_).trans (looNames_wrong_le_of_excess P data A hnull ha)
  obtain ⟨B, hBA, hB⟩ := h
  exact ⟨B, hBA, hB.2⟩

open Classical in
/-- `confirmed_wrong_le_of_excess` in the special case where the rates of the groups other than `A`
are exchangeable. -/
theorem confirmed_wrong_le [DecidableEq J] {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (A : G)
    (hnull : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => dropGroup A (data ω)) {a : ℝ}
    (ha : 0 ≤ a) : P.probOf (fun ω => ConfirmedWrongName A a (data ω)) ≤ a :=
  confirmed_wrong_le_of_excess P data A (lawInvariant_excess P _ hnull) ha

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

/-- The draws of the leave-one-out tests: for each group `C`, the `R` shuffles of the test
without `C`. -/
abbrev LooDraws (G I : Type*) [DecidableEq G] (R : ℕ) :=
  ∀ C : G, Fin R → Relabel {c // c ≠ C} I

open Classical in
/-- **At most the level, with random shuffles.** The Monte Carlo version of
`looNames_wrong_le_of_excess`: every leave-one-out test draws its own `R` uniform shuffles,
independently of the others. Over the data and all the draws, a wrong name has chance at most `a`.
-/
theorem looNames_wrong_mc_le_of_excess {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (A : G)
    (hnull : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => excess (dropGroup A (data ω)))
    (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => (∑ g : LooDraws G I R,
      if ∃ B, B ≠ A ∧ LooNamesMc a (data ω) g B then (1 : ℝ) else 0) /
        Fintype.card (LooDraws G I R)) ≤ a := by
  refine (P.expect_mono fun ω => ?_).trans (registered_mc_valid P _ hnull R ha)
  -- a wrong name makes the test without `A` reject, and that test reads only its own draws
  calc _ ≤ (∑ g : LooDraws G I R,
        if mcPValue statS (excess (dropGroup A (data ω))) (g A) ≤ a then (1 : ℝ) else 0) /
          Fintype.card (LooDraws G I R) := by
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

open Classical in
/-- `looNames_wrong_mc_le_of_excess` in the special case where the rates of the groups other than
`A` are exchangeable. -/
theorem looNames_wrong_mc_le {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (A : G)
    (hnull : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => dropGroup A (data ω)) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    P.expect (fun ω => (∑ g : ∀ C : G, Fin R → Relabel {c // c ≠ C} I,
      if ∃ B, B ≠ A ∧ LooNamesMc a (data ω) g B then (1 : ℝ) else 0) /
        Fintype.card (∀ C : G, Fin R → Relabel {c // c ≠ C} I)) ≤ a :=
  looNames_wrong_mc_le_of_excess P data A (lawInvariant_excess P _ hnull) R ha

open Classical in
/-- **The chance that the confirmed name is wrong, on fixed data.** The registered name uses `R`
shuffles at the level `a₀`. Every leave-one-out test uses its own `R'` shuffles at the level `a`.
All shuffles are uniform and independent. -/
noncomputable def confirmedWrongProb [DecidableEq J] (x : RateGrid G I J) (A : G) (R R' : ℕ)
    (a₀ a : ℝ) : ℝ :=
  (FinDist.uniform : FinDist (Fin R → Relabel G I)).expect fun g₀ =>
    (∑ g : LooDraws G I R', if ∃ B, B ≠ A ∧ Names (rejectSetMc (excess x) g₀ a₀) (excess x) B ∧
      LooNamesMc a x g B then (1 : ℝ) else 0) / Fintype.card (LooDraws G I R')

/-- **The confirmed name as an auditor would compute it.** Under the hypothesis of
`looNames_wrong_mc_le_of_excess`, the chance that a group other than `A` is named by the registered
rule and confirmed is at most `a`. The leave-one-out tests alone give the bound, so the registered
test may use a different level `a₀`. -/
theorem confirmed_wrong_mc_le_of_excess [DecidableEq J] {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J) (A : G)
    (hnull : LawInvariant (Relabel {c // c ≠ A} I) P fun ω => excess (dropGroup A (data ω)))
    (R R' : ℕ) (a₀ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => confirmedWrongProb (data ω) A R R' a₀ a) ≤ a := by
  refine (P.expect_mono fun ω => FinDist.expect_le_of_le _ fun g₀ => ?_).trans
    (looNames_wrong_mc_le_of_excess P data A hnull R' ha)
  refine div_le_div_of_nonneg_right (sum_le_sum fun g _ => ?_) (Nat.cast_nonneg _)
  split_ifs with both loo
  · exact le_rfl
  · obtain ⟨B, other, -, names⟩ := both
    exact absurd ⟨B, other, names⟩ loo
  · exact zero_le_one
  · exact le_rfl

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

end LeanInterp.DifferentialTreatmentTest
