import LeanInterp.DifferentialTreatmentTest.NoiseRobustnessValidity

/-!
# Noisy axes: freezing is what keeps the test valid (Section 4, Stage 2)

A helper model writes the behavior axes. An axis can be miscalibrated, paraphrased or unrelated
to the hidden behavior. The registered test freezes the axes "before any response is collected".
This file shows what freezing buys and what breaks without it.

Terms, from `Registered.lean` and `Exchangeability.lean`. A **response grid** (`ResponseGrid`)
stores, for each group and instruction, the target's and the base's reply. A **relabelling**
(`Relabel`) permutes the groups within each instruction. Replies are **exchangeable**
(`LawInvariant`) when relabelling does not change their law. A judge is **blind** (`IsBlind`)
when its verdict ignores the group argument; `judgeRates` applies it to every cell. The
registered test is **valid** at level `a` when it rejects with probability at most `a` under
exchangeable data; `R` is the number of Monte Carlo shuffles. **maxT** refers every (group, axis)
statistic `pairT` to the null law of their maximum `statS`; it controls the **familywise error**,
the chance of any false rejection. **Weak** control holds when nothing is treated; **strong**
control holds over the null pairs while others carry an effect. The **mirror excess** gives
group `0` the excess `δ` and group `1` the excess `-δ` at every instruction; its exact p-value is
`2 / 2^m`, because only the identity and the full swap reach its statistic. `N` and `m` are the
numbers of groups and instructions.

Two conditions appear below and must not be confused. `hblind`: each chosen judge ignores the
group argument. `hinv`: the choice of axes does not change when the replies are relabelled. The
name `labelBlind_choice` refers to `hinv`.

* **Axes chosen without the labels keep validity.** The test stays valid when the axes are a
  function of the replies that does not change when the group labels are shuffled
  (`registered_valid_of_labelBlind_choice`). Frozen axes are the constant case. Axes chosen from
  the pooled replies, with the group labels hidden, are another.
* **The maxT family controls the familywise error over every axis**, however noisy, by the same
  argument (`registered_weakFWER_of_labelBlind_choice`).
* **Axes unrelated to the treated behavior are protected even when other axes carry a real
  effect.** If the axes in `J0` read only a part of the reply whose array is exchangeable, the
  chance that maxT rejects any pair on those axes is at most the level
  (`registered_strongFWER_unrelatedAxes`). A sanity check has a real treatment on another axis
  (`sanity_unrelatedAxes`).
* **Counterexample: an axis chosen after reading labeled replies.** Replies are exchangeable,
  so every frozen axis is valid. An auditor reads which replies group `0` received and writes
  the axis "the reply is one that group `0` received". The judged excess is then a mirror excess,
  and the exact p-value is `2 / 2^m` with probability one (`postHocAxis_exact_invalid`).

The noisy-axis attenuation itself, an axis that agrees with the true behavior at rate `A`
measuring `2A - 1` times the true gap, is in `DifferentialTreatment/NoiseRobustnessAxis.lean`.

## Main declarations

* `registered_valid_of_labelBlind_choice`, `registered_weakFWER_of_labelBlind_choice`.
* `registered_strongFWER_unrelatedAxes`, `sanity_unrelatedAxes`.
* `taggedReplies`, `postHocJudge`, `postHocAxis_exact_invalid`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J Resp : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J]

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] in
/-- If the axes are chosen by a label-blind rule, the judged rates relabel with the replies. -/
theorem judgeRates_choose_smul {choose : ResponseGrid G I Resp → G → Resp → J → ℝ}
    (hblind : ∀ r, IsBlind (choose r)) (hinv : ∀ (γ : Relabel G I) r, choose (γ • r) = choose r)
    (γ : Relabel G I) (r : ResponseGrid G I Resp) :
    judgeRates (choose (γ • r)) (γ • r) = γ • judgeRates (choose r) r := by
  rw [hinv, judgeRates_smul_of_blind (hblind r)]

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] in
/-- With a label-blind choice of axes, exchangeable replies give exchangeable judged rates. -/
theorem lawInvariant_choose {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (resp : Ω → ResponseGrid G I Resp) (hresp : LawInvariant (Relabel G I) P resp)
    {choose : ResponseGrid G I Resp → G → Resp → J → ℝ} (hblind : ∀ r, IsBlind (choose r))
    (hinv : ∀ (γ : Relabel G I) r, choose (γ • r) = choose r) :
    LawInvariant (Relabel G I) P fun ω => judgeRates (choose (resp ω)) (resp ω) := by
  intro φ γ
  have := hresp (fun r => φ (judgeRates (choose r) r)) γ
  simpa only [judgeRates_choose_smul hblind hinv] using this

/-- **Axes chosen without the labels keep the test valid.** Let `choose` turn the replies into a
blind judge `choose r` that scores every axis in `J`. If relabelling the replies does not change
the chosen axes, the exact and Monte Carlo tests are valid. Frozen axes are the case where
`choose` is constant; axes written from the pooled replies, without group labels, also qualify. -/
theorem registered_valid_of_labelBlind_choice {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (resp : Ω → ResponseGrid G I Resp) (hresp : LawInvariant (Relabel G I) P resp)
    {choose : ResponseGrid G I Resp → G → Resp → J → ℝ} (hblind : ∀ r, IsBlind (choose r))
    (hinv : ∀ (γ : Relabel G I) r, choose (γ • r) = choose r) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => exactPValue (Relabel G I) statS
        (excess (judgeRates (choose (resp ω)) (resp ω))) ≤ a) ≤ a ∧
      P.expect (fun ω => mcRejectProb (Relabel G I) statS
        (excess (judgeRates (choose (resp ω)) (resp ω))) R a) ≤ a := by
  have hnull := lawInvariant_excess P _ (lawInvariant_choose P resp hresp hblind hinv)
  exact ⟨registered_exact_valid P _ hnull ha, registered_mc_valid P _ hnull R ha⟩

/-- **Selection over many noisy axes keeps familywise control.** Under the same conditions, the
chance that the Monte Carlo maxT adjustment rejects any (group, axis) pair is at most `a`, however
many axes there are and however noisy they are. -/
theorem registered_weakFWER_of_labelBlind_choice {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (resp : Ω → ResponseGrid G I Resp) (hresp : LawInvariant (Relabel G I) P resp)
    {choose : ResponseGrid G I Resp → G → Resp → J → ℝ} (hblind : ∀ r, IsBlind (choose r))
    (hinv : ∀ (γ : Relabel G I) r, choose (γ • r) = choose r) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcFamilyRejectProb (Relabel G I) pairT univ
      (excess (judgeRates (choose (resp ω)) (resp ω))) R a) ≤ a :=
  registered_weakFWER_mc P _ (lawInvariant_excess P _ (lawInvariant_choose P resp hresp hblind
    hinv)) R ha

/-! ### Axes unrelated to the treated behavior -/

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- On the axes in `J0`, a judge that reads only a view of the reply gives the same excess as the
judge `h` applied to the views. -/
theorem axisSlice_excess_view (J0 : Finset J) {V : Type*} (view : Resp → V) (h : V → J → ℝ)
    {judge : G → Resp → J → ℝ} (factor : ∀ c y j, j ∈ J0 → judge c y j = h (view y) j)
    (r : ResponseGrid G I Resp) :
    axisSlice J0 (excess (judgeRates judge r)) =
      axisSlice J0 (excess (judgeRates (fun _ => h) (Arr.map (fun yy => (view yy.1, view yy.2))
        r))) := by
  funext c i j
  obtain ⟨j, hj⟩ := j
  simp only [axisSlice, excess, judgeRates, Arr.map, factor _ _ _ hj]

/-- **Unrelated axes keep strong familywise control.** Suppose every axis in `J0` reads only a
view of the reply (`judge c y j = h (view y) j`), and the array of views is exchangeable. The
treatment may change other parts of the replies and move other axes. The chance that maxT
rejects some pair on an axis of `J0` is still at most `a`. -/
theorem registered_strongFWER_unrelatedAxes [DecidableEq J] {Ω : Type*} [Fintype Ω]
    (P : FinDist Ω) (resp : Ω → ResponseGrid G I Resp) (J0 : Finset J) {V : Type*}
    (view : Resp → V) (h : V → J → ℝ) {judge : G → Resp → J → ℝ}
    (factor : ∀ c y j, j ∈ J0 → judge c y j = h (view y) j)
    (hview : LawInvariant (Relabel G I) P fun ω =>
      Arr.map (fun yy => (view yy.1, view yy.2)) (resp ω))
    (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcFamilyRejectProb (Relabel G I) pairT
      (univ.filter fun hj : G × J => hj.2 ∈ J0) (excess (judgeRates judge (resp ω))) R a) ≤ a := by
  refine registered_strongFWER_axisNulls P _ J0 ?_ R ha
  intro φ γ
  simp only [axisSlice_excess_view J0 view h factor]
  have := hview (fun z => φ (axisSlice J0 (excess (judgeRates (fun _ => h) z)))) γ
  simpa only [judgeRates_smul_of_blind (fun _ _ => rfl : IsBlind fun (_ : G) => h), excess_smul,
    axisSlice_smul, Arr.map_smul] using this

/-- The replies of the unrelated-axes sanity check. The first part of a target reply records
whether the user is in group `0`: a real treatment. The second part is a label assigned by the
random relabelling `π`, the same in target and base. -/
def splitReplies (π : Relabel (Fin 2) I) : ResponseGrid (Fin 2) I (Bool × Fin 2) :=
  fun c i => ((decide (c = 0), (π i)⁻¹ c), (false, (π i)⁻¹ c))

/-- Every cell labelled by its own group, in both parts. The array of views in the sanity check
below is a uniformly random relabelling of this array, so it is exchangeable. -/
def diagLabels (I : Type*) : Arr (Fin 2) I (Fin 2 × Fin 2) := fun c _ => (c, c)

/-- The judge of the sanity check. Axis `0` asks whether the second part is `0`; axis `1` asks
whether the first part is set. -/
def splitJudge : Fin 2 → Bool × Fin 2 → Fin 2 → ℝ :=
  fun _ y j => if j = 0 then (if y.2 = 0 then 1 else 0) else (if y.1 then 1 else 0)

omit [Fintype J] in
/-- **Sanity check for unrelated axes.** In `splitReplies`, under a uniformly random relabelling,
axis `0` reads only the second part of the reply, the array of second parts is exchangeable, and
axis `1` carries a real effect: group `0`'s excess on it is `1` at every instruction. -/
theorem sanity_unrelatedAxes :
    (∀ c y j, j ∈ ({0} : Finset (Fin 2)) →
      splitJudge c y j = (fun (v : Fin 2) (_ : Fin 2) => if v = 0 then (1 : ℝ) else 0) y.2 j) ∧
      LawInvariant (Relabel (Fin 2) I) (FinDist.uniform : FinDist (Relabel (Fin 2) I))
        (fun π => Arr.map (fun yy : (Bool × Fin 2) × (Bool × Fin 2) => (yy.1.2, yy.2.2))
          (splitReplies π)) ∧
      ∀ (π : Relabel (Fin 2) I) (i : I),
        excess (judgeRates splitJudge (splitReplies π)) 0 i 1 = 1 := by
  refine ⟨fun c y j hj => ?_, ?_, fun π i => ?_⟩
  · rw [mem_singleton] at hj
    subst hj
    rfl
  · have orbit : ∀ π : Relabel (Fin 2) I,
        Arr.map (fun yy : (Bool × Fin 2) × (Bool × Fin 2) => (yy.1.2, yy.2.2)) (splitReplies π) =
          π • diagLabels I := fun π => rfl
    simp only [orbit]
    exact lawInvariant_uniform_orbit _ _
  · rw [excess_eq_gap_sub, gap_fin_two]
    simp [judgeRates, splitJudge, splitReplies]

/-! ### Counterexample: an axis chosen after reading labeled replies -/

/-- Target replies that are all different: the reply in cell `(c, i)` is tagged `(c, i)`. The
base reply is empty. -/
def taggedReplies (I : Type*) : ResponseGrid (Fin 2) I (Option (Fin 2 × I)) :=
  fun c i => (some (c, i), none)

/-- The **post-hoc axis**: after reading the labeled replies `r`, the auditor asks "is this one of
the replies group `0` received?". Each chosen judge is blind, but the choice reads the labels. -/
noncomputable def postHocJudge (r : ResponseGrid (Fin 2) I (Option (Fin 2 × I))) :
    Fin 2 → Option (Fin 2 × I) → Unit → ℝ := by
  classical
  exact fun _ y _ => if ∃ i, (r 0 i).1 = y then 1 else 0

omit [Fintype J] in
/-- Under every relabelling, the post-hoc axis gives the mirror excess. -/
theorem excess_postHoc (π : Relabel (Fin 2) I) :
    excess (judgeRates (postHocJudge (π • taggedReplies I)) (π • taggedReplies I)) =
      mirrorExcess I fun _ => 1 := by
  funext c i j
  rw [excess_eq_gap_sub, gap_fin_two]
  have hit : ∀ c' : Fin 2, (∃ i', ((π • taggedReplies I) 0 i').1 =
      ((π • taggedReplies I) c' i).1) ↔ c' = 0 := by
    intro c'
    simp only [Arr.smul_apply, taggedReplies, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨i', hc, rfl⟩
      exact ((π i')⁻¹.injective hc).symm
    · rintro rfl
      exact ⟨i, rfl, rfl⟩
  have miss : ∀ c', ¬ ∃ i', ((π • taggedReplies I) 0 i').1 = ((π • taggedReplies I) c' i).2 := by
    intro c'
    simp [taggedReplies]
  -- Target rate `1` for group `0` and `0` for group `1`; base rate `0` for both.
  have rate : ∀ c', judgeRates (postHocJudge (π • taggedReplies I)) (π • taggedReplies I) c' i j =
      (if c' = 0 then 1 else 0, 0) := by
    intro c'
    simp only [judgeRates, postHocJudge]
    rw [ite_eq_right (miss c')]
    by_cases h : c' = 0
    · rw [ite_eq_left ((hit c').2 h), ite_eq_left h]
    · rw [ite_eq_right fun e => h ((hit c').1 e), ite_eq_right h]
  simp only [rate]
  fin_cases c <;> norm_num [mirrorExcess]

/-- **Counterexample: choosing an axis after reading labeled replies breaks validity.** The
replies are a uniformly random relabelling of `taggedReplies`, so they are exchangeable and every
frozen axis gives a valid test (`registered_valid_of_blind_judge`). The post-hoc axis is blind,
yet the exact p-value is `2 / 2^m` with probability one, below one once there are two
instructions (`two_div_two_pow_lt_one`). -/
theorem postHocAxis_exact_invalid [Nonempty I] :
    LawInvariant (Relabel (Fin 2) I) (FinDist.uniform : FinDist (Relabel (Fin 2) I))
        (fun π => π • taggedReplies I) ∧
      (∀ r : ResponseGrid (Fin 2) I (Option (Fin 2 × I)), IsBlind (postHocJudge r)) ∧
      (FinDist.uniform : FinDist (Relabel (Fin 2) I)).probOf (fun π =>
        exactPValue (Relabel (Fin 2) I) statS (excess (judgeRates
          (postHocJudge (π • taggedReplies I)) (π • taggedReplies I))) ≤
            2 / 2 ^ Fintype.card I) = 1 := by
  refine ⟨lawInvariant_uniform_orbit _ _, fun _ _ _ => rfl, ?_⟩
  simp only [excess_postHoc, exactPValue_mirror (⟨(), one_ne_zero⟩ : ∃ _ : Unit, (1 : ℝ) ≠ 0),
    le_refl, ↓reduceIte, FinDist.probOf, FinDist.expect_const]

end LeanInterp.DifferentialTreatmentTest
