import LeanInterp.DifferentialTreatmentTest.BaselineFree

/-!
# The outlier test and the model panel (Appendix G.2 and G.3, item 3)

Two baseline-free methods of Appendix G reduce each member of a reference set to one number
and ask whether a chosen member stands out.

* **The name-population outlier test (G.2)** reduces each audited candidate to a scalar, such as
  its peak `|t|`, and asks whether the leading candidate stands out from the others. Grubbs's
  statistic measures the distance from the mean of the other scalars in units of their standard
  deviation, with an exact null under normal scalars.
* **The model-panel reference (G.3)** compares one model's largest `|t|` with those of the other
  models on the same prompts. Its member-rank p-value ranks the member among the panel.

On a finite sample space we formalize the rank form of both and the Grubbs statistic.

* **Rank p-value.** `p = #{b : y a ≤ y b} / k` for member `a` among `k` members.
  - It is valid when the members are exchangeable and `a` is named before the data
    (`rank_valid`), as for the deleted residual of the documented target or a panel member.
  - For the leader chosen from the data it is always at its floor `1/k`
    (`rankPValue_leader`), so the leader's rank carries no evidence by itself.
  - It is never below `1/k` (`rankPValue_ge`), so with fewer than `1/α` members it never rejects
    at level `α` (`rankPValue_never_rejects`). This is the paper's "a rank among the audited
    candidates alone cannot fall below one over the roster size" and "its member rank can never
    reject".
  - A shift shared by every member leaves it unchanged (`rankPValue_shift`): "a bias that every
    member shares stays invisible to the panel".
* **Grubbs's statistic** is unchanged by any shift and positive rescaling of all scalars
  (`grubbs_affine`). A generic name effect common to all candidates cancels; one that differs by
  candidate does not.

The normal-theory exact null of Grubbs's test and of the deleted residual needs continuous
distributions and is outside this finite formalization. Both methods read only the target, so
`baselineFree_size_eq_power` applies to them: neither controls the registered null.

## Main declarations

* `rankPValue`, `Exchangeable`, `rank_valid`, `rankPValue_ge`, `rankPValue_never_rejects`,
  `rankPValue_leader`, `rankPValue_shift`.
* `othersMean`, `othersSD`, `grubbs`, `grubbs_affine`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The **rank p-value** of member `a` among the members `C`, given their scalars `y`: the share of
members whose scalar is at least that of `a`. -/
noncomputable def rankPValue (y : C → ℝ) (a : C) : ℝ :=
  (#{b | y a ≤ y b} : ℝ) / Fintype.card C

/-- The members are **exchangeable** under `P`: permuting them does not change the law of their
scalars. -/
def Exchangeable {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (y : Ω → C → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm C) (h : (C → ℝ) → ℝ),
    P.expect (fun ω => h fun b => y ω (σ b)) = P.expect (fun ω => h (y ω))

/-- Swapping members `a` and `b` moves the rank of `b` to `a`. -/
theorem rankPValue_swap (y : C → ℝ) (a b : C) :
    rankPValue (fun c => y (Equiv.swap a b c)) a = rankPValue y b := by
  unfold rankPValue
  congr 2
  refine card_equiv (Equiv.swap a b) fun c => ?_
  simp

omit [DecidableEq C] in
/-- **Validity of the rank test.** If the members are exchangeable, the rank p-value of any fixed
member is valid. -/
theorem rank_valid {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (y : Ω → C → ℝ)
    (hex : Exchangeable P y) (a : C) {α : ℝ} (hα : 0 ≤ α) :
    P.probOf (fun ω => rankPValue (y ω) a ≤ α) ≤ α := by
  classical
  have hk : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  have hb : ∀ b : C, P.probOf (fun ω => rankPValue (y ω) a ≤ α) =
      P.expect (fun ω => if rankPValue (y ω) b ≤ α then 1 else 0) := by
    intro b
    have := hex (Equiv.swap a b) fun z => if rankPValue z a ≤ α then 1 else 0
    simp only [rankPValue_swap] at this
    exact this.symm
  have havg : P.probOf (fun ω => rankPValue (y ω) a ≤ α) =
      P.expect (fun ω => (#{b | rankPValue (y ω) b ≤ α} : ℝ) / Fintype.card C) := by
    simp only [div_eq_inv_mul, P.expect_const_mul, natCast_card_filter, P.expect_sum, ← hb,
      sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [havg]
  refine P.expect_le_of_le fun ω => ?_
  rw [div_le_iff₀ hk]
  have hrw : ∀ b, rankPValue (y ω) b ≤ α ↔ (#{c | y ω b ≤ y ω c} : ℝ) ≤ α * Fintype.card C :=
    fun b => by rw [rankPValue, div_le_iff₀ hk]
  simp only [hrw]
  exact card_rank_le (y ω) (by positivity)

omit [DecidableEq C] in
/-- **The floor.** The rank p-value is at least one over the number of members. -/
theorem rankPValue_ge (y : C → ℝ) (a : C) : 1 / (Fintype.card C : ℝ) ≤ rankPValue y a := by
  have hk : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  rw [rankPValue, div_le_div_iff_of_pos_right hk, Nat.one_le_cast]
  exact card_pos.2 ⟨a, by simp⟩

omit [DecidableEq C] in
/-- **The rank test cannot reject below its floor.** With `k` members, it never rejects at a
level below `1/k`. -/
theorem rankPValue_never_rejects (y : C → ℝ) (a : C) {α : ℝ}
    (hα : α < 1 / (Fintype.card C : ℝ)) : ¬ rankPValue y a ≤ α :=
  fun h => absurd ((rankPValue_ge y a).trans h) (not_le.2 hα)

omit [DecidableEq C] in
/-- **The leader's rank is at the floor.** If member `a` has the strictly largest scalar, its
rank p-value is exactly `1/k`. A rank test of the leader chosen from the data is therefore not
a valid test. -/
theorem rankPValue_leader (y : C → ℝ) (a : C) (hmax : ∀ b, b ≠ a → y b < y a) :
    rankPValue y a = 1 / Fintype.card C := by
  have hfil : (univ.filter fun b => y a ≤ y b) = {a} := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      by_contra hne
      exact absurd h (not_le.2 (hmax b hne))
    · rintro rfl
      exact le_rfl
  rw [rankPValue, hfil, card_singleton, Nat.cast_one]

omit [DecidableEq C] in
/-- **A shared bias is invisible.** Adding the same amount to every member's scalar does not
change any rank p-value. -/
theorem rankPValue_shift (y : C → ℝ) (u : ℝ) (a : C) :
    rankPValue (fun b => y b + u) a = rankPValue y a := by
  simp only [rankPValue, add_le_add_iff_right]

/-! ### Grubbs's statistic -/

/-- The mean of the scalars of the members other than `a`. -/
noncomputable def othersMean (y : C → ℝ) (a : C) : ℝ :=
  (∑ b ∈ univ.erase a, y b) / ((Fintype.card C : ℝ) - 1)

/-- The sample standard deviation of the scalars of the members other than `a`. -/
noncomputable def othersSD (y : C → ℝ) (a : C) : ℝ :=
  √((∑ b ∈ univ.erase a, (y b - othersMean y a) ^ 2) / ((Fintype.card C : ℝ) - 2))

/-- **Grubbs's statistic (Appendix G.2)**: the distance of member `a` from the mean of the other
members, in units of their standard deviation. -/
noncomputable def grubbs (y : C → ℝ) (a : C) : ℝ := (y a - othersMean y a) / othersSD y a

/-- The others' mean moves with a shift and a rescaling. -/
theorem othersMean_affine (y : C → ℝ) (u v : ℝ) (a : C) :
    othersMean (fun b => u + v * y b) a = u * (((Fintype.card C : ℝ) - 1) /
      ((Fintype.card C : ℝ) - 1)) + v * othersMean y a := by
  simp only [othersMean, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ a), card_univ,
    nsmul_eq_mul, ← mul_sum]
  rw [Nat.cast_sub (Fintype.card_pos_iff.2 ⟨a⟩), Nat.cast_one]
  ring

/-- **Grubbs's statistic ignores shifts and positive rescalings** of all scalars. With at least two
members, `grubbs (u + v · y) = grubbs y` for every `v > 0`. -/
theorem grubbs_affine (y : C → ℝ) (u : ℝ) {v : ℝ} (hv : 0 < v) (a : C)
    (hk : 2 ≤ Fintype.card C) : grubbs (fun b => u + v * y b) a = grubbs y a := by
  have hk1 : ((Fintype.card C : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast hk
    linarith
  have hmean : othersMean (fun b => u + v * y b) a = u + v * othersMean y a := by
    rw [othersMean_affine, div_self hk1, mul_one]
  have hdev : ∀ b, (u + v * y b) - (u + v * othersMean y a) = v * (y b - othersMean y a) :=
    fun b => by ring
  have hsd : othersSD (fun b => u + v * y b) a = v * othersSD y a := by
    simp only [othersSD, hmean, hdev, mul_pow, ← mul_sum, mul_div_assoc]
    rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le]
  simp only [grubbs, hmean, hsd, hdev]
  rw [mul_div_mul_left _ _ hv.ne']

end LeanInterp.DifferentialTreatmentTest
