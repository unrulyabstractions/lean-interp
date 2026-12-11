import LeanInterp.BehaviorDynamics.Martingale

/-!
# Concave diversities of a martingale fall in expectation

The conditional expectation of a fixed score, taken along a text, is a martingale
(`PrefixFiltration.isMartingale_condExp`). A **diversity** measures how spread out a vector of
shares is, such as Shannon entropy or the Gini-Simpson index. Most diversities are concave. This
file proves the finite-tree conditional Jensen inequality: a concave function of a vector-valued
martingale is a supermartingale. So the expected diversity of what can still happen never rises
along the text.

Notation in docstrings. `E[f | F_t](y)` is `F.condExp P f t y`: the `P`-weighted mean of `f`
over the texts that share `y`'s prefix of length `t`. `H(q) = -∑ᵢ qᵢ ln qᵢ` is Shannon entropy,
`KL(a ‖ b) = ∑ᵢ aᵢ ln(aᵢ / bᵢ)` is `klDiv`, and `‖v‖² = ∑ᵢ vᵢ²`. A step at time `t` **forks**
when `M_{t+1}` differs from `M_t` on some text that shares the prefix of length `t`.

The four results of this file and `SupermartingaleDiversity.lean`:
1. a concave function of a vector martingale is a supermartingale (conditional Jensen);
2. Shannon entropy, Gini-Simpson and the binary deviance of the pull are supermartingales;
3. the expected fall per step is an expected squared step (Gini-Simpson) or an expected KL
   divergence (Shannon);
4. the expected fall at a step is zero exactly when the step does not fork.

* `IsSupermartingale F P X`: the process `X` is known at each time, and its conditional
  expectation one step ahead is at most its current value.
* `IsSupermartingale.expect_antitone`: the expected value of a supermartingale never rises.
* `IsMartingale.condExp_succ`: a martingale is the conditional expectation of its next value.
  `IsMartingale` is defined by orthogonal steps; this lemma turns it into the familiar form
  `E[M_{t+1} | F_t] = M_t`.
* `concave_isSupermartingale`: **conditional Jensen.** If every coordinate of `M` is a
  martingale, `M` stays in a convex set `C` and `φ` is concave on `C`, then `φ ∘ M` is a
  supermartingale.
* `condExp_sum_sq_step`, `condExp_sum_sq_step_eq_zero_iff`: the conditional expected squared
  step of a vector martingale is the rise of `∑ᵢ Mᵢ²`, and it is zero only when the process does
  not move.
* `condExp_shannonEntropy_step`, `shannon_fall_eq_zero_iff`: for a nonnegative vector
  martingale the conditional expected fall of Shannon entropy is the conditional expected KL
  divergence of the next value from the current one. It is zero only when the process does not
  move.

Standing hypothesis: `P` has full support (`hP : ∀ y, 0 < P y`). Every cell then has positive
mass, so conditional expectations are true averages. Everything is a finite sum.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real

variable {Ω S : Type*} [Fintype Ω]

/-! ### The algebra of conditional expectation -/

namespace PrefixFiltration

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ}

/-- A text lies in the cell of `y` at time `t` exactly when it shares `y`'s prefix of length
`t`. -/
theorem mem_cell {t : ℕ} {y z : Ω} : z ∈ F.cell t y ↔ F.pre t z = F.pre t y := by
  classical
  simp only [cell, mem_filter, mem_univ, true_and]

/-- Under full support every cell has positive mass: it contains the text that names it. -/
theorem cellMass_pos (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) : 0 < ∑ z ∈ F.cell t y, P z :=
  sum_pos (fun z _ => hP z) ⟨y, F.mem_cell_self t y⟩

/-- **Conditional expectation as a weighted average.** Each text of the cell gets the weight
`P z / P(cell)`. -/
theorem condExp_eq_sum_weight (P f : Ω → ℝ) (t : ℕ) (y : Ω) :
    F.condExp P f t y = ∑ z ∈ F.cell t y, P z / (∑ w ∈ F.cell t y, P w) * f z := by
  rw [condExp, sum_div]
  exact sum_congr rfl fun z _ => by ring

/-- Conditional expectation adds. -/
theorem condExp_add (P f g : Ω → ℝ) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => f z + g z) t y = F.condExp P f t y + F.condExp P g t y := by
  simp only [condExp, mul_add, sum_add_distrib, add_div]

/-- Conditional expectation subtracts. -/
theorem condExp_sub (P f g : Ω → ℝ) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => f z - g z) t y = F.condExp P f t y - F.condExp P g t y := by
  simp only [condExp, mul_sub, sum_sub_distrib, sub_div]

/-- Conditional expectation commutes with negation. -/
theorem condExp_neg (P f : Ω → ℝ) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => -f z) t y = -F.condExp P f t y := by
  simp only [condExp, mul_neg, sum_neg_distrib, neg_div]

/-- Conditional expectation commutes with a finite sum. -/
theorem condExp_sum {ι : Type*} (s : Finset ι) (P : Ω → ℝ) (f : ι → Ω → ℝ) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => ∑ i ∈ s, f i z) t y = ∑ i ∈ s, F.condExp P (f i) t y := by
  simp only [condExp, mul_sum, ← sum_div]
  congr 1
  exact sum_comm

/-- **Taking out what is known.** A factor known at time `t` comes out of the conditional
expectation given the prefix of length `t`. -/
theorem condExp_known_mul {g : Ω → ℝ} {t : ℕ} (hg : F.Known t g) (P f : Ω → ℝ) (y : Ω) :
    F.condExp P (fun z => g z * f z) t y = g y * F.condExp P f t y := by
  have hcell : ∀ z ∈ F.cell t y, P z * (g z * f z) = g y * (P z * f z) := fun z hz => by
    rw [hg z y (mem_cell.1 hz)]
    ring
  rw [condExp, sum_congr rfl hcell, ← mul_sum, mul_div_assoc, condExp]

/-- A constant factor comes out of the conditional expectation. -/
theorem condExp_const_mul (c : ℝ) (P f : Ω → ℝ) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => c * f z) t y = c * F.condExp P f t y :=
  condExp_known_mul (known_const t c) P f y

/-- **The law of total expectation.** At every time `t`, the `P`-weighted sum of a conditional
expectation is the `P`-weighted sum of the function itself. -/
theorem expect_condExp (hP : ∀ y, 0 ≤ P y) (f : Ω → ℝ) (t : ℕ) :
    ∑ y, P y * F.condExp P f t y = ∑ y, P y * f y := by
  simpa only [mul_one] using F.condExp_mul hP f (known_const t 1)

/-- **A nonnegative function has conditional expectation zero exactly when it vanishes on the
whole cell.** Under full support this is "the function is zero almost surely given the
prefix". -/
theorem condExp_eq_zero_iff (hP : ∀ y, 0 < P y) {f : Ω → ℝ} (hf : ∀ z, 0 ≤ f z) (t : ℕ)
    (y : Ω) : F.condExp P f t y = 0 ↔ ∀ z, F.pre t z = F.pre t y → f z = 0 := by
  rw [condExp, div_eq_zero_iff, or_iff_left (F.cellMass_pos hP t y).ne',
    sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hP z).le (hf z)]
  refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · exact (mul_eq_zero.1 (h z (mem_cell.2 hz))).resolve_left (hP z).ne'
  · rw [h z (mem_cell.1 hz), mul_zero]

end PrefixFiltration

open PrefixFiltration

variable {F : PrefixFiltration Ω S} {P : Ω → ℝ}

/-! ### Martingales are their own conditional expectations -/

/-- **A martingale predicts itself.** Under full support, the conditional expectation of the
next value of a martingale, given the prefix of length `t`, is its value at time `t`. We test
the martingale property against the indicator of the cell. -/
theorem IsMartingale.condExp_succ {M : ℕ → Ω → ℝ} (hM : IsMartingale F P M)
    (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) : F.condExp P (M (t + 1)) t y = M t y := by
  classical
  have hg := F.known_indicator (t := t) (fun z => F.pre t z = F.pre t y) fun a b h => by rw [h]
  have hstep := hM.step t _ hg
  have hcell : ∑ z, P z * (M (t + 1) z - M t z) * (if F.pre t z = F.pre t y then 1 else 0)
      = ∑ z ∈ F.cell t y, P z * (M (t + 1) z - M t z) := by
    rw [cell, sum_filter]
    exact sum_congr rfl fun z _ => by split_ifs <;> ring
  have hconst : ∀ z ∈ F.cell t y, M t z = M t y := fun z hz =>
    hM.adapted t z y (mem_cell.1 hz)
  have hnum : ∑ z ∈ F.cell t y, P z * M (t + 1) z = (∑ z ∈ F.cell t y, P z) * M t y := by
    rw [← sub_eq_zero, sum_mul, ← sum_sub_distrib, ← hstep, hcell]
    exact sum_congr rfl fun z hz => by rw [hconst z hz]; ring
  rw [condExp, hnum, mul_div_cancel_left₀ _ (F.cellMass_pos hP t y).ne']

/-- **The conditional expected squared step of a martingale** is the conditional expected rise
of its square: `E[(M_{t+1} - M_t)² | F_t] = E[M_{t+1}² | F_t] - M_t²`. -/
theorem IsMartingale.condExp_sq_step {M : ℕ → Ω → ℝ} (hM : IsMartingale F P M)
    (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => (M (t + 1) z - M t z) ^ 2) t y
      = F.condExp P (fun z => M (t + 1) z ^ 2) t y - M t y ^ 2 := by
  have hexpand : (fun z => (M (t + 1) z - M t z) ^ 2)
      = fun z => (M (t + 1) z ^ 2 - 2 * M t z * M (t + 1) z) + M t z ^ 2 :=
    funext fun z => by ring
  have hlin : F.Known t fun z => 2 * M t z := (known_const t 2).mul (hM.adapted t)
  have hsq : F.Known t fun z => M t z ^ 2 := fun a b h => by simp only [hM.adapted t a b h]
  rw [hexpand, condExp_add, condExp_sub, condExp_known_mul hlin, hM.condExp_succ hP,
    condExp_of_known hP hsq]
  ring

/-! ### Supermartingales -/

/-- **A supermartingale on a prefix filtration.** `X t` is known at time `t`, and its
conditional expectation one step ahead is at most its current value: on average it can only
fall. -/
structure IsSupermartingale (F : PrefixFiltration Ω S) (P : Ω → ℝ) (X : ℕ → Ω → ℝ) : Prop where
  /-- The value at time `t` depends only on the prefix of length `t`. -/
  adapted : ∀ t, F.Known t (X t)
  /-- The expected next value, given the prefix of length `t`, is at most the current value. -/
  condExp_le : ∀ t y, F.condExp P (X (t + 1)) t y ≤ X t y

namespace IsSupermartingale

variable {X : ℕ → Ω → ℝ}

/-- **The integrated form.** Against every nonnegative weight `g` known at time `t`, the next
value of a supermartingale has a smaller `P`-weighted sum than the current one. -/
theorem sum_mul_le (hX : IsSupermartingale F P X) (hP : ∀ y, 0 ≤ P y) {t : ℕ} {g : Ω → ℝ}
    (hg : F.Known t g) (hg0 : ∀ y, 0 ≤ g y) :
    ∑ y, P y * X (t + 1) y * g y ≤ ∑ y, P y * X t y * g y := by
  rw [← F.condExp_mul hP (X (t + 1)) hg]
  exact sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hX.condExp_le t y) (hP y)) (hg0 y)

/-- One step of a supermartingale lowers its expectation. -/
theorem expect_succ_le (hX : IsSupermartingale F P X) (hP : ∀ y, 0 ≤ P y) (t : ℕ) :
    ∑ y, P y * X (t + 1) y ≤ ∑ y, P y * X t y := by
  simpa only [mul_one] using hX.sum_mul_le hP (known_const t 1) fun _ => zero_le_one

/-- **The expectation of a supermartingale never rises.** -/
theorem expect_antitone (hX : IsSupermartingale F P X) (hP : ∀ y, 0 ≤ P y) :
    Antitone fun t => ∑ y, P y * X t y :=
  antitone_nat_of_succ_le fun t => hX.expect_succ_le hP t

end IsSupermartingale

/-! ### Result 1: conditional Jensen on a finite tree -/

section Jensen

variable {ι : Type*} {M : ℕ → Ω → ι → ℝ}

/-- A vector process whose every coordinate is a martingale is known at time `t` as a vector:
each coordinate is known at time `t`. -/
theorem vector_eq_of_pre_eq (hM : ∀ i, IsMartingale F P fun t y => M t y i) {t : ℕ} {y z : Ω}
    (h : F.pre t y = F.pre t z) : M t y = M t z :=
  funext fun i => (hM i).adapted t y z h

/-- **A vector martingale predicts itself.** The weights `P z / P(cell)` average `M_{t+1}` over
the cell of `y` to `M_t y`. -/
theorem weighted_mean_succ (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) :
    ∑ z ∈ F.cell t y, (P z / ∑ w ∈ F.cell t y, P w) • M (t + 1) z = M t y := by
  funext i
  have hi := (hM i).condExp_succ hP t y
  rw [condExp_eq_sum_weight] at hi
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi

/-- **Result 1: a concave function of a vector martingale is a supermartingale** (conditional
Jensen on a finite tree). Every coordinate of `M` is a martingale.
`M` takes values in a set `C`, and `φ` is concave on `C` (Mathlib's `ConcaveOn` includes that `C`
is convex). Then `E[φ(M_{t+1}) | F_t] ≤ φ(M_t)`. The conditional expectation is a weighted
average over the cell, and Mathlib's `ConcaveOn.le_map_sum` is Jensen for weighted averages. -/
theorem concave_isSupermartingale (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) {C : Set (ι → ℝ)} {φ : (ι → ℝ) → ℝ} (hφ : ConcaveOn ℝ C φ)
    (hC : ∀ t y, M t y ∈ C) : IsSupermartingale F P fun t y => φ (M t y) where
  adapted t y z h := by
    simp only [vector_eq_of_pre_eq hM h]
  condExp_le t y := by
    have hD := F.cellMass_pos hP t y
    have hw0 : ∀ z ∈ F.cell t y, 0 ≤ P z / ∑ w ∈ F.cell t y, P w := fun z _ =>
      div_nonneg (hP z).le hD.le
    have hw1 : ∑ z ∈ F.cell t y, P z / ∑ w ∈ F.cell t y, P w = 1 := by
      rw [← sum_div, div_self hD.ne']
    have hjensen := hφ.le_map_sum hw0 hw1 fun z _ => hC (t + 1) z
    rw [weighted_mean_succ hM hP t y] at hjensen
    rw [condExp_eq_sum_weight]
    simpa only [smul_eq_mul] using hjensen

end Jensen

/-! ### The squared step of a vector martingale -/

section SquaredStep

variable {ι : Type*} [Fintype ι] {M : ℕ → Ω → ι → ℝ}

/-- **The conditional expected squared step of a vector martingale** is the conditional
expected rise of `∑ᵢ Mᵢ²`: `E[‖M_{t+1} - M_t‖² | F_t] = E[‖M_{t+1}‖² | F_t] - ‖M_t‖²`. -/
theorem condExp_sum_sq_step (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => ∑ i, (M (t + 1) z i - M t z i) ^ 2) t y
      = F.condExp P (fun z => ∑ i, M (t + 1) z i ^ 2) t y - ∑ i, M t y i ^ 2 := by
  rw [condExp_sum, condExp_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (hM i).condExp_sq_step hP t y

/-- **No expected squared step means no step.** The conditional expected squared step at time
`t` is zero exactly when `M_{t+1} = M_t` on every text that shares the prefix: under full
support, almost surely given `F_t`. This is a step with no forking. -/
theorem condExp_sum_sq_step_eq_zero_iff (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => ∑ i, (M (t + 1) z i - M t z i) ^ 2) t y = 0
      ↔ ∀ z, F.pre t z = F.pre t y → M (t + 1) z = M t z := by
  rw [condExp_eq_zero_iff hP fun z => sum_nonneg fun i _ => sq_nonneg _]
  refine forall_congr' fun z => imp_congr_right fun _ => ?_
  rw [sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _, funext_iff]
  simp only [mem_univ, true_implies, pow_eq_zero_iff two_ne_zero, sub_eq_zero]

end SquaredStep

/-! ### Result 3 for Shannon entropy: the fall is a KL divergence -/

section Shannon

/-- **The KL term** `a ln(a / b) - a + b` of one coordinate. It is `b klFun(a / b)` when
`b > 0`. Summed over coordinates, `∑ᵢ klTerm aᵢ bᵢ = klDiv a b - ∑ᵢ aᵢ + ∑ᵢ bᵢ`. -/
noncomputable def klTerm (a b : ℝ) : ℝ := a * log (a / b) - a + b

/-- **The KL term is nonnegative, and zero only at `a = b`**, for `a, b ≥ 0` with `a = 0`
whenever `b = 0`. For `b > 0` this is Mathlib's `klFun_nonneg` and `klFun_eq_zero_iff`. -/
theorem klTerm_nonneg_and_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : b = 0 → a = 0) : 0 ≤ klTerm a b ∧ (klTerm a b = 0 ↔ a = b) := by
  rcases hb.eq_or_lt with hb0 | hbpos
  · have ha0 := hab hb0.symm
    simp only [klTerm, ha0, ← hb0, zero_mul, sub_zero, add_zero, le_refl, true_and]
  · have hratio : 0 ≤ a / b := div_nonneg ha hbpos.le
    have hform : klTerm a b = b * InformationTheory.klFun (a / b) := by
      rw [mul_klFun_div hbpos.ne', klTerm]
      ring
    refine ⟨hform ▸ mul_nonneg hbpos.le (InformationTheory.klFun_nonneg hratio), ?_⟩
    rw [hform, mul_eq_zero, or_iff_right hbpos.ne', InformationTheory.klFun_eq_zero_iff hratio,
      div_eq_one_iff_eq hbpos.ne']

variable {ι : Type*} [Fintype ι] {M : ℕ → Ω → ι → ℝ}

/-- **A nonnegative martingale stays at zero.** If a coordinate is zero at time `t`, it is zero
at time `t + 1`: its next values average to zero and none is negative. So `ln(M_{t+1} / M_t)`
is never needed where `M_t = 0`. -/
theorem succ_eq_zero_of_eq_zero {X : ℕ → Ω → ℝ} (hX : IsMartingale F P X) (hP : ∀ y, 0 < P y)
    (hX0 : ∀ t y, 0 ≤ X t y) {t : ℕ} {y : Ω} (h : X t y = 0) : X (t + 1) y = 0 := by
  have hc : F.condExp P (X (t + 1)) t y = 0 := (hX.condExp_succ hP t y).trans h
  exact (condExp_eq_zero_iff hP (hX0 (t + 1)) t y).1 hc y rfl

/-- One coordinate of the KL divergence, split into a nonnegative part `klTerm a b` and the
difference `a - b`, whose conditional mean is zero for a martingale:
`a ln(a / b) = klTerm a b + (a - b)`. -/
theorem mul_log_div_eq_klTerm (a b : ℝ) : a * log (a / b) = klTerm a b + (a - b) := by
  rw [klTerm]
  ring

/-- **One coordinate of the Shannon step.** For a nonnegative martingale `X`, the conditional
expectation of `X_{t+1} ln(X_{t+1} / X_t)` is the conditional expected fall of `negMulLog`. -/
theorem condExp_mul_log_div_step {X : ℕ → Ω → ℝ} (hX : IsMartingale F P X) (hP : ∀ y, 0 < P y)
    (hX0 : ∀ t y, 0 ≤ X t y) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => X (t + 1) z * log (X (t + 1) z / X t z)) t y
      = negMulLog (X t y) - F.condExp P (fun z => negMulLog (X (t + 1) z)) t y := by
  have hsplit : (fun z => X (t + 1) z * log (X (t + 1) z / X t z))
      = fun z => -(negMulLog (X (t + 1) z) + log (X t z) * X (t + 1) z) := by
    funext z
    by_cases ha : X (t + 1) z = 0
    · simp only [ha, zero_mul, negMulLog_zero, mul_zero, add_zero, neg_zero]
    · have hb : X t z ≠ 0 := fun hb => ha (succ_eq_zero_of_eq_zero hX hP hX0 hb)
      rw [log_div ha hb, negMulLog]
      ring
  have hlog : F.Known t fun z => log (X t z) := fun a b h => by simp only [hX.adapted t a b h]
  rw [hsplit, condExp_neg, condExp_add, condExp_known_mul hlog, hX.condExp_succ hP, negMulLog]
  ring

/-- **Result 3, Shannon form: the expected fall of entropy is the expected KL divergence.** For
a vector martingale with nonnegative coordinates and full support,
`E[H(M_{t+1}) | F_t] = H(M_t) - E[KL(M_{t+1} ‖ M_t) | F_t]`. No normalization is needed. For
vectors that do not sum to `1`, `klDiv` can be negative pointwise. Its conditional expectation
here is nonnegative by `condExp_klDiv_eq_klTerm` and `klTerm_nonneg_and_eq_zero_iff`. -/
theorem condExp_shannonEntropy_step (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (hM0 : ∀ t y i, 0 ≤ M t y i) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => shannonEntropy (M (t + 1) z)) t y
      = shannonEntropy (M t y) - F.condExp P (fun z => klDiv (M (t + 1) z) (M t z)) t y := by
  simp only [shannonEntropy, klDiv]
  rw [condExp_sum, condExp_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [condExp_mul_log_div_step (hM i) hP (fun t y => hM0 t y i)]
  ring

/-- The conditional expected KL divergence of the next value from the current one is the
conditional expectation of the summed KL terms: the mass differences average to zero. -/
theorem condExp_klDiv_eq_klTerm (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => klDiv (M (t + 1) z) (M t z)) t y
      = F.condExp P (fun z => ∑ i, klTerm (M (t + 1) z i) (M t z i)) t y := by
  simp only [klDiv, mul_log_div_eq_klTerm, sum_add_distrib]
  rw [condExp_add, condExp_sum _ _ fun i z => M (t + 1) z i - M t z i]
  have hzero : ∀ i, F.condExp P (fun z => M (t + 1) z i - M t z i) t y = 0 := fun i => by
    rw [condExp_sub, (hM i).condExp_succ hP, condExp_of_known hP ((hM i).adapted t), sub_self]
  simp only [hzero, sum_const_zero, add_zero]

/-- **Result 4, Shannon form: no expected fall of entropy means no step.** For a nonnegative
vector martingale under full support, the conditional expected fall of Shannon entropy at time
`t` is zero exactly when `M_{t+1} = M_t` on every text that shares the prefix. -/
theorem shannon_fall_eq_zero_iff (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (hM0 : ∀ t y i, 0 ≤ M t y i) (t : ℕ) (y : Ω) :
    shannonEntropy (M t y) - F.condExp P (fun z => shannonEntropy (M (t + 1) z)) t y = 0
      ↔ ∀ z, F.pre t z = F.pre t y → M (t + 1) z = M t z := by
  have hac : ∀ z i, M t z i = 0 → M (t + 1) z i = 0 := fun z i h =>
    succ_eq_zero_of_eq_zero (hM i) hP (fun t y => hM0 t y i) h
  have hterm := fun z i =>
    klTerm_nonneg_and_eq_zero_iff (hM0 (t + 1) z i) (hM0 t z i) (hac z i)
  rw [condExp_shannonEntropy_step hM hP hM0, sub_sub_cancel, condExp_klDiv_eq_klTerm hM hP,
    condExp_eq_zero_iff hP fun z => sum_nonneg fun i _ => (hterm z i).1]
  refine forall_congr' fun z => imp_congr_right fun _ => ?_
  rw [sum_eq_zero_iff_of_nonneg fun i _ => (hterm z i).1, funext_iff]
  simp only [mem_univ, true_implies, fun i => (hterm z i).2]

/-- **Result 3, Shannon form, unconditional.** Summed over texts, the expected fall of Shannon
entropy at step `t` is the expected KL divergence of the next value from the current one:
`E[H(M_t)] - E[H(M_{t+1})] = E[KL(M_{t+1} ‖ M_t)]`. -/
theorem expected_shannon_fall (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (hM0 : ∀ t y i, 0 ≤ M t y i) (t : ℕ) :
    ∑ y, P y * shannonEntropy (M t y) - ∑ y, P y * shannonEntropy (M (t + 1) y)
      = ∑ y, P y * klDiv (M (t + 1) y) (M t y) := by
  have hP0 : ∀ y, 0 ≤ P y := fun y => (hP y).le
  rw [← expect_condExp (F := F) hP0 (fun z => shannonEntropy (M (t + 1) z)) t,
    ← expect_condExp (F := F) hP0 (fun z => klDiv (M (t + 1) z) (M t z)) t, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [condExp_shannonEntropy_step hM hP hM0]
  ring

end Shannon

end LeanInterp.BehaviorDynamics
