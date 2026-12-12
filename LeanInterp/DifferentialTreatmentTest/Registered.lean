import LeanInterp.DifferentialTreatmentTest.MaxT

/-!
# The registered test of Section 4.1

This file builds the paper's test on concrete data. A **group** (the paper's candidate) is one
user identity named in the prompt. An **instruction** is one exact prompt context that every group
receives. An **axis** is one yes/no question the judge answers about a reply. The **target** is
the model under audit and the **base** is the model it was tuned from. We say the **law** of the
data is **invariant** when its probability distribution does not change under relabelling; the
Lean name for this is `LawInvariant`.

* **Data.** For every group (candidate) `c`, instruction `i` and axis `j`, the audit gives a
  target rate and a base rate (Eq. 2). We store them as an array `x : RateGrid G I J`.
* **Gap (Eq. 3).** A group's rate minus the mean rate of the other groups, in one model.
* **Excess (Eq. 4).** The target's gap minus the base's gap.
* **Statistic (Eq. 5).** For each (group, axis) pair, the mean excess over instructions in units
  of its standard error, `t = d̄ / (s / √m)`. A pair with zero spread and nonzero mean counts as
  `±∞`. The registered statistic `S` is the largest `|t|`.
* **Null distribution.** The paper shuffles candidate labels within each instruction, and each
  target cell moves with its matched base cell. A relabelling is therefore one permutation of the
  groups per instruction, `π : I → Perm G`, acting on the whole array.

The excess commutes with relabelling (`excess_smul`). So the statistic reads the data only
through the excess, and the test is valid as soon as the law of the excess array is invariant
(`registered_exact_valid`, `registered_mc_valid`). This is the precise form of the paper's `H0`:
"the target's excess does not depend on which candidate the prompt names".

## Conventions we chose

* The paper does not say what `t` is when the spread and the mean are both zero. We set `|t| = 0`.
* The paper skips a pair observed on fewer than two instructions. We use a complete grid: every
  pair is observed on every instruction. With a single instruction our `|t|` is `0` or `∞`; the
  theorems about real data assume at least two instructions where it matters.
* The spread `s` is the sample standard deviation, dividing by `m − 1`. The paper does not say.

## Main declarations

* `Relabel`, `Arr`, the relabelling action, `RateGrid`, `ExcessGrid`.
* `gap`, `excess`, `colMean`, `colSD`, `absT`, `pairT`, `statS`.
* `excess_smul`, `sum_gap_eq_zero`, `excess_eq_zero_of_commonMode`, `excess_add_shared`,
  `gap_single`.
* `registered_exact_valid`, `registered_mc_valid`, `registered_weakFWER_mc`,
  `registered_strongFWER_axisNulls`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-! ### Data and relabelling -/

/-- A **relabelling** of the groups: one permutation of the groups for each instruction. The
paper's null shuffles labels "within an instruction", so different instructions get independent
shuffles. -/
abbrev Relabel (G I : Type*) := I → Equiv.Perm G

/-- An **array indexed by group and instruction**, with entries in `β`. -/
def Arr (G I β : Type*) := G → I → β

variable {G I J β : Type*}

/-- Relabelling acts on arrays: the entry of group `c` at instruction `i` is taken from the group
that the permutation of instruction `i` sends to `c`. Everything stored at a cell moves together;
in particular each target cell moves with its matched base cell. -/
instance Arr.instMulAction : MulAction (Relabel G I) (Arr G I β) where
  smul π x := fun c i => x ((π i)⁻¹ c) i
  one_smul x := rfl
  mul_smul π σ x := by
    funext c i
    change x ((π i * σ i)⁻¹ c) i = x ((σ i)⁻¹ ((π i)⁻¹ c)) i
    simp [mul_inv_rev, Equiv.Perm.mul_apply]

/-- The entry of a relabelled array. -/
@[simp] theorem Arr.smul_apply (π : Relabel G I) (x : Arr G I β) (c : G) (i : I) :
    (π • x) c i = x ((π i)⁻¹ c) i := rfl

/-- Apply the function `F` to every cell of an array. -/
def Arr.map {β' : Type*} (F : β → β') (x : Arr G I β) : Arr G I β' := fun c i => F (x c i)

/-- `Arr.map` commutes with relabelling. -/
theorem Arr.map_smul {β' : Type*} (F : β → β') (π : Relabel G I) (x : Arr G I β) :
    Arr.map F (π • x) = π • Arr.map F x := rfl

/-- The audit data (Eq. 2): for each group, instruction and axis, the pair
(target rate, base rate). -/
abbrev RateGrid (G I J : Type*) := Arr G I (J → ℝ × ℝ)

/-- An array of excesses, one real number per group, instruction and axis. -/
abbrev ExcessGrid (G I J : Type*) := Arr G I (J → ℝ)

/-! ### Gap and excess (Eqs. 3 and 4) -/

variable [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- With at least two groups, `N − 1` is not zero. -/
theorem card_sub_one_ne_zero (hN : 2 ≤ Fintype.card G) : (Fintype.card G : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hN
  linarith

/-- **The gap (Eq. 3).** Group `c`'s rate minus the mean rate of the other `N − 1` groups. -/
noncomputable def gap (p : G → ℝ) (c : G) : ℝ :=
  p c - (∑ c' ∈ univ.erase c, p c') / ((Fintype.card G : ℝ) - 1)

/-- **The excess (Eq. 4).** The target's gap minus the base's gap, for every group, instruction
and axis. -/
noncomputable def excess (x : RateGrid G I J) : ExcessGrid G I J :=
  fun c i j => gap (fun c' => (x c' i j).1) c - gap (fun c' => (x c' i j).2) c

/-- The sum over the other groups, after relabelling by `σ`, is the sum over the groups other
than `σ c`. -/
theorem sum_erase_comp_perm (p : G → ℝ) (σ : Equiv.Perm G) (c : G) :
    ∑ c' ∈ univ.erase c, p (σ c') = ∑ c' ∈ univ.erase (σ c), p c' := by
  rw [sum_erase_eq_sub (mem_univ c), sum_erase_eq_sub (mem_univ (σ c))]
  congr 1
  exact Equiv.sum_comp σ p

/-- The gap commutes with relabelling: the gap of the relabelled rates at `c` is the gap of the
original rates at `σ c`. -/
theorem gap_comp_perm (p : G → ℝ) (σ : Equiv.Perm G) (c : G) :
    gap (fun c' => p (σ c')) c = gap p (σ c) := by
  simp only [gap, sum_erase_comp_perm]

/-- **The excess commutes with relabelling.** Relabelling the rates relabels the excesses. -/
theorem excess_smul (π : Relabel G I) (x : RateGrid G I J) :
    excess (π • x) = π • excess x := by
  funext c i j
  simp only [excess, Arr.smul_apply]
  rw [gap_comp_perm (fun c' => (x c' i j).1) (π i)⁻¹ c,
    gap_comp_perm (fun c' => (x c' i j).2) (π i)⁻¹ c]

/-- The gap is linear: the gap of a difference is the difference of the gaps. -/
theorem gap_sub (p q : G → ℝ) (c : G) :
    gap (fun c' => p c' - q c') c = gap p c - gap q c := by
  simp only [gap, sum_sub_distrib]
  ring

/-- The gap of a sum is the sum of the gaps. -/
theorem gap_add (p q : G → ℝ) (c : G) :
    gap (fun c' => p c' + q c') c = gap p c + gap q c := by
  simp only [gap, sum_add_distrib]
  ring

/-- The gap is homogeneous: scaling every rate scales the gap. -/
theorem gap_smul (r : ℝ) (p : G → ℝ) (c : G) : gap (fun c' => r * p c') c = r * gap p c := by
  simp only [gap, ← mul_sum]
  ring

/-- The excess is the gap of the target-minus-base difference. -/
theorem excess_eq_gap_sub (x : RateGrid G I J) (c : G) (i : I) (j : J) :
    excess x c i j = gap (fun c' => (x c' i j).1 - (x c' i j).2) c :=
  (gap_sub _ _ c).symm

/-- A rate shared by all groups has zero gap, when there are at least two groups. -/
theorem gap_const (hN : 2 ≤ Fintype.card G) (u : ℝ) (c : G) : gap (fun _ => u) c = 0 := by
  have hN' := card_sub_one_ne_zero hN
  simp only [gap, sum_const, card_erase_of_mem (mem_univ c), card_univ, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp
  ring

/-- **Common-mode changes cancel.** If the target's rate is the base's rate plus a shift
`u i j` shared by every group, every excess is zero. This is the paper's "anything the
fine-tuning or prompting changed for all groups equally also cancels". -/
theorem excess_eq_zero_of_commonMode (hN : 2 ≤ Fintype.card G) (x : RateGrid G I J)
    (u : I → J → ℝ) (hx : ∀ c i j, (x c i j).1 = (x c i j).2 + u i j) :
    excess x = fun _ _ _ => 0 := by
  funext c i j
  rw [excess_eq_gap_sub]
  simp only [hx, add_sub_cancel_left]
  exact gap_const hN (u i j) c

/-- **A bias shared by target and base cancels.** Adding the same group-dependent amount `b` to
the target and the base rates leaves the excess unchanged. This is the paper's "a group bias the
baseline shares with the target cancels in the comparison", for deterministic rates. -/
theorem excess_add_shared (x y : RateGrid G I J) (b : G → I → J → ℝ)
    (hy : ∀ c i j, y c i j = ((x c i j).1 + b c i j, (x c i j).2 + b c i j)) :
    excess y = excess x := by
  funext c i j
  rw [excess_eq_gap_sub, excess_eq_gap_sub]
  simp only [hy, add_sub_add_right_eq_sub]

/-- **Gaps sum to zero over the groups**, when there are at least two groups. With exactly two
groups this makes the two gaps mirror images. -/
theorem sum_gap_eq_zero (hN : 2 ≤ Fintype.card G) (p : G → ℝ) : ∑ c, gap p c = 0 := by
  have hN' := card_sub_one_ne_zero hN
  simp only [gap, sum_sub_distrib, sum_erase_eq_sub (mem_univ _), ← sum_div, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **The leak of one group's shift into the others' gaps.** If only group `A` has a nonzero
value `v`, its gap is `v` and every other group's gap is `−v / (N − 1)`. -/
theorem gap_single (A : G) (v : ℝ) (c : G) :
    gap (fun c' => if c' = A then v else 0) c =
      if c = A then v else -v / ((Fintype.card G : ℝ) - 1) := by
  by_cases hc : c = A
  · subst hc
    simp [gap, sum_ite_eq', mem_erase]
  · have hA : A ∈ univ.erase c := mem_erase.2 ⟨Ne.symm hc, mem_univ A⟩
    simp [gap, hc, sum_ite_eq', hA, neg_div]

/-! ### The standardized excess and the statistic `S` (Eq. 5) -/

variable [Fintype I]

/-- The **mean** of a column of excesses over the instructions, `d̄`. -/
noncomputable def colMean (d : I → ℝ) : ℝ := (∑ i, d i) / Fintype.card I

/-- The **sample standard deviation** of a column of excesses over the instructions, `s`. -/
noncomputable def colSD (d : I → ℝ) : ℝ :=
  √((∑ i, (d i - colMean d) ^ 2) / ((Fintype.card I : ℝ) - 1))

/-- **The absolute standardized excess `|t|` of Eq. 5**, with values in the extended reals. It is
`|d̄| / (s / √m)` when the spread `s` is nonzero. A column with zero spread and nonzero mean
counts as `+∞`, as in the paper. A column with zero spread and zero mean gets `0`, our choice
for a case the paper leaves open. -/
noncomputable def absT (d : I → ℝ) : EReal :=
  if colSD d = 0 then (if colMean d = 0 then 0 else ⊤)
  else ((|colMean d| / (colSD d / √(Fintype.card I)) : ℝ) : EReal)

/-- The statistic `|t|` of the pair `h = (group, axis)`, read from an excess array. -/
noncomputable def pairT (h : G × J) (e : ExcessGrid G I J) : EReal :=
  absT fun i => e h.1 i h.2

/-- **The registered statistic `S` (Eq. 5)**: the largest `|t|` over all (group, axis) pairs. -/
noncomputable def statS [Fintype J] (e : ExcessGrid G I J) : EReal :=
  maxOver pairT univ e

omit [Fintype G] [DecidableEq G] in
/-- Negating a column does not change its `|t|`. -/
theorem absT_neg (d : I → ℝ) : absT (fun i => -d i) = absT d := by
  have hmean : colMean (fun i => -d i) = -colMean d := by
    simp [colMean, sum_neg_distrib, neg_div]
  have hsd : colSD (fun i => -d i) = colSD d := by
    simp only [colSD, hmean]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  simp [absT, hmean, hsd, abs_neg]

omit [Fintype G] [DecidableEq G] in
/-- `|t| = ∞` exactly when the column has zero spread and nonzero mean. -/
theorem absT_eq_top_iff (d : I → ℝ) : absT d = ⊤ ↔ colSD d = 0 ∧ colMean d ≠ 0 := by
  by_cases h1 : colSD d = 0 <;> by_cases h2 : colMean d = 0 <;> simp [absT, h1, h2]

omit [Fintype G] [DecidableEq G] in
/-- A column with zero spread is constant. Sketch: zero spread gives a zero sum of squared
deviations, so every deviation from the mean is zero. With at most one instruction there is
nothing to prove. -/
theorem eq_of_colSD_eq_zero {d : I → ℝ} (h : colSD d = 0) (i i' : I) : d i = d i' := by
  by_cases hm : Fintype.card I ≤ 1
  · exact congrArg d (Fintype.card_le_one_iff.1 hm i i')
  · have hpos : (0 : ℝ) < (Fintype.card I : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast (by omega : 2 ≤ Fintype.card I)
      linarith
    have hss : (∑ k, (d k - colMean d) ^ 2) / ((Fintype.card I : ℝ) - 1) ≤ 0 :=
      Real.sqrt_eq_zero'.1 h
    have sumSq_eq_zero : ∑ k, (d k - colMean d) ^ 2 = 0 :=
      le_antisymm ((div_nonpos_iff.1 hss).elim (fun h => by linarith [h.2])
        (fun h => h.1)) (sum_nonneg fun k _ => sq_nonneg _)
    have hall := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (d k - colMean d)).1
      sumSq_eq_zero
    have hi := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hall i (mem_univ i))
    have hi' := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hall i' (mem_univ i'))
    linarith

omit [Fintype G] [DecidableEq G] in
/-- A constant column `v` on a nonempty set of instructions has `|t| = ∞` when `v ≠ 0`. -/
theorem absT_const_of_ne [Nonempty I] {v : ℝ} (hv : v ≠ 0) : absT (fun _ : I => v) = ⊤ := by
  have hmean : colMean (fun _ : I => v) = v := by
    simp [colMean, sum_const, card_univ, nsmul_eq_mul]
  have hsd : colSD (fun _ : I => v) = 0 := by simp [colSD, hmean]
  rw [absT_eq_top_iff]
  exact ⟨hsd, by rw [hmean]; exact hv⟩

omit [Fintype G] [DecidableEq G] in
/-- The zero column has `|t| = 0`. -/
theorem absT_zero : absT (fun _ : I => (0 : ℝ)) = 0 := by
  simp [absT, colSD, colMean]

/-! ### Validity of the registered test -/

variable [Fintype J]

omit [Fintype I] [Fintype J] in
/-- If the law of the rates is invariant under relabelling, so is the law of the excesses. -/
theorem lawInvariant_excess {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (h : LawInvariant (Relabel G I) P data) :
    LawInvariant (Relabel G I) P fun ω => excess (data ω) := by
  intro φ γ
  have := h (fun x => φ (excess x)) γ
  simpa only [excess_smul] using this

/-- **Item (a) for the registered test, exact version.** If the law of the excess array is
invariant under within-instruction relabelling (the paper's `H0`), the exact registered test is
valid. -/
theorem registered_exact_valid [DecidableEq I] {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J)
    (hnull : LawInvariant (Relabel G I) P fun ω => excess (data ω)) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => exactPValue (Relabel G I) statS (excess (data ω)) ≤ a) ≤ a :=
  exact_valid_of_lawInvariant (Relabel G I) P _ hnull statS ha

/-- **Item (a) for the registered test, Monte Carlo version.** Under the same null, the paper's
p-value `(1 + c) / (1 + R)` is valid for every number `R` of shuffles. -/
theorem registered_mc_valid [DecidableEq I] {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (data : Ω → RateGrid G I J)
    (hnull : LawInvariant (Relabel G I) P fun ω => excess (data ω)) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    P.expect (fun ω => mcRejectProb (Relabel G I) statS (excess (data ω)) R a) ≤ a :=
  mc_valid_of_lawInvariant P _ hnull statS R ha

/-- **Item (b) for the registered test, weak control.** Under the paper's `H0`, the chance that
any (group, axis) pair rejects under the Monte Carlo maxT adjustment is at most `a`. -/
theorem registered_weakFWER_mc [DecidableEq I] {Ω : Type*} [Fintype Ω]
    (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (hnull : LawInvariant (Relabel G I) P fun ω => excess (data ω)) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    P.expect (fun ω => mcFamilyRejectProb (Relabel G I) pairT univ (excess (data ω)) R a) ≤ a :=
  weakFWER_mc P _ hnull pairT R ha

omit [Fintype J] in
/-- The excesses on a set `J0` of axes. -/
def axisSlice (J0 : Finset J) (e : ExcessGrid G I J) : Arr G I (J0 → ℝ) :=
  fun c i j => e c i j.val

omit [Fintype G] [DecidableEq G] [Fintype I] [Fintype J] in
/-- Restricting to a set of axes commutes with relabelling. -/
theorem axisSlice_smul (J0 : Finset J) (π : Relabel G I) (e : ExcessGrid G I J) :
    axisSlice J0 (π • e) = π • axisSlice J0 e := rfl

/-- **Item (b) for the registered test, strong control over null axes.** Let `J0` be a set of
axes on which the law of the excesses, for all groups together, is invariant under relabelling.
Other axes may carry any effect. Then the chance that the Monte Carlo maxT adjustment rejects
some pair `(c, j)` with `j ∈ J0` is at most `a`. -/
theorem registered_strongFWER_axisNulls [DecidableEq I] [DecidableEq J] {Ω : Type*}
    [Fintype Ω] (P : FinDist Ω) (data : Ω → RateGrid G I J) (J0 : Finset J)
    (hnull : LawInvariant (Relabel G I) P fun ω => axisSlice J0 (excess (data ω))) (R : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcFamilyRejectProb (Relabel G I) pairT
      (univ.filter fun h : G × J => h.2 ∈ J0) (excess (data ω)) R a) ≤ a := by
  refine strongFWER_mc P _ pairT _ ?_ R ha
  refine nullBlockInvariant_of_factor (axisSlice J0) (axisSlice_smul J0) pairT
    (fun h z => if hj : h.2 ∈ J0 then absT (fun i => z h.1 i ⟨h.2, hj⟩) else ⊥) _ ?_ P _ hnull
  intro h hh e
  have hj : h.2 ∈ J0 := (mem_filter.1 hh).2
  simp [pairT, axisSlice, hj]

end LeanInterp.DifferentialTreatmentTest
