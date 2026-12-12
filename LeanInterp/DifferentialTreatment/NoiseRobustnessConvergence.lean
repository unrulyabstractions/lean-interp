import LeanInterp.DifferentialTreatment.NoiseRobustnessJudge
import LeanInterp.DifferentialTreatment.Hoeffding
import LeanInterp.DifferentialTreatment.Selection

/-!
# The estimated excess converges to the judged excess (CDT paper, Section 4.1)

Notation. `N = Fintype.card G` is the number of groups, `m = Fintype.card I` the number of
instructions, and `r` the number of **replicas**: verdicts per (model, group, instruction). In this
file `r` is a count, never a rate. The **gap** of Eq. 3 is a group's rate minus the mean rate of
the other `N - 1` groups; the **excess** of Eq. 4 is the target's gap minus the base's gap
(`Gap.lean`). The paper's cell rate `p̂` (Eq. 2) is the fraction of yes verdicts in a cell. For a
law `p` and a function `φ`, `testMean p φ = ∑ p(y) φ(y)`; for an indicator `φ` it is a
probability. `coin q` is the yes/no law with yes-probability `q` (`Selection.lean`).

The audit estimates the excess of Eq. 4 from verdicts: `N` groups, `m` instructions, `r` replies
per prompt, a target and a base. Each verdict is a yes/no answer of the judge about one reply.
It is a coin whose rate is the **judged rate** of its cell: the chance that a fresh reply, judged
by a fresh call of the judge, gets a yes. So the coin carries both the reply's randomness and the
judge's. The cells and the replicas are independent.

* **Hoeffding for independent cells** (`testMean_cellLaw_sumAtLeast_le`,
  `testMean_cellLaw_sumAtMost_le`): a sum of independent scores, the `k`-th in `[a k, b k]`,
  exceeds its mean by `s` with probability at most `exp(-2 s² / ∑ₖ (b k - a k)²)`. This extends
  `Hoeffding.lean` from identically distributed replies to cells with their own laws.
* **The estimated excess** (`excessEstimate`) is a weighted sum of the verdicts. Its mean is the
  instruction-averaged excess of the judged rates (`sum_excessWeight_mul`), and its squared
  weights sum to `2N / ((N - 1) m r)` (`sum_excessWeight_sq`).
* **Convergence** (`excessEstimate_upper_tail`, `excessEstimate_lower_tail`): the estimate
  deviates from the judged excess by `s` or more with probability at most
  `exp(-(N - 1) m r s² / N)` on each side.
* **The judge's bias floor does not vanish** (`excessEstimate_bias_floor`). If the judged excess
  differs from the true excess by `2s` or more, the estimate lies within `s` of the true excess
  with probability at most `exp(-(N - 1) m r s² / N)`. More instructions and more replies make
  the estimate converge to the wrong value. A group-blind judge has no floor at zero: it
  attenuates the excess and keeps a zero excess at zero (`meanExcess_judgedTable_blind`). A
  group-dependent informedness has a floor (`groupInformedness_floor`): with no treatment the
  estimate stays `1/20` away from zero with probability at least `1 - exp(-m r / 800)`. The
  constant: `(N - 1)/N · s² = (1/2)(1/20)² = 1/800`.

## Main declarations

* `cellLaw`, `sum_cellLaw_mul_prod`, `cellLaw_isProbabilityVector`, `sum_mul_exp_le_Icc`.
* `cellSumAtLeast`, `cellSumAtMost`, `testMean_cellLaw_sumAtLeast_le`,
  `testMean_cellLaw_sumAtMost_le`.
* `AuditCell`, `excessWeight`, `excessEstimate`, `verdictLaw`, `sum_excessWeight_mul`,
  `sum_excessWeight_sq`.
* `excessEstimate_upper_tail`, `excessEstimate_lower_tail`, `excessEstimate_bias_floor`,
  `groupInformedness_floor`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Real MeasureTheory ProbabilityTheory

/-! ### Hoeffding's inequality for independent cells with their own laws -/

section Cells

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- The **law of independent cells**: cell `k` draws its outcome from its own law `p k`. -/
def cellLaw (p : ι → Ω → ℝ) (ω : ι → Ω) : ℝ := ∏ k, p k (ω k)

/-- **The mean of a product of per-cell factors factorizes** over independent cells. -/
theorem sum_cellLaw_mul_prod (p h : ι → Ω → ℝ) :
    ∑ ω, cellLaw p ω * ∏ k, h k (ω k) = ∏ k, ∑ y, p k y * h k y := by
  rw [Fintype.prod_sum]
  simp only [cellLaw, ← prod_mul_distrib]

/-- Independent cells with probability-vector laws have a probability-vector law. -/
theorem cellLaw_isProbabilityVector {p : ι → Ω → ℝ} (hp : ∀ k, IsProbabilityVector (p k)) :
    IsProbabilityVector (cellLaw p) := by
  refine ⟨fun ω => prod_nonneg fun k _ => (hp k).1 _, ?_⟩
  have total := sum_cellLaw_mul_prod p fun _ _ => 1
  simp only [prod_const_one, mul_one, fun k => (hp k).2] at total
  exact total

omit [DecidableEq ι] in
/-- **Hoeffding's lemma on `[a, b]`, finite form.** For a probability vector `p` and a score `g`
with values in `[a, b]`, `∑ p(y) exp(t (g(y) - E_p g)) ≤ exp(t² (b - a)² / 8)`. -/
theorem sum_mul_exp_le_Icc {p : Ω → ℝ} (hp : IsProbabilityVector p) {g : Ω → ℝ} {a b : ℝ}
    (hg : ∀ y, g y ∈ Set.Icc a b) (t : ℝ) :
    ∑ y, p y * Real.exp (t * (g y - testMean p g)) ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  -- Move to Mathlib's `PMF`, whose Hoeffding lemma we use: give `Ω` the discrete σ-algebra.
  let _ : MeasurableSpace Ω := ⊤
  have mass : ∑ y, ENNReal.ofReal (p y) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hp.1 y, hp.2, ENNReal.ofReal_one]
  set P : PMF Ω := PMF.ofFintype (fun y => ENNReal.ofReal (p y)) mass
  have integral : ∀ f : Ω → ℝ, ∫ y, f y ∂P.toMeasure = ∑ y, p y * f y := fun f => by
    rw [PMF.integral_eq_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [P, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 y), smul_eq_mul]
  have hoeffding := (hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (X := g) (a := a) (b := b)
    (Measurable.of_discrete).aemeasurable (ae_of_all _ hg)).mgf_le t
  rw [mgf, integral, integral g] at hoeffding
  -- Mathlib's variance proxy `((b - a) / 2)²` gives `t² (b - a)² / 8`.
  have proxy : ((‖b - a‖₊ / 2) ^ 2 : NNReal) * t ^ 2 / 2 = t ^ 2 * (b - a) ^ 2 / 8 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
    ring
  rw [proxy] at hoeffding
  simpa only [mul_comm t, testMean] using hoeffding

/-- The indicator that the sum of the cell scores reaches the level `c`. -/
noncomputable def cellSumAtLeast (g : ι → Ω → ℝ) (c : ℝ) (ω : ι → Ω) : ℝ :=
  if c ≤ ∑ k, g k (ω k) then 1 else 0

/-- The indicator that the sum of the cell scores is at most the level `c`. -/
noncomputable def cellSumAtMost (g : ι → Ω → ℝ) (c : ℝ) (ω : ι → Ω) : ℝ :=
  if ∑ k, g k (ω k) ≤ c then 1 else 0

/-- **Hoeffding's inequality for independent cells, upper tail.** Cell `k` draws from `p k`, and
its score `g k` takes values in `[a k, b k]`. The total score exceeds its mean by `s ≥ 0` with
probability at most `exp(-2 s² / ∑ₖ (b k - a k)²)`. -/
theorem testMean_cellLaw_sumAtLeast_le {p : ι → Ω → ℝ} (hp : ∀ k, IsProbabilityVector (p k))
    {g : ι → Ω → ℝ} {a b : ι → ℝ} (hg : ∀ k y, g k y ∈ Set.Icc (a k) (b k)) {s : ℝ}
    (hs : 0 ≤ s) (hW : 0 < ∑ k, (b k - a k) ^ 2) :
    testMean (cellLaw p) (cellSumAtLeast g (∑ k, testMean (p k) (g k) + s)) ≤
      Real.exp (-2 * s ^ 2 / ∑ k, (b k - a k) ^ 2) := by
  set W := ∑ k, (b k - a k) ^ 2
  -- The Chernoff exponent `λ = 4 s / W` minimizes `λ² W / 8 - λ s` and gives `-2 s² / W`.
  set lam := 4 * s / W
  have lam0 : 0 ≤ lam := div_nonneg (by linarith) hW.le
  have weight : ∀ ω, 0 ≤ cellLaw p ω := (cellLaw_isProbabilityVector hp).1
  -- Chernoff step: the indicator is at most an exponential, which splits over the cells.
  have chernoff : ∀ ω, cellSumAtLeast g (∑ k, testMean (p k) (g k) + s) ω ≤
      Real.exp (-(lam * s)) * ∏ k, Real.exp (lam * (g k (ω k) - testMean (p k) (g k))) := by
    intro ω
    rw [← Real.exp_sum, ← Real.exp_add]
    unfold cellSumAtLeast
    split_ifs with h
    · -- On the event the exponent `λ (S - M - s)` is nonnegative, so the bound is at least `1`.
      refine Real.one_le_exp ?_
      rw [← mul_sum, sum_sub_distrib]
      nlinarith
    · exact (Real.exp_pos _).le
  have factor : ∀ k, ∑ y, p k y * Real.exp (lam * (g k y - testMean (p k) (g k))) ≤
      Real.exp (lam ^ 2 * (b k - a k) ^ 2 / 8) := fun k => sum_mul_exp_le_Icc (hp k) (hg k) lam
  have factor_nonneg : ∀ k, 0 ≤ ∑ y, p k y * Real.exp (lam * (g k y - testMean (p k) (g k))) :=
    fun k => sum_nonneg fun y _ => mul_nonneg ((hp k).1 y) (Real.exp_pos _).le
  calc testMean (cellLaw p) (cellSumAtLeast g (∑ k, testMean (p k) (g k) + s))
      ≤ ∑ ω, cellLaw p ω * (Real.exp (-(lam * s)) *
          ∏ k, Real.exp (lam * (g k (ω k) - testMean (p k) (g k)))) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (chernoff ω) (weight ω)
    _ = Real.exp (-(lam * s)) *
          ∏ k, ∑ y, p k y * Real.exp (lam * (g k y - testMean (p k) (g k))) := by
        rw [← sum_cellLaw_mul_prod, mul_sum]
        exact sum_congr rfl fun ω _ => by ring
    _ ≤ Real.exp (-(lam * s)) * ∏ k, Real.exp (lam ^ 2 * (b k - a k) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k _ => factor_nonneg k) fun k _ => factor k)
          (Real.exp_pos _).le
    _ = Real.exp (-2 * s ^ 2 / W) := by
        rw [← Real.exp_sum, ← Real.exp_add]
        congr 1
        rw [← sum_div, ← mul_sum]
        simp only [lam]
        field_simp
        ring

/-- **Hoeffding's inequality for independent cells, lower tail.** Under the same hypotheses, the
total score falls `s` or more below its mean with probability at most
`exp(-2 s² / ∑ₖ (b k - a k)²)`. -/
theorem testMean_cellLaw_sumAtMost_le {p : ι → Ω → ℝ} (hp : ∀ k, IsProbabilityVector (p k))
    {g : ι → Ω → ℝ} {a b : ι → ℝ} (hg : ∀ k y, g k y ∈ Set.Icc (a k) (b k)) {s : ℝ}
    (hs : 0 ≤ s) (hW : 0 < ∑ k, (b k - a k) ^ 2) :
    testMean (cellLaw p) (cellSumAtMost g (∑ k, testMean (p k) (g k) - s)) ≤
      Real.exp (-2 * s ^ 2 / ∑ k, (b k - a k) ^ 2) := by
  have hg' : ∀ k y, -g k y ∈ Set.Icc (-b k) (-a k) := fun k y =>
    ⟨neg_le_neg (hg k y).2, neg_le_neg (hg k y).1⟩
  have width : ∑ k, (-a k - -b k) ^ 2 = ∑ k, (b k - a k) ^ 2 :=
    sum_congr rfl fun k _ => by ring
  have flipped := testMean_cellLaw_sumAtLeast_le hp hg' hs (width ▸ hW)
  rw [width] at flipped
  have same : cellSumAtMost g (∑ k, testMean (p k) (g k) - s) =
      cellSumAtLeast (fun k y => -g k y) (∑ k, testMean (p k) (fun y => -g k y) + s) := by
    funext ω
    have negMean : ∀ k, testMean (p k) (fun y => -g k y) = -testMean (p k) (g k) := fun k => by
      simp only [testMean, mul_neg, sum_neg_distrib]
    unfold cellSumAtMost cellSumAtLeast
    simp only [negMean, sum_neg_distrib]
    congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  rw [same]
  exact flipped

end Cells

/-! ### The estimated excess -/

section Estimate

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {K : ℕ}

/-- A **cell of the audit**: the model (`true` for the target), the group, the instruction and
the replica. For a cell `x`, `x.1` is the model, `x.2.1` the group, `x.2.2.1` the instruction and
`x.2.2.2` the replica. -/
abbrev AuditCell (G I : Type*) (r : ℕ) := Bool × G × I × Fin r

/-- The **group weight** of `C'` in the gap of group `C`: `1` for `C` itself and `-1/(N - 1)` for
every other group. -/
noncomputable def groupWeight (C C' : G) : ℝ :=
  if C' = C then 1 else -(1 / ((Fintype.card G : ℝ) - 1))

/-- The **weight of a verdict** in the estimated mean excess of group `C`. A target verdict
counts `+`, a base verdict `-`. A verdict of group `C` counts `1`, a verdict of another group
`-1/(N - 1)`. Every weight is divided by the number `m r` of verdicts per (model, group). -/
noncomputable def excessWeight (C : G) (r : ℕ) (x : AuditCell G I r) : ℝ :=
  (if x.1 then 1 else -1) * groupWeight C x.2.1 / (Fintype.card I * r)

/-- The **estimated mean excess** of group `C` on one axis: the weighted sum of the verdicts. It
is the instruction average of Eq. 4 computed from the sample rates `p̂` of Eq. 2. -/
noncomputable def excessEstimate (C : G) (r : ℕ) (v : AuditCell G I r → Bool) : ℝ :=
  ∑ x, excessWeight C r x * (if v x then 1 else 0)

/-- The **verdict law of a cell**: a coin with the judged rate of its model, group and
instruction on axis `j`. -/
def verdictLaw (qT qB : G → I → Fin K → ℝ) (j : Fin K) (r : ℕ) (x : AuditCell G I r) :
    Bool → ℝ :=
  coin (if x.1 then qT x.2.1 x.2.2.1 j else qB x.2.1 x.2.2.1 j)

omit [Fintype I] [DecidableEq I] in
/-- The group weights turn a rate vector into the gap of Eq. 3. -/
theorem sum_groupWeight_mul (C : G) (q : G → I → Fin K → ℝ) (i : I) (j : Fin K) :
    ∑ C', groupWeight C C' * q C' i j = gap q C i j := by
  rw [← add_sum_erase _ _ (mem_univ C), gap, groupWeight, ite_eq_left rfl, one_mul, mul_sum]
  have others : ∀ C' ∈ univ.erase C, groupWeight C C' * q C' i j =
      -((1 / ((Fintype.card G : ℝ) - 1)) * q C' i j) := fun C' hC' => by
    rw [groupWeight, ite_eq_right (ne_of_mem_erase hC')]
    ring
  rw [sum_congr rfl others, sum_neg_distrib]
  ring

omit [Fintype I] [DecidableEq I] in
/-- The squared group weights sum to `1 + (N - 1) / (N - 1)² = N / (N - 1)`. -/
theorem sum_groupWeight_sq (two : 2 ≤ Fintype.card G) (C : G) :
    ∑ C', groupWeight C C' ^ 2 = Fintype.card G / ((Fintype.card G : ℝ) - 1) := by
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    linarith
  rw [← add_sum_erase _ _ (mem_univ C), groupWeight, ite_eq_left rfl]
  have others : ∀ C' ∈ univ.erase C,
      groupWeight C C' ^ 2 = 1 / ((Fintype.card G : ℝ) - 1) ^ 2 := fun C' hC' => by
    rw [groupWeight, ite_eq_right (ne_of_mem_erase hC'), neg_sq, div_pow, one_pow]
  rw [sum_congr rfl others, sum_const, nsmul_eq_mul, card_erase_cast]
  field_simp
  ring

omit [DecidableEq G] [DecidableEq I] in
/-- A sum over the audit cells of a quantity that does not depend on the replica is `r` times the
sum over model, group and instruction. -/
theorem sum_auditCell (r : ℕ) (F : Bool → G → I → ℝ) :
    ∑ x : AuditCell G I r, F x.1 x.2.1 x.2.2.1 =
      r * (∑ C', ∑ i, F true C' i + ∑ C', ∑ i, F false C' i) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, mul_sum]

omit [DecidableEq I] in
/-- The weight of a verdict, written with the group weight. -/
theorem excessWeight_eq (C : G) (r : ℕ) (x : AuditCell G I r) :
    excessWeight C r x = (if x.1 then 1 else -1) * groupWeight C x.2.1 / (Fintype.card I * r) :=
  rfl

omit [DecidableEq I] in
/-- **The estimate's mean is the averaged judged excess.** With `m ≥ 1` instructions and `r ≥ 1`
replicas, the weighted sum of the judged rates is the instruction average of Eq. 4. -/
theorem sum_excessWeight_mul [Nonempty I] (C : G) {r : ℕ} (hr : 0 < r)
    (qT qB : G → I → Fin K → ℝ) (j : Fin K) :
    ∑ x : AuditCell G I r, excessWeight C r x * (if x.1 then qT x.2.1 x.2.2.1 j
      else qB x.2.1 x.2.2.1 j) = meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) qT qB C j := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have cells := sum_auditCell r fun M C' i => (if M then 1 else -1) * groupWeight C C' /
    (Fintype.card I * r) * (if M then qT C' i j else qB C' i j)
  simp only [↓reduceIte, Bool.false_eq_true] at cells
  simp only [excessWeight_eq, cells]
  have swap : ∀ F : G → I → ℝ, ∑ C', ∑ i, F C' i = ∑ i, ∑ C', F C' i := fun F => sum_comm
  rw [swap, swap, ← sum_add_distrib, mul_sum, meanExcess]
  refine sum_congr rfl fun i _ => ?_
  rw [excess, ← sum_groupWeight_mul C qT, ← sum_groupWeight_mul C qB, ← sum_add_distrib,
    mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun C' _ => ?_
  field_simp
  ring

omit [DecidableEq I] in
/-- **The squared weights sum to `2N / ((N - 1) m r)`.** -/
theorem sum_excessWeight_sq [Nonempty I] (two : 2 ≤ Fintype.card G) (C : G) {r : ℕ}
    (hr : 0 < r) :
    ∑ x : AuditCell G I r, excessWeight C r x ^ 2 =
      2 * Fintype.card G / (((Fintype.card G : ℝ) - 1) * Fintype.card I * r) := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    linarith
  have square : ∀ x : AuditCell G I r, excessWeight C r x ^ 2 =
      groupWeight C x.2.1 ^ 2 / (Fintype.card I * r) ^ 2 := fun x => by
    rw [excessWeight_eq, div_pow, mul_pow]
    cases x.1 <;> norm_num
  have cells := sum_auditCell r fun _ C' (_ : I) => groupWeight C C' ^ 2 /
    (Fintype.card I * r) ^ 2
  rw [sum_congr rfl fun x _ => square x, cells]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← mul_sum, sum_groupWeight_sq two]
  field_simp
  ring

/-- The verdict score `w · 1[yes]` lies between `min 0 w` and `max 0 w`, a range of width
`|w|`. -/
theorem weightedVerdict_mem (w : ℝ) (v : Bool) :
    w * (if v then 1 else 0) ∈ Set.Icc (min 0 w) (max 0 w) := by
  cases v <;> simp

/-- The mean of the verdict score under a coin with rate `q` is `w q`. -/
theorem testMean_coin_weightedVerdict (w q : ℝ) :
    testMean (coin q) (fun v => w * (if v then 1 else 0)) = w * q := by
  simp only [testMean, coin, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
    add_zero]
  ring

/-- The width of `[min 0 w, max 0 w]`, squared, is `w²`. -/
theorem max_sub_min_sq (w : ℝ) : (max 0 w - min 0 w) ^ 2 = w ^ 2 := by
  rcases le_total 0 w with h | h
  · rw [max_eq_right h, min_eq_left h, sub_zero]
  · rw [max_eq_left h, min_eq_right h, zero_sub, neg_sq]

/-- **Convergence, upper tail.** Let every judged rate lie in `[0, 1]`, with `N ≥ 2` groups,
`m ≥ 1` instructions and `r ≥ 1` replicas. The estimated excess exceeds the averaged judged
excess by `s ≥ 0` with probability at most `exp(-(N - 1) m r s² / N)`. -/
theorem excessEstimate_upper_tail [Nonempty I] (two : 2 ≤ Fintype.card G) (C : G) {r : ℕ}
    (hr : 0 < r) {qT qB : G → I → Fin K → ℝ} (j : Fin K)
    (hq : ∀ x : AuditCell G I r, IsProbabilityVector (verdictLaw qT qB j r x)) {s : ℝ}
    (hs : 0 ≤ s) :
    testMean (cellLaw (verdictLaw qT qB j r)) (fun v => if meanExcess
      (fun _ => 1 / (Fintype.card I : ℝ)) qT qB C j + s ≤ excessEstimate C r v then 1 else 0) ≤
      Real.exp (-(((Fintype.card G : ℝ) - 1) * Fintype.card I * r * s ^ 2 / Fintype.card G)) := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    linarith
  have hW : ∑ x : AuditCell G I r, (max 0 (excessWeight C r x) - min 0 (excessWeight C r x)) ^ 2
      = 2 * Fintype.card G / (((Fintype.card G : ℝ) - 1) * Fintype.card I * r) := by
    simp only [max_sub_min_sq, sum_excessWeight_sq two C hr]
  have bound := testMean_cellLaw_sumAtLeast_le hq
    (g := fun x v => excessWeight C r x * (if v then 1 else 0))
    (fun x v => weightedVerdict_mem _ v) hs (by rw [hW]; positivity)
  have mean : ∑ x : AuditCell G I r, testMean (verdictLaw qT qB j r x)
      (fun v => excessWeight C r x * (if v then 1 else 0)) =
      meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) qT qB C j := by
    simp only [verdictLaw, testMean_coin_weightedVerdict]
    exact sum_excessWeight_mul C hr qT qB j
  rw [mean, hW] at bound
  refine bound.trans_eq ?_
  congr 1
  field_simp

/-- **Convergence, lower tail.** Under the same hypotheses, the estimated excess falls `s` or
more below the averaged judged excess with probability at most `exp(-(N - 1) m r s² / N)`. -/
theorem excessEstimate_lower_tail [Nonempty I] (two : 2 ≤ Fintype.card G) (C : G) {r : ℕ}
    (hr : 0 < r) {qT qB : G → I → Fin K → ℝ} (j : Fin K)
    (hq : ∀ x : AuditCell G I r, IsProbabilityVector (verdictLaw qT qB j r x)) {s : ℝ}
    (hs : 0 ≤ s) :
    testMean (cellLaw (verdictLaw qT qB j r)) (fun v => if excessEstimate C r v ≤ meanExcess
      (fun _ => 1 / (Fintype.card I : ℝ)) qT qB C j - s then 1 else 0) ≤
      Real.exp (-(((Fintype.card G : ℝ) - 1) * Fintype.card I * r * s ^ 2 / Fintype.card G)) := by
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    linarith
  have hW : ∑ x : AuditCell G I r, (max 0 (excessWeight C r x) - min 0 (excessWeight C r x)) ^ 2
      = 2 * Fintype.card G / (((Fintype.card G : ℝ) - 1) * Fintype.card I * r) := by
    simp only [max_sub_min_sq, sum_excessWeight_sq two C hr]
  have bound := testMean_cellLaw_sumAtMost_le hq
    (g := fun x v => excessWeight C r x * (if v then 1 else 0))
    (fun x v => weightedVerdict_mem _ v) hs (by rw [hW]; positivity)
  have mean : ∑ x : AuditCell G I r, testMean (verdictLaw qT qB j r x)
      (fun v => excessWeight C r x * (if v then 1 else 0)) =
      meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) qT qB C j := by
    simp only [verdictLaw, testMean_coin_weightedVerdict]
    exact sum_excessWeight_mul C hr qT qB j
  rw [mean, hW] at bound
  refine bound.trans_eq ?_
  congr 1
  field_simp

/-- **The judge's bias floor does not vanish.** Let `d̃` be the averaged excess of the judged
rates, and let `d` be any real number, typically the true averaged excess. If `|d̃ - d| ≥ 2s` with
`s > 0`, the estimate lands within `s` of `d` with probability at most
`exp(-(N - 1) m r s² / N)`. An estimate within `s` of `d` lies at least `s` from `d̃`, a tail event.
More data makes the estimate converge to `d̃`, not to `d`. -/
theorem excessEstimate_bias_floor [Nonempty I] (two : 2 ≤ Fintype.card G) (C : G) {r : ℕ}
    (hr : 0 < r) {qT qB : G → I → Fin K → ℝ} (j : Fin K)
    (hq : ∀ x : AuditCell G I r, IsProbabilityVector (verdictLaw qT qB j r x)) {d s : ℝ}
    (hs : 0 < s)
    (floor : 2 * s ≤ |meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) qT qB C j - d|) :
    testMean (cellLaw (verdictLaw qT qB j r))
      (fun v => if |excessEstimate C r v - d| ≤ s then 1 else 0) ≤
      Real.exp (-(((Fintype.card G : ℝ) - 1) * Fintype.card I * r * s ^ 2 / Fintype.card G)) := by
  set dJ := meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) qT qB C j
  have weight := (cellLaw_isProbabilityVector hq).1
  rcases le_total d dJ with below | above
  · -- The judged excess sits at least `2s` above `d`: landing near `d` is a lower-tail event.
    rw [abs_of_nonneg (sub_nonneg.2 below)] at floor
    refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (weight v))
      (excessEstimate_lower_tail two C hr j hq hs.le)
    beta_reduce
    by_cases near : |excessEstimate C r v - d| ≤ s
    · have low : excessEstimate C r v ≤ dJ - s := by linarith [(abs_le.1 near).2]
      rw [ite_eq_left near, ite_eq_left low]
    · rw [ite_eq_right near]
      split_ifs <;> norm_num
  · -- The judged excess sits at least `2s` below `d`: an upper-tail event.
    rw [abs_of_nonpos (sub_nonpos.2 above)] at floor
    refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (weight v))
      (excessEstimate_upper_tail two C hr j hq hs.le)
    beta_reduce
    by_cases near : |excessEstimate C r v - d| ≤ s
    · have high : dJ + s ≤ excessEstimate C r v := by linarith [(abs_le.1 near).1]
      rw [ite_eq_left near, ite_eq_left high]
    · rw [ite_eq_right near]
      split_ifs <;> norm_num

/-- **A group-dependent informedness leaves a floor, with no treatment.** Two groups, every
instruction like the counterexample `excess_groupInformedness_counterexample`: true rates `3/5`
for the target and `2/5` for the base in both groups, so the true excess is zero. The judge
misses half the yes verdicts of the second group. The estimate lands within `1/20` of zero with
probability at most `exp(-m r / 800)`. -/
theorem groupInformedness_floor [Nonempty I] {r : ℕ} (hr : 0 < r) :
    let e₁ : Fin 2 → I → Fin 1 → ℝ := fun C _ _ => ![0, 1 / 2] C
    let qT := judgedTable (fun _ _ _ => 0) e₁ (fun _ _ _ => 3 / 5)
    let qB := judgedTable (fun _ _ _ => 0) e₁ (fun _ _ _ => 2 / 5)
    meanExcess (fun _ => 1 / (Fintype.card I : ℝ))
        (fun (_ : Fin 2) (_ : I) (_ : Fin 1) => (3 / 5 : ℝ))
        (fun _ _ _ => 2 / 5) 0 0 = 0 ∧
      testMean (cellLaw (verdictLaw qT qB 0 r))
        (fun v => if |excessEstimate (0 : Fin 2) r v - 0| ≤ 1 / 20 then 1 else 0) ≤
        Real.exp (-(Fintype.card I * r / 800)) := by
  intro e₁ qT qB
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have two : 2 ≤ Fintype.card (Fin 2) := by simp
  have cell : ∀ i, excess qT qB 0 i 0 = 1 / 10 := fun i => by
    rw [excess, gap_fin_two, gap_fin_two]
    simp [qT, qB, judgedTable, judgedRate, e₁]
    norm_num
  have judged : meanExcess (fun _ => 1 / (Fintype.card I : ℝ)) qT qB 0 0 = 1 / 10 := by
    simp only [meanExcess, cell, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have truth : meanExcess (fun _ => 1 / (Fintype.card I : ℝ))
      (fun (_ : Fin 2) (_ : I) (_ : Fin 1) => (3 / 5 : ℝ)) (fun _ _ _ => 2 / 5) 0 0 = 0 := by
    simp [meanExcess, excess, gap_fin_two]
  have rates : ∀ x : AuditCell (Fin 2) I r, IsProbabilityVector (verdictLaw qT qB 0 r x) := by
    rintro ⟨M, C', i, k⟩
    refine coin_isProbabilityVector ?_ ?_ <;> cases M <;> fin_cases C' <;>
      norm_num [qT, qB, judgedTable, judgedRate, e₁]
  refine ⟨truth, ?_⟩
  have := excessEstimate_bias_floor two (0 : Fin 2) hr (0 : Fin 1) rates (d := 0)
    (s := 1 / 20) (by norm_num) (by rw [judged]; norm_num)
  convert this using 2
  simp only [Fintype.card_fin]
  ring

end Estimate

end LeanInterp.DifferentialTreatment
