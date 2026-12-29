import LeanInterp.DifferentialTreatment.ConsistentDiscoveryDivergence
import LeanInterp.DifferentialTreatment.SampleComplexity
import LeanInterp.DifferentialTreatment.ConsistentDiscoveryPermutation

/-!
# The power of the registered permutation test tends to one (our addition)

`DifferentialTreatmentTest/Registered.lean` proves that the registered test of the CDT paper
(Section 4.1) rejects a true null with probability at most its level. This file proves the
companion fact: when some pair is treated, the chance of rejection tends to `1` as the number `n` of
instructions grows.

**The test.** The **target** is the model under audit, and the **base** is the model that it is
compared with. An **axis** is one question about a reply, and a **rate** is how often the answer is
yes. A **pair** is a group and an axis. A group's **gap** is its rate minus the mean rate of the
other groups. Its **excess** is the target's gap minus the base's gap. For each pair, `t` is the
mean excess over instructions divided by its standard error. The statistic is the largest `|t|` over
all pairs. A **relabelling** permutes the groups, separately at each instruction. The **exact
p-value** is the share of relabellings whose statistic is at least the observed one. The **Monte
Carlo test** estimates this share from `R` random relabellings. A test **rejects** at level `a` when
its p-value is at most `a`. The test is called **registered** because the paper fixes it before the
data are read. We write `|G|` and `|J|` for the numbers of groups and axes.

**Model.** One instruction is a draw `z` from a law `q` on a finite set `Z`. The `n` instructions of
the audit are independent draws, and together they form the **sample**. The draw `z` fixes every
rate that the audit measures for that instruction: `r z c j` holds the target's and the base's rate
for group `c` on axis `j`, both in `[0, 1]`. The draw may include the random replies, so the
measured rates may be noisy. The excess of a pair on one instruction is `drawExcess` (Eq. 4 of the
paper).

**What treated means.** The pair `(c₀, j₀)` is **treated** when its mean excess is not zero. We ask
nothing of the other pairs. An axis may show no excess at all, and other pairs may be treated too.
In particular, treating one group gives the other groups an excess of the opposite sign.

**Quantities.** The **size** of an axis is the mean over instructions of the squared excess,
averaged over groups (`axisSize`). Let `δ > 0` be a lower bound on the absolute mean excess of
`(c₀, j₀)`. Let `ν > 0` be a lower bound on every size that is not zero. Such a `ν` always exists
(`exists_axisSize_ge`).

**Results.** Let there be at least two groups and `n ≥ 2` instructions.

* `prob_pValue_gt_le`: the exact p-value exceeds
  `|G| |J| (2 exp(-n δ² ν / 512) + exp(-n ν² / 128))` with probability at most
  `2 exp(-n δ² / 32) + |J| exp(-n ν² / 32)`.
* `tendsto_prob_exact_rejects`: at every level `a > 0`, the chance that the exact test rejects tends
  to `1`.
* `mean_mcRejectProb_ge` and `tendsto_mean_mcRejectProb`: the Monte Carlo test with `R` relabellings
  rejects at any level `a ≥ 1 / (R + 1)` with a chance that tends to `1`. The number `R` stays
  fixed.
* `permutation_nondegenerate`: two groups, two axes, `16384` instructions, `R = 99` and `a = 1/20`
  give power at least `19/20`.

**Limits.** The rates `δ² ν / 512` and `ν² / 128` come from Hoeffding's inequality and are far from
sharp. The example needs `16384` instructions for a mean excess of `3/4`. So at the size of a real
audit the bounds say nothing, and only the limits carry content. The theorem covers rejection only.
It does not say that the test names the treated pair. The large-sample power of permutation tests is
classical (Hoeffding, *The large-sample power of tests based on permutations of observations*,
1952), and Dobriban (*Consistency of invariance-based randomization tests*, 2022) treats consistency
for general groups of transformations. Our statement is for the registered statistic, the largest
`|t|` over pairs.

## Main declarations

* `drawnRates`, `drawExcess`, `axisSize`, `pValueBound`, `badSampleBound`.
* `prob_pValue_gt_le`, `tendsto_prob_exact_rejects`.
* `mean_pValue_le`, `mean_mcRejectProb_ge`, `tendsto_mean_mcRejectProb`.
* `twoAxisRates`, `permutation_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset Filter Topology
open DifferentialTreatmentTest (Relabel RateGrid ExcessGrid pairT statS exactPValue mcPValue
  mcRejectProb)

variable {Z G J : Type*} [Fintype Z] [Fintype G] [DecidableEq G] [Fintype J]

/-! ### The model -/

/-- The array of measured rates after drawing the instructions `zs`. -/
def drawnRates (r : Z → G → J → ℝ × ℝ) {n : ℕ} (zs : Fin n → Z) : RateGrid G (Fin n) J :=
  fun c i j => r (zs i) c j

/-- The excess of the pair `(c, j)` on one drawn instruction `z` (Eq. 4): the target's gap minus the
base's gap. -/
noncomputable def drawExcess (r : Z → G → J → ℝ × ℝ) (c : G) (j : J) (z : Z) : ℝ :=
  DifferentialTreatmentTest.gap (fun c' => (r z c' j).1) c -
    DifferentialTreatmentTest.gap (fun c' => (r z c' j).2) c

/-- The **size** of axis `j`: the mean over instructions of the group average of the squared excess.
It is zero exactly when no group shows an excess on any instruction of positive probability. -/
noncomputable def axisSize (q : Z → ℝ) (r : Z → G → J → ℝ × ℝ) (j : J) : ℝ :=
  testMean q fun z => (∑ c, drawExcess r c j z ^ 2) / Fintype.card G

omit [Fintype Z] [Fintype J] in
/-- The excess grid of the drawn rates lists the excesses of the drawn instructions. -/
theorem excess_drawnRates (r : Z → G → J → ℝ × ℝ) {n : ℕ} (zs : Fin n → Z) (c : G) (i : Fin n)
    (j : J) : DifferentialTreatmentTest.excess (drawnRates r zs) c i j = drawExcess r c j (zs i) :=
  rfl

/-- The gap of rates in `[0, 1]` is at most `1` in size, with at least two groups. -/
theorem abs_testGap_le_one (two : 2 ≤ Fintype.card G) {p : G → ℝ}
    (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1) (c : G) : |DifferentialTreatmentTest.gap p c| ≤ 1 := by
  have others : (0 : ℝ) < (Fintype.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast two
    linarith
  have sum_le : ∑ c' ∈ univ.erase c, p c' ≤ (Fintype.card G : ℝ) - 1 := by
    refine (sum_le_sum fun c' _ => (hp c').2).trans_eq ?_
    rw [sum_const, card_erase_of_mem (mem_univ c), card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one]
  have mean_nonneg : 0 ≤ (∑ c' ∈ univ.erase c, p c') / ((Fintype.card G : ℝ) - 1) :=
    div_nonneg (sum_nonneg fun c' _ => (hp c').1) others.le
  have mean_le : (∑ c' ∈ univ.erase c, p c') / ((Fintype.card G : ℝ) - 1) ≤ 1 :=
    div_le_one_of_le₀ sum_le others.le
  rw [DifferentialTreatmentTest.gap, abs_le]
  constructor <;> linarith [(hp c).1, (hp c).2]

section Bounded

variable {r : Z → G → J → ℝ × ℝ}

omit [Fintype Z] [Fintype J] in
/-- The excess of rates in `[0, 1]` is at most `2` in size. -/
theorem abs_drawExcess_le (two : 2 ≤ Fintype.card G)
    (hr : ∀ z c j, (r z c j).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (r z c j).2 ∈ Set.Icc (0 : ℝ) 1) (c : G)
    (j : J) (z : Z) : |drawExcess r c j z| ≤ 2 := by
  have target := abs_testGap_le_one two (p := fun c' => (r z c' j).1) (fun c' => (hr z c' j).1) c
  have base := abs_testGap_le_one two (p := fun c' => (r z c' j).2) (fun c' => (hr z c' j).2) c
  exact (abs_sub _ _).trans (by linarith)

omit [Fintype Z] [Fintype J] in
/-- The group average of the squared excess lies in `[0, 4]`. -/
theorem meanSq_drawExcess_mem (two : 2 ≤ Fintype.card G)
    (hr : ∀ z c j, (r z c j).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (r z c j).2 ∈ Set.Icc (0 : ℝ) 1) (j : J)
    (z : Z) : (∑ c, drawExcess r c j z ^ 2) / Fintype.card G ∈ Set.Icc (0 : ℝ) 4 := by
  have card_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 (by omega)
  refine ⟨div_nonneg (sum_nonneg fun c _ => sq_nonneg _) card_pos.le, ?_⟩
  rw [div_le_iff₀ card_pos]
  refine (sum_le_sum fun c _ => ?_).trans_eq
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm])
  have bound := abs_le.1 (abs_drawExcess_le two hr c j z)
  nlinarith [bound.1, bound.2]

omit [Fintype J] in
/-- An axis of size zero shows no excess on any instruction that can be drawn. -/
theorem drawExcess_eq_zero_of_axisSize {q : Z → ℝ} (hq : IsProbabilityVector q) {j : J}
    (zero : axisSize q r j = 0) (c : G) {z : Z} (hz : 0 < q z) : drawExcess r c j z = 0 := by
  have card_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have term := (sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hq.1 z)
    (div_nonneg (sum_nonneg fun c _ => sq_nonneg (drawExcess r c j z)) card_pos.le)).1 zero z
    (mem_univ z)
  have total : ∑ c, drawExcess r c j z ^ 2 = 0 :=
    (div_eq_zero_iff.1 ((mul_eq_zero.1 term).resolve_left hz.ne')).resolve_right card_pos.ne'
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).1 total c (mem_univ c))

omit [Fintype J] in
/-- **The sizes that are not zero have a positive lower bound.** There are finitely many axes. -/
theorem exists_axisSize_ge [Finite J] (two : 2 ≤ Fintype.card G) {q : Z → ℝ}
    (hq : IsProbabilityVector q)
    (hr : ∀ z c j, (r z c j).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (r z c j).2 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ j, axisSize q r j = 0 ∨ ν ≤ axisSize q r j := by
  classical
  have _ := Fintype.ofFinite J
  have nonneg : ∀ j, 0 ≤ axisSize q r j := fun j =>
    sum_nonneg fun z _ => mul_nonneg (hq.1 z) (meanSq_drawExcess_mem two hr j z).1
  rcases (univ.filter fun j => 0 < axisSize q r j).eq_empty_or_nonempty with none | some
  · refine ⟨1, one_pos, fun j => Or.inl ?_⟩
    have := filter_eq_empty_iff.1 none (mem_univ j)
    exact le_antisymm (not_lt.1 this) (nonneg j)
  · obtain ⟨j₁, hj₁, least⟩ := exists_min_image _ (axisSize q r) some
    refine ⟨axisSize q r j₁, (mem_filter.1 hj₁).2, fun j => ?_⟩
    rcases (nonneg j).eq_or_lt with zero | pos
    · exact Or.inl zero.symm
    · exact Or.inr (least j (mem_filter.2 ⟨mem_univ j, pos⟩))

/-! ### The p-value on most samples -/

/-- The bound on the exact p-value: `|G| |J| (2 exp(-n δ² ν / 512) + exp(-n ν² / 128))`. -/
noncomputable def pValueBound (G J : Type*) [Fintype G] [Fintype J] (δ ν : ℝ) (n : ℕ) : ℝ :=
  Fintype.card G * Fintype.card J *
    (2 * Real.exp (-(n * (δ ^ 2 * ν / 512))) + Real.exp (-(n * (ν ^ 2 / 128))))

/-- The bound on the probability of a **bad sample**: `2 exp(-n δ² / 32) + |J| exp(-n ν² / 32)`. A
sample is bad when the total excess of the treated pair is far from its mean, or when the squared
excesses of some axis add up to far less than their mean. -/
noncomputable def badSampleBound (J : Type*) [Fintype J] (δ ν : ℝ) (n : ℕ) : ℝ :=
  2 * Real.exp (-(n * (δ ^ 2 / 32))) + Fintype.card J * Real.exp (-(n * (ν ^ 2 / 32)))

omit [Fintype G] [DecidableEq G] [Fintype J] in
/-- Suppose `E` implies `E'` on every sample of positive probability. Then the probability of `E` is
at most that of `E'`. -/
theorem roundProb_mono_of_pos {q : Z → ℝ} (hq : IsProbabilityVector q) {n : ℕ}
    {E E' : (Fin n → Z) → Prop} (sub : ∀ zs, (∀ i, 0 < q (zs i)) → E zs → E' zs) :
    roundProb q n E ≤ roundProb q n E' := by
  refine sum_le_sum fun zs _ => ?_
  by_cases pos : ∀ i, 0 < q (zs i)
  · refine mul_le_mul_of_nonneg_left ?_ ((iidLaw_isProbabilityVector hq n).1 zs)
    by_cases h : E zs
    · simp [h, sub zs pos h]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  · push Not at pos
    obtain ⟨i, hi⟩ := pos
    have zero : iidLaw q n zs = 0 :=
      prod_eq_zero (mem_univ i) (le_antisymm hi (hq.1 (zs i)))
    rw [zero, zero_mul, zero_mul]

variable {q : Z → ℝ} {δ ν : ℝ} {c₀ : G} {j₀ : J}

omit [Fintype Z] in
/-- **The p-value is small on a good sample.** Suppose the observed total excess of `(c₀, j₀)` is at
least `n δ / 2`, and the squared excesses of every axis are either all zero or add up to at least
`n ν / 2`. Then the exact p-value is at most `pValueBound`. -/
theorem pValue_le_of_good (two : 2 ≤ Fintype.card G)
    (hr : ∀ z c j, (r z c j).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (r z c j).2 ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (hν : 0 < ν) {n : ℕ} (hn : 2 ≤ n) {zs : Fin n → Z}
    (large : n * δ / 2 ≤ |∑ i, drawExcess r c₀ j₀ (zs i)|)
    (axes : ∀ j, (∀ c i, drawExcess r c j (zs i) = 0) ∨
      n * ν / 2 ≤ ∑ i, (∑ c, drawExcess r c j (zs i) ^ 2) / Fintype.card G) :
    exactPValue (Relabel G (Fin n)) statS (DifferentialTreatmentTest.excess (drawnRates r zs)) ≤
      pValueBound G J δ ν n := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have two_draws : 2 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have total_ne : ∑ i, drawExcess r c₀ j₀ (zs i) ≠ 0 := fun zero => by
    rw [zero, abs_zero] at large
    linarith [mul_pos n_pos hδ]
  refine (exactPValue_statS_le_sum (c₀, j₀)).trans ?_
  -- Every pair has a small share of relabellings that lift it.
  refine (sum_le_sum fun h _ => (?_ : _ ≤ 2 * Real.exp (-(n * (δ ^ 2 * ν / 512))) +
    Real.exp (-(n * (ν ^ 2 / 128))))).trans_eq ?_
  · rcases axes h.2 with zero | size
    · refine (share_relabel_eq_zero two_draws total_ne h.1 (j := h.2)
        (e := DifferentialTreatmentTest.excess (drawnRates r zs)) fun c i => zero c i).le.trans ?_
      positivity
    · have share := share_relabel_le (e := DifferentialTreatmentTest.excess (drawnRates r zs))
        (d := fun i => drawExcess r c₀ j₀ (zs i)) two_draws (B := 2) two_pos hδ hν
        (fun c i j => abs_drawExcess_le two hr c j (zs i))
        (fun i j => by
          simp only [DifferentialTreatmentTest.excess, sum_sub_distrib,
            DifferentialTreatmentTest.sum_gap_eq_zero two, sub_zero])
        (fun i => abs_drawExcess_le two hr c₀ j₀ (zs i)) (by rwa [Fintype.card_fin]) h.1 h.2
        (by rw [Fintype.card_fin]; exact size)
      rw [Fintype.card_fin] at share
      norm_num at share ⊢
      exact share
  · rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, pValueBound]

/-- **The registered p-value is exponentially small with high probability.** Let `n ≥ 2`
instructions be drawn independently from `q`, with rates in `[0, 1]` and at least two groups. Let
the pair `(c₀, j₀)` have a mean excess of size at least `δ > 0`, and let every axis have size zero
or at least `ν > 0`. Then the exact p-value exceeds
`|G| |J| (2 exp(-n δ² ν / 512) + exp(-n ν² / 128))` with probability at most
`2 exp(-n δ² / 32) + |J| exp(-n ν² / 32)`. -/
theorem prob_pValue_gt_le (two : 2 ≤ Fintype.card G) (hq : IsProbabilityVector q)
    (hr : ∀ z c j, (r z c j).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (r z c j).2 ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (treated : δ ≤ |testMean q (drawExcess r c₀ j₀)|) (hν : 0 < ν)
    (sizes : ∀ j, axisSize q r j = 0 ∨ ν ≤ axisSize q r j) {n : ℕ} (hn : 2 ≤ n) :
    roundProb q n (fun zs => pValueBound G J δ ν n < exactPValue (Relabel G (Fin n)) statS
      (DifferentialTreatmentTest.excess (drawnRates r zs))) ≤ badSampleBound J δ ν n := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  -- Rescale the excess of the treated pair and the squared excess of each axis to `[0, 1]`.
  set g : Z → ℝ := fun z => (drawExcess r c₀ j₀ z + 2) / 4
  set h : J → Z → ℝ := fun j z => (∑ c, drawExcess r c j z ^ 2) / Fintype.card G / 4
  have g_mem : ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := fun z => by
    have bound := abs_le.1 (abs_drawExcess_le two hr c₀ j₀ z)
    constructor <;> simp only [g] <;> linarith [bound.1, bound.2]
  have h_mem : ∀ j z, h j z ∈ Set.Icc (0 : ℝ) 1 := fun j z => by
    have bound := meanSq_drawExcess_mem two hr j z
    constructor <;> simp only [h] <;> linarith [bound.1, bound.2]
  have g_mean : testMean q g = (testMean q (drawExcess r c₀ j₀) + 2) / 4 := by
    have each : ∀ z, q z * g z = q z * drawExcess r c₀ j₀ z / 4 + q z / 2 := fun z => by
      simp only [g]; ring
    simp only [testMean, each, sum_add_distrib, ← sum_div, hq.2]
    ring
  have h_mean : ∀ j, testMean q (h j) = axisSize q r j / 4 := fun j => by
    simp only [testMean, h, axisSize, ← mul_div_assoc, ← sum_div]
  -- The two kinds of bad sample.
  set far : (Fin n → Z) → Prop := fun zs => δ / 8 ≤ |(∑ i, g (zs i)) / n - testMean q g|
  set low : J → (Fin n → Z) → Prop := fun j zs =>
    ∑ i, h j (zs i) ≤ n * (testMean q (h j) - ν / 8)
  have far_le : roundProb q n far ≤ 2 * Real.exp (-(n * (δ ^ 2 / 32))) := by
    refine (prob_mean_deviation_le hq g_mem (by positivity) n).trans_eq ?_
    ring_nf
  have low_le : ∀ j, roundProb q n (low j) ≤ Real.exp (-(n * (ν ^ 2 / 32))) := fun j => by
    refine (roundProb_le_testMean hq (φ := sumAtMost (h j) (n * (testMean q (h j) - ν / 8)))
      (fun zs => ?_) fun zs hz => ?_).trans
      ((testMean_iidLaw_sumAtMost_le hq (h_mem j) (by positivity) n).trans_eq ?_)
    · unfold sumAtMost
      split_ifs <;> norm_num
    · exact (ite_eq_left (show ∑ i, h j (zs i) ≤ _ from hz)).ge
    · ring_nf
  set bad : Option J → (Fin n → Z) → Prop := fun o zs => o.elim (far zs) fun j => low j zs
  -- Every other sample is good, except for samples of probability zero.
  have cover := roundProb_mono_of_pos hq (n := n)
    (E := fun zs => pValueBound G J δ ν n < exactPValue (Relabel G (Fin n)) statS
      (DifferentialTreatmentTest.excess (drawnRates r zs)))
    (E' := fun zs => ∃ o ∈ (univ : Finset (Option J)), bad o zs)
    fun zs pos big => by
      by_contra good
      push Not at good
      have not_far : ¬ far zs := good none (mem_univ _)
      have not_low : ∀ j, ¬ low j zs := fun j => good (some j) (mem_univ _)
      refine absurd big (not_lt.2 (pValue_le_of_good (c₀ := c₀) (j₀ := j₀) two hr hδ hν hn ?_
        fun j => ?_))
      · have average : (∑ i, g (zs i)) / n - testMean q g =
            ((∑ i, drawExcess r c₀ j₀ (zs i)) / n - testMean q (drawExcess r c₀ j₀)) / 4 := by
          rw [g_mean]
          simp only [g, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp
          ring
        simp only [far, average, abs_div, not_le] at not_far
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at not_far
        have near := abs_sub_abs_le_abs_sub (testMean q (drawExcess r c₀ j₀))
          ((∑ i, drawExcess r c₀ j₀ (zs i)) / n)
        rw [abs_sub_comm, abs_div, abs_of_pos n_pos] at near
        have ratio : δ / 2 ≤ |∑ i, drawExcess r c₀ j₀ (zs i)| / n := by linarith
        rw [le_div_iff₀ n_pos] at ratio
        linarith
      · refine (sizes j).imp (fun zero c i => drawExcess_eq_zero_of_axisSize hq zero c (pos i))
          fun size => ?_
        have above := not_low j
        simp only [low, h_mean, not_le] at above
        simp only [h, ← sum_div] at above
        simp only [← sum_div]
        nlinarith [mul_le_mul_of_nonneg_left size n_pos.le]
  refine cover.trans ((roundProb_exists_le hq univ bad).trans ?_)
  rw [Fintype.sum_option, badSampleBound]
  refine add_le_add far_le ((sum_le_sum fun j _ => low_le j).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

/-! ### Consistency -/

omit [DecidableEq G] in
/-- Both error bounds tend to `0`. -/
theorem tendsto_permutation_bounds (hδ : 0 < δ) (hν : 0 < ν) :
    Tendsto (pValueBound G J δ ν) atTop (𝓝 0) ∧ Tendsto (badSampleBound J δ ν) atTop (𝓝 0) := by
  constructor
  · have main := ((tendsto_mul_exp_neg 2 (by positivity : 0 < δ ^ 2 * ν / 512)).add
      (tendsto_mul_exp_neg 1 (by positivity : 0 < ν ^ 2 / 128))).const_mul
        ((Fintype.card G : ℝ) * Fintype.card J)
    simp only [one_mul, add_zero, mul_zero] at main
    exact main
  · have main := (tendsto_mul_exp_neg 2 (by positivity : 0 < δ ^ 2 / 32)).add
      (tendsto_mul_exp_neg (Fintype.card J : ℝ) (by positivity : 0 < ν ^ 2 / 32))
    rw [add_zero] at main
    exact main

/-- **The exact registered test is consistent.** Let instructions be drawn independently, with rates
in `[0, 1]` and at least two groups. If some pair `(c₀, j₀)` has a nonzero mean excess, then at
every level `a > 0` the probability that the exact p-value is at most `a` tends to `1`. -/
theorem tendsto_prob_exact_rejects (two : 2 ≤ Fintype.card G) (hq : IsProbabilityVector q)
    (hr : ∀ z c j, (r z c j).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (r z c j).2 ∈ Set.Icc (0 : ℝ) 1)
    (treated : testMean q (drawExcess r c₀ j₀) ≠ 0) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => roundProb q n fun zs => exactPValue (Relabel G (Fin n)) statS
      (DifferentialTreatmentTest.excess (drawnRates r zs)) ≤ a) atTop (𝓝 1) := by
  obtain ⟨ν, hν, sizes⟩ := exists_axisSize_ge two hq hr
  have hδ := abs_pos.2 treated
  obtain ⟨small, rare⟩ := tendsto_permutation_bounds (G := G) (J := J) hδ hν
  refine tendsto_one_of_not hq (squeeze_zero' (Eventually.of_forall fun n =>
    roundProb_nonneg hq _) ?_ rare)
  filter_upwards [small.eventually (gt_mem_nhds ha), eventually_ge_atTop 2] with n below hn
  exact (roundProb_mono hq fun zs big => below.trans (not_le.1 big)).trans
    (prob_pValue_gt_le two hq hr hδ le_rfl hν sizes hn)

/-- **The mean p-value is exponentially small**: under the hypotheses of `prob_pValue_gt_le`, it is
at most `pValueBound + badSampleBound`. -/
theorem mean_pValue_le (two : 2 ≤ Fintype.card G) (hq : IsProbabilityVector q)
    (hr : ∀ z c j, (r z c j).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (r z c j).2 ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (treated : δ ≤ |testMean q (drawExcess r c₀ j₀)|) (hν : 0 < ν)
    (sizes : ∀ j, axisSize q r j = 0 ∨ ν ≤ axisSize q r j) {n : ℕ} (hn : 2 ≤ n) :
    testMean (iidLaw q n) (fun zs => exactPValue (Relabel G (Fin n)) statS
      (DifferentialTreatmentTest.excess (drawnRates r zs))) ≤
        pValueBound G J δ ν n + badSampleBound J δ ν n := by
  classical
  have law := iidLaw_isProbabilityVector hq n
  have bound_nonneg : 0 ≤ pValueBound G J δ ν n := by unfold pValueBound; positivity
  refine le_trans ?_ (add_le_add_right (prob_pValue_gt_le two hq hr hδ treated hν sizes hn) _)
  have constant : pValueBound G J δ ν n = ∑ zs, iidLaw q n zs * pValueBound G J δ ν n := by
    rw [← sum_mul, law.2, one_mul]
  rw [constant, roundProb, testMean, probOf, ← sum_add_distrib]
  refine sum_le_sum fun zs _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (law.1 zs)
  rw [← constant]
  split_ifs with big
  · linarith [exactPValue_le_one (Γ := Relabel G (Fin n)) statS
      (DifferentialTreatmentTest.excess (drawnRates r zs))]
  · linarith [not_lt.1 big]

/-- **The power of the registered Monte Carlo test, for a finite number of instructions.** Under the
hypotheses of `prob_pValue_gt_le`, the test with `R` random relabellings rejects at any level
`a ≥ 1 / (R + 1)` with chance at least `1 - R (pValueBound + badSampleBound)`. The chance is over
the instructions and the relabellings. -/
theorem mean_mcRejectProb_ge (two : 2 ≤ Fintype.card G) (hq : IsProbabilityVector q)
    (hr : ∀ z c j, (r z c j).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (r z c j).2 ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (treated : δ ≤ |testMean q (drawExcess r c₀ j₀)|) (hν : 0 < ν)
    (sizes : ∀ j, axisSize q r j = 0 ∨ ν ≤ axisSize q r j) {n : ℕ} (hn : 2 ≤ n) (R : ℕ) {a : ℝ}
    (ha : 1 / ((R : ℝ) + 1) ≤ a) :
    1 - R * (pValueBound G J δ ν n + badSampleBound J δ ν n) ≤
      testMean (iidLaw q n) fun zs => mcRejectProb (Relabel G (Fin n)) statS
        (DifferentialTreatmentTest.excess (drawnRates r zs)) R a := by
  have law := iidLaw_isProbabilityVector hq n
  have small := mean_pValue_le two hq hr hδ treated hν sizes hn
  have pointwise : 1 - R * testMean (iidLaw q n) (fun zs => exactPValue (Relabel G (Fin n)) statS
      (DifferentialTreatmentTest.excess (drawnRates r zs))) ≤
      testMean (iidLaw q n) fun zs => mcRejectProb (Relabel G (Fin n)) statS
        (DifferentialTreatmentTest.excess (drawnRates r zs)) R a := by
    simp only [testMean]
    rw [← law.2, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun zs _ => ?_
    have := mul_le_mul_of_nonneg_left (mcRejectProb_ge (Γ := Relabel G (Fin n)) statS
      (DifferentialTreatmentTest.excess (drawnRates r zs)) R ha) (law.1 zs)
    linarith
  linarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) R)]

/-- **The registered Monte Carlo test is consistent.** Let instructions be drawn independently, with
rates in `[0, 1]` and at least two groups. Fix the number `R` of relabellings and a level
`a ≥ 1 / (R + 1)`. If some pair `(c₀, j₀)` has a nonzero mean excess, the chance of rejection tends
to `1` as the number of instructions grows. -/
theorem tendsto_mean_mcRejectProb (two : 2 ≤ Fintype.card G) (hq : IsProbabilityVector q)
    (hr : ∀ z c j, (r z c j).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (r z c j).2 ∈ Set.Icc (0 : ℝ) 1)
    (treated : testMean q (drawExcess r c₀ j₀) ≠ 0) (R : ℕ) {a : ℝ}
    (ha : 1 / ((R : ℝ) + 1) ≤ a) :
    Tendsto (fun n => testMean (iidLaw q n) fun zs => mcRejectProb (Relabel G (Fin n)) statS
      (DifferentialTreatmentTest.excess (drawnRates r zs)) R a) atTop (𝓝 1) := by
  obtain ⟨ν, hν, sizes⟩ := exists_axisSize_ge two hq hr
  have hδ := abs_pos.2 treated
  obtain ⟨small, rare⟩ := tendsto_permutation_bounds (G := G) (J := J) hδ hν
  have lower : Tendsto (fun n => 1 - R * (pValueBound G J |testMean q (drawExcess r c₀ j₀)| ν n +
      badSampleBound J |testMean q (drawExcess r c₀ j₀)| ν n)) atTop (𝓝 1) := by
    simpa only [add_zero, mul_zero, sub_zero] using
      ((small.add rare).const_mul (R : ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_
    (Eventually.of_forall fun n => ?_)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact mean_mcRejectProb_ge two hq hr hδ le_rfl hν sizes hn R ha
  · have law := iidLaw_isProbabilityVector hq n
    refine (sum_le_sum fun zs _ => mul_le_mul_of_nonneg_left
      (mcRejectProb_le_one statS _ R a) (law.1 zs)).trans_eq ?_
    simp only [mul_one, law.2]

end Bounded

/-! ### A worked example -/

/-- Rates for two groups, two axes and two kinds of instruction. On axis `0` the target treats group
`0`: its rate is `1` on instructions of kind `0` and `1/2` on kind `1`, and every other rate is `0`.
On axis `1` every rate is `1/2`, so the axis shows no excess. -/
noncomputable def twoAxisRates (z : Fin 2) (c : Fin 2) (j : Fin 2) : ℝ × ℝ :=
  if j = 1 then (1 / 2, 1 / 2) else if c = 1 then (0, 0) else if z = 0 then (1, 0) else (1 / 2, 0)

/-- The rates of the example lie in `[0, 1]`. -/
theorem twoAxisRates_mem (z c j : Fin 2) : (twoAxisRates z c j).1 ∈ Set.Icc (0 : ℝ) 1 ∧
    (twoAxisRates z c j).2 ∈ Set.Icc (0 : ℝ) 1 := by
  unfold twoAxisRates
  split_ifs <;> norm_num

/-- In the example the treated pair has mean excess `3/4`, axis `0` has size `5/8`, and axis `1` has
size `0`. -/
theorem twoAxisRates_values : testMean evenLaw (drawExcess twoAxisRates 0 0) = 3 / 4 ∧
    axisSize evenLaw twoAxisRates 0 = 5 / 8 ∧ axisSize evenLaw twoAxisRates 1 = 0 := by
  have erase_zero : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [axisSize, testMean, drawExcess, DifferentialTreatmentTest.gap, twoAxisRates, evenLaw,
      Fin.sum_univ_two, erase_zero] <;> norm_num

/-- **Sanity check, with explicit numbers.** Two groups, two axes, and two equally likely kinds of
instruction. The target treats group `0` on axis `0` with mean excess `3/4`, and axis `1` shows no
excess. With `16384` instructions, `99` relabellings and level `1/20`, the registered Monte Carlo
test rejects with chance at least `19/20`. -/
theorem permutation_nondegenerate :
    19 / 20 ≤ testMean (iidLaw evenLaw 16384) fun zs =>
      mcRejectProb (Relabel (Fin 2) (Fin 16384)) statS
        (DifferentialTreatmentTest.excess (drawnRates twoAxisRates zs)) 99 (1 / 20) := by
  obtain ⟨mean, size_zero, size_one⟩ := twoAxisRates_values
  have power := mean_mcRejectProb_ge (G := Fin 2) (J := Fin 2) (δ := 3 / 4) (ν := 5 / 8)
    (c₀ := 0) (j₀ := 0) (by simp) replies_needed_nondegenerate.2.1 twoAxisRates_mem (by norm_num)
    (by rw [mean]; norm_num) (by norm_num)
    (fun j => by
      fin_cases j
      · exact Or.inr size_zero.ge
      · exact Or.inl size_one)
    (n := 16384) (by norm_num) 99 (a := 1 / 20) (by norm_num)
  refine le_trans ?_ power
  -- Every exponential in the bound is at most `exp(-11)`, which is below `1 / 50000`.
  have tiny : Real.exp (-11) ≤ 1 / 50000 := by
    have e_gt : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have power : (2.7 : ℝ) ^ 11 ≤ Real.exp 11 := by
      rw [show (11 : ℝ) = (11 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) e_gt 11
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) power)
  have each : ∀ x : ℝ, 11 ≤ x → Real.exp (-x) ≤ 1 / 50000 := fun x hx =>
    (Real.exp_le_exp.2 (by linarith)).trans tiny
  have first := each (((16384 : ℕ) : ℝ) * ((3 / 4) ^ 2 * (5 / 8) / 512)) (by norm_num)
  have second := each (((16384 : ℕ) : ℝ) * ((5 / 8) ^ 2 / 128)) (by norm_num)
  have third := each (((16384 : ℕ) : ℝ) * ((3 / 4) ^ 2 / 32)) (by norm_num)
  have fourth := each (((16384 : ℕ) : ℝ) * ((5 / 8) ^ 2 / 32)) (by norm_num)
  simp only [pValueBound, badSampleBound, Fintype.card_fin]
  push_cast at first second third fourth ⊢
  linarith

end LeanInterp.DifferentialTreatment.Consistency
