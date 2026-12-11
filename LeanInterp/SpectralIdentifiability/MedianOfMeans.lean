import Mathlib

/-!
# Median of means (Theorem 7.2)

Paper: Dhor and Chen, arXiv 2608.10172, Section 7.2, Theorem 7.2, equations (61) and (62), and
Remark 7.3.

**The idea.** Real activations have heavy tails, so an average of many samples can be thrown off
by a few huge ones. **Median of means** is the standard repair. Split the `M` samples into `K`
blocks, average inside each block, and report the median of the `K` block averages. A block
average is **good** when it lands within `r` of the truth. If more than half the blocks are
good, the median is good too, whatever the bad blocks do. Each block is good with probability
at least `3/4` by Chebyshev's inequality, which needs only a second moment. Hoeffding's
inequality then makes "at most half the blocks are good" exponentially unlikely in `K`. With
`K ≥ 8 log(1/δ)` blocks, the failure probability is at most `δ`.

The paper applies this to Gramian matrices, with the **geometric median** in Frobenius norm in
place of the scalar median (Minsker's theorem, (62)). We prove the scalar argument in full. The
matrix bound is not in Mathlib; we state it as the named hypothesis
`MinskerGeometricMedianBound`, for use in the conditional form of Theorem 7.2.

## Main declarations

* `IsMedian`, `exists_isMedian`: a median of `K` reals, and its existence for `K ≥ 1`.
* `abs_sub_le_of_isMedian`: the deterministic step. If more than half the values are within `r`
  of `t`, so is any median.
* `badBlock_prob_le_quarter`: Chebyshev's step. A variance at most `r²/4` makes a block bad
  with probability at most `1/4`.
* `median_concentration`: Hoeffding's step. Independent blocks, each bad with probability at
  most `1/4`, give a median that is bad with probability at most `exp(-K/8)`.
* `median_concentration_delta`: the same with `K ≥ 8 log(1/δ)`, failure at most `δ`.
* `IsGeometricMedian`, `MinskerGeometricMedianBound`: the matrix step, open.
* `medianOfMeans_nondegenerate`: sanity checks.
-/

namespace LeanInterp.SpectralIdentifiability

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ## The deterministic step -/

/-- **A median of `K` reals.** At least half the values lie at or below `m`, and at least half
lie at or above `m`. -/
def IsMedian {K : ℕ} (v : Fin K → ℝ) (m : ℝ) : Prop :=
  K ≤ 2 * (Finset.univ.filter fun k => v k ≤ m).card ∧
    K ≤ 2 * (Finset.univ.filter fun k => m ≤ v k).card

/-- **One side of the median step.** If more than half the values are within `r` of `t`, a
median cannot lie above `t + r`. The values at or above the median and the good values would be
disjoint, and together they would number more than `K`. -/
theorem le_add_of_isMedian {K : ℕ} {v : Fin K → ℝ} {m t r : ℝ} (hm : IsMedian v m)
    (hgood : K < 2 * (Finset.univ.filter fun k => |v k - t| ≤ r).card) : m ≤ t + r := by
  by_contra hlt
  rw [not_le] at hlt
  set good := Finset.univ.filter fun k => |v k - t| ≤ r
  set high := Finset.univ.filter fun k => m ≤ v k
  have hdisj : Disjoint good high := by
    rw [Finset.disjoint_filter]
    intro k _ hk hmk
    have h1 := (abs_le.1 hk).2
    linarith
  have hunion : (good ∪ high).card ≤ K := by
    simpa using Finset.card_le_univ (good ∪ high)
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  have hhigh : K ≤ 2 * high.card := by convert hm.2
  omega

/-- **The other side of the median step.** If more than half the values are within `r` of `t`,
a median cannot lie below `t - r`. -/
theorem sub_le_of_isMedian {K : ℕ} {v : Fin K → ℝ} {m t r : ℝ} (hm : IsMedian v m)
    (hgood : K < 2 * (Finset.univ.filter fun k => |v k - t| ≤ r).card) : t - r ≤ m := by
  by_contra hlt
  rw [not_le] at hlt
  set good := Finset.univ.filter fun k => |v k - t| ≤ r
  set low := Finset.univ.filter fun k => v k ≤ m
  have hdisj : Disjoint good low := by
    rw [Finset.disjoint_filter]
    intro k _ hk hkm
    have h1 := (abs_le.1 hk).1
    linarith
  have hunion : (good ∪ low).card ≤ K := by
    simpa using Finset.card_le_univ (good ∪ low)
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  have hlow : K ≤ 2 * low.card := by convert hm.1
  omega

/-- **The deterministic median step** (proof of Theorem 7.2). If strictly more than half of the
values `v k` are within `r` of `t`, then every median is within `r` of `t`. -/
theorem abs_sub_le_of_isMedian {K : ℕ} {v : Fin K → ℝ} {m t r : ℝ} (hm : IsMedian v m)
    (hgood : K < 2 * (Finset.univ.filter fun k => |v k - t| ≤ r).card) : |m - t| ≤ r :=
  abs_le.2 ⟨by linarith [sub_le_of_isMedian hm hgood], by linarith [le_add_of_isMedian hm hgood]⟩

/-- **A median exists** for `K ≥ 1` values. Take the smallest value `m` with at least half the
values at or below it. Every value strictly below `m` lies at or below the largest such value,
which fails the defining property, so fewer than half lie below `m`. -/
theorem exists_isMedian {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) : ∃ m, IsMedian v m := by
  classical
  set S := (Finset.univ.image v).filter
    fun x => K ≤ 2 * (Finset.univ.filter fun k => v k ≤ x).card with hS
  have hne : S.Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ v
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩)
    refine ⟨v j, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem v (Finset.mem_univ j), ?_⟩⟩
    have hall : (Finset.univ.filter fun k => v k ≤ v j) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ => hj k (Finset.mem_univ k)
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  set m := S.min' hne
  have hmS : m ∈ S := S.min'_mem hne
  refine ⟨m, (Finset.mem_filter.1 hmS).2, ?_⟩
  set below := Finset.univ.filter fun k => v k < m
  have hsplit : below.card + (Finset.univ.filter fun k => m ≤ v k).card = K := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun k => v k < m)
    simpa [not_lt] using h
  suffices hbelow : 2 * below.card < K by omega
  rcases below.eq_empty_or_nonempty with hempty | hbne
  · rw [hempty, Finset.card_empty]
    omega
  · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image below v hbne
    have hjlt : v j < m := (Finset.mem_filter.1 hj).2
    have heq : below = Finset.univ.filter fun k => v k ≤ v j := by
      ext k
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hk => hjmax k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩),
        fun hk => lt_of_le_of_lt hk hjlt⟩
    have hnotS : v j ∉ S := fun hjS => absurd (S.min'_le (v j) hjS) (not_le.2 hjlt)
    rw [heq]
    by_contra hge
    exact hnotS (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem v (Finset.mem_univ j),
      by omega⟩)

/-! ## The probabilistic steps -/

/-- **The bad set.** A value `z` is bad when it lies farther than `r` from the truth `t`. -/
def badSet (t r : ℝ) : Set ℝ := {z | r < |z - t|}

/-- The bad set is measurable. -/
theorem measurableSet_badSet (t r : ℝ) : MeasurableSet (badSet t r) :=
  measurableSet_lt measurable_const (by fun_prop)

/-- **The bad indicator.** It is `1` on a bad value and `0` on a good one. -/
noncomputable def badIndicator (t r z : ℝ) : ℝ := (badSet t r).indicator 1 z

/-- The bad indicator is measurable. -/
theorem measurable_badIndicator (t r : ℝ) : Measurable (badIndicator t r) :=
  measurable_const.indicator (measurableSet_badSet t r)

/-- The sum of the bad indicators counts the bad values. -/
theorem sum_badIndicator {K : ℕ} (v : Fin K → ℝ) (t r : ℝ) :
    ∑ k, badIndicator t r (v k) = (Finset.univ.filter fun k => r < |v k - t|).card := by
  simp only [badIndicator, badSet, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [Finset.sum_boole]

/-- **A bad median forces at least half the blocks to be bad.** This is the contrapositive of
`abs_sub_le_of_isMedian`, counted with the bad indicators. -/
theorem half_le_sum_badIndicator {K : ℕ} {v : Fin K → ℝ} {m t r : ℝ} (hm : IsMedian v m)
    (hbad : r < |m - t|) : (K : ℝ) / 2 ≤ ∑ k, badIndicator t r (v k) := by
  have hnot : ¬ K < 2 * (Finset.univ.filter fun k => |v k - t| ≤ r).card :=
    fun h => absurd (abs_sub_le_of_isMedian hm h) (not_le.2 hbad)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun k => |v k - t| ≤ r)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hsplit
  have hcount : K ≤ 2 * (Finset.univ.filter fun k => r < |v k - t|).card := by omega
  rw [sum_badIndicator]
  have hcast : (K : ℝ) ≤ 2 * ((Finset.univ.filter fun k => r < |v k - t|).card : ℝ) := by
    exact_mod_cast hcount
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Chebyshev's step** (proof of Theorem 7.2). A block estimate whose variance is at most
`r²/4` is farther than `r` from its mean with probability at most `1/4`. The paper gets the
variance bound from the fourth-moment condition (61) and the block size. -/
theorem badBlock_prob_le_quarter [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    {r : ℝ} (hr : 0 < r) (hvar : variance Y μ ≤ r ^ 2 / 4) :
    μ.real {ω | r < |Y ω - μ[Y]|} ≤ 1 / 4 := by
  have hsub : {ω | r < |Y ω - μ[Y]|} ⊆ {ω | r ≤ |Y ω - μ[Y]|} :=
    Set.ofPred_subset_ofPred.2 fun _ hω => hω.le
  have hcheb := meas_ge_le_variance_div_sq hY hr
  have hratio : variance Y μ / r ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc μ.real {ω | r < |Y ω - μ[Y]|} ≤ μ.real {ω | r ≤ |Y ω - μ[Y]|} := measureReal_mono hsub
    _ ≤ variance Y μ / r ^ 2 := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal
          (div_nonneg (variance_nonneg _ _) (sq_nonneg r)) hcheb
    _ ≤ 1 / 4 := hratio

/-- A bad indicator takes values in `[0, 1]`. -/
theorem badIndicator_mem_Icc (t r z : ℝ) : badIndicator t r z ∈ Set.Icc 0 1 := by
  unfold badIndicator Set.indicator
  split_ifs <;> simp

/-- **The mean of a bad indicator is the probability of a bad block.** -/
theorem integral_badIndicator_comp {Y : Ω → ℝ} (hY : Measurable Y) {t r : ℝ} :
    μ[fun ω => badIndicator t r (Y ω)] = μ.real {ω | r < |Y ω - t|} := by
  have hpre : MeasurableSet (Y ⁻¹' badSet t r) := hY (measurableSet_badSet t r)
  have hYeq : (fun ω => badIndicator t r (Y ω)) = (Y ⁻¹' badSet t r).indicator 1 :=
    funext fun _ => rfl
  rw [hYeq, integral_indicator_one hpre]
  rfl

/-- **The Hoeffding exponent.** With `K` summands of sub-Gaussian parameter `((1 - 0)/2)² = 1/4`
and threshold `K/4`, the exponent `-(K/4)² / (2 · K/4)` equals `-K/8`. -/
theorem hoeffding_exponent (K : ℕ) :
    -((K : ℝ) / 4) ^ 2 /
      (2 * ((∑ _k ∈ (Finset.univ : Finset (Fin K)), (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      -(K : ℝ) / 8 := by
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
    simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun _ _ => hc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos K with hK | hK
  · simp [hK]
  · have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    field_simp
    ring

/-- **Hoeffding's step** (proof of Theorem 7.2). Let `Z k` be `K` independent block estimates of
`t`, each farther than `r` from `t` with probability at most `1/4`. Then any median of the block
estimates is farther than `r` from `t` with probability at most `exp(-K/8)`. The bad indicators
are bounded, so Hoeffding's inequality bounds the chance that at least half are `1`. -/
theorem median_concentration [IsProbabilityMeasure μ] {K : ℕ} (Z : Fin K → Ω → ℝ)
    (hZ : ∀ k, Measurable (Z k)) (hind : iIndepFun Z μ) {t r : ℝ}
    (hbad : ∀ k, μ.real {ω | r < |Z k ω - t|} ≤ 1 / 4) (m : Ω → ℝ)
    (hm : ∀ ω, IsMedian (fun k => Z k ω) (m ω)) :
    μ.real {ω | r < |m ω - t|} ≤ Real.exp (-(K : ℝ) / 8) := by
  set Y : Fin K → Ω → ℝ := fun k ω => badIndicator t r (Z k ω) with hYdef
  have hYmeas : ∀ k, Measurable (Y k) := fun k => (measurable_badIndicator t r).comp (hZ k)
  have hYmean : ∀ k, μ[Y k] ≤ 1 / 4 := fun k => (integral_badIndicator_comp (hZ k)).trans_le
    (hbad k)
  have hsubG : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasSubgaussianMGF (fun ω => Y k ω - μ[Y k]) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ :=
    fun k _ => hasSubgaussianMGF_of_mem_Icc (hYmeas k).aemeasurable
      (ae_of_all _ fun ω => badIndicator_mem_Icc t r (Z k ω))
  have hg : ∀ k, Measurable (fun z => badIndicator t r z - μ[Y k]) :=
    fun k => (measurable_badIndicator t r).sub_const _
  have hindX : iIndepFun (fun k ω => Y k ω - μ[Y k]) μ := by
    have h := hind.comp (γ := fun _ => ℝ) (fun k z => badIndicator t r z - μ[Y k]) hg
    exact h
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindX hsubG
    (ε := (K : ℝ) / 4) (by positivity)
  have hsub : {ω | r < |m ω - t|} ⊆
      {ω | (K : ℝ) / 4 ≤ ∑ k ∈ Finset.univ, (Y k ω - μ[Y k])} := by
    intro ω hω
    have hhalf := half_le_sum_badIndicator (hm ω) hω
    have hmeans : ∑ k, μ[Y k] ≤ (K : ℝ) / 4 := by
      calc ∑ k, μ[Y k] ≤ ∑ _k : Fin K, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ => hYmean k
        _ = (K : ℝ) / 4 := by simp [div_eq_mul_inv]
    have hsum : ∑ k, (Y k ω - μ[Y k]) = ∑ k, badIndicator t r (Z k ω) - ∑ k, μ[Y k] :=
      Finset.sum_sub_distrib _ _
    change (K : ℝ) / 4 ≤ ∑ k, (Y k ω - μ[Y k])
    linarith
  calc μ.real {ω | r < |m ω - t|}
      ≤ μ.real {ω | (K : ℝ) / 4 ≤ ∑ k ∈ Finset.univ, (Y k ω - μ[Y k])} := measureReal_mono hsub
    _ ≤ _ := hhoeff
    _ = Real.exp (-(K : ℝ) / 8) := by rw [hoeffding_exponent K]

/-- **The block count of Theorem 7.2.** With `K ≥ 8 log(1/δ)` blocks, the failure probability
`exp(-K/8)` of `median_concentration` is at most `δ`. -/
theorem exp_neg_div_eight_le {K δ : ℝ} (hδ : 0 < δ) (hK : 8 * Real.log (1 / δ) ≤ K) :
    Real.exp (-K / 8) ≤ δ := by
  have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  calc Real.exp (-K / 8) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 (by linarith)
    _ = δ := Real.exp_log hδ

/-- **The scalar median-of-means guarantee** (Theorem 7.2, scalar form). Under the hypotheses of
`median_concentration` and with `K ≥ 8 log(1/δ)` blocks, the median is within `r` of `t` except
on an event of probability at most `δ`. -/
theorem median_concentration_delta [IsProbabilityMeasure μ] {K : ℕ} (Z : Fin K → Ω → ℝ)
    (hZ : ∀ k, Measurable (Z k)) (hind : iIndepFun Z μ) {t r δ : ℝ}
    (hbad : ∀ k, μ.real {ω | r < |Z k ω - t|} ≤ 1 / 4) (m : Ω → ℝ)
    (hm : ∀ ω, IsMedian (fun k => Z k ω) (m ω)) (hδ : 0 < δ)
    (hK : 8 * Real.log (1 / δ) ≤ K) :
    μ.real {ω | r < |m ω - t|} ≤ δ :=
  (median_concentration Z hZ hind hbad m hm).trans (exp_neg_div_eight_le hδ hK)

/-! ## The matrix step (open) -/

section Matrix

open scoped Matrix.Norms.Frobenius

/-- **A geometric median** of `K` matrices in Frobenius norm (equation (62)). It minimises the
sum of the Frobenius distances to the `K` matrices. -/
def IsGeometricMedian {n K : ℕ} (G : Fin K → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ Y, ∑ k, ‖X - G k‖ ≤ ∑ k, ‖Y - G k‖

/-- **Minsker's geometric-median-of-means bound (open)** (Theorem 7.2, equation (62); Minsker,
Theorem 3.1). Take `K` independent block Gramians on a probability space, each with mean square
Frobenius error at most `v` around the target. Take `K ≥ 8 log(1/δ)` blocks. Then any geometric
median of the blocks is farther than `C √v` from the target with probability at most `δ`. The
paper uses `v = κ₄ (N + p)² / m` with block size `m = ⌊M/K⌋`, which turns `C √v` into
`C⋆ √(κ₄ (N + p)² K / M)`, and takes `C⋆ = 11`. We do not check that constant. Mathlib has
neither geometric medians nor Minsker's theorem, so this stays a hypothesis. -/
def MinskerGeometricMedianBound (C : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n K : ℕ)
    (blocks : Fin K → Ω → Matrix (Fin n) (Fin n) ℂ) (target : Matrix (Fin n) (Fin n) ℂ)
    (v δ : ℝ), 0 < δ → 8 * Real.log (1 / δ) ≤ K → (∀ k, Measurable (blocks k)) →
    iIndepFun blocks μ →
    (∀ k, Integrable (fun ω => ‖blocks k ω - target‖ ^ 2) μ) →
    (∀ k, ∫ ω, ‖blocks k ω - target‖ ^ 2 ∂μ ≤ v) →
    ∀ med : Ω → Matrix (Fin n) (Fin n) ℂ, (∀ ω, IsGeometricMedian (fun k => blocks k ω) (med ω)) →
    μ.real {ω | C * √v < ‖med ω - target‖} ≤ δ

end Matrix

/-! ## Sanity checks -/

/-- **Sanity check for the median step.** For the values `(0, 1, 5)`, the value `1` is a median.
Two of the three values lie within `1` of `t = 1/2`, more than half, and indeed the median is
within `1` of `t`. -/
theorem medianOfMeans_nondegenerate :
    IsMedian (![0, 1, 5] : Fin 3 → ℝ) 1 ∧
      3 < 2 * (Finset.univ.filter fun k => |(![0, 1, 5] : Fin 3 → ℝ) k - 1 / 2| ≤ 1).card ∧
      |(1 : ℝ) - 1 / 2| ≤ 1 := by
  have hlow : (Finset.univ.filter fun k => (![0, 1, 5] : Fin 3 → ℝ) k ≤ 1) = {0, 1} := by
    ext k
    fin_cases k <;> norm_num
  have hhigh : (Finset.univ.filter fun k => (1 : ℝ) ≤ (![0, 1, 5] : Fin 3 → ℝ) k) = {1, 2} := by
    ext k
    fin_cases k <;> norm_num
  have hgood : (Finset.univ.filter fun k => |(![0, 1, 5] : Fin 3 → ℝ) k - 1 / 2| ≤ 1) =
      {0, 1} := by
    ext k
    fin_cases k <;> norm_num [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, by norm_num [abs_le]⟩
  · rw [hlow]
    decide
  · rw [hhigh]
    decide
  · rw [hgood]
    decide

/-- **A skewed coin**, which shows heads (`true`) with probability `1/4`. -/
noncomputable def skewedCoin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩

/-- The skewed coin is a probability measure. -/
instance : IsProbabilityMeasure skewedCoin := by
  unfold skewedCoin
  infer_instance

/-- **A block estimate driven by the coin.** It reads `5` on heads and the truth `2` on tails. -/
def coinBlock (b : Bool) : ℝ := if b then 5 else 2

/-- **Sanity check for the probabilistic hypotheses.** Three independent skewed coins drive three
block estimates of the truth `t = 2`. They are independent, and each is bad (farther than `1`
from `2`) with probability `1/4`. So the hypotheses of `median_concentration` hold for genuinely
random blocks. -/
theorem median_concentration_hypotheses_nondegenerate :
    iIndepFun (fun (k : Fin 3) (ω : Fin 3 → Bool) => coinBlock (ω k))
        (Measure.pi fun _ => skewedCoin) ∧
      ∀ k : Fin 3, (Measure.pi fun _ => skewedCoin).real
        {ω : Fin 3 → Bool | (1 : ℝ) < |coinBlock (ω k) - 2|} ≤ 1 / 4 := by
  refine ⟨iIndepFun_pi (X := fun _ => coinBlock) fun _ => (measurable_of_finite _).aemeasurable,
    fun k => ?_⟩
  have hset : {ω : Fin 3 → Bool | (1 : ℝ) < |coinBlock (ω k) - 2|} =
      Function.eval k ⁻¹' ({true} : Set Bool) := by
    ext ω
    cases hω : ω k <;> norm_num [coinBlock, hω]
  have hpres := measurePreserving_eval (fun _ : Fin 3 => skewedCoin) k
  rw [hset, measureReal_def,
    hpres.measure_preimage (measurableSet_singleton true).nullMeasurableSet, ← measureReal_def,
    skewedCoin, bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by simp)]

end LeanInterp.SpectralIdentifiability
