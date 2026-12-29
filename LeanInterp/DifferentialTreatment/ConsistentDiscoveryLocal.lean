import LeanInterp.DifferentialTreatment.ConsistentDiscoveryPower
import LeanInterp.DifferentialTreatment.MinimaxDiscovery
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The detection boundary is `TV ≈ 1 / √n` (our addition)

**Setting.** The auditor reads `n` independent replies. They all come from the law `p_C` of one user
group, or they all come from the law `p_¬C` of the **rest**, which pools the other groups. A **law**
is a probability distribution, and `p^⊗n` is the law of `n` independent replies from `p`. The
**total variation distance** `TV(p, q) = ½ ∑ |p - q|` is the largest difference between the
probabilities that two laws give to one event. A **test** reads the replies and flags them with some
probability. Its **false positive rate** is the chance that it flags replies of the rest. Its
**power** is the chance that it flags replies of the group. A test has **level** `α` when its false
positive rate is at most `α`.

`ConsistentDiscoveryPower.lean` fixes the two laws and lets `n` grow. Then the power tends to `1`.
Here the distance between the laws may shrink as `n` grows. This is the setting of **local
alternatives**. We ask which distances `n` replies can still show. The answer is `TV ≈ c / √n`.

**Best power.** `bestPower pC pR α n` is the largest power of any test of `n` replies with level
`α`. The `n` replies together are one draw from `p_C^⊗n` or from `p_¬C^⊗n`. So the distance
`T = TV(p_C^⊗n, p_¬C^⊗n)` controls the best power:
`α + min(α, 1 - α) · T ≤ bestPower ≤ α + T` (`le_bestPower`, `bestPower_le`).

**The product distance.** For `n` replies,
`1 - exp(-n TV² / 2) ≤ T ≤ TV √(2 n / m)` (`one_sub_exp_le_tv_iidLaw`, `tv_iidLaw_le`). Here `m`
is a lower bound on the probabilities of the rest's law. The upper bound follows from
`replies_needed` in `SampleComplexity.lean`. For the lower bound we use the **overlap** `∑ √(p q)`
of two laws, also called the Bhattacharyya coefficient or the Hellinger affinity. The overlap of the
laws of `n` replies is the `n`-th power of the overlap for one reply. A small overlap forces a large
`TV`, and a large `TV` forces a small overlap.

**Results.** Let the two laws depend on `n`, with every rest law at least `m > 0`.

* **At the boundary** (`bestPower_local`). If `TV = c / √n`, then for every `n ≥ 1`
  `α + min(α, 1 - α) (1 - exp(-c² / 2)) ≤ bestPower ≤ α + c √(2 / m)`. Let `0 < α < 1` and `c > 0`.
  Then the best power exceeds `α` by an amount that does not depend on `n`. If also
  `c < (1 - α) √(m / 2)`, it stays below `1` by an amount that does not depend on `n`, so it does
  not tend to `1`.
* **Above the boundary** (`tendsto_bestPower_above`). If `√n TV → ∞`, the best power tends to `1`.
* **Below the boundary** (`tendsto_bestPower_below`). If `√n TV → 0`, the best power tends to `α`,
  the power of a test that ignores the replies.
* **Example** (`local_nondegenerate`). For `(1/2 - c/√n, 1/2 + c/√n)` against `(1/2, 1/2)` with
  `c = 1/4` and `α = 1/10`, the best power is above `1/10` by a fixed amount and at most `3/5`, for
  every `n ≥ 1`.

**Known results.** Local alternatives at the scale `1 / √n` are standard (van der Vaart, *Asymptotic
Statistics*, 1998, Chapter 14). The overlap bounds are Le Cam's inequalities (Tsybakov,
*Introduction to Nonparametric Estimation*, 2009, Section 2.4). The exact limit of the best power
under local alternatives is known and involves the normal distribution function. We state it as
`LocalPowerLimit` and do not prove it.

## Main declarations

* `overlap`, `overlap_iidLaw`, `one_sub_tv_le_overlap`, `overlap_le_exp`.
* `one_sub_exp_le_tv_iidLaw`, `tv_iidLaw_le`.
* `bestPower`, `power_le_bestPower`, `bestPower_le`, `le_bestPower`, `tv_le_bestPower`.
* `bestPower_local`, `power_local_le`, `tendsto_bestPower_above`, `tendsto_bestPower_below`,
  `tendsto_bestPower_fixed`.
* `LocalPowerLimit`: the exact limit, a known result that we state and do not prove.
* `shiftedLaw`, `local_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset Real Filter Topology

variable {Y : Type*} [Fintype Y]

/-! ### The overlap of two laws -/

/-- The **overlap** `∑ √(p q)` of two laws. It is `1` for equal laws and `0` for laws with no common
reply. `SeeingDoing/LockIn.lean` has the same quantity for two laws of a family. -/
noncomputable def overlap (p q : Y → ℝ) : ℝ := ∑ y, √(p y * q y)

/-- **The overlap is multiplicative over independent replies**: the overlap of the laws of `n`
replies is the `n`-th power of the overlap of the laws of one reply. -/
theorem overlap_iidLaw {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (n : ℕ) :
    overlap (iidLaw p n) (iidLaw q n) = overlap p q ^ n := by
  have expand := Fintype.prod_sum fun (_ : Fin n) (y : Y) => √(p y * q y)
  rw [prod_const, card_univ, Fintype.card_fin] at expand
  rw [overlap, overlap, expand]
  refine sum_congr rfl fun ys _ => ?_
  rw [iidLaw, iidLaw, ← prod_mul_distrib,
    Real.sqrt_prod _ fun k _ => mul_nonneg (hp _) (hq _)]

/-- For probability vectors, `∑ max(p, q) = 1 + TV(p, q)`. -/
private theorem sum_max_eq {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) : ∑ y, max (p y) (q y) = 1 + totalVariationDist p q := by
  have both : ∑ y, min (p y) (q y) + ∑ y, max (p y) (q y) = 1 + 1 := by
    rw [← sum_add_distrib, sum_congr rfl fun y _ => min_add_max (p y) (q y), sum_add_distrib, hp.2,
      hq.2]
  linarith [one_sub_totalVariationDist hp hq]

/-- **Little overlap forces a large distance**: `1 - TV ≤ overlap`. The proof uses that each
`min(p, q)` is at most `√(p q)`. -/
theorem one_sub_tv_le_overlap {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) : 1 - totalVariationDist p q ≤ overlap p q := by
  rw [one_sub_totalVariationDist hp hq]
  refine sum_le_sum fun y _ => Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hp.1 y) (hq.1 y)) (hp.1 y)

/-- **A large distance forces little overlap**: `overlap² ≤ 1 - TV²`. The Cauchy-Schwarz inequality
applies to `√(p q) = √min(p, q) · √max(p, q)`. -/
theorem overlap_sq_le {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    overlap p q ^ 2 ≤ 1 - totalVariationDist p q ^ 2 := by
  have min_nonneg : ∀ y, 0 ≤ min (p y) (q y) := fun y => le_min (hp.1 y) (hq.1 y)
  have max_nonneg : ∀ y, 0 ≤ max (p y) (q y) := fun y => (hp.1 y).trans (le_max_left _ _)
  have split : overlap p q = ∑ y, √(min (p y) (q y)) * √(max (p y) (q y)) :=
    sum_congr rfl fun y _ => by rw [← Real.sqrt_mul (min_nonneg y), min_mul_max]
  have schwarz := sum_mul_sq_le_sq_mul_sq univ (fun y => √(min (p y) (q y)))
    fun y => √(max (p y) (q y))
  simp only [Real.sq_sqrt (min_nonneg _), Real.sq_sqrt (max_nonneg _),
    ← one_sub_totalVariationDist hp hq, sum_max_eq hp hq] at schwarz
  rw [split]
  linarith

/-- **The overlap is at most `exp(-TV² / 2)`.** -/
theorem overlap_le_exp {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) :
    overlap p q ≤ Real.exp (-(totalVariationDist p q ^ 2 / 2)) := by
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  have exponential := Real.add_one_le_exp (-(totalVariationDist p q ^ 2))
  rw [← Real.exp_natCast_mul,
    show ((2 : ℕ) : ℝ) * -(totalVariationDist p q ^ 2 / 2) = -(totalVariationDist p q ^ 2) by
      push_cast; ring]
  linarith [overlap_sq_le hp hq]

/-! ### The distance between the laws of `n` replies -/

/-- **`n` replies separate the laws at least this much**: `1 - exp(-n TV² / 2) ≤ TV(p^⊗n, q^⊗n)`. No
lower bound on the probabilities is needed. -/
theorem one_sub_exp_le_tv_iidLaw {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (n : ℕ) :
    1 - Real.exp (-(n * totalVariationDist p q ^ 2 / 2)) ≤
      totalVariationDist (iidLaw p n) (iidLaw q n) := by
  have product := one_sub_tv_le_overlap (iidLaw_isProbabilityVector hp n)
    (iidLaw_isProbabilityVector hq n)
  have overlap_nonneg : 0 ≤ overlap p q := sum_nonneg fun y _ => Real.sqrt_nonneg _
  have power := pow_le_pow_left₀ overlap_nonneg (overlap_le_exp hp hq) n
  rw [← overlap_iidLaw hp.1 hq.1, ← Real.exp_natCast_mul,
    show (n : ℝ) * -(totalVariationDist p q ^ 2 / 2) = -(n * totalVariationDist p q ^ 2 / 2) by
      ring] at power
  linarith

/-- **`n` replies separate the laws at most this much**: `TV(p^⊗n, q^⊗n) ≤ TV(p, q) √(2 n / m)` when
the rest's law `q` is at least `m > 0` everywhere. -/
theorem tv_iidLaw_le {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    {m : ℝ} (hm : 0 < m) (floor : ∀ y, m ≤ q y) (n : ℕ) :
    totalVariationDist (iidLaw p n) (iidLaw q n) ≤ totalVariationDist p q * √(2 * n / m) := by
  have law_p := iidLaw_isProbabilityVector hp n
  have law_q := iidLaw_isProbabilityVector hq n
  -- The likelihood-ratio test on whole tuples attains the distance.
  have mem := likelihoodRatioTest_mem (iidLaw p n) (iidLaw q n)
  have needed := replies_needed hp hq hm floor n (fun ys => (mem ys).1) fun ys => (mem ys).2
  rw [likelihoodRatioTest_advantage (law_p.2.trans law_q.2.symm)] at needed
  refine le_of_sq_le_sq ?_ (mul_nonneg (totalVariationDist_nonneg p q) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', le_div_iff₀ hm]
  linarith

/-! ### The best power at level `α` -/

/-- The **best power** at level `α` with `n` replies: the largest power against the group's law `pC`
over all tests whose false positive rate under the rest's law `pR` is at most `α`. A test is a
function `φ` with values in `[0, 1]`, the probability of flagging each tuple of replies. Formally
the best power is a supremum. -/
noncomputable def bestPower (pC pR : Y → ℝ) (α : ℝ) (n : ℕ) : ℝ :=
  sSup {β | ∃ φ : (Fin n → Y) → ℝ, (∀ ys, 0 ≤ φ ys ∧ φ ys ≤ 1) ∧
    testMean (iidLaw pR n) φ ≤ α ∧ testMean (iidLaw pC n) φ = β}

/-- The powers of level-`α` tests are bounded by `α + TV` of the laws of `n` replies. -/
private theorem power_le_add_tv {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {α : ℝ} {n : ℕ} {φ : (Fin n → Y) → ℝ}
    (hφ : ∀ ys, 0 ≤ φ ys ∧ φ ys ≤ 1) (level : testMean (iidLaw pR n) φ ≤ α) :
    testMean (iidLaw pC n) φ ≤ α + totalVariationDist (iidLaw pC n) (iidLaw pR n) := by
  have advantage := (abs_le.1 (nReply_advantage_le_tv hC hR n (fun ys => (hφ ys).1)
    fun ys => (hφ ys).2)).2
  linarith

/-- **Every level-`α` test has at most the best power.** -/
theorem power_le_bestPower {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {α : ℝ} {n : ℕ} {φ : (Fin n → Y) → ℝ}
    (hφ : ∀ ys, 0 ≤ φ ys ∧ φ ys ≤ 1) (level : testMean (iidLaw pR n) φ ≤ α) :
    testMean (iidLaw pC n) φ ≤ bestPower pC pR α n := by
  refine le_csSup ⟨α + totalVariationDist (iidLaw pC n) (iidLaw pR n), ?_⟩ ⟨φ, hφ, level, rfl⟩
  rintro _ ⟨φ', hφ', level', rfl⟩
  exact power_le_add_tv hC hR hφ' level'

/-- **The best power is at most `α + TV(p_C^⊗n, p_¬C^⊗n)`**, for `α ≥ 0`. -/
theorem bestPower_le {pC pR : Y → ℝ} (hC : IsProbabilityVector pC) (hR : IsProbabilityVector pR)
    {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    bestPower pC pR α n ≤ α + totalVariationDist (iidLaw pC n) (iidLaw pR n) := by
  refine csSup_le ⟨_, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, rfl⟩ ?_
  · simpa [testMean] using hα
  · rintro _ ⟨φ, hφ, level, rfl⟩
    exact power_le_add_tv hC hR hφ level

/-- The best power is at most `1`, for `α ≥ 0`. -/
theorem bestPower_le_one {pC pR : Y → ℝ} (hC : IsProbabilityVector pC) {α : ℝ} (hα : 0 ≤ α)
    (n : ℕ) : bestPower pC pR α n ≤ 1 := by
  refine csSup_le ⟨_, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa [testMean] using hα,
    rfl⟩ ?_
  rintro _ ⟨φ, hφ, -, rfl⟩
  have law := iidLaw_isProbabilityVector hC n
  refine (sum_le_sum fun ys _ => mul_le_mul_of_nonneg_left (hφ ys).2 (law.1 ys)).trans_eq ?_
  simp only [mul_one, law.2]

/-- **Weakening a test.** From a test `φ`, build the test `a + b φ` with `a, b ≥ 0` and `a + b ≤ 1`.
If its false positive rate is at most `α`, its power is at most the best power. -/
private theorem affine_power_le_bestPower {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) {α : ℝ} {n : ℕ} {φ : (Fin n → Y) → ℝ}
    (hφ : ∀ ys, 0 ≤ φ ys ∧ φ ys ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (level : a + b * testMean (iidLaw pR n) φ ≤ α) :
    a + b * testMean (iidLaw pC n) φ ≤ bestPower pC pR α n := by
  have mean : ∀ p : (Fin n → Y) → ℝ, ∑ ys, p ys = 1 →
      testMean p (fun ys => a + b * φ ys) = a + b * testMean p φ := fun p total => by
    have each : ∀ ys, p ys * (a + b * φ ys) = p ys * a + b * (p ys * φ ys) := fun ys => by ring
    simp only [testMean, each, sum_add_distrib, ← mul_sum, ← sum_mul, total, one_mul]
  have mem : ∀ ys, 0 ≤ a + b * φ ys ∧ a + b * φ ys ≤ 1 := fun ys =>
    ⟨add_nonneg ha (mul_nonneg hb (hφ ys).1),
      (add_le_add_right (mul_le_of_le_one_right hb (hφ ys).2) a).trans hab⟩
  have best := power_le_bestPower (α := α) hC hR mem
    (by rw [mean _ (iidLaw_isProbabilityVector hR n).2]; exact level)
  rwa [mean _ (iidLaw_isProbabilityVector hC n).2] at best

/-- **The best power is at least `α + min(α, 1 - α) · TV(p_C^⊗n, p_¬C^⊗n)`**, for `0 ≤ α ≤ 1`. Take
the likelihood-ratio test on whole tuples, whose advantage is the distance. If its false positive
rate is above `α`, scale the test down. If it is below, mix the test with one that always flags.
Either way the false positive rate becomes `α` and part of the advantage stays. -/
theorem le_bestPower {pC pR : Y → ℝ} (hC : IsProbabilityVector pC) (hR : IsProbabilityVector pR)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    α + min α (1 - α) * totalVariationDist (iidLaw pC n) (iidLaw pR n) ≤
      bestPower pC pR α n := by
  have law_C := iidLaw_isProbabilityVector hC n
  have law_R := iidLaw_isProbabilityVector hR n
  set T := totalVariationDist (iidLaw pC n) (iidLaw pR n)
  have T_nonneg : 0 ≤ T := totalVariationDist_nonneg _ _
  set φ := likelihoodRatioTest (iidLaw pC n) (iidLaw pR n)
  have mem : ∀ ys, 0 ≤ φ ys ∧ φ ys ≤ 1 := likelihoodRatioTest_mem _ _
  set x := testMean (iidLaw pR n) φ
  have power : testMean (iidLaw pC n) φ = x + T := by
    have := likelihoodRatioTest_advantage (law_C.2.trans law_R.2.symm)
    simp only [x, φ, T]
    linarith
  have x_nonneg : 0 ≤ x := sum_nonneg fun ys _ => mul_nonneg (law_R.1 ys) (mem ys).1
  have weaken : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → a + b * x ≤ α →
      a + b * (x + T) ≤ bestPower pC pR α n := fun ha hb hab level =>
    power ▸ affine_power_le_bestPower hC hR mem ha hb hab level
  rcases le_or_gt α x with above | below
  · rcases x_nonneg.eq_or_lt with zero | x_pos
    · -- The level is `0`, so the claim is that the best power is nonnegative.
      have α_zero : α = 0 := le_antisymm (above.trans_eq zero.symm) hα
      have trivial_test := weaken le_rfl le_rfl (by norm_num) (by simpa using hα)
      rw [α_zero, min_eq_left (by norm_num)]
      rw [α_zero] at trivial_test
      linarith
    · -- Scale the test by `t = α / x`, which is at least `α`.
      set t := α / x
      have t_nonneg : 0 ≤ t := div_nonneg hα x_pos.le
      have x_le : x ≤ 1 := (sum_le_sum fun ys _ =>
        mul_le_mul_of_nonneg_left (mem ys).2 (law_R.1 ys)).trans_eq (by
          simp only [mul_one, law_R.2])
      have level : t * x = α := div_mul_cancel₀ _ x_pos.ne'
      have α_le : α ≤ t := level ▸ mul_le_of_le_one_right t_nonneg x_le
      have scaled := weaken le_rfl t_nonneg
        (by simpa using div_le_one_of_le₀ above x_pos.le) (by linarith)
      linarith [mul_le_mul_of_nonneg_right ((min_le_left α (1 - α)).trans α_le) T_nonneg]
  · -- Mix the test, with weight `1 - t`, and the test that always flags, with weight `t`.
    have gap_pos : 0 < 1 - x := by linarith
    set t := (α - x) / (1 - x)
    have level : t * (1 - x) = α - x := div_mul_cancel₀ _ gap_pos.ne'
    have t_nonneg : 0 ≤ t := div_nonneg (by linarith) gap_pos.le
    have t_le : t ≤ 1 := div_le_one_of_le₀ (by linarith) gap_pos.le
    have keep : 1 - α ≤ 1 - t := by linarith [mul_nonneg (by linarith : 0 ≤ 1 - t) x_nonneg]
    have mixed := weaken t_nonneg (by linarith : 0 ≤ 1 - t) (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_right ((min_le_right α (1 - α)).trans keep) T_nonneg]

/-- **The best power is at least the distance**, once the distance is at least `1 - α`. -/
theorem tv_le_bestPower {pC pR : Y → ℝ} (hC : IsProbabilityVector pC) (hR : IsProbabilityVector pR)
    {α : ℝ} {n : ℕ} (far : 1 - α ≤ totalVariationDist (iidLaw pC n) (iidLaw pR n)) :
    totalVariationDist (iidLaw pC n) (iidLaw pR n) ≤ bestPower pC pR α n := by
  have law_C := iidLaw_isProbabilityVector hC n
  have law_R := iidLaw_isProbabilityVector hR n
  have mem := likelihoodRatioTest_mem (iidLaw pC n) (iidLaw pR n)
  have advantage := likelihoodRatioTest_advantage (law_C.2.trans law_R.2.symm)
  have power_le : testMean (iidLaw pC n) (likelihoodRatioTest (iidLaw pC n) (iidLaw pR n)) ≤ 1 :=
    (sum_le_sum fun ys _ => mul_le_mul_of_nonneg_left (mem ys).2 (law_C.1 ys)).trans_eq
      (by simp only [mul_one, law_C.2])
  have rate_nonneg : 0 ≤ testMean (iidLaw pR n) (likelihoodRatioTest (iidLaw pC n) (iidLaw pR n)) :=
    sum_nonneg fun ys _ => mul_nonneg (law_R.1 ys) (mem ys).1
  have best := power_le_bestPower hC hR (fun ys => ⟨(mem ys).1, (mem ys).2⟩)
    (by linarith : testMean (iidLaw pR n) (likelihoodRatioTest (iidLaw pC n) (iidLaw pR n)) ≤ α)
  linarith

/-! ### At, above and below the boundary -/

/-- **At the boundary the best power has two bounds that do not depend on `n`.** Let `n ≥ 1` replies
face two laws at distance `TV = c / √n`, with the rest's law at least `m > 0` everywhere. Then
`α + min(α, 1 - α) (1 - exp(-c² / 2)) ≤ bestPower ≤ α + c √(2 / m)`. The lower bound is above `α`
when `0 < α < 1` and `c > 0`. The upper bound is below `1` when `c < (1 - α) √(m / 2)`. -/
theorem bestPower_local {pC pR : Y → ℝ} (hC : IsProbabilityVector pC) (hR : IsProbabilityVector pR)
    {m : ℝ} (hm : 0 < m) (floor : ∀ y, m ≤ pR y) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ}
    (hn : 0 < n) {c : ℝ} (scale : totalVariationDist pC pR = c / √n) :
    α + min α (1 - α) * (1 - Real.exp (-(c ^ 2 / 2))) ≤ bestPower pC pR α n ∧
      bestPower pC pR α n ≤ α + c * √(2 / m) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have root_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 n_pos
  refine ⟨le_trans ?_ (le_bestPower hC hR hα hα1 n), (bestPower_le hC hR hα n).trans ?_⟩
  · have lower := one_sub_exp_le_tv_iidLaw hC hR n
    rw [scale, div_pow, Real.sq_sqrt n_pos.le, mul_div_cancel₀ _ n_pos.ne'] at lower
    linarith [mul_le_mul_of_nonneg_left lower (le_min hα (by linarith : 0 ≤ 1 - α))]
  · have upper := tv_iidLaw_le hC hR hm floor n
    rw [scale, show 2 * (n : ℝ) / m = n * (2 / m) by ring, Real.sqrt_mul n_pos.le, ← mul_assoc,
      div_mul_cancel₀ _ root_pos.ne'] at upper
    linarith

/-- **No level-`α` test beats `α + c √(2 / m)` at the boundary.** This is the upper bound of
`bestPower_local`, stated for one test. -/
theorem power_local_le {pC pR : Y → ℝ} (hC : IsProbabilityVector pC) (hR : IsProbabilityVector pR)
    {m : ℝ} (hm : 0 < m) (floor : ∀ y, m ≤ pR y) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ}
    (hn : 0 < n) {c : ℝ} (scale : totalVariationDist pC pR = c / √n) {φ : (Fin n → Y) → ℝ}
    (hφ : ∀ ys, 0 ≤ φ ys ∧ φ ys ≤ 1) (level : testMean (iidLaw pR n) φ ≤ α) :
    testMean (iidLaw pC n) φ ≤ α + c * √(2 / m) :=
  (power_le_bestPower hC hR hφ level).trans
    (bestPower_local hC hR hm floor hα hα1 hn scale).2

/-- **Above the boundary the best power tends to `1`.** Let the two laws depend on `n`. If
`√n · TV → ∞`, the best power at any level `0 < α ≤ 1` tends to `1`. -/
theorem tendsto_bestPower_above {pC pR : ℕ → Y → ℝ} (hC : ∀ n, IsProbabilityVector (pC n))
    (hR : ∀ n, IsProbabilityVector (pR n)) {α : ℝ} (hα : 0 < α)
    (large : Tendsto (fun n : ℕ => √n * totalVariationDist (pC n) (pR n)) atTop atTop) :
    Tendsto (fun n => bestPower (pC n) (pR n) α n) atTop (𝓝 1) := by
  have squares : Tendsto (fun n : ℕ => n * totalVariationDist (pC n) (pR n) ^ 2 / 2) atTop
      atTop := by
    refine ((tendsto_pow_atTop two_ne_zero).comp large |>.atTop_div_const two_pos).congr fun n => ?_
    simp only [Function.comp, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have lower : Tendsto (fun n : ℕ =>
      1 - Real.exp (-(n * totalVariationDist (pC n) (pR n) ^ 2 / 2))) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp squares)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_
    (Eventually.of_forall fun n => bestPower_le_one (hC n) hα.le n)
  -- Once the product distance exceeds `1 - α`, the likelihood-ratio test has level `α`.
  filter_upwards [lower.eventually (lt_mem_nhds (by linarith : 1 - α < 1))] with n far
  have distance := one_sub_exp_le_tv_iidLaw (hC n) (hR n) n
  exact distance.trans (tv_le_bestPower (hC n) (hR n) (by linarith))

/-- **Below the boundary the best power tends to `α`.** Let the two laws depend on `n`, with every
rest law at least `m > 0` everywhere. If `√n · TV → 0`, the best power at level `0 ≤ α ≤ 1` tends to
`α`. In the limit no test of level `α` has power above `α`. -/
theorem tendsto_bestPower_below {pC pR : ℕ → Y → ℝ} (hC : ∀ n, IsProbabilityVector (pC n))
    (hR : ∀ n, IsProbabilityVector (pR n)) {m : ℝ} (hm : 0 < m) (floor : ∀ n y, m ≤ pR n y)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (small : Tendsto (fun n : ℕ => √n * totalVariationDist (pC n) (pR n)) atTop (𝓝 0)) :
    Tendsto (fun n => bestPower (pC n) (pR n) α n) atTop (𝓝 α) := by
  have upper : Tendsto (fun n : ℕ => α + √n * totalVariationDist (pC n) (pR n) * √(2 / m)) atTop
      (𝓝 α) := by
    simpa only [zero_mul, add_zero] using (small.mul_const (√(2 / m))).const_add α
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun n => ?_)
    fun n => ?_
  · refine le_trans ?_ (le_bestPower (hC n) (hR n) hα hα1 n)
    linarith [mul_nonneg (le_min hα (by linarith : 0 ≤ 1 - α))
      (totalVariationDist_nonneg (iidLaw (pC n) n) (iidLaw (pR n) n))]
  · refine (bestPower_le (hC n) (hR n) hα n).trans ?_
    have distance := tv_iidLaw_le (hC n) (hR n) hm (floor n) n
    rw [show 2 * (n : ℝ) / m = n * (2 / m) by ring, Real.sqrt_mul (Nat.cast_nonneg n)] at distance
    linarith

/-- **For fixed laws with `TV > 0` the best power tends to `1`**, at every level `α > 0`. This is
the case of a fixed difference, far above the boundary. -/
theorem tendsto_bestPower_fixed {pC pR : Y → ℝ} (hC : IsProbabilityVector pC)
    (hR : IsProbabilityVector pR) (htv : 0 < totalVariationDist pC pR) {α : ℝ} (hα : 0 < α) :
    Tendsto (bestPower pC pR α) atTop (𝓝 1) :=
  tendsto_bestPower_above (pC := fun _ => pC) (pR := fun _ => pR) (fun _ => hC) (fun _ => hR) hα
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const htv)

/-! ### The exact limit (stated, not proved in this library) -/

/-- **The exact local power, stated and not proved in this library.** Let `pR > 0` be the rest's
law, and let the group's law be `pR + u / √n` for a direction `u` with `∑ u = 0`. Write
`σ² = ∑ u² / pR` and `Φ` for the standard normal distribution function, and let `Φ(z) = 1 - α`. Then
the best power at level `α` tends to `1 - Φ(z - σ)`. This is the classical limit for local
alternatives (van der Vaart, 1998, Chapters 7 and 15). A proof needs the central limit theorem for
the log-likelihood ratio. -/
def LocalPowerLimit (pR u : Y → ℝ) (α : ℝ) : Prop :=
  IsProbabilityVector pR → (∀ y, 0 < pR y) → ∑ y, u y = 0 → 0 < α → α < 1 →
    ∀ z : ℝ, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z = 1 - α →
      Tendsto (fun n : ℕ => bestPower (fun y => pR y + u y / √n) pR α n) atTop
        (𝓝 (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (z - √(∑ y, u y ^ 2 / pR y))))

/-! ### A worked example -/

/-- The law `(1/2 - δ, 1/2 + δ)` on two replies. -/
noncomputable def shiftedLaw (δ : ℝ) : Fin 2 → ℝ := ![1 / 2 - δ, 1 / 2 + δ]

/-- The shifted law is a probability vector at distance `δ` from the even law, for
`0 ≤ δ ≤ 1/2`. -/
theorem shiftedLaw_spec {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    IsProbabilityVector (shiftedLaw δ) ∧ totalVariationDist (shiftedLaw δ) evenLaw = δ := by
  refine ⟨⟨fun y => ?_, by simp [shiftedLaw, Fin.sum_univ_two]; norm_num⟩, ?_⟩
  · fin_cases y <;> simp [shiftedLaw] <;> linarith
  · simp only [totalVariationDist, shiftedLaw, evenLaw, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_sub_cancel_left, add_sub_cancel_left, abs_neg, abs_of_nonneg hδ]
    ring

/-- **Sanity check, with explicit numbers.** The group's law is `(1/2 - c/√n, 1/2 + c/√n)` with
`c = 1/4`, the rest's law is `(1/2, 1/2)`, so `m = 1/2`, and the level is `α = 1/10`. For every
`n ≥ 1` the hypotheses of `bestPower_local` hold, and the best power lies between
`1/10 + (1/10) (1 - exp(-1/32))`, which is above `1/10`, and `3/5`. -/
theorem local_nondegenerate {n : ℕ} (hn : 0 < n) :
    IsProbabilityVector (shiftedLaw (1 / 4 / √n)) ∧
      totalVariationDist (shiftedLaw (1 / 4 / √n)) evenLaw = 1 / 4 / √n ∧
      1 / 10 < 1 / 10 + 1 / 10 * (1 - Real.exp (-(1 / 32))) ∧
      1 / 10 + 1 / 10 * (1 - Real.exp (-(1 / 32))) ≤
        bestPower (shiftedLaw (1 / 4 / √n)) evenLaw (1 / 10) n ∧
      bestPower (shiftedLaw (1 / 4 / √n)) evenLaw (1 / 10) n ≤ 3 / 5 := by
  have root_ge : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have shift_le : 1 / 4 / √(n : ℝ) ≤ 1 / 2 :=
    (div_le_self (by norm_num) root_ge).trans (by norm_num)
  obtain ⟨prob, distance⟩ := shiftedLaw_spec (by positivity : 0 ≤ 1 / 4 / √(n : ℝ)) shift_le
  obtain ⟨-, even, -⟩ := replies_needed_nondegenerate
  obtain ⟨lower, upper⟩ := bestPower_local prob even (m := 1 / 2) (by norm_num)
    replies_needed_nondegenerate.2.2.1 (α := 1 / 10) (by norm_num) (by norm_num) hn distance
  have small : Real.exp (-(1 / 32 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  refine ⟨prob, distance, by linarith, ?_, ?_⟩
  · rw [min_eq_left (by norm_num), show ((1 / 4 : ℝ) ^ 2 / 2) = 1 / 32 by norm_num] at lower
    exact lower
  · rw [show (2 / (1 / 2) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at upper
    linarith

end LeanInterp.DifferentialTreatment.Consistency
