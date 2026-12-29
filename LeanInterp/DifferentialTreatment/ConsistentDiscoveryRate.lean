import LeanInterp.DifferentialTreatment.ConsistentDiscovery
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# How fast the reported candidate becomes as good as the best (our addition to CDT, Eq. 1)

`ConsistentDiscovery.lean` shows that the empirical argmax of a finite search finds a best candidate
in the limit. This file bounds the **regret** after `n` rounds: the population value of the best
candidate minus the population value of the reported one. The regret says how much of the true
difference between groups the report leaves behind.

* **Slow rate, in probability** (`prob_regret_ge_le`, `prob_regret_lt`). The regret reaches `r` with
  probability at most `|F| exp(-n r² / 2)`. So with probability at least `1 - δ` it is below
  `√(2 log(|F| / δ) / n)`.
* **Slow rate, on average** (`mean_regret_le`). The expected regret is at most `√(2 log|F| / n)`.
  This holds with no margin, however close the runner-up is.
* **Fast rate** (`mean_regret_le_of_margin`). If the best candidate leads every other by `γ`, the
  report is exactly the best candidate except with probability `(|F| - 1) exp(-n γ² / 2)`. The
  expected regret is then at most that same number, which is exponentially small in `n`.

A **selection rule** `sel` maps the data to a reported candidate. We only ask that the report is an
empirical maximizer (`IsEmpiricalArgmax`), so every rule for breaking ties is allowed.

**Known results.** The slow rate is the standard bound for empirical risk minimization over a finite
class. The mean bound uses the exponential moment of a maximum. That a margin gives fast rates is
the theme of Mammen and Tsybakov (1999) and of Tsybakov (*Optimal aggregation of classifiers in
statistical learning*, 2004). Our
margin is the simplest case, a strict gap below the best candidate. We prove no lower bound for the
regret. For the related task of naming the treated one of `N` groups, `MinimaxDiscoveryFano.lean`
shows that a number of replies of order `log N` is needed.

`UniformDiscoverySelection.lean` bounds the same regret through the error of every single estimate.
Here we compare candidates in pairs, and we also treat the mean regret. Neither route is always
better. For the rate gap the route through every single estimate gives the exponent `n γ² / 4`,
and the pairs in `ConsistentDiscoveryAudit.lean` give `n γ² / 8`. The two files also sample
differently.

## Main declarations

* `IsEmpiricalArgmax`: a selection rule that reports an empirical maximizer.
* `prob_regret_ge_le`, `prob_regret_lt`.
* `exp_testMean_le`, `mean_exp_deviation_le`, `mean_regret_le`.
* `mean_regret_le_of_margin`.
-/

namespace LeanInterp.DifferentialTreatment.Consistency

open Finset Real Filter Topology

variable {Z F : Type*} [Fintype Z]

omit [Fintype Z] in
/-- A **selection rule** `sel` that always reports a candidate with the largest empirical value.
How it breaks ties is free. -/
def IsEmpiricalArgmax (h : F → Z → ℝ) {n : ℕ} (sel : (Fin n → Z) → F) : Prop :=
  ∀ zs, IsBest (empiricalValue h zs) (sel zs)

/-! ### The slow rate, in probability -/

/-- **Large regret is unlikely.** Some empirical maximizer has a value at least `r ≥ 0` below the
value of `e₀` with probability at most `|F| exp(-n r² / 2)`. We need no margin. -/
theorem prob_regret_ge_le [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) (e₀ : F) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    roundProb q n (fun zs => ∃ e, IsBest (empiricalValue h zs) e ∧
        r ≤ populationValue q h e₀ - populationValue q h e) ≤
      Fintype.card F * Real.exp (-(n * (r ^ 2 / 2))) := by
  classical
  -- The candidates within `r` of `e₀` have margin `r`, by definition.
  set S : Set F := {e | populationValue q h e₀ < populationValue q h e + r}
  have margin : HasMargin (populationValue q h) S r := ⟨e₀, fun e he => not_lt.1 he⟩
  refine (roundProb_mono hq fun zs => ?_).trans ((prob_best_notMem_le hq hh hr margin n).trans ?_)
  · rintro ⟨e, best, far⟩
    exact ⟨e, not_lt.2 (by linarith : populationValue q h e + r ≤ populationValue q h e₀), best⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

/-- **The value of the report is within `√(2 log(|F| / δ) / n)` of the best**, with probability at
least `1 - δ`, for `0 < δ ≤ 1` and at least one round. The statement covers every empirical
maximizer at once. -/
theorem prob_regret_lt [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) (e₀ : F) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {n : ℕ}
    (hn : 0 < n) :
    1 - δ ≤ roundProb q n fun zs => ∀ e, IsBest (empiricalValue h zs) e →
      populationValue q h e₀ - populationValue q h e <
        √(2 * Real.log (Fintype.card F / δ) / n) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have card_ge : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨e₀⟩
  have log_nonneg : 0 ≤ Real.log (Fintype.card F / δ) :=
    Real.log_nonneg ((one_le_div hδ).2 (hδ1.trans card_ge))
  set r := √(2 * Real.log (Fintype.card F / δ) / n)
  have fail := prob_regret_ge_le hq hh e₀ (Real.sqrt_nonneg _ : 0 ≤ r) n
  have value : (Fintype.card F : ℝ) * Real.exp (-(n * (r ^ 2 / 2))) = δ := by
    have exponent : n * (r ^ 2 / 2) = Real.log (Fintype.card F / δ) := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    rw [exponent, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    field_simp
  rw [value] at fail
  have complement := roundProb_add_not hq fun zs : Fin n → Z => ∃ e,
    IsBest (empiricalValue h zs) e ∧ r ≤ populationValue q h e₀ - populationValue q h e
  have same : roundProb q n (fun zs => ¬ ∃ e, IsBest (empiricalValue h zs) e ∧
      r ≤ populationValue q h e₀ - populationValue q h e) ≤
      roundProb q n fun zs => ∀ e, IsBest (empiricalValue h zs) e →
        populationValue q h e₀ - populationValue q h e < r :=
    roundProb_mono hq fun zs none e best => not_le.1 fun far => none ⟨e, best, far⟩
  linarith

/-! ### The slow rate, on average -/

/-- **Jensen's inequality for the exponential**, on a finite probability vector:
`exp(E X) ≤ E exp(X)`. -/
theorem exp_testMean_le {Ω : Type*} [Fintype Ω] {P : Ω → ℝ} (hP : IsProbabilityVector P)
    (X : Ω → ℝ) : Real.exp (testMean P X) ≤ testMean P fun ω => Real.exp (X ω) := by
  have jensen := convexOn_exp.map_sum_le (t := univ) (w := P) (p := X) (fun ω _ => hP.1 ω) hP.2
    fun ω _ => Set.mem_univ _
  simpa only [smul_eq_mul, testMean] using jensen

omit [Fintype Z] in
/-- The deviation of the empirical difference between `e` and `e₀` from its population value, as a
sum of centered pair scores. -/
private theorem deviation_eq_sum (h : F → Z → ℝ) (e e₀ : F) (V : ℝ) {n : ℕ} (hn : 0 < n)
    (zs : Fin n → Z) : empiricalValue h zs e - empiricalValue h zs e₀ - V =
      2 / n * ∑ k, (pairScore h e e₀ (zs k) - (1 + V) / 2) := by
  have n_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  rw [sum_sub_distrib, sum_pairScore, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold empiricalValue
  field_simp
  ring

/-- **The exponential moment of an estimated difference.** Let `D` be the empirical value of `e`
minus that of `e₀`, minus the same difference of the population values. For every `t`,
`E exp(t D) ≤ exp(t² / (2 n))`. This is Hoeffding's lemma, one round at a time. -/
theorem mean_exp_deviation_le {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) (e e₀ : F) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    testMean (iidLaw q n) (fun zs => Real.exp (t * (empiricalValue h zs e - empiricalValue h zs e₀ -
        (populationValue q h e - populationValue q h e₀)))) ≤ Real.exp (t ^ 2 / (2 * n)) := by
  have n_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  set c := testMean q (pairScore h e e₀)
  have center : (1 + (populationValue q h e - populationValue q h e₀)) / 2 = c := by
    rw [show c = _ from testMean_pairScore hq h e e₀]
    ring
  -- The exponential splits into one factor per round.
  have split : ∀ zs : Fin n → Z, Real.exp (t * (empiricalValue h zs e - empiricalValue h zs e₀ -
      (populationValue q h e - populationValue q h e₀))) =
      ∏ k, Real.exp (t * (2 / n) * (pairScore h e e₀ (zs k) - c)) := fun zs => by
    rw [deviation_eq_sum h e e₀ _ hn, center, ← Real.exp_sum, ← mul_sum, mul_assoc]
  simp only [split, testMean]
  rw [sum_iidLaw_mul_prod q fun z => Real.exp (t * (2 / n) * (pairScore h e e₀ z - c))]
  have factor := sum_mul_exp_le hq (pairScore_mem hh e e₀) (t * (2 / n))
  have factor_nonneg : 0 ≤ ∑ z, q z * Real.exp (t * (2 / n) * (pairScore h e e₀ z - c)) :=
    sum_nonneg fun z _ => mul_nonneg (hq.1 z) (Real.exp_pos _).le
  refine (pow_le_pow_left₀ factor_nonneg factor n).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp
  ring

/-- The mean regret, bounded through the exponential moment with a free exponent `t > 0`:
`E(regret) ≤ log|F| / t + t / (2 n)`. -/
private theorem mean_regret_le_exponent [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q)
    {h : F → Z → ℝ} (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) (e₀ : F) {n : ℕ} (hn : 0 < n)
    {sel : (Fin n → Z) → F} (rule : IsEmpiricalArgmax h sel) {t : ℝ} (ht : 0 < t) :
    testMean (iidLaw q n) (fun zs => populationValue q h e₀ - populationValue q h (sel zs)) ≤
      Real.log (Fintype.card F) / t + t / (2 * n) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have card_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨e₀⟩)
  have law := iidLaw_isProbabilityVector hq n
  set dev : F → (Fin n → Z) → ℝ := fun e zs => empiricalValue h zs e - empiricalValue h zs e₀ -
    (populationValue q h e - populationValue q h e₀)
  set R : (Fin n → Z) → ℝ := fun zs => populationValue q h e₀ - populationValue q h (sel zs)
  -- The regret of the report is at most the deviation of the reported candidate.
  have regret_le : ∀ zs, R zs ≤ dev (sel zs) zs := fun zs => by
    simp only [R, dev]
    linarith [rule zs e₀]
  -- One term of a sum of positive terms is at most the sum.
  have exp_le : ∀ zs, Real.exp (t * R zs) ≤ ∑ e, Real.exp (t * dev e zs) := fun zs =>
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (regret_le zs) ht.le)).trans
      (single_le_sum (f := fun e => Real.exp (t * dev e zs)) (fun e _ => (Real.exp_pos _).le)
        (mem_univ (sel zs)))
  have moment : Real.exp (testMean (iidLaw q n) fun zs => t * R zs) ≤
      Fintype.card F * Real.exp (t ^ 2 / (2 * n)) := by
    refine (exp_testMean_le law _).trans ?_
    calc testMean (iidLaw q n) (fun zs => Real.exp (t * R zs))
        ≤ testMean (iidLaw q n) fun zs => ∑ e, Real.exp (t * dev e zs) :=
          sum_le_sum fun zs _ => mul_le_mul_of_nonneg_left (exp_le zs) (law.1 zs)
      _ = ∑ e, testMean (iidLaw q n) fun zs => Real.exp (t * dev e zs) := by
          simp only [testMean, mul_sum]
          exact sum_comm
      _ ≤ ∑ _e : F, Real.exp (t ^ 2 / (2 * n)) :=
          sum_le_sum fun e _ => mean_exp_deviation_le hq hh e e₀ t hn
      _ = Fintype.card F * Real.exp (t ^ 2 / (2 * n)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  -- Take logarithms and divide by `t`.
  have logs := Real.log_le_log (Real.exp_pos _) moment
  rw [Real.log_exp, Real.log_mul card_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at logs
  have scale : (testMean (iidLaw q n) fun zs => t * R zs) = t * testMean (iidLaw q n) R := by
    simp only [testMean, mul_sum]
    exact sum_congr rfl fun zs _ => by ring
  rw [scale] at logs
  have target : Real.log (Fintype.card F) / t + t / (2 * n) =
      (Real.log (Fintype.card F) + t ^ 2 / (2 * n)) / t := by
    field_simp
  rw [target, le_div_iff₀ ht]
  linarith

/-- **The expected regret is at most `√(2 log|F| / n)`.** Let the scores lie in `[0, 1]`. Let `e₀`
be any candidate, for example a best one, and let the report be an empirical maximizer over
`n ≥ 1` rounds. On average the population value of the report is at most `√(2 log|F| / n)` below
the value of `e₀`. We assume no margin. -/
theorem mean_regret_le [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) (e₀ : F) {n : ℕ} (hn : 0 < n)
    {sel : (Fin n → Z) → F} (rule : IsEmpiricalArgmax h sel) :
    testMean (iidLaw q n) (fun zs => populationValue q h e₀ - populationValue q h (sel zs)) ≤
      √(2 * Real.log (Fintype.card F) / n) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases (Nat.one_le_iff_ne_zero.2 (Fintype.card_pos_iff.2 ⟨e₀⟩).ne').eq_or_lt with one | many
  · -- With one candidate the report is `e₀` itself.
    have only : ∀ e, e = e₀ := fun e =>
      (Fintype.card_le_one_iff.1 one.ge) e e₀
    simp only [only, sub_self, testMean, mul_zero, sum_const_zero]
    exact Real.sqrt_nonneg _
  · set L := Real.log (Fintype.card F)
    have L_pos : 0 < L := Real.log_pos (by exact_mod_cast many)
    -- The exponent `t = √(2 n log|F|)` balances the two terms.
    set t := √(2 * n * L)
    have t_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
    have t_sq : t ^ 2 = 2 * n * L := Real.sq_sqrt (by positivity)
    refine (mean_regret_le_exponent hq hh e₀ hn rule t_pos).trans_eq ?_
    have balance : L / t + t / (2 * n) = t / n := by
      field_simp
      rw [t_sq]
      ring
    rw [balance, show 2 * L / n = 2 * n * L / (n : ℝ) ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq n_pos.le]

/-! ### The fast rate under a margin -/

/-- **With a margin the expected regret is exponentially small.** If `e₀` leads every other
candidate by `γ ≥ 0`, the expected regret of the report is at most `(|F| - 1) exp(-n γ² / 2)`. The
report is exactly `e₀` outside an event of that probability, and the regret is never above `1`. -/
theorem mean_regret_le_of_margin [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q)
    {h : F → Z → ℝ} (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) {e₀ : F} {γ : ℝ} (hγ : 0 ≤ γ)
    (lead : ∀ e ≠ e₀, populationValue q h e + γ ≤ populationValue q h e₀) {n : ℕ}
    {sel : (Fin n → Z) → F} (rule : IsEmpiricalArgmax h sel) :
    testMean (iidLaw q n) (fun zs => populationValue q h e₀ - populationValue q h (sel zs)) ≤
      ((Fintype.card F : ℝ) - 1) * Real.exp (-(n * (γ ^ 2 / 2))) := by
  refine le_trans ?_ (prob_wrong_le hq hh hγ lead n)
  refine sum_le_sum fun zs _ =>
    mul_le_mul_of_nonneg_left ?_ ((iidLaw_isProbabilityVector hq n).1 zs)
  dsimp only
  have value_mem : ∀ e, populationValue q h e ∈ Set.Icc (0 : ℝ) 1 := fun e =>
    ⟨sum_nonneg fun z _ => mul_nonneg (hq.1 z) (hh e z).1,
      (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hh e z).2 (hq.1 z)).trans_eq
        (by simp only [mul_one, hq.2])⟩
  split_ifs with wrong
  · linarith [(value_mem e₀).2, (value_mem (sel zs)).1]
  · have right : sel zs = e₀ := by
      by_contra ne
      exact wrong ⟨sel zs, ne, rule zs⟩
    rw [right, sub_self]

/-- **With a margin the selection rule reports exactly `e₀`** except with probability at most
`(|F| - 1) exp(-n γ² / 2)`. -/
theorem prob_sel_ne_le [Fintype F] {q : Z → ℝ} (hq : IsProbabilityVector q) {h : F → Z → ℝ}
    (hh : ∀ e z, h e z ∈ Set.Icc (0 : ℝ) 1) {e₀ : F} {γ : ℝ} (hγ : 0 ≤ γ)
    (lead : ∀ e ≠ e₀, populationValue q h e + γ ≤ populationValue q h e₀) {n : ℕ}
    {sel : (Fin n → Z) → F} (rule : IsEmpiricalArgmax h sel) :
    roundProb q n (fun zs => sel zs ≠ e₀) ≤
      ((Fintype.card F : ℝ) - 1) * Real.exp (-(n * (γ ^ 2 / 2))) :=
  (roundProb_mono hq fun zs ne => ⟨sel zs, ne, rule zs⟩).trans (prob_wrong_le hq hh hγ lead n)

end LeanInterp.DifferentialTreatment.Consistency
