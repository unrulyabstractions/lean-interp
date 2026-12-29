import LeanInterp.DifferentialTreatment.MinimaxDiscovery
import LeanInterp.KLChain.TwoStage

/-!
# Fano's inequality, and naming one group among `N` (our addition)

The two-point bound of `MinimaxDiscovery.lean` does not depend on the number of groups. **Fano's
inequality** gives a bound that grows with it. Suppose the truth is one of `M` hypotheses, drawn
uniformly. Hypothesis `j` gives the data law `P j`. If the data carry little information about `j`,
every rule errs often:

  `average error ≥ 1 - (I + log 2) / log M`.

Here `I` is the **mutual information** between the hypothesis and the data. For a uniform hypothesis
it is the average divergence `(1/M) ∑ⱼ D(P j ‖ P̄)` from the laws to their average `P̄`. For `M = 2`
the right side is at most `0`, so the bound says nothing. It is useful when `log M` is much larger
than `I + log 2`.

**A reference law suffices.** A law `Q` **dominates** `P j` when `P j x = 0` wherever `Q x = 0`. We
prove the inequality with `I` replaced by the average divergence to any law `Q` that dominates every
`P j` (`fano_averageError_ge`). The choice `Q = P̄` gives the usual form
(`fano_uniformInformation`). It is also the strongest choice, because `I` is the smallest of these
averages (`averageKL_eq`, `uniformInformation_le_averageKL`). Taking `Q` to be one of the hypotheses
gives the bound with the largest pairwise divergence (`uniformInformation_le_of_pairwise`,
`fano_pairwise`).

**The proof.** Let `a, b ≥ 0`, with `a = 0` if `b = 0`. Then `a log (a / b) ≥ a t + a - b e^t` for
every `t` (`mul_add_sub_le_mul_log_div`). Let `ψ(x, j)` be the probability that the rule answers `j`
on the data `x`. We take `a = P j x`, `b = Q x` and `t = ψ(x, j) log M - log 2`. Then we sum over
`x` and `j`. Randomized rules need no extra step.

**The consequence for naming.** Take one treated group among `N ≥ 2`, and let `p ≠ q` and `q > 0`.
We compare each data law with the untreated law. The divergence is `n D(p ‖ q)` for `n` replies per
group. So naming the treated group at error `δ` needs `n ≥ ((1 - δ) log N - log 2) / D(p ‖ q)`
replies per group (`CanName.fano`, `CanName.fano_div`). For fixed laws this grows like `log N`. If
`q ≥ m > 0`, then `D(p ‖ q) ≤ 4 TV² / m`, and `n` is at least of order `m log N / TV²`
(`CanName.fano_tv`).

This is the weak form of the inequality. It has `log 2` for the entropy of the error and `log M` for
`log (M - 1)`.

Fano's inequality is classical (Fano 1961; Cover and Thomas, second edition, Theorem 2.10.1), and so
is its use for lower bounds with a reference law (Yu 1997; Tsybakov 2009, Section 2.7). Mathlib does
not have it.

## Main declarations

* `averageError`, `averageKL`, `mixtureLaw`, `uniformInformation`.
* `mul_add_sub_le_mul_log_div`, `sum_success_mul_log_le`, `fano_averageError_ge`,
  `fano_exists_errorProb_ge`.
* `averageKL_eq`, `uniformInformation_le_averageKL`, `uniformInformation_le_of_pairwise`,
  `fano_uniformInformation`, `fano_pairwise`.
* `namingError_fano`, `CanName.fano`, `CanName.fano_div`, `CanName.fano_tv`.
* `uniformInformation_nondegenerate`, `fano_nondegenerate`, `fano_pairwise_nondegenerate`: explicit
  numbers.
-/

namespace LeanInterp.DifferentialTreatment

open Finset KLChain

/-! ### Fano's inequality with a reference law -/

section Fano

variable {J X : Type*} [Fintype J] [Fintype X]

/-- The **average error** of the rule `ψ` when the truth is drawn uniformly from `J`. -/
noncomputable def averageError (P : J → X → ℝ) (ψ : X → J → ℝ) : ℝ :=
  (∑ j, errorProb P ψ j) / Fintype.card J

/-- The **average divergence** from the laws `P j` to one reference law `Q`. -/
noncomputable def averageKL (P : J → X → ℝ) (Q : X → ℝ) : ℝ :=
  (∑ j, klDiv (P j) Q) / Fintype.card J

/-- The **mixture law** `P̄`: the law of the data when the hypothesis is drawn uniformly. -/
noncomputable def mixtureLaw (P : J → X → ℝ) (x : X) : ℝ := (∑ j, P j x) / Fintype.card J

/-- The **mutual information** between a uniform hypothesis `j` and data drawn from `P j`: the
average divergence from the laws to their mixture. -/
noncomputable def uniformInformation (P : J → X → ℝ) : ℝ := averageKL P (mixtureLaw P)

/-- **The pointwise inequality behind Fano.** For numbers `x, y ≥ 0`, with `x = 0` if `y = 0`, and
any `t`, `x t + x - y e^t ≤ x log (x / y)`. It is `log z ≤ z - 1` at `z = y e^t / x`. -/
theorem mul_add_sub_le_mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y = 0 → x = 0)
    (t : ℝ) : x * t + x - y * Real.exp t ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_mul, zero_add, zero_sub, Left.neg_nonpos_iff]
    positivity
  have hy : 0 < y := hy.lt_of_ne fun h => hx.ne' (hxy h.symm)
  have e := Real.exp_pos t
  have tangent := Real.log_le_sub_one_of_pos (div_pos (mul_pos hy e) hx)
  rw [Real.log_div (mul_pos hy e).ne' hx.ne', Real.log_mul hy.ne' e.ne', Real.log_exp] at tangent
  have scaled := mul_le_mul_of_nonneg_left tangent hx.le
  have clear : x * (y * Real.exp t / x - 1) = y * Real.exp t - x := by field_simp
  rw [clear] at scaled
  rw [Real.log_div hx.ne' hy.ne']
  linarith

/-- On `[0, 1]` the exponential lies below its chord: `e^{s L} ≤ 1 + s (e^L - 1)`. -/
private theorem exp_mul_le_chord {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (L : ℝ) :
    Real.exp (s * L) ≤ 1 + s * (Real.exp L - 1) := by
  have convex := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ L) (by linarith : 0 ≤ 1 - s) hs0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at convex
  linarith

/-- **Fano's inequality, summed form.** Let `M = |J|`. For probability vectors `P j` dominated by a
probability vector `Q`, the success probabilities of any rule satisfy
`(∑ⱼ success(j)) log M ≤ ∑ⱼ D(P j ‖ Q) + M log 2`. -/
theorem sum_success_mul_log_le [Nonempty J] {P : J → X → ℝ} (hP : ∀ j, IsProbabilityVector (P j))
    {Q : X → ℝ} (hQ : IsProbabilityVector Q) (dom : ∀ j, AbsCont (P j) Q) {ψ : X → J → ℝ}
    (hψ : IsDecisionRule ψ) :
    (∑ j, testMean (P j) fun x => ψ x j) * Real.log (Fintype.card J) ≤
      ∑ j, klDiv (P j) Q + Fintype.card J * Real.log 2 := by
  set M : ℝ := (Fintype.card J : ℝ)
  have M_pos : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  -- The pointwise inequality with `t = ψ(x, j) log M - log 2`, summed over `x`.
  have each : ∀ j, (testMean (P j) fun x => ψ x j) * Real.log M - Real.log 2 + 1 -
      ∑ x, Q x * (Real.exp (ψ x j * Real.log M) / 2) ≤ klDiv (P j) Q := fun j => by
    have points := sum_le_sum fun x (_ : x ∈ univ) => mul_add_sub_le_mul_log_div ((hP j).1 x)
      (hQ.1 x) (dom j x) (ψ x j * Real.log M - Real.log 2)
    refine le_of_eq_of_le ?_ points
    have split : ∀ x, P j x * (ψ x j * Real.log M - Real.log 2) + P j x -
        Q x * Real.exp (ψ x j * Real.log M - Real.log 2) =
          P j x * ψ x j * Real.log M - P j x * Real.log 2 + P j x -
            Q x * (Real.exp (ψ x j * Real.log M) / 2) := fun x => by
      rw [Real.exp_sub, Real.exp_log zero_lt_two]
      ring
    simp only [split, sum_sub_distrib, sum_add_distrib, ← sum_mul, (hP j).2, one_mul, testMean]
  -- At each data point the exponentials add up to at most `2M`.
  have exponentials : ∑ j, ∑ x, Q x * (Real.exp (ψ x j * Real.log M) / 2) ≤ M := by
    have point : ∀ x, ∑ j, Q x * (Real.exp (ψ x j * Real.log M) / 2) ≤ Q x * M := fun x => by
      have chord : ∑ j, Real.exp (ψ x j * Real.log M) ≤ ∑ j, (1 + ψ x j * (M - 1)) :=
        sum_le_sum fun j _ => by
          have := exp_mul_le_chord ((hψ x).1 j) ((hψ x).le_one j) (Real.log M)
          rwa [Real.exp_log M_pos] at this
      have total : ∑ j, (1 + ψ x j * (M - 1)) = M + (M - 1) := by
        rw [sum_add_distrib, ← sum_mul, (hψ x).2, sum_const, card_univ, nsmul_eq_mul, mul_one,
          one_mul]
      rw [← mul_sum, ← sum_div]
      exact mul_le_mul_of_nonneg_left (by linarith) (hQ.1 x)
    rw [sum_comm]
    refine (sum_le_sum fun x _ => point x).trans_eq ?_
    rw [← sum_mul, hQ.2, one_mul]
  have all := sum_le_sum fun j (_ : j ∈ univ) => each j
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at all
  change _ - M * _ + M - _ ≤ _ at all
  linarith

/-- The average error is `1` minus the average success. -/
theorem averageError_eq [Nonempty J] (P : J → X → ℝ) (ψ : X → J → ℝ) :
    averageError P ψ =
      1 - (∑ j, testMean (P j) fun x => ψ x j) / Fintype.card J := by
  have M_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  rw [averageError]
  simp only [errorProb, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [sub_div, div_self M_pos.ne']

/-- **Fano's inequality with a reference law.** Draw one of `M ≥ 2` hypotheses uniformly, and data
from its law `P j`. For every rule and every law `Q` that dominates the `P j`,
`average error ≥ 1 - ((1/M) ∑ⱼ D(P j ‖ Q) + log 2) / log M`. -/
theorem fano_averageError_ge (two : 2 ≤ Fintype.card J) {P : J → X → ℝ}
    (hP : ∀ j, IsProbabilityVector (P j)) {Q : X → ℝ} (hQ : IsProbabilityVector Q)
    (dom : ∀ j, AbsCont (P j) Q) {ψ : X → J → ℝ} (hψ : IsDecisionRule ψ) :
    1 - (averageKL P Q + Real.log 2) / Real.log (Fintype.card J) ≤ averageError P ψ := by
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have many : (1 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 1 < Fintype.card J)
  have summed := sum_success_mul_log_le hP hQ dom hψ
  rw [averageError_eq, averageKL]
  refine sub_le_sub_left ?_ 1
  rw [le_div_iff₀ (Real.log_pos many), div_mul_eq_mul_div, div_le_iff₀ (by linarith), add_mul,
    div_mul_cancel₀ _ (by linarith)]
  linarith

/-- **Some truth has a large error.** Under the assumptions of Fano's inequality, there is a truth
`j` whose error probability is at least the bound on the average. -/
theorem fano_exists_errorProb_ge (two : 2 ≤ Fintype.card J) {P : J → X → ℝ}
    (hP : ∀ j, IsProbabilityVector (P j)) {Q : X → ℝ} (hQ : IsProbabilityVector Q)
    (dom : ∀ j, AbsCont (P j) Q) {ψ : X → J → ℝ} (hψ : IsDecisionRule ψ) :
    ∃ j, 1 - (averageKL P Q + Real.log 2) / Real.log (Fintype.card J) ≤ errorProb P ψ j := by
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have M_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have average := fano_averageError_ge two hP hQ dom hψ
  rw [averageError, le_div_iff₀ M_pos] at average
  obtain ⟨j, -, large⟩ := exists_le_of_sum_le univ_nonempty
    (f := fun _ : J => 1 - (averageKL P Q + Real.log 2) / Real.log (Fintype.card J))
    (g := errorProb P ψ) (by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      exact average)
  exact ⟨j, large⟩

/-! ### Mutual information -/

/-- The mixture of probability vectors is a probability vector. -/
theorem mixtureLaw_isProbabilityVector [Nonempty J] {P : J → X → ℝ}
    (hP : ∀ j, IsProbabilityVector (P j)) : IsProbabilityVector (mixtureLaw P) := by
  have M_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun x => div_nonneg (sum_nonneg fun j _ => (hP j).1 x) M_pos.le, ?_⟩
  unfold mixtureLaw
  rw [← sum_div, sum_comm]
  simp only [fun j => (hP j).2, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self M_pos.ne'

/-- The mixture dominates each of its laws. -/
theorem absCont_mixtureLaw [Nonempty J] {P : J → X → ℝ} (hP : ∀ j, IsProbabilityVector (P j))
    (j : J) : AbsCont (P j) (mixtureLaw P) := fun x zero => by
  have M_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  have total : ∑ j, P j x = 0 := (div_eq_zero_iff.1 zero).resolve_right M_pos.ne'
  exact (sum_eq_zero_iff_of_nonneg fun j _ => (hP j).1 x).1 total j (mem_univ j)

/-- **Fano's inequality.** For a uniform hypothesis among `M ≥ 2`, every rule has
`average error ≥ 1 - (I + log 2) / log M`, where `I` is the mutual information between the
hypothesis and the data. -/
theorem fano_uniformInformation (two : 2 ≤ Fintype.card J) {P : J → X → ℝ}
    (hP : ∀ j, IsProbabilityVector (P j)) {ψ : X → J → ℝ} (hψ : IsDecisionRule ψ) :
    1 - (uniformInformation P + Real.log 2) / Real.log (Fintype.card J) ≤ averageError P ψ := by
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  exact fano_averageError_ge two hP (mixtureLaw_isProbabilityVector hP) (absCont_mixtureLaw hP) hψ

/-- **The average divergence splits.** Let `Q` dominate every `P j`. The average divergence to `Q`
is the mutual information plus the divergence from the mixture to `Q`. -/
theorem averageKL_eq [Nonempty J] {P : J → X → ℝ} (hP : ∀ j, IsProbabilityVector (P j))
    {Q : X → ℝ} (dom : ∀ j, AbsCont (P j) Q) :
    averageKL P Q = uniformInformation P + klDiv (mixtureLaw P) Q := by
  have term : ∀ j x, P j x * Real.log (P j x / Q x) =
      P j x * Real.log (P j x / mixtureLaw P x) + P j x * Real.log (mixtureLaw P x / Q x) :=
    fun j x => by
    by_cases zero : P j x = 0
    · simp only [zero, zero_mul, add_zero]
    · have mix : mixtureLaw P x ≠ 0 := fun h => zero (absCont_mixtureLaw hP j x h)
      have ref : Q x ≠ 0 := fun h => zero (dom j x h)
      rw [← mul_add, ← Real.log_mul (div_ne_zero zero mix) (div_ne_zero mix ref),
        div_mul_div_cancel₀ mix]
  have second : (∑ j, ∑ x, P j x * Real.log (mixtureLaw P x / Q x)) / Fintype.card J =
      klDiv (mixtureLaw P) Q := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, mul_div_right_comm]
    rfl
  rw [← second, uniformInformation, averageKL, averageKL, ← add_div, ← sum_add_distrib]
  simp only [klDiv, term, sum_add_distrib]

/-- **Mutual information is the smallest average divergence**: `I ≤ (1/M) ∑ⱼ D(P j ‖ Q)` for every
probability vector `Q` that dominates the `P j`. -/
theorem uniformInformation_le_averageKL [Nonempty J] {P : J → X → ℝ}
    (hP : ∀ j, IsProbabilityVector (P j)) {Q : X → ℝ} (hQ : IsProbabilityVector Q)
    (dom : ∀ j, AbsCont (P j) Q) : uniformInformation P ≤ averageKL P Q := by
  have mix := mixtureLaw_isProbabilityVector hP
  have dominated : AbsCont (mixtureLaw P) Q := fun x h => by
    simp only [mixtureLaw, fun j => dom j x h, sum_const_zero, zero_div]
  have gibbs : 0 ≤ klDiv (mixtureLaw P) Q := by
    have points := sum_le_sum fun x (_ : x ∈ univ) =>
      mul_add_sub_le_mul_log_div (mix.1 x) (hQ.1 x) (dominated x) 0
    simp only [mul_zero, zero_add, Real.exp_zero, mul_one, sum_sub_distrib, mix.2, hQ.2,
      sub_self] at points
    exact points
  linarith [averageKL_eq hP dom]

/-- **Mutual information is at most the largest pairwise divergence.** If `D(P j ‖ P k) ≤ κ` for all
`j` and `k`, then `I ≤ κ`. Take one hypothesis as the reference law. -/
theorem uniformInformation_le_of_pairwise [Nonempty J] {P : J → X → ℝ}
    (hP : ∀ j, IsProbabilityVector (P j)) (dom : ∀ j k, AbsCont (P j) (P k)) {κ : ℝ}
    (close : ∀ j k, klDiv (P j) (P k) ≤ κ) : uniformInformation P ≤ κ := by
  obtain ⟨k⟩ := ‹Nonempty J›
  have : Nonempty J := ⟨k⟩
  have M_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  refine (uniformInformation_le_averageKL hP (hP k) fun j => dom j k).trans ?_
  rw [averageKL, div_le_iff₀ M_pos]
  refine (sum_le_sum fun j _ => close j k).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- **Fano's inequality with pairwise divergences.** If any two of the `M ≥ 2` laws are at KL
divergence at most `κ`, every rule has `average error ≥ 1 - (κ + log 2) / log M`. -/
theorem fano_pairwise (two : 2 ≤ Fintype.card J) {P : J → X → ℝ}
    (hP : ∀ j, IsProbabilityVector (P j)) (dom : ∀ j k, AbsCont (P j) (P k)) {κ : ℝ}
    (close : ∀ j k, klDiv (P j) (P k) ≤ κ) {ψ : X → J → ℝ} (hψ : IsDecisionRule ψ) :
    1 - (κ + Real.log 2) / Real.log (Fintype.card J) ≤ averageError P ψ := by
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have many : (1 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 1 < Fintype.card J)
  have information := uniformInformation_le_of_pairwise hP dom close
  refine le_trans (sub_le_sub_left ?_ 1) (fano_uniformInformation two hP hψ)
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos many).le

end Fano

/-! ### Naming one treated group among `N` -/

section Naming

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y]

/-- **Fano's bound for naming.** One of `N ≥ 2` groups is treated, drawn uniformly. For `q > 0`, any
rule that names a group from `n` replies per group has average error at least
`1 - (n D(p ‖ q) + log 2) / log N`. The reference law is the one with no treated group. -/
theorem namingError_fano (two : 2 ≤ Fintype.card G) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hqos : ∀ y, 0 < q y) (n : ℕ) {ψ : (G → Fin n → Y) → G → ℝ}
    (hψ : IsDecisionRule ψ) :
    1 - (n * klDiv p q + Real.log 2) / Real.log (Fintype.card G) ≤
      averageError (namingLaw p q n) ψ := by
  have M_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 0 < Fintype.card G)
  have bound := fano_averageError_ge two (namingLaw_isProbabilityVector (G := G) hp hq n)
    (untreatedLaw_isProbabilityVector hq n)
    (fun c => absCont_of_ne_zero fun D => (untreatedLaw_pos hqos n D).ne') hψ
  have same : averageKL (namingLaw (G := G) p q n) (untreatedLaw G q n) = n * klDiv p q := by
    rw [averageKL]
    simp only [klDiv_namingLaw_untreatedLaw hp hq hqos, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ M_pos.ne'
  rwa [same] at bound

/-- **Replies needed to name one group among `N`.** Let `q > 0` and `N ≥ 2`. If `n` replies per
group name the treated group at error `δ`, then `n D(p ‖ q) ≥ (1 - δ) log N - log 2`. -/
theorem CanName.fano (two : 2 ≤ Fintype.card G) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hqos : ∀ y, 0 < q y) {δ : ℝ} {n : ℕ}
    (name : CanName G p q δ n) :
    (1 - δ) * Real.log (Fintype.card G) - Real.log 2 ≤ n * klDiv p q := by
  obtain ⟨ψ, hψ, small⟩ := name
  have M_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 0 < Fintype.card G)
  have many : (1 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have average : averageError (namingLaw p q n) ψ ≤ δ := by
    rw [averageError, div_le_iff₀ M_pos]
    refine (sum_le_sum fun c _ => small c).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have share : 1 - δ ≤ (n * klDiv p q + Real.log 2) / Real.log (Fintype.card G) := by
    linarith [namingError_fano two hp hq hqos n hψ]
  rw [le_div_iff₀ (Real.log_pos many)] at share
  linarith

omit [Fintype G] [DecidableEq G] in
/-- Two different laws are at positive KL divergence when the second is positive. -/
theorem klDiv_pos_of_ne {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hqos : ∀ y, 0 < q y) (hpq : p ≠ q) : 0 < klDiv p q := by
  have mass := hp.2.trans hq.2.symm
  exact (klDiv_nonneg hp.1 hqos mass).lt_of_ne fun h =>
    hpq ((klDiv_eq_zero_iff hp.1 hqos mass).1 h.symm)

/-- **The number of replies, solved for `n`.** Let `q > 0`, `p ≠ q` and `N ≥ 2`. If `n` replies per
group name the treated group at error `δ`, then `n ≥ ((1 - δ) log N - log 2) / D(p ‖ q)`. -/
theorem CanName.fano_div (two : 2 ≤ Fintype.card G) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hqos : ∀ y, 0 < q y) (hpq : p ≠ q) {δ : ℝ} {n : ℕ}
    (name : CanName G p q δ n) :
    ((1 - δ) * Real.log (Fintype.card G) - Real.log 2) / klDiv p q ≤ n := by
  rw [div_le_iff₀ (klDiv_pos_of_ne hp hq hqos hpq)]
  exact name.fano two hp hq hqos

/-- **The bound in total variation, with a floor.** Let `q` give every reply probability at least
`m > 0`, and `N ≥ 2`. If `n` replies per group name the treated group at error `δ`, then
`4 n TV(p, q)² ≥ m ((1 - δ) log N - log 2)`. -/
theorem CanName.fano_tv (two : 2 ≤ Fintype.card G) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {m : ℝ} (hm : 0 < m) (hqm : ∀ y, m ≤ q y) {δ : ℝ} {n : ℕ}
    (name : CanName G p q δ n) :
    m * ((1 - δ) * Real.log (Fintype.card G) - Real.log 2) ≤
      4 * n * totalVariationDist p q ^ 2 := by
  have kl := klDiv_le_four_mul_tv_sq hp.1 hm hqm (hp.2.trans hq.2.symm)
  have needed := name.fano two hp hq fun y => hm.trans_le (hqm y)
  have scaled := mul_le_mul_of_nonneg_left kl (mul_nonneg hm.le (Nat.cast_nonneg n))
  have clear : m * n * (4 * totalVariationDist p q ^ 2 / m) =
      4 * n * totalVariationDist p q ^ 2 := by field_simp
  have := mul_le_mul_of_nonneg_left needed hm.le
  linarith

end Naming

/-! ### Explicit numbers -/

/-- For `p = (1/4, 3/4)` and `q = (1/2, 1/2)`, `D(p ‖ q) = (3/4) log 3 - log 2`, about `0.131`. -/
theorem klDiv_example : klDiv skewLaw evenLaw = 3 / 4 * Real.log 3 - Real.log 2 := by
  have quarter : Real.log (1 / 4 / (1 / 2)) = -Real.log 2 := by
    rw [← Real.log_inv]
    norm_num
  have up : Real.log (3 / 4 / (1 / 2)) = Real.log 3 - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  simp only [klDiv, skewLaw, evenLaw, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    quarter, up]
  ring

/-- **Sanity check for the mutual information.** Two hypotheses with the laws `(1/4, 3/4)` and
`(1/2, 1/2)`. They dominate each other, and the information is positive. So the assumptions of
`uniformInformation_le_of_pairwise` and `fano_pairwise` hold with `I > 0`. For two hypotheses Fano's
bound itself says nothing. `fano_pairwise_nondegenerate` shows it with `1024`. -/
theorem uniformInformation_nondegenerate :
    let P : Fin 2 → Fin 2 → ℝ := ![skewLaw, evenLaw]
    (∀ j, IsProbabilityVector (P j)) ∧ (∀ j k, AbsCont (P j) (P k)) ∧ 0 < uniformInformation P := by
  intro P
  obtain ⟨probS, probE, -, -⟩ := singleReply_nondegenerate
  have prob : ∀ j, IsProbabilityVector (P j) := fun j => by
    fin_cases j
    exacts [probS, probE]
  have positive : ∀ j y, 0 < P j y := fun j y => by
    fin_cases j <;> fin_cases y <;> norm_num [P, skewLaw, evenLaw]
  refine ⟨prob, fun j k => absCont_of_ne_zero fun y => (positive k y).ne', ?_⟩
  have mix := mixtureLaw_isProbabilityVector prob
  have mix_pos : ∀ y, 0 < mixtureLaw P y := fun y =>
    div_pos (sum_pos (fun j _ => positive j y) univ_nonempty) (by simp)
  have differ : P 0 ≠ mixtureLaw P := fun h => by
    have := congrFun h 0
    norm_num [P, mixtureLaw, skewLaw, evenLaw, Fin.sum_univ_two] at this
  have first := klDiv_pos_of_ne (prob 0) mix mix_pos differ
  have second := klDiv_nonneg (prob 1).1 mix_pos ((prob 1).2.trans mix.2.symm)
  rw [uniformInformation, averageKL, Fin.sum_univ_two]
  exact div_pos (by linarith) (by simp)

/-- **Sanity check, with explicit numbers.** One treated group among `1024`, treated law
`(1/4, 3/4)`, untreated law `(1/2, 1/2)`. From `10` replies per group, every rule has average error
at least `7/10`. Naming the treated group at error `1/10` needs at least `43` replies per group.
For two groups the two-point bound of `twoPoint_nondegenerate` gives `5`. -/
theorem fano_nondegenerate :
    IsProbabilityVector skewLaw ∧ IsProbabilityVector evenLaw ∧ (∀ y, 0 < evenLaw y) ∧
      skewLaw ≠ evenLaw ∧
      (∀ ψ : (Fin 1024 → Fin 10 → Fin 2) → Fin 1024 → ℝ, IsDecisionRule ψ →
        7 / 10 ≤ averageError (namingLaw skewLaw evenLaw 10) ψ) ∧
      ∀ n, CanName (Fin 1024) skewLaw evenLaw (1 / 10) n → 43 ≤ n := by
  obtain ⟨probS, probE, -, -⟩ := singleReply_nondegenerate
  have posE : ∀ y, 0 < evenLaw y := fun y => by fin_cases y <;> norm_num [evenLaw]
  have differ : skewLaw ≠ evenLaw := fun h => by
    have := congrFun h 0
    norm_num [skewLaw, evenLaw] at this
  have many : 2 ≤ Fintype.card (Fin 1024) := by simp only [Fintype.card_fin, Nat.reduceLeDiff]
  have log1024 : Real.log (Fintype.card (Fin 1024) : ℕ) = 10 * Real.log 2 := by
    rw [Fintype.card_fin, show ((1024 : ℕ) : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    norm_num
  have log2_low := Real.log_two_gt_d9
  have log3 := Real.log_three_lt_d9
  refine ⟨probS, probE, posE, differ, fun ψ hψ => ?_, fun n name => ?_⟩
  · refine le_trans ?_ (namingError_fano many probS probE posE 10 hψ)
    rw [log1024, klDiv_example, le_sub_comm, div_le_iff₀ (by linarith)]
    push_cast
    linarith
  · have bound := name.fano many probS probE posE
    rw [log1024, klDiv_example] at bound
    by_contra few
    have : (n : ℝ) ≤ 42 := by exact_mod_cast (by omega : n ≤ 42)
    have positive : 0 < 3 / 4 * Real.log 3 - Real.log 2 := by
      rw [← klDiv_example]
      exact klDiv_pos_of_ne probS probE posE differ
    linarith [mul_le_mul_of_nonneg_right this positive.le]

/-- **Sanity check for the pairwise form.** One treated group among `1024`, with the same laws. Any
two of the `1024` data laws for one reply per group are at KL divergence at most `(log 3) / 4`. So
`fano_pairwise` gives every rule average error at least `4/5`. -/
theorem fano_pairwise_nondegenerate {ψ : (Fin 1024 → Fin 1 → Fin 2) → Fin 1024 → ℝ}
    (hψ : IsDecisionRule ψ) : 4 / 5 ≤ averageError (namingLaw skewLaw evenLaw 1) ψ := by
  obtain ⟨probS, probE, posE, -, -⟩ := fano_nondegenerate
  have posS : ∀ y, 0 < skewLaw y := fun y => by fin_cases y <;> norm_num [skewLaw]
  have log1024 : Real.log (Fintype.card (Fin 1024) : ℕ) = 10 * Real.log 2 := by
    rw [Fintype.card_fin, show ((1024 : ℕ) : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    norm_num
  have log2 := Real.log_two_gt_d9
  have log3 := Real.log_three_lt_d9
  have log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have close : ∀ c c' : Fin 1024, klDiv (namingLaw skewLaw evenLaw 1 c)
      (namingLaw skewLaw evenLaw 1 c') ≤ Real.log 3 / 4 := fun c c' => by
    by_cases same : c = c'
    · rw [same, klDiv_self]
      linarith
    · rw [klDiv_namingLaw probS probE posS posE 1 same, klDiv_example_sum, Nat.cast_one, one_mul]
  have dominated : ∀ c c' : Fin 1024, AbsCont (namingLaw skewLaw evenLaw 1 c)
      (namingLaw skewLaw evenLaw 1 c') := fun c c' => absCont_of_ne_zero fun D =>
    (namingLaw_pos posS posE 1 c' D).ne'
  refine le_trans ?_ (fano_pairwise (by simp only [Fintype.card_fin, Nat.reduceLeDiff])
    (namingLaw_isProbabilityVector probS probE 1) dominated close hψ)
  rw [log1024, le_sub_comm, div_le_iff₀ (by linarith)]
  linarith

end LeanInterp.DifferentialTreatment
