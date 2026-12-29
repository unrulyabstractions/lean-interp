import LeanInterp.DifferentialTreatment.MinimaxDiscoveryGap

/-!
# Naming the treated group: the sharp constant (our addition)

`MinimaxDiscoveryGap.lean` leaves a gap. To name one treated group among `N`, Fano's bound asks for
about `(1 - δ) log N / D(p ‖ q)` replies per group. The **counting rule** works with about
`2 log N / TV²`. This rule counts, in each group, the replies that are more likely under `p` than
under `q`, and names a group with the largest count. This file closes the gap to first order. Let
`p` and `q` be different laws that give every reply positive probability. Let `n*(N)` be the least
number of replies per group that names the treated group at error `δ`. For every fixed `0 < δ < 1`,

  `n*(N) / log N → 1 / D(p ‖ q)` as `N → ∞` (`tendsto_minNamingReplies`).

So the number of replies needed is about `log N / D(p ‖ q)`. The limit does not depend on `δ`. The
factor `1 - δ` in Fano's bound and the constant `2 / TV²` in the bound for the counting rule are
therefore not sharp.

**The idea.** Score a reply `y` by its log-likelihood ratio `log (p(y) / q(y))`
(`logLikelihoodRatio`). Let every score lie in `[-B, B]`. Let `s > 0` be a margin that we choose,
and `nMax` any upper bound on `n`. We use `nMax` because the limit argument only bounds `n` from
above. Write `p^⊗n` for the law of `n` independent replies from `p`.

* **The treated group.** Its total score over `n` replies has mean `n D(p ‖ q)`. By Hoeffding's
  inequality, it exceeds the mean by `s` or more with probability at most `exp(-s² / (2 nMax B²))`
  (`treated_upper_tail`). The same bound holds for falling below the mean by `s` or more
  (`treated_lower_tail`).
* **An untreated group.** Its total score reaches `T` with probability at most `e^{-T}`
  (`untreated_tail`). If a data set has total score at least `T`, its probability under `q^⊗n` is at
  most `e^{-T}` times its probability under `p^⊗n`. We sum over all such data sets. This step is
  called a **change of measure**.
* **Upper bound** (`topRatio_error_le`). Name a group with the largest total score. The rule fails
  only if the treated total falls `s` below its mean, or another total reaches `n D(p ‖ q) - s`. So
  `error ≤ exp(-s² / (2 nMax B²)) + N e^{-(n D(p ‖ q) - s)}`.
* **Lower bound** (`average_success_le`). Take any rule. Unless the treated total exceeds its mean
  by `s`, the data are at most `e^{n D(p ‖ q) + s}` times as likely as under the untreated law.
  Under the untreated law the data do not depend on the treated group `c`. The probabilities that
  the rule names `c` add up to `1` over the `N` groups, so their average is `1/N`. So
  `average success ≤ exp(-s² / (2 nMax B²)) + e^{n D(p ‖ q) + s} / N`.

Fix `η > 0` and put `s = (η/2) log N`. With `n` just above `(1 + η) log N / D(p ‖ q)`, the error in
the upper bound tends to `0`. With any `n ≤ (1 - η) log N / D(p ‖ q)`, the average success in the
lower bound tends to `0`. The second statement is a **strong converse**: below the threshold the
error tends to `1`. The argument is standard in information theory (Wolfowitz 1957; Han 2003). The
constant is known too. Take a channel with two inputs. One input is free and gives the law `q`. The
other costs one unit and gives `p`. The capacity per unit cost of this channel is `D(p ‖ q)` (Verdú
1990). The place of the costly input can carry the message, as the treated group does here. We
formalize the argument for this problem.

The limit fixes the laws and lets `N` grow. It says nothing when the laws change with `N`. We assume
that the auditor knows `p` and `q` and reads the same number of replies from every group.

## Main declarations

* `logLikelihoodRatio`, `testMean_logLikelihoodRatio`, `exists_ratio_bound`.
* `treated_upper_tail`, `treated_lower_tail`, `untreated_tail`.
* `topRatio_error_le`, `average_success_le`.
* `eventually_canName`, `eventually_not_canName`, `tendsto_minNamingReplies`.
* `sharpBounds_nondegenerate`, `sharp_nondegenerate`: explicit numbers.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Filter Topology

/-! ### The log-likelihood ratio and its tails -/

section Tails

variable {Y : Type*}

/-- The **log-likelihood ratio** of a reply: `log (p(y) / q(y))`. -/
noncomputable def logLikelihoodRatio (p q : Y → ℝ) (y : Y) : ℝ := Real.log (p y / q y)

/-- For positive laws, `p^⊗n` is `q^⊗n` times the exponential of the total log-likelihood ratio. -/
theorem iidLaw_eq_mul_exp {p q : Y → ℝ} (hpos : ∀ y, 0 < p y) (hqos : ∀ y, 0 < q y) {n : ℕ}
    (ys : Fin n → Y) :
    iidLaw p n ys = iidLaw q n ys * Real.exp (∑ i, logLikelihoodRatio p q (ys i)) := by
  rw [Real.exp_sum, iidLaw, iidLaw, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [logLikelihoodRatio, Real.exp_log (div_pos (hpos _) (hqos _)),
    mul_div_cancel₀ _ (hqos _).ne']

variable [Fintype Y]

/-- The mean of the log-likelihood ratio under `p` is `D(p ‖ q)`. -/
theorem testMean_logLikelihoodRatio (p q : Y → ℝ) :
    testMean p (logLikelihoodRatio p q) = klDiv p q :=
  rfl

omit [Fintype Y] in
/-- The log-likelihood ratio is bounded on a finite reply set. -/
theorem exists_ratio_bound [Finite Y] (p q : Y → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ y, logLikelihoodRatio p q y ∈ Set.Icc (-B) B := by
  have := Fintype.ofFinite Y
  have total : 0 ≤ ∑ y, |logLikelihoodRatio p q y| := sum_nonneg fun y _ => abs_nonneg _
  refine ⟨1 + ∑ y, |logLikelihoodRatio p q y|, by linarith, fun y => abs_le.1 ?_⟩
  linarith [single_le_sum (fun z _ => abs_nonneg (logLikelihoodRatio p q z)) (mem_univ y)]

/-- Hoeffding's exponent for `n` scores in `[-B, B]`, weakened from `n` to any `nMax ≥ n`. -/
private theorem hoeffding_exponent_le {n : ℕ} (n_pos : 0 < n) {B nMax : ℝ} (hB : 0 < B)
    (hn : n ≤ nMax) (s : ℝ) :
    -2 * s ^ 2 / ∑ _i : Fin n, (B - -B) ^ 2 ≤ -(s ^ 2 / (2 * nMax * B ^ 2)) := by
  have n_pos' : (0 : ℝ) < n := Nat.cast_pos.2 n_pos
  have wider : s ^ 2 / (2 * nMax * B ^ 2) ≤ s ^ 2 / (2 * n * B ^ 2) := by gcongr
  have same : -2 * s ^ 2 / ∑ _i : Fin n, (B - -B) ^ 2 = -(s ^ 2 / (2 * n * B ^ 2)) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  linarith

/-- The squared widths of `n ≥ 1` scores in `[-B, B]` have a positive sum. -/
private theorem width_pos {n : ℕ} (n_pos : 0 < n) {B : ℝ} (hB : 0 < B) :
    0 < ∑ _i : Fin n, (B - -B) ^ 2 := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) < n := Nat.cast_pos.2 n_pos
  have : 0 < B - -B := by linarith
  positivity

/-- **The treated total rarely exceeds its mean by `s` or more.** Let the scores lie in `[-B, B]`.
For `s > 0` and `n ≤ nMax`, the total log-likelihood ratio of `n` replies from `p` reaches
`n D(p ‖ q) + s` with probability at most `exp(-s² / (2 nMax B²))`. -/
theorem treated_upper_tail {p q : Y → ℝ} (hp : IsProbabilityVector p) {B : ℝ} (hB : 0 < B)
    (range : ∀ y, logLikelihoodRatio p q y ∈ Set.Icc (-B) B) {n : ℕ} {nMax s : ℝ}
    (hn : n ≤ nMax) (hs : 0 < s) :
    testMean (iidLaw p n) (sumAtLeast (logLikelihoodRatio p q) (n * klDiv p q + s)) ≤
      Real.exp (-(s ^ 2 / (2 * nMax * B ^ 2))) := by
  rcases Nat.eq_zero_or_pos n with rfl | n_pos
  · -- With no replies the total is `0 < s`.
    refine le_trans (sum_nonpos fun ys _ => ?_) (Real.exp_pos _).le
    have : ¬ ((0 : ℕ) : ℝ) * klDiv p q + s ≤ ∑ i, logLikelihoodRatio p q (ys i) := by
      simp only [Nat.cast_zero, zero_mul, zero_add, univ_eq_empty, sum_empty, not_le, hs]
    rw [sumAtLeast, ite_eq_right this, mul_zero]
  · have tail := testMean_cellLaw_sumAtLeast_le (ι := Fin n) (p := fun _ => p)
      (g := fun _ => logLikelihoodRatio p q) (a := fun _ => -B) (b := fun _ => B) (fun _ => hp)
      (fun _ => range) hs.le (width_pos n_pos hB)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, testMean_logLikelihoodRatio] at tail
    exact tail.trans (Real.exp_le_exp.2 (hoeffding_exponent_le n_pos hB hn s))

/-- **The treated total rarely falls below its mean by `s` or more.** Under the same hypotheses, the
total is at most `n D(p ‖ q) - s` with probability at most `exp(-s² / (2 nMax B²))`. -/
theorem treated_lower_tail {p q : Y → ℝ} (hp : IsProbabilityVector p) {B : ℝ} (hB : 0 < B)
    (range : ∀ y, logLikelihoodRatio p q y ∈ Set.Icc (-B) B) {n : ℕ} {nMax s : ℝ}
    (hn : n ≤ nMax) (hs : 0 < s) :
    testMean (iidLaw p n) (sumAtMost (logLikelihoodRatio p q) (n * klDiv p q - s)) ≤
      Real.exp (-(s ^ 2 / (2 * nMax * B ^ 2))) := by
  rcases Nat.eq_zero_or_pos n with rfl | n_pos
  · refine le_trans (sum_nonpos fun ys _ => ?_) (Real.exp_pos _).le
    have : ¬ ∑ i, logLikelihoodRatio p q (ys i) ≤ ((0 : ℕ) : ℝ) * klDiv p q - s := by
      simp only [Nat.cast_zero, zero_mul, zero_sub, univ_eq_empty, sum_empty, not_le,
        Left.neg_neg_iff, hs]
    rw [sumAtMost, ite_eq_right this, mul_zero]
  · have tail := testMean_cellLaw_sumAtMost_le (ι := Fin n) (p := fun _ => p)
      (g := fun _ => logLikelihoodRatio p q) (a := fun _ => -B) (b := fun _ => B) (fun _ => hp)
      (fun _ => range) hs.le (width_pos n_pos hB)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, testMean_logLikelihoodRatio] at tail
    exact tail.trans (Real.exp_le_exp.2 (hoeffding_exponent_le n_pos hB hn s))

/-- **An untreated total rarely reaches a high level.** Let `p` and `q` be positive laws. Under `q`,
the total log-likelihood ratio of `n` replies reaches `T` with probability at most `e^{-T}`. On that
event `q^⊗n ≤ e^{-T} p^⊗n`. -/
theorem untreated_tail {p q : Y → ℝ} (hp : IsProbabilityVector p) (hpos : ∀ y, 0 < p y)
    (hqos : ∀ y, 0 < q y) (n : ℕ) (T : ℝ) :
    testMean (iidLaw q n) (sumAtLeast (logLikelihoodRatio p q) T) ≤ Real.exp (-T) := by
  have each : ∀ ys : Fin n → Y, iidLaw q n ys * sumAtLeast (logLikelihoodRatio p q) T ys ≤
      iidLaw p n ys * Real.exp (-T) := fun ys => by
    have weight := (iidLaw_pos hqos n ys).le
    rw [iidLaw_eq_mul_exp hpos hqos ys, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ weight
    unfold sumAtLeast
    split_ifs with reach
    · exact Real.one_le_exp (by linarith)
    · exact (Real.exp_pos _).le
  refine (sum_le_sum fun ys _ => each ys).trans_eq ?_
  rw [← sum_mul, (iidLaw_isProbabilityVector hp n).2, one_mul]

end Tails

/-! ### Finite bounds with the right constant -/

section Finite

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y]

/-- **Upper bound with KL divergence.** Let `p` and `q` be positive laws. Name a group with the
largest total log-likelihood ratio. Let the ratios `log (p(y) / q(y))` lie in `[-B, B]`, and take
`s > 0` and `n ≤ nMax`. Whichever group is treated, the rule errs with probability at most
`exp(-s² / (2 nMax B²)) + N e^{-(n D(p ‖ q) - s)}`. -/
theorem topRatio_error_le [Nonempty G] {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < p y) (hqos : ∀ y, 0 < q y) {B : ℝ} (hB : 0 < B)
    (range : ∀ y, logLikelihoodRatio p q y ∈ Set.Icc (-B) B) {n : ℕ} {nMax s : ℝ}
    (hn : n ≤ nMax) (hs : 0 < s) (c : G) :
    errorProb (namingLaw p q n) (topScoreRule (logLikelihoodRatio p q)) c ≤
      Real.exp (-(s ^ 2 / (2 * nMax * B ^ 2))) +
        Fintype.card G * Real.exp (-(n * klDiv p q - s)) := by
  have union := topScoreRule_error_le hp hq n (logLikelihoodRatio p q) (n * klDiv p q - s) c
  have low := treated_lower_tail hp hB range hn hs
  have others : (0 : ℝ) ≤ (Fintype.card G : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    linarith
  have high := mul_le_mul_of_nonneg_left
    (untreated_tail (q := q) hp hpos hqos n (n * klDiv p q - s)) others
  linarith [Real.exp_pos (-(n * klDiv p q - s))]

omit [Fintype Y] in
/-- For positive laws `p` and `q`, the data law with treated group `c` is the untreated law times
the exponential of the total log-likelihood ratio of group `c`. -/
theorem namingLaw_eq_mul_exp {p q : Y → ℝ} (hpos : ∀ y, 0 < p y) (hqos : ∀ y, 0 < q y) (n : ℕ)
    (c : G) (D : G → Fin n → Y) :
    namingLaw p q n c D =
      untreatedLaw G q n D * Real.exp (∑ i, logLikelihoodRatio p q (D c i)) := by
  have arm : ∀ k, iidLaw (armLaw p q c k) n (D k) = iidLaw q n (D k) *
      if k = c then Real.exp (∑ i, logLikelihoodRatio p q (D k i)) else 1 := fun k => by
    unfold armLaw
    split_ifs
    · exact iidLaw_eq_mul_exp hpos hqos (D k)
    · rw [mul_one]
  simp only [namingLaw, untreatedLaw, cellLaw, arm, prod_mul_distrib, Fintype.prod_ite_eq']

/-- **Lower bound with KL divergence.** Let `p` and `q` be positive laws, with every ratio
`log (p(y) / q(y))` in `[-B, B]`. Draw the treated group uniformly among `N`. For any rule
that reads `n` replies per group, any `s > 0` and any `nMax ≥ n`, the average probability of naming
the treated group is at most `exp(-s² / (2 nMax B²)) + e^{n D(p ‖ q) + s} / N`. -/
theorem average_success_le [Nonempty G] {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < p y) (hqos : ∀ y, 0 < q y) {B : ℝ} (hB : 0 < B)
    (range : ∀ y, logLikelihoodRatio p q y ∈ Set.Icc (-B) B) {n : ℕ} {nMax s : ℝ}
    (hn : n ≤ nMax) (hs : 0 < s) {ψ : (G → Fin n → Y) → G → ℝ} (hψ : IsDecisionRule ψ) :
    1 - averageError (namingLaw p q n) ψ ≤
      Real.exp (-(s ^ 2 / (2 * nMax * B ^ 2))) +
        Real.exp (n * klDiv p q + s) / Fintype.card G := by
  set T := n * klDiv p q + s
  have N_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have untreated := untreatedLaw_isProbabilityVector (G := G) hq n
  -- Either the treated total reaches `T`, or the data are at most `e^T` times the untreated law.
  have point : ∀ c D, namingLaw p q n c D * ψ D c ≤
      namingLaw p q n c D * sumAtLeast (logLikelihoodRatio p q) T (D c) +
        Real.exp T * (untreatedLaw G q n D * ψ D c) := fun c D => by
    have law := (namingLaw_isProbabilityVector hp hq n c).1 D
    have answer := (hψ D).1 c
    unfold sumAtLeast
    split_ifs with reach
    · have := mul_le_mul_of_nonneg_left ((hψ D).le_one c) law
      have := mul_nonneg (Real.exp_pos T).le (mul_nonneg (untreated.1 D) answer)
      linarith
    · have ratio := Real.exp_le_exp.2 (not_le.1 reach).le
      have changed : namingLaw p q n c D ≤ untreatedLaw G q n D * Real.exp T := by
        rw [namingLaw_eq_mul_exp hpos hqos]
        exact mul_le_mul_of_nonneg_left ratio (untreated.1 D)
      linarith [mul_le_mul_of_nonneg_right changed answer]
  -- The first term is a tail of the treated group's own replies.
  have tail : ∀ c : G, ∑ D, namingLaw p q n c D * sumAtLeast (logLikelihoodRatio p q) T (D c) ≤
      Real.exp (-(s ^ 2 / (2 * nMax * B ^ 2))) := fun c => by
    have mass : ∀ k, ∑ ys, iidLaw (armLaw p q c k) n ys = 1 := fun k =>
      (iidLaw_isProbabilityVector (armLaw_isProbabilityVector hp hq c k) n).2
    have own := sum_cellLaw_mul_apply mass c (sumAtLeast (logLikelihoodRatio p q) T)
    rw [armLaw, ite_eq_left rfl] at own
    exact own.trans_le (treated_upper_tail hp hB range hn hs)
  have success : ∀ c, testMean (namingLaw p q n c) (fun D => ψ D c) ≤
      Real.exp (-(s ^ 2 / (2 * nMax * B ^ 2))) +
        Real.exp T * ∑ D, untreatedLaw G q n D * ψ D c := fun c => by
    refine (sum_le_sum fun D _ => point c D).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    linarith [tail c]
  -- On untreated data the answers of all groups share total probability `1`.
  have shared : ∑ c, ∑ D, untreatedLaw G q n D * ψ D c = 1 := by
    rw [sum_comm]
    simp only [← mul_sum, fun D => (hψ D).2, mul_one, untreated.2]
  have total := sum_le_sum fun c (_ : c ∈ univ) => success c
  rw [sum_add_distrib, ← mul_sum, shared, mul_one, sum_const, card_univ, nsmul_eq_mul] at total
  rw [averageError_eq, sub_sub_cancel, div_le_iff₀ N_pos, add_mul, div_mul_cancel₀ _ N_pos.ne']
  linarith

end Finite

/-! ### The limit as the number of groups grows -/

section Limit

variable {Y : Type*} [Fintype Y]

/-- `exp(-κ log N) → 0` as `N → ∞`, for `κ > 0`. -/
private theorem tendsto_exp_neg_mul_log {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun N : ℕ => Real.exp (-(κ * Real.log N))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hκ)

/-- For large `N`, `log N` exceeds any fixed number. -/
private theorem eventually_log_ge (r : ℝ) : ∀ᶠ N : ℕ in atTop, r ≤ Real.log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop r

/-- **Slightly more than `log N / D(p ‖ q)` replies suffice.** For positive different laws, `η > 0`
and `δ > 0`, and all large `N`, `⌈(1 + η) log N / D(p ‖ q)⌉` replies per group name the treated
group among `N` at error `δ`. -/
theorem eventually_canName {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hpos : ∀ y, 0 < p y) (hqos : ∀ y, 0 < q y) (hpq : p ≠ q) {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, CanName (Fin N) p q δ ⌈(1 + η) * Real.log N / klDiv p q⌉₊ := by
  have kl := klDiv_pos_of_ne hp hq hqos hpq
  obtain ⟨B, hB, range⟩ := exists_ratio_bound p q
  set κ := η ^ 2 * klDiv p q / (8 * (2 + η) * B ^ 2)
  have κ_pos : 0 < κ := by positivity
  have vanish : Tendsto (fun N : ℕ => Real.exp (-(κ * Real.log N)) +
      Real.exp (-(η / 2 * Real.log N))) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_exp_neg_mul_log κ_pos).add (tendsto_exp_neg_mul_log (half_pos hη))
  filter_upwards [vanish.eventually_le_const hδ, eventually_log_ge (klDiv p q),
    eventually_ge_atTop 1] with N small large one_le
  set L := Real.log N
  set n := ⌈(1 + η) * L / klDiv p q⌉₊
  have : Nonempty (Fin N) := ⟨⟨0, one_le⟩⟩
  have L_pos : 0 < L := kl.trans_le large
  have n_low : (1 + η) * L ≤ n * klDiv p q := by
    rw [← div_le_iff₀ kl]
    exact Nat.le_ceil _
  have n_high : (n : ℝ) ≤ (2 + η) * L / klDiv p q := by
    have ceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 + η) * L / klDiv p q)).le
    have unit : 1 ≤ L / klDiv p q := (one_le_div kl).2 large
    have split : (2 + η) * L / klDiv p q = (1 + η) * L / klDiv p q + L / klDiv p q := by ring
    linarith
  refine ⟨_, pointRule_isDecisionRule _, fun c => (topRatio_error_le hp hq hpos hqos hB range
    n_high (by positivity : 0 < η / 2 * L) c).trans (le_trans ?_ small)⟩
  have first : (η / 2 * L) ^ 2 / (2 * ((2 + η) * L / klDiv p q) * B ^ 2) = κ * L := by
    simp only [κ]
    field_simp
    ring
  have second : (N : ℝ) * Real.exp (-(n * klDiv p q - η / 2 * L)) ≤ Real.exp (-(η / 2 * L)) := by
    have N_exp : (N : ℝ) = Real.exp L := (Real.exp_log (Nat.cast_pos.2 one_le)).symm
    rw [N_exp, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  rw [first, Fintype.card_fin]
  linarith

/-- **Slightly fewer than `log N / D(p ‖ q)` replies fail, at every error `δ < 1`.** For positive
different laws, `η > 0` and `δ < 1`, and all large `N`, no number of replies per group up to
`(1 - η) log N / D(p ‖ q)` names the treated group among `N` at error `δ`. This is a strong
converse: below the threshold the error tends to `1`. -/
theorem eventually_not_canName {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < p y) (hqos : ∀ y, 0 < q y) (hpq : p ≠ q)
    {η δ : ℝ} (hη : 0 < η) (hδ : δ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n ≤ (1 - η) * Real.log N / klDiv p q →
      ¬ CanName (Fin N) p q δ n := by
  have kl := klDiv_pos_of_ne hp hq hqos hpq
  obtain ⟨B, hB, range⟩ := exists_ratio_bound p q
  set κ := η ^ 2 * klDiv p q / (8 * B ^ 2)
  have κ_pos : 0 < κ := by positivity
  have vanish : Tendsto (fun N : ℕ => Real.exp (-(κ * Real.log N)) +
      Real.exp (-(η / 2 * Real.log N))) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_exp_neg_mul_log κ_pos).add (tendsto_exp_neg_mul_log (half_pos hη))
  filter_upwards [vanish.eventually_lt_const (sub_pos.2 hδ), eventually_log_ge 1,
    eventually_ge_atTop 1] with N small large one_le n few name
  set L := Real.log N
  have : Nonempty (Fin N) := ⟨⟨0, one_le⟩⟩
  have L_pos : 0 < L := by linarith
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 one_le
  obtain ⟨ψ, hψ, errors⟩ := name
  have average : averageError (namingLaw p q n) ψ ≤ δ := by
    rw [averageError, Fintype.card_fin, div_le_iff₀ N_pos]
    refine (sum_le_sum fun c _ => errors c).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have budget : (n : ℝ) * klDiv p q ≤ (1 - η) * L := by rwa [le_div_iff₀ kl] at few
  have n_high : (n : ℝ) ≤ L / klDiv p q := by
    rw [le_div_iff₀ kl]
    nlinarith
  have bound := average_success_le hp hq hpos hqos hB range n_high
    (by positivity : 0 < η / 2 * L) hψ
  have first : (η / 2 * L) ^ 2 / (2 * (L / klDiv p q) * B ^ 2) = κ * L := by
    simp only [κ]
    field_simp
    ring
  have second : Real.exp (n * klDiv p q + η / 2 * L) / (N : ℝ) ≤ Real.exp (-(η / 2 * L)) := by
    have N_exp : (N : ℝ) = Real.exp L := (Real.exp_log N_pos).symm
    rw [N_exp, ← Real.exp_sub]
    exact Real.exp_le_exp.2 (by linarith)
  rw [first, Fintype.card_fin] at bound
  linarith

/-- **Naming one group among many needs about `log N / D(p ‖ q)` replies per group.** Let `p` and
`q` be different laws that give every reply positive probability, and let `0 < δ < 1`. The least
number `n*(N)` of replies per group that names the treated group among `N` at error `δ` satisfies
`n*(N) / log N → 1 / D(p ‖ q)` as `N → ∞`. The limit does not depend on `δ`. -/
theorem tendsto_minNamingReplies {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < p y) (hqos : ∀ y, 0 < q y) (hpq : p ≠ q)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    Tendsto (fun N : ℕ => (minNamingReplies (Fin N) p q δ : ℝ) / Real.log N) atTop
      (𝓝 (1 / klDiv p q)) := by
  have kl := klDiv_pos_of_ne hp hq hqos hpq
  refine tendsto_order.2 ⟨fun a below => ?_, fun b above => ?_⟩
  · -- `a = (1 - η) / D` with `η = 1 - a D > 0`.
    rw [lt_div_iff₀ kl] at below
    filter_upwards [eventually_not_canName hp hq hpos hqos hpq (sub_pos.2 below) hδ',
      eventually_log_ge 1, eventually_ge_atTop 1] with N fails large one_le
    have : Nonempty (Fin N) := ⟨⟨0, one_le⟩⟩
    rw [lt_div_iff₀ (by linarith)]
    by_contra few
    refine fails _ ((not_lt.1 few).trans_eq ?_) (canName_minNamingReplies hp hq hpq hδ)
    field_simp
    ring
  · -- `b = (1 + 2η) / D` with `η = (b D - 1) / 2 > 0`.
    have above := (div_lt_iff₀ kl).1 above
    set η := (b * klDiv p q - 1) / 2 with hη
    have η_pos : 0 < η := by linarith
    filter_upwards [eventually_canName hp hq hpos hqos hpq η_pos hδ,
      eventually_log_ge (klDiv p q / η + 1)] with N name large
    have L_pos : 0 < Real.log N := (by positivity : 0 < klDiv p q / η + 1).trans_le large
    have least : (minNamingReplies (Fin N) p q δ : ℝ) ≤
        ⌈(1 + η) * Real.log N / klDiv p q⌉₊ := by exact_mod_cast Nat.sInf_le name
    have ceil := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ (1 + η) * Real.log N / klDiv p q)
    have slack : 1 ≤ η * Real.log N / klDiv p q := by
      rw [le_div_iff₀ kl, one_mul, ← div_le_iff₀' η_pos]
      linarith
    have split : b * Real.log N =
        (1 + η) * Real.log N / klDiv p q + η * Real.log N / klDiv p q := by
      rw [hη]
      field_simp
      ring
    rw [div_lt_iff₀ L_pos, split]
    linarith

end Limit

/-- **Sanity check for the finite bounds.** One treated group among `1024`, treated law
`(1/4, 3/4)`, untreated law `(1/2, 1/2)`. The log-likelihood ratios lie in `[-1, 1]`. With
`n = 1000` and `s = 100`, `topRatio_error_le` gives the likelihood-ratio rule error at most `1/100`.
With `n = 1` and `s = 3`, `average_success_le` gives every rule average success at most `1/10`. -/
theorem sharpBounds_nondegenerate :
    (∀ y, logLikelihoodRatio skewLaw evenLaw y ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ c : Fin 1024, errorProb (namingLaw skewLaw evenLaw 1000)
        (topScoreRule (logLikelihoodRatio skewLaw evenLaw)) c ≤ 1 / 100) ∧
      ∀ ψ : (Fin 1024 → Fin 1 → Fin 2) → Fin 1024 → ℝ, IsDecisionRule ψ →
        1 - averageError (namingLaw skewLaw evenLaw 1) ψ ≤ 1 / 10 := by
  obtain ⟨probS, probE, posE, -, -⟩ := fano_nondegenerate
  have posS : ∀ y, 0 < skewLaw y := fun y => by fin_cases y <;> norm_num [skewLaw]
  have log2 := Real.log_two_gt_d9
  have log2' := Real.log_two_lt_d9
  have log3 := Real.log_three_gt_d9
  have log3' := Real.log_three_lt_d9
  have first : logLikelihoodRatio skewLaw evenLaw 0 = -Real.log 2 := by
    rw [logLikelihoodRatio, ← Real.log_inv]
    norm_num [skewLaw, evenLaw]
  have second : logLikelihoodRatio skewLaw evenLaw 1 = Real.log 3 - Real.log 2 := by
    rw [logLikelihoodRatio, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num [skewLaw, evenLaw]
  have range : ∀ y, logLikelihoodRatio skewLaw evenLaw y ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Fin.forall_fin_two, first, second]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have e_low : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have e_high : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  -- `exp (-k) ≤ 2.7^(-k)` for a natural number `k`.
  have decay : ∀ k : ℕ, Real.exp (-(k : ℝ)) ≤ ((2.7 : ℝ) ^ k)⁻¹ := fun k => by
    rw [Real.exp_neg, ← mul_one (k : ℝ), Real.exp_natCast_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) e_low.le k)
  refine ⟨range, fun c => ?_, fun ψ hψ => ?_⟩
  · have bound := topRatio_error_le (n := 1000) (nMax := 1000) (s := 100) probS probE posS posE
      one_pos range (by norm_num) (by norm_num) c
    rw [klDiv_example, Fintype.card_fin] at bound
    have tail : Real.exp (-((100 : ℝ) ^ 2 / (2 * 1000 * 1 ^ 2))) ≤ ((2.7 : ℝ) ^ 5)⁻¹ :=
      (Real.exp_le_exp.2 (by norm_num)).trans (decay 5)
    have others : Real.exp (-(((1000 : ℕ) : ℝ) * (3 / 4 * Real.log 3 - Real.log 2) - 100)) ≤
        ((2.7 : ℝ) ^ 30)⁻¹ :=
      (Real.exp_le_exp.2 (by push_cast; linarith)).trans (decay 30)
    refine bound.trans ((add_le_add tail (mul_le_mul_of_nonneg_left others (by simp))).trans ?_)
    norm_num
  · have bound := average_success_le (n := 1) (nMax := 1) (s := 3) probS probE posS posE one_pos
      range (by norm_num) (by norm_num) hψ
    rw [klDiv_example, Fintype.card_fin] at bound
    have tail : Real.exp (-((3 : ℝ) ^ 2 / (2 * 1 * 1 ^ 2))) ≤ ((2.7 : ℝ) ^ 4)⁻¹ :=
      (Real.exp_le_exp.2 (by norm_num)).trans (decay 4)
    have likely : Real.exp (((1 : ℕ) : ℝ) * (3 / 4 * Real.log 3 - Real.log 2) + 3) ≤ 2.72 ^ 4 := by
      refine (Real.exp_le_exp.2 (by push_cast; linarith : _ ≤ ((4 : ℕ) : ℝ) * 1)).trans ?_
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le e_high.le 4
    refine bound.trans ((add_le_add tail (div_le_div_of_nonneg_right likely (by simp))).trans ?_)
    norm_num

/-- **Sanity check for the limit, with explicit numbers.** Treated law `(1/4, 3/4)`, untreated law
`(1/2, 1/2)`, error `1/10`. The replies needed per group grow like `log N / ((3/4) log 3 - log 2)`.
The constant lies between `15/2` and `8`. The bound for the counting rule, `canName_of_le`, has the
constant `2 / TV² = 32`. -/
theorem sharp_nondegenerate :
    Tendsto (fun N : ℕ => (minNamingReplies (Fin N) skewLaw evenLaw (1 / 10) : ℝ) / Real.log N)
        atTop (𝓝 (1 / (3 / 4 * Real.log 3 - Real.log 2))) ∧
      15 / 2 < 1 / (3 / 4 * Real.log 3 - Real.log 2) ∧
      1 / (3 / 4 * Real.log 3 - Real.log 2) < 8 ∧
      2 / totalVariationDist skewLaw evenLaw ^ 2 = 32 := by
  obtain ⟨probS, probE, posE, differ, -⟩ := fano_nondegenerate
  have posS : ∀ y, 0 < skewLaw y := fun y => by fin_cases y <;> norm_num [skewLaw]
  have limit := tendsto_minNamingReplies probS probE posS posE differ
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have positive := klDiv_pos_of_ne probS probE posE differ
  rw [klDiv_example] at limit positive
  have log2 := Real.log_two_gt_d9
  have log2' := Real.log_two_lt_d9
  have log3 := Real.log_three_gt_d9
  have log3' := Real.log_three_lt_d9
  refine ⟨limit, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ positive]
    linarith
  · rw [div_lt_iff₀ positive]
    linarith
  · rw [cdt_exists.2]
    norm_num

end LeanInterp.DifferentialTreatment
