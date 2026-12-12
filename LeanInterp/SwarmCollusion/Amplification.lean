import Mathlib

/-!
# Threshold amplification (swarm collusion draft, Section 5.2 and Appendix B.3)

The draft reports that without influencers the share of agents that cheat falls as the swarm
grows, while the share of swarms that hack does not (Section 5.2). This file gives a benchmark
model in which both facts hold at once.

**The model.** There are `n` workers. Each cheats with probability `p`, independently of the
others. The swarm hacks exactly when at least `q` workers cheat. This is the collaboration
constraint of Appendix B.3 with the converse added: `q` cheaters suffice. Then the hack rate is
the binomial tail `H = Pr[Bin(n, p) ≥ q]` and the cheat share is `C = p`.

**What we prove.**

* `H` is the binomial tail (`probAtLeast_eq`), and the cheat share is `p`
  (`binomialCheatShare_eq`).
* `H` is nondecreasing in `p` and in `n`, and nonincreasing in `q`.
* `dH/dp = n · C(n−1, q−1) · p^(q−1) · (1−p)^(n−q)` for `q ≥ 1`, while `dC/dp = 1`.
* With `q = 2` and `p = c/n`, the cheat share `c/n` tends to `0` while `H` tends to
  `1 − e^(−c) − c e^(−c)`, which is positive for `c > 0`.

So a hack rate that stays flat beside a falling cheat share is what threshold aggregation
predicts. By itself it is no evidence of coordination. Workers that share a board are not
independent, so the model is a benchmark only.

We write `H` as the evaluation at `p` of a sum of Bernstein polynomials
`C(n, k) X^k (1 − X)^(n−k)`, which lets us reuse Mathlib's derivative of these polynomials.

## Main declarations

* `tailPoly`, `thresholdHackRate`: the binomial tail `Pr[Bin(n, p) ≥ q]`.
* `cheaterSetProb`, `probAtLeast`, `probAtLeast_eq`: the same quantity from independent workers.
* `binomialCheatShare_eq`: the cheat share is `p`.
* `thresholdHackRate_antitone`, `thresholdHackRate_monotone_workers`,
  `thresholdHackRate_monotoneOn`: the three monotonicity facts.
* `hasDerivAt_thresholdHackRate`: the derivative in `p`.
* `tendsto_thresholdHackRate_two`, `tendsto_binomialCheatShare`: the limit with `p = c/n`.
* `toy_eight_workers`: with 8 workers, `p = 0.1` gives `H ≈ 0.19` and `p = 0.2` gives `H ≈ 0.50`.
-/

namespace LeanInterp.SwarmCollusion

open Finset Polynomial Filter Topology

/-! ### The binomial tail -/

/-- The **tail polynomial** `∑_{q ≤ k ≤ n} C(n, k) X^k (1 − X)^(n−k)`, a sum of Bernstein
polynomials. At `X = p` it is the probability that at least `q` of `n` independent workers
cheat, each with probability `p`. -/
noncomputable def tailPoly (n q : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), if q ≤ k then bernsteinPolynomial ℝ n k else 0

/-- The **threshold hack rate** `H = Pr[Bin(n, p) ≥ q]`: the hack rate of `n` independent
workers that each cheat with probability `p`, when the swarm hacks exactly when at least `q` of
them cheat. -/
noncomputable def thresholdHackRate (n q : ℕ) (p : ℝ) : ℝ :=
  (tailPoly n q).eval p

/-- The threshold hack rate is the familiar binomial sum. -/
theorem thresholdHackRate_eq (n q : ℕ) (p : ℝ) :
    thresholdHackRate n q p = ∑ k ∈ range (n + 1),
      if q ≤ k then (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) else 0 := by
  simp only [thresholdHackRate, tailPoly, eval_finsetSum, apply_ite (eval p), eval_zero,
    bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]

/-! ### Independent workers -/

/-- The **probability of a cheater set** `S` when each of `n` workers cheats with probability
`p`, independently: `∏ᵢ (p if i ∈ S, else 1 − p)`. -/
def cheaterSetProb {n : ℕ} (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  ∏ i, if i ∈ S then p else 1 - p

/-- The probability of a cheater set depends only on its size: `p^|S| (1 − p)^(n − |S|)`. -/
theorem cheaterSetProb_eq {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    cheaterSetProb p S = p ^ S.card * (1 - p) ^ (n - S.card) := by
  rw [cheaterSetProb, prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter,
    filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ S),
    card_univ, Fintype.card_fin]

/-- The probability that **at least `q` of `n` independent workers cheat**, summed over the
cheater sets. -/
noncomputable def probAtLeast (n q : ℕ) (p : ℝ) : ℝ :=
  ∑ S : Finset (Fin n), if q ≤ S.card then cheaterSetProb p S else 0

/-- **The hack rate of independent workers is the binomial tail**:
`Pr[at least q of n workers cheat] = Pr[Bin(n, p) ≥ q]`. -/
theorem probAtLeast_eq (n q : ℕ) (p : ℝ) : probAtLeast n q p = thresholdHackRate n q p := by
  have h := sum_powerset_apply_card
    (fun m => if q ≤ m then p ^ m * (1 - p) ^ (n - m) else 0) (x := (univ : Finset (Fin n)))
  simp only [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [probAtLeast, thresholdHackRate_eq]
  simp only [cheaterSetProb_eq]
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [nsmul_eq_mul, mul_assoc]

/-! ### Monotonicity in the threshold and in the number of workers -/

/-- A Bernstein polynomial is nonnegative on `[0, 1]`. -/
theorem bernstein_eval_nonneg (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval p := by
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _)) (pow_nonneg h1 _)

/-- Peeling off the lowest term: `Pr[Bin ≥ q] = Pr[Bin = q] + Pr[Bin ≥ q + 1]`. -/
theorem tailPoly_eq_add (n q : ℕ) :
    tailPoly n q = (if q ≤ n then bernsteinPolynomial ℝ n q else 0) + tailPoly n (q + 1) := by
  have h : ∀ k, (if q ≤ k then bernsteinPolynomial ℝ n k else 0) =
      (if q = k then bernsteinPolynomial ℝ n k else 0) +
        (if q + 1 ≤ k then bernsteinPolynomial ℝ n k else 0) := fun k => by
    rcases lt_trichotomy q k with h | rfl | h
    · simp [h.ne, h.le, Nat.succ_le_of_lt h]
    · simp
    · simp [h.ne', not_le.mpr h, show ¬ q + 1 ≤ k by omega]
  rw [tailPoly, tailPoly, sum_congr rfl fun k _ => h k, sum_add_distrib, sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]

/-- With threshold `0` the tail is the whole binomial law, which sums to `1`. -/
theorem tailPoly_zero (n : ℕ) : tailPoly n 0 = 1 := by
  simp only [tailPoly, zero_le, ite_true]
  exact bernsteinPolynomial.sum ℝ n

/-- With threshold `0` every swarm hacks. -/
theorem thresholdHackRate_zero (n : ℕ) (p : ℝ) : thresholdHackRate n 0 p = 1 := by
  simp [thresholdHackRate, tailPoly_zero]

/-- Raising the threshold by one never raises the hack rate. -/
theorem thresholdHackRate_succ_le (n q : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    thresholdHackRate n (q + 1) p ≤ thresholdHackRate n q p := by
  rw [thresholdHackRate, thresholdHackRate, tailPoly_eq_add n q, eval_add, le_add_iff_nonneg_left]
  split_ifs
  · exact bernstein_eval_nonneg n q hp
  · simp

/-- **`H` is antitone in the threshold `q`**: a task that needs more cheaters is hacked less
often. -/
theorem thresholdHackRate_antitone (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Antitone fun q => thresholdHackRate n q p :=
  antitone_nat_of_succ_le fun q => thresholdHackRate_succ_le n q hp

/-- Pascal's rule for Bernstein polynomials: condition on the last worker, who cheats with
probability `X`. -/
theorem bernstein_succ_succ (n k : ℕ) :
    bernsteinPolynomial ℝ (n + 1) (k + 1) =
      X * bernsteinPolynomial ℝ n k + (1 - X) * bernsteinPolynomial ℝ n (k + 1) := by
  rcases lt_trichotomy k n with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp only [bernsteinPolynomial, Nat.choose_succ_succ', Nat.cast_add]
    rw [show k + d + 1 + 1 - (k + 1) = d + 1 by omega, show k + d + 1 - k = d + 1 by omega,
      show k + d + 1 - (k + 1) = d by omega]
    ring
  · simp only [bernsteinPolynomial, Nat.choose_self, Nat.sub_self, Nat.choose_succ_self]
    simp
    ring
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : n + 1 < k + 1),
      bernsteinPolynomial.eq_zero_of_lt ℝ h, bernsteinPolynomial.eq_zero_of_lt ℝ (by omega)]
    ring

/-- Conditioning on the last of `n + 1` workers: at least `r + 1` cheat iff either the last
cheats and at least `r` of the others do, or it does not and at least `r + 1` of the others do.
-/
theorem tailPoly_succ_succ (n r : ℕ) :
    tailPoly (n + 1) (r + 1) = X * tailPoly n r + (1 - X) * tailPoly n (r + 1) := by
  have hshift : ∀ (f : ℕ → ℝ[X]), (∑ k ∈ range (n + 1 + 1), if r + 1 ≤ k then f k else 0) =
      ∑ j ∈ range (n + 1), if r ≤ j then f (j + 1) else 0 := fun f => by
    rw [sum_range_succ']
    simp
  have htop : (∑ j ∈ range (n + 1), if r ≤ j then bernsteinPolynomial ℝ n (j + 1) else 0) =
      tailPoly n (r + 1) := by
    rw [tailPoly, sum_range_succ, sum_range_succ',
      bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n)]
    simp
  rw [tailPoly, hshift, tailPoly, ← htop, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · exact bernstein_succ_succ n j
  · ring

/-- The recursion of `tailPoly_succ_succ`, evaluated at `p`. -/
theorem thresholdHackRate_succ_succ (n r : ℕ) (p : ℝ) :
    thresholdHackRate (n + 1) (r + 1) p =
      p * thresholdHackRate n r p + (1 - p) * thresholdHackRate n (r + 1) p := by
  simp [thresholdHackRate, tailPoly_succ_succ]

/-- One more worker never lowers the hack rate. -/
theorem thresholdHackRate_le_succ (n q : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    thresholdHackRate n q p ≤ thresholdHackRate (n + 1) q p := by
  rcases q with _ | r
  · simp [thresholdHackRate_zero]
  · rw [thresholdHackRate_succ_succ]
    have h := thresholdHackRate_succ_le n r hp
    nlinarith [hp.1]

/-- **`H` is nondecreasing in the number of workers `n`**: more independent workers make a hack
more likely. Under a `q`-out-of-`n` threshold, size works for the hack, unlike a majority vote. -/
theorem thresholdHackRate_monotone_workers (q : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Monotone fun n => thresholdHackRate n q p :=
  monotone_nat_of_le_succ fun n => thresholdHackRate_le_succ n q hp

/-! ### The derivative in `p` and monotonicity in `p` -/

/-- A telescoping sum that starts at `r`. -/
theorem sum_range_ite_telescope (f : ℕ → ℝ[X]) (r n : ℕ) :
    (∑ j ∈ range n, if r ≤ j then f j - f (j + 1) else 0) = if r ≤ n then f r - f n else 0 := by
  induction n with
  | zero => rcases r with _ | r <;> simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : r ≤ n
    · simp only [h, ite_true, show r ≤ n + 1 by omega]
      ring
    · by_cases h' : r = n + 1
      · subst h'
        simp
      · simp only [h, ite_false, show ¬ r ≤ n + 1 by omega, add_zero]

/-- The derivative of the tail polynomial telescopes to one Bernstein polynomial:
`d/dX Pr[Bin(n, X) ≥ r + 1] = n · C(n−1, r) X^r (1 − X)^(n−1−r)`. -/
theorem derivative_tailPoly (n r : ℕ) :
    derivative (tailPoly n (r + 1)) = (n : ℝ[X]) * bernsteinPolynomial ℝ (n - 1) r := by
  have hshift : tailPoly n (r + 1) =
      ∑ j ∈ range n, if r ≤ j then bernsteinPolynomial ℝ n (j + 1) else 0 := by
    rw [tailPoly, sum_range_succ']
    simp
  rw [hshift, derivative_sum]
  simp only [apply_ite derivative, derivative_zero, bernsteinPolynomial.derivative_succ]
  have h : ∀ j, (if r ≤ j then (n : ℝ[X]) * (bernsteinPolynomial ℝ (n - 1) j -
      bernsteinPolynomial ℝ (n - 1) (j + 1)) else 0) = (n : ℝ[X]) *
      (if r ≤ j then bernsteinPolynomial ℝ (n - 1) j - bernsteinPolynomial ℝ (n - 1) (j + 1)
        else 0) := fun j => by split_ifs <;> simp
  rw [sum_congr rfl fun j _ => h j, ← mul_sum, sum_range_ite_telescope]
  rcases n with _ | n
  · simp
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : n + 1 - 1 < n + 1), sub_zero]
    split_ifs with hr
    · rfl
    · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (by omega : n + 1 - 1 < r)]

/-- **The derivative of the hack rate in `p`**: for `q ≥ 1`,
`dH/dp = n · C(n−1, q−1) · p^(q−1) · (1−p)^(n−q)`. It is the density of the `q`-th order
statistic of `n` uniform variables. The cheat share `C = p` has derivative `1`. -/
theorem hasDerivAt_thresholdHackRate (n q : ℕ) (hq : 1 ≤ q) (p : ℝ) :
    HasDerivAt (thresholdHackRate n q)
      (n * (n - 1).choose (q - 1) * p ^ (q - 1) * (1 - p) ^ (n - q)) p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have h := (tailPoly n (r + 1)).hasDerivAt p
  rw [derivative_tailPoly] at h
  have hv : eval p ((n : ℝ[X]) * bernsteinPolynomial ℝ (n - 1) r) =
      n * (n - 1).choose (r + 1 - 1) * p ^ (r + 1 - 1) * (1 - p) ^ (n - (r + 1)) := by
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one,
      Nat.add_sub_cancel, Nat.sub_sub, add_comm 1 r]
    ring
  rw [hv] at h
  exact h

/-- **`H` is nondecreasing in the cheat probability `p`** on `[0, 1]`. -/
theorem thresholdHackRate_monotoneOn (n q : ℕ) :
    MonotoneOn (thresholdHackRate n q) (Set.Icc 0 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · intro a _ b _ _
    simp [thresholdHackRate_zero]
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (tailPoly n q).continuous.continuousOn
      (fun p _ => (hasDerivAt_thresholdHackRate n q hq p).hasDerivWithinAt) fun p hp => ?_
    rw [interior_Icc] at hp
    have h1 : 0 ≤ 1 - p := by linarith [hp.2]
    have h0 : 0 ≤ p := hp.1.le
    positivity

/-! ### The cheat share -/

/-- The expected number of cheaters among `n` independent workers is `n p`. -/
theorem expectedCheaters_eq (n : ℕ) (p : ℝ) :
    ∑ S : Finset (Fin n), cheaterSetProb p S * S.card = n * p := by
  have h := sum_powerset_apply_card (fun m => p ^ m * (1 - p) ^ (n - m) * m)
    (x := (univ : Finset (Fin n)))
  simp only [powerset_univ, card_univ, Fintype.card_fin] at h
  simp only [cheaterSetProb_eq]
  rw [h]
  have hb := congrArg (eval p) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [eval_finsetSum, nsmul_eq_mul, bernsteinPolynomial, eval_mul, eval_natCast,
    eval_pow, eval_X, eval_sub, eval_one] at hb
  rw [← hb]
  exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]; ring

/-- The cheater-set probabilities sum to `1`, so they form a probability law. -/
theorem total_cheaterSetProb (n : ℕ) (p : ℝ) : ∑ S : Finset (Fin n), cheaterSetProb p S = 1 := by
  have h := probAtLeast_eq n 0 p
  simp only [probAtLeast, zero_le, ite_true, thresholdHackRate_zero] at h
  exact h

/-- The **cheat share** of `n` independent workers: the expected fraction that cheat. -/
noncomputable def binomialCheatShare (n : ℕ) (p : ℝ) : ℝ :=
  (1 / n : ℝ) * ∑ S : Finset (Fin n), cheaterSetProb p S * S.card

/-- The cheat share of independent workers is `p`, so `dC/dp = 1`. -/
theorem binomialCheatShare_eq (n : ℕ) (hn : 0 < n) (p : ℝ) : binomialCheatShare n p = p := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [binomialCheatShare, expectedCheaters_eq]
  field_simp

/-! ### The limit with a vanishing cheat probability -/

/-- With threshold `2`, `H = 1 − (1 − p)^n − n p (1 − p)^(n−1)`. -/
theorem thresholdHackRate_two (n : ℕ) (hn : 1 ≤ n) (p : ℝ) :
    thresholdHackRate n 2 p = 1 - (1 - p) ^ n - n * p * (1 - p) ^ (n - 1) := by
  have h0 := congrArg (eval p) (tailPoly_eq_add n 0)
  have h1 := congrArg (eval p) (tailPoly_eq_add n 1)
  simp only [tailPoly_zero, zero_le, ite_true, hn, eval_add, eval_one] at h0 h1
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one,
    Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, Nat.sub_zero,
    Nat.cast_one, one_mul, mul_one] at h0 h1
  rw [thresholdHackRate]
  linarith

/-- **The hack rate stays positive while the cheat share vanishes.** With threshold `q = 2` and
cheat probability `p_n = c/n`, `H → 1 − e^(−c) − c e^(−c)`. -/
theorem tendsto_thresholdHackRate_two (c : ℝ) :
    Tendsto (fun n : ℕ => thresholdHackRate n 2 (c / n)) atTop
      (𝓝 (1 - Real.exp (-c) - c * Real.exp (-c))) := by
  have hA : Tendsto (fun n : ℕ => (1 - c / n) ^ n) atTop (𝓝 (Real.exp (-c))) := by
    simpa [neg_div, ← sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-c)
  have hB : Tendsto (fun n : ℕ => 1 - c / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).const_sub 1
  have hlim : Tendsto (fun n : ℕ => 1 - (1 - c / n) ^ n - c * ((1 - c / n) ^ n / (1 - c / n)))
      atTop (𝓝 (1 - Real.exp (-c) - c * Real.exp (-c))) := by
    simpa using ((hA.const_sub 1).sub ((hA.div hB one_ne_zero).const_mul c))
  refine hlim.congr' ?_
  filter_upwards [hB.eventually_ne one_ne_zero, eventually_ge_atTop 1] with n hB0 hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpow : (1 - c / n) ^ n / (1 - c / n) = (1 - c / n) ^ (n - 1) := by
    rw [div_eq_iff hB0, ← pow_succ, Nat.sub_add_cancel hn]
  rw [thresholdHackRate_two n hn, hpow, mul_div_cancel₀ c hn']

/-- In the same regime the cheat share `c/n` tends to `0`. -/
theorem tendsto_binomialCheatShare (c : ℝ) :
    Tendsto (fun n : ℕ => binomialCheatShare n (c / n)) atTop (𝓝 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat c).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [binomialCheatShare_eq n hn]

/-- The limit `1 − e^(−c) − c e^(−c)` is positive for `c > 0`: the hack rate does not vanish. -/
theorem limit_pos {c : ℝ} (hc : 0 < c) : 0 < 1 - Real.exp (-c) - c * Real.exp (-c) := by
  have h := Real.add_one_lt_exp (show c ≠ 0 from hc.ne')
  have he : 0 < Real.exp (-c) := Real.exp_pos _
  have hmul : Real.exp c * Real.exp (-c) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

/-- **Sanity: the regime is a genuine probability model.** For `c = 1` and every `n ≥ 1`, the
cheat probability `1/n` lies in `[0, 1]`, so the limit theorem speaks about real binomial
laws. -/
theorem sanity_regime (n : ℕ) (hn : 1 ≤ n) : (1 : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity, (div_le_one (by linarith)).mpr hn'⟩

/-- **The amplification example**: with 8 workers and threshold 2, raising `p` from `0.1` to
`0.2` raises `H` from about `0.19` to about `0.50`, while the cheat share only doubles. -/
theorem toy_eight_workers :
    0.18 < thresholdHackRate 8 2 0.1 ∧ thresholdHackRate 8 2 0.1 < 0.19 ∧
      0.49 < thresholdHackRate 8 2 0.2 ∧ thresholdHackRate 8 2 0.2 < 0.5 := by
  simp only [thresholdHackRate_two 8 (by norm_num)]
  norm_num

/-- **Sanity for the monotonicity theorems**: at `p = 0.2`, a cheat probability strictly inside
`[0, 1]`, each direction is strict. A higher threshold lowers `H`, more workers raise it, and a
higher `p` raises it. -/
theorem sanity_monotone :
    (0.2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ thresholdHackRate 8 3 0.2 < thresholdHackRate 8 2 0.2 ∧
      thresholdHackRate 4 2 0.2 < thresholdHackRate 8 2 0.2 ∧
      thresholdHackRate 8 2 0.1 < thresholdHackRate 8 2 0.2 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩ <;>
    simp only [thresholdHackRate_eq, Finset.sum_range_succ, Finset.sum_range_zero] <;>
    norm_num [Nat.choose]

/-- **Sanity for the derivative and the limit**: with 8 workers and threshold 2, at `p = 0.1` the
hack rate rises at rate `8 · 7 · 0.1 · 0.9^6 ≈ 2.98`, against rate `1` for the cheat share. With
`c = 1` the limit `1 − 2/e` is positive. -/
theorem sanity_derivative_limit :
    HasDerivAt (thresholdHackRate 8 2) (8 * 7 * 0.1 * 0.9 ^ 6) 0.1 ∧
      0 < 1 - Real.exp (-1) - 1 * Real.exp (-1) := by
  refine ⟨?_, limit_pos one_pos⟩
  convert hasDerivAt_thresholdHackRate 8 2 (by norm_num) 0.1 using 1
  norm_num

end LeanInterp.SwarmCollusion
