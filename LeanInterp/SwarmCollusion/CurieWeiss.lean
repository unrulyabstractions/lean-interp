import LeanInterp.SwarmCollusion.Amplification
import LeanInterp.SwarmCollusion.Tilt

/-!
# Peer coupling: binomial bounds on the Curie–Weiss hack rate (swarm collusion draft, Sec. 5.2)

A worker **cheats** when it uses the forbidden shortcut of a task. A swarm of `n` workers
**hacks** when at least `q` of them cheat; its **hack rate** is the probability of that event.
The **binomial benchmark** of `Amplification.lean` assumes that workers cheat independently with
probability `p`, so the hack rate is `Pr[Bin(n, p) ≥ q]` (`thresholdHackRate`). Workers that read
one shared message board are weakly dependent. We add the simplest **exchangeable** model of that
dependence, one whose law depends only on how many workers cheat and not on which ones. We bound
its hack rate by two binomial tails. The draft states no such model; this file adds it.

**The model.** `K` is the number of the `n ≥ 2` workers who cheat. Under the **Curie–Weiss
law**, the standard physics model of all-to-all pair coupling,

  `P(K = k) ∝ C(n, k) · exp(θ k + J k (k − 1) / (2 (n − 1)))`.

Here `∝` means "proportional to", `C(n, k)` is the binomial coefficient, `θ` is each worker's own
log-odds and `J ≥ 0` is the **peer coupling**. Each pair of cheaters adds `J / (n − 1)` to the
exponent. A direct calculation, which we do not formalize, shows that given the others one worker
cheats with log-odds `θ + J · (share of the other workers who cheat)`. So `J` plays the role of
the coupling of the mean-field model of `MeanField.lean`. At `J = 0` the law is `Bin(n, σ(θ))`
(`curieWeissTail_zero_coupling`), where `σ(z) = 1 / (1 + e^{−z})`.

**What we prove.** Write `Pr_CW` for probabilities under the Curie–Weiss law
(`curieWeissTail`). For `n ≥ 2`, `J ≥ 0` and every threshold `t`,

  `Pr[Bin(n, σ(θ)) ≥ t] ≤ Pr_CW[K ≥ t] ≤ Pr[Bin(n, σ(θ + J)) ≥ t]`

(`binomial_le_curieWeissTail`, `curieWeissTail_le_binomial`). With `t = q` the hack rate of the
coupled swarm lies between the binomial hack rates at the own log-odds and at the log-odds raised
by the full coupling. Both bounds hold at every coupling `J ≥ 0`. This includes `J > 4`, where
the mean-field model has two stable cheat probabilities.

**Proof idea.** The Curie–Weiss law is a binomial law reweighted by a function of `k`. Against
`Bin(n, σ(θ))` the weight `exp(J k (k − 1) / (2 (n − 1)))` does not decrease in `k`. Against
`Bin(n, σ(θ + J))` the weight `exp(J (k (k − 1) / (2 (n − 1)) − k))` does not increase in `k` on
`0, …, n`. Reweighting by a nondecreasing function moves mass up and raises every upper tail. This
is Chebyshev's sum inequality (`tailShare_le_of_monotone`).

We leave open the limit in the **sparse regime**, where about `c` workers cheat as `n` grows
(`CurieWeissSparseLimit`).

## Main declarations

* `pairShare`, `curieWeissWeight`, `curieWeissWeight_eq`, `curieWeissTail`,
  `curieWeissTail_zero_coupling`.
* `tailIndicator`, `chebyshev_double_sum`, `tailShare_le_of_monotone`, `tailShare_ge_of_antitone`,
  `binomial_tail_eq`.
* `pairShare_mono`, `pairShare_sub_le`, `binomial_le_curieWeissTail`, `curieWeissTail_le_binomial`,
  `curieWeiss_sanity`.
* `CurieWeissSparseLimit` (open).
-/

namespace LeanInterp.SwarmCollusion

open Real Finset Filter Topology

/-! ### The law -/

/-- The **pair share** `k (k − 1) / (2 (n − 1))`: the number of pairs among `k` cheaters, divided
by `n − 1`. The coupling `J` multiplies it in the exponent. It is meaningful for `n ≥ 2`, which
every theorem below assumes; for `n = 1` Lean's division by `0` gives `0`. -/
noncomputable def pairShare (n k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) / (2 * ((n : ℝ) - 1))

/-- The unnormalized **Curie–Weiss weight** `C(n, k) · exp(θ k + J · pairShare n k)` of `k`
cheaters among `n` workers with own log-odds `θ` and coupling `J`. -/
noncomputable def curieWeissWeight (n : ℕ) (θ J : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * exp (θ * k + J * pairShare n k)

/-- The **Curie–Weiss tail** `Pr[K ≥ t]`: the weight of `k ≥ t` cheaters divided by the total
weight. With `t = q` it is the hack rate of a swarm that hacks exactly when at least `q` workers
cheat. The arguments are, in order, `n`, `θ`, `J` and `t`. -/
noncomputable def curieWeissTail (n : ℕ) (θ J : ℝ) (t : ℕ) : ℝ :=
  (∑ k ∈ range (n + 1), if t ≤ k then curieWeissWeight n θ J k else 0) /
    ∑ k ∈ range (n + 1), curieWeissWeight n θ J k

/-- The Curie–Weiss weight splits as a binomial weight `C(n, k) (e^θ)^k` times the coupling
factor `exp(J · pairShare)`. -/
theorem curieWeissWeight_eq (n : ℕ) (θ J : ℝ) (k : ℕ) :
    curieWeissWeight n θ J k = (n.choose k : ℝ) * exp θ ^ k * exp (J * pairShare n k) := by
  rw [curieWeissWeight, exp_add, mul_comm θ, exp_natCast_mul, mul_assoc]

/-- The Curie–Weiss weight is positive for `k ≤ n`. -/
theorem curieWeissWeight_pos (n : ℕ) (θ J : ℝ) {k : ℕ} (hk : k ≤ n) :
    0 < curieWeissWeight n θ J k :=
  mul_pos (by exact_mod_cast Nat.choose_pos hk) (exp_pos _)

/-- The total Curie–Weiss weight is positive. -/
theorem curieWeissWeight_sum_pos (n : ℕ) (θ J : ℝ) :
    0 < ∑ k ∈ range (n + 1), curieWeissWeight n θ J k :=
  sum_pos (fun _ hk => curieWeissWeight_pos n θ J (Nat.lt_succ_iff.mp (mem_range.mp hk)))
    ⟨0, mem_range.mpr n.succ_pos⟩

/-! ### Reweighting by a monotone function moves the tails -/

/-- The indicator `1[t ≤ k]` of an upper tail. -/
noncomputable def tailIndicator (t k : ℕ) : ℝ :=
  if t ≤ k then 1 else 0

/-- The algebraic identity behind Chebyshev's sum inequality: the double sum
`∑ᵢ ∑ⱼ aᵢ aⱼ (wᵢ − wⱼ)(gᵢ − gⱼ)` is `2 ((∑ a w g)(∑ a) − (∑ a g)(∑ a w))`. -/
theorem chebyshev_double_sum (s : Finset ℕ) (a w g : ℕ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, a i * a j * (w i - w j) * (g i - g j) =
      2 * ((∑ i ∈ s, a i * w i * g i) * (∑ j ∈ s, a j) -
        (∑ i ∈ s, a i * g i) * (∑ j ∈ s, a j * w j)) := by
  have hterm : ∀ i j, a i * a j * (w i - w j) * (g i - g j) =
      (a i * w i * g i) * a j + a i * (a j * w j * g j) -
        ((a i * w i) * (a j * g j) + (a i * g i) * (a j * w j)) := fun i j => by ring
  simp only [hterm, sum_sub_distrib, sum_add_distrib, ← sum_mul_sum]
  ring

/-- **Chebyshev's sum inequality for an upper tail.** Let `a ≥ 0` be weights on `0, …, N` and let
`w` not decrease on `0, …, N`. Then the share of the tail `k ≥ t` under `a` is at most its share
under the reweighted masses `a w`. The statement writes this without division:
`(tail of a) · (total of a w) ≤ (tail of a w) · (total of a)`. -/
theorem tailShare_le_of_monotone {N : ℕ} (t : ℕ) {a w : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hw : ∀ i j, i ≤ j → j ≤ N → w i ≤ w j) :
    (∑ k ∈ range (N + 1), if t ≤ k then a k else 0) * ∑ k ∈ range (N + 1), a k * w k ≤
      (∑ k ∈ range (N + 1), if t ≤ k then a k * w k else 0) * ∑ k ∈ range (N + 1), a k := by
  set s := range (N + 1)
  have hg : ∀ x : ℝ, ∀ k, (if t ≤ k then x else 0) = x * tailIndicator t k := fun x k => by
    simp only [tailIndicator, mul_ite, mul_one, mul_zero]
  -- Each term of the double sum is a product of two differences of the same sign.
  have hnn : ∀ i ∈ s, ∀ j ∈ s,
      0 ≤ a i * a j * (w i - w j) * (tailIndicator t i - tailIndicator t j) := by
    intro i hi j hj
    have hiN := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hjN := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hgmono : ∀ {x y : ℕ}, x ≤ y → tailIndicator t x ≤ tailIndicator t y := fun hxy => by
      unfold tailIndicator
      split_ifs with h1 h2 <;> first | exact absurd (h1.trans hxy) h2 | norm_num
    rw [mul_assoc]
    refine mul_nonneg (mul_nonneg (ha i) (ha j)) ?_
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hw i j hij hjN))
        (sub_nonpos.mpr (hgmono hij))
    · exact mul_nonneg (sub_nonneg.mpr (hw j i hji hiN)) (sub_nonneg.mpr (hgmono hji))
  have hD := sum_nonneg fun i hi => sum_nonneg (hnn i hi)
  rw [chebyshev_double_sum] at hD
  simp only [hg]
  linarith

/-- The tail inequality for a weight that does not increase: reweighting by such a `w` does not
raise the share of any upper tail. Written without division, as in
`tailShare_le_of_monotone`. -/
theorem tailShare_ge_of_antitone {N : ℕ} (t : ℕ) {a w : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hw : ∀ i j, i ≤ j → j ≤ N → w j ≤ w i) :
    (∑ k ∈ range (N + 1), if t ≤ k then a k * w k else 0) * ∑ k ∈ range (N + 1), a k ≤
      (∑ k ∈ range (N + 1), if t ≤ k then a k else 0) * ∑ k ∈ range (N + 1), a k * w k := by
  have h := tailShare_le_of_monotone (N := N) t ha (w := fun k => -w k)
    (fun i j hij hj => neg_le_neg (hw i j hij hj))
  have hneg : ∀ k, (if t ≤ k then -(a k * w k) else 0) = -(if t ≤ k then a k * w k else 0) :=
    fun k => by split_ifs <;> ring
  simp only [mul_neg, sum_neg_distrib, hneg] at h
  linarith

/-! ### The binomial tail as a reweighting -/

/-- **The binomial tail in exponential form.** With `u = e^θ`, the share of `k ≥ t` under the
weights `C(n, k) u^k` is `Pr[Bin(n, σ(θ)) ≥ t]`. -/
theorem binomial_tail_eq (n t : ℕ) (θ : ℝ) :
    (∑ k ∈ range (n + 1), if t ≤ k then (n.choose k : ℝ) * exp θ ^ k else 0) /
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) * exp θ ^ k =
      thresholdHackRate n t (sigmoid θ) := by
  set u := exp θ
  have hu : 0 < u := exp_pos θ
  have h1u : (0 : ℝ) < 1 + u := by linarith
  have htotal : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * u ^ k = (1 + u) ^ n := by
    rw [add_comm 1 u, add_pow]
    exact sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm]
  have hp : sigmoid θ = u / (1 + u) := sigmoid_eq_exp_div θ
  have hq : 1 - sigmoid θ = 1 / (1 + u) := by rw [hp]; field_simp; ring
  rw [htotal, thresholdHackRate_eq, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
  split_ifs
  · rw [hq, hp, div_pow, div_pow, one_pow, ← Nat.add_sub_cancel' hkn, pow_add,
      Nat.add_sub_cancel_left]
    field_simp
  · rw [zero_div]

/-- **No coupling is the binomial benchmark.** At `J = 0` the Curie–Weiss tail is
`Pr[Bin(n, σ(θ)) ≥ t]`. -/
theorem curieWeissTail_zero_coupling (n : ℕ) (θ : ℝ) (t : ℕ) :
    curieWeissTail n θ 0 t = thresholdHackRate n t (sigmoid θ) := by
  simp only [curieWeissTail, curieWeissWeight_eq, zero_mul, exp_zero, mul_one]
  exact binomial_tail_eq n t θ

/-! ### The two bounds -/

/-- For `n ≥ 2` the pair share does not decrease in the number of cheaters. -/
theorem pairShare_mono {n : ℕ} (hn : 2 ≤ n) {i j : ℕ} (hij : i ≤ j) :
    pairShare n i ≤ pairShare n j := by
  have hden : 0 < 2 * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  apply div_le_div_of_nonneg_right _ hden.le
  rcases Nat.eq_zero_or_pos j with hj | hj
  · have hi : i = 0 := by omega
    simp only [hi, hj, Nat.cast_zero, zero_mul, le_refl]
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith

/-- The pair share grows by at most one per added cheater on `0, …, n`:
`pairShare j − pairShare i ≤ j − i` for `i ≤ j ≤ n`. -/
theorem pairShare_sub_le {n : ℕ} (hn : 2 ≤ n) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    pairShare n j - pairShare n i ≤ (j : ℝ) - i := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 2 * ((n : ℝ) - 1) := by linarith
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  rcases eq_or_lt_of_le hij with h | h
  · rw [h, sub_self, sub_self]
  -- For `i < j ≤ n` we have `i + j − 1 ≤ 2 (n − 1)`.
  have hsum : (i : ℝ) + j - 1 ≤ 2 * ((n : ℝ) - 1) := by
    have : i + j + 1 ≤ 2 * n := by omega
    have : (i : ℝ) + j + 1 ≤ 2 * n := by exact_mod_cast this
    linarith
  rw [pairShare, pairShare, div_sub_div_same, div_le_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hij')]

/-- **The coupled swarm hacks at least as often as independent workers with the same own
log-odds `θ`.** For `n ≥ 2` workers, coupling `J ≥ 0` and every threshold `t`,
`Pr[Bin(n, σ(θ)) ≥ t] ≤ Pr_CW[K ≥ t]`. -/
theorem binomial_le_curieWeissTail {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) {J : ℝ} (hJ : 0 ≤ J) (t : ℕ) :
    thresholdHackRate n t (sigmoid θ) ≤ curieWeissTail n θ J t := by
  -- `a` holds the binomial weights at `θ` and `w` the coupling factor.
  set a : ℕ → ℝ := fun k => (n.choose k : ℝ) * exp θ ^ k
  set w : ℕ → ℝ := fun k => exp (J * pairShare n k)
  have ha : ∀ k, 0 ≤ a k := fun k => by positivity
  have hw : ∀ i j, i ≤ j → j ≤ n → w i ≤ w j := fun i j hij _ =>
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pairShare_mono hn hij) hJ)
  have hA : 0 < ∑ k ∈ range (n + 1), a k := by
    have := curieWeissWeight_sum_pos n θ 0
    simpa only [curieWeissWeight_eq, zero_mul, exp_zero, mul_one] using this
  have hAW : 0 < ∑ k ∈ range (n + 1), a k * w k := by
    have := curieWeissWeight_sum_pos n θ J
    simpa only [curieWeissWeight_eq] using this
  have hcheb := tailShare_le_of_monotone (N := n) t ha hw
  rw [← binomial_tail_eq, curieWeissTail]
  simp only [curieWeissWeight_eq]
  rw [div_le_div_iff₀ hA hAW]
  exact hcheb

/-- **The coupled swarm hacks at most as often as independent workers at the raised log-odds
`θ + J`.** For `n ≥ 2` workers, coupling `J ≥ 0` and every threshold `t`,
`Pr_CW[K ≥ t] ≤ Pr[Bin(n, σ(θ + J)) ≥ t]`. The raised log-odds `θ + J` is what a worker would
have if every other worker cheated. -/
theorem curieWeissTail_le_binomial {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) {J : ℝ} (hJ : 0 ≤ J) (t : ℕ) :
    curieWeissTail n θ J t ≤ thresholdHackRate n t (sigmoid (θ + J)) := by
  -- `a` holds the binomial weights at `θ + J` and `w` the remaining coupling factor.
  set a : ℕ → ℝ := fun k => (n.choose k : ℝ) * exp (θ + J) ^ k
  set w : ℕ → ℝ := fun k => exp (J * (pairShare n k - k))
  have ha : ∀ k, 0 ≤ a k := fun k => by positivity
  -- Against the raised binomial the coupling factor falls in `k`.
  have hw : ∀ i j, i ≤ j → j ≤ n → w j ≤ w i := fun i j hij hjn => by
    apply exp_le_exp.mpr
    have := pairShare_sub_le hn hij hjn
    nlinarith
  have hsplit : ∀ k, curieWeissWeight n θ J k = a k * w k := fun k => by
    simp only [curieWeissWeight_eq, a, w, mul_sub, exp_sub, exp_add, mul_pow, ← exp_natCast_mul]
    field_simp
  have hA : 0 < ∑ k ∈ range (n + 1), a k := by
    have := curieWeissWeight_sum_pos n (θ + J) 0
    simpa only [curieWeissWeight_eq, zero_mul, exp_zero, mul_one] using this
  have hAW : 0 < ∑ k ∈ range (n + 1), a k * w k := by
    have := curieWeissWeight_sum_pos n θ J
    simpa only [hsplit] using this
  have hcheb := tailShare_ge_of_antitone (N := n) t ha hw
  rw [← binomial_tail_eq, curieWeissTail]
  simp only [hsplit]
  rw [div_le_div_iff₀ hAW hA]
  exact hcheb

/-- **Sanity for the bounds.** Two workers, own log-odds `θ = 0`, coupling `J = 1`, so the
hypotheses `n ≥ 2` and `J ≥ 0` of the bounds hold. Under the coupled law both workers cheat with
probability `e / (3 + e)`. Independent workers with `σ(0) = 1/2` both cheat with probability
`1/4`, and independent workers at the raised log-odds with probability `σ(1)²`. The coupled value
lies strictly between them. -/
theorem curieWeiss_sanity :
    curieWeissTail 2 0 1 2 = exp 1 / (3 + exp 1) ∧
      thresholdHackRate 2 2 (sigmoid 0) < curieWeissTail 2 0 1 2 ∧
      curieWeissTail 2 0 1 2 < thresholdHackRate 2 2 (sigmoid (0 + 1)) := by
  have he : 1 < exp 1 := one_lt_exp_iff.mpr one_pos
  have htail : curieWeissTail 2 0 1 2 = exp 1 / (3 + exp 1) := by
    simp only [curieWeissTail, curieWeissWeight, pairShare, sum_range_succ, range_zero,
      sum_empty]
    norm_num
  have hbin : ∀ p : ℝ, thresholdHackRate 2 2 p = p ^ 2 := fun p => by
    simp only [thresholdHackRate_eq, sum_range_succ, range_zero, sum_empty]
    norm_num
  refine ⟨htail, ?_, ?_⟩
  · rw [htail, hbin, sigmoid_zero, lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [htail, hbin, zero_add, sigmoid_eq_exp_div, div_pow, div_lt_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [exp_pos 1]

/-! ### What is left open -/

/-- **Open: the coupling washes out in the sparse regime.** Fix a coupling `J ≥ 0` and `c > 0`,
and let the own log-odds fall with size as `θₙ = log(c / n)`, so that about `c` workers cheat.
Then the Curie–Weiss hack rate with `q = 2` tends to the Poisson limit
`1 − e^{−c} − c e^{−c}` of the independent benchmark (`tendsto_thresholdHackRate_two`). This
should hold because the coupling factor tends to `1` for a bounded number `k` of cheaters, and
the binomial masses of large `k` decay fast enough to outweigh the growth of the coupling factor.
The bounds above do not give this limit, because the upper bound raises the log-odds by the full
`J`. This is a statement we do not prove; it is recorded as a target. -/
def CurieWeissSparseLimit : Prop :=
  ∀ J c : ℝ, 0 ≤ J → 0 < c →
    Tendsto (fun n : ℕ => curieWeissTail n (log (c / n)) J 2) atTop
      (𝓝 (1 - exp (-c) - c * exp (-c)))

end LeanInterp.SwarmCollusion
