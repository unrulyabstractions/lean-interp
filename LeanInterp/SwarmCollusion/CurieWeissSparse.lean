import LeanInterp.SwarmCollusion.CurieWeiss
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Choose

/-!
# The sparse limit of the Curie–Weiss hack rate (swarm collusion draft, Sec. 5.2)

`CurieWeiss.lean` bounds the hack rate of `n` coupled workers by two binomial tails. Here we let
the swarm grow while about `c` workers cheat. The own log-odds falls as `θₙ = log(c / n)`, so a
single worker cheats with odds `c / n`. We prove that the peer coupling then washes out. With
threshold `q = 2` the Curie–Weiss hack rate tends to `1 − e^{−c} − c e^{−c}`, the Poisson limit of
the independent benchmark (`tendsto_thresholdHackRate_two`). This proves
`CurieWeissSparseLimit`. It holds at every coupling `J`, positive or negative.

**Proof idea.** At `θₙ = log(c / n)` the weight of `k` cheaters is

  `C(n, k) (c / n)^k · exp(J k (k − 1) / (2 (n − 1)))`.

For fixed `k` this tends to `c^k / k!`: the binomial part tends to the Poisson weight and the
coupling factor tends to `1`. The weight never exceeds `(c e^{|J|/2})^k / k!`, whose sum is
finite. Tannery's theorem (dominated convergence for series) then sends the total weight to
`∑ c^k / k! = e^c`. The weights of `0` and `1` cheaters are exactly `1` and `c`, so the hack rate
is `1 − (1 + c) / (total weight)`. It tends to `1 − (1 + c) e^{−c}`.

## Main declarations

* `sparseWeight`, `curieWeissWeight_sparse`, `sparseTotal`.
* `pairShare_nonneg`, `pairShare_le_half`, `sparseWeight_le`, `tendsto_sparseWeight`.
* `tendsto_sparseTotal`, `curieWeissTail_sparse_eq`.
* `tendsto_curieWeissTail_sparse`, `curieWeissSparseLimit`, `curieWeissSparse_sanity`.
-/

namespace LeanInterp.SwarmCollusion

open Real Finset Filter Topology Asymptotics Nat

/-! ### The weights in the sparse regime -/

/-- The **sparse weight** `C(n, k) (c / n)^k · exp(J · pairShare n k)`: the Curie–Weiss weight of
`k` cheaters among `n` workers when the own odds are `c / n`. -/
noncomputable def sparseWeight (J c : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (c / n) ^ k * exp (J * pairShare n k)

/-- At own log-odds `log(c / n)` the Curie–Weiss weight is the sparse weight, for `c > 0` and
`n ≠ 0`. -/
theorem curieWeissWeight_sparse {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : n ≠ 0) (J : ℝ) (k : ℕ) :
    curieWeissWeight n (log (c / n)) J k = sparseWeight J c n k := by
  have hcn : 0 < c / n := div_pos hc (by exact_mod_cast Nat.pos_of_ne_zero hn)
  rw [curieWeissWeight_eq, exp_log hcn, sparseWeight]

/-- The **total sparse weight** `∑_{k ≤ n} sparseWeight J c n k`: the normalizer of the law. -/
noncomputable def sparseTotal (J c : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), sparseWeight J c n k

/-- The sparse weight vanishes beyond `n` cheaters, because `C(n, k) = 0` there. So the total is
the sum of the whole series. -/
theorem sparseTotal_eq_tsum (J c : ℝ) (n : ℕ) :
    sparseTotal J c n = ∑' k, sparseWeight J c n k := by
  refine (tsum_eq_sum fun k hk => ?_).symm
  have hnk : n < k := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hk
  rw [sparseWeight, Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, zero_mul, zero_mul]

/-! ### A bound and a limit for each weight -/

/-- The scaling identity `x^k (c / x)^k = c^k` for `x ≠ 0`. -/
theorem pow_mul_div_pow (c : ℝ) {x : ℝ} (hx : x ≠ 0) (k : ℕ) : x ^ k * (c / x) ^ k = c ^ k := by
  rw [← mul_pow, mul_div_cancel₀ c hx]

/-- The pair share is nonnegative for `n ≥ 1`: `k (k − 1) ≥ 0` for every natural `k`. -/
theorem pairShare_nonneg {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 ≤ pairShare n k := by
  have hden : (0 : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnum : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp only [hk, Nat.cast_zero, zero_mul, le_refl]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
  exact div_nonneg hnum hden

/-- The pair share of `k ≤ n` cheaters is at most `k / 2`, for `n ≥ 2`. -/
theorem pairShare_le_half {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n) :
    pairShare n k ≤ (k : ℝ) / 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hden : 0 < 2 * ((n : ℝ) - 1) := by linarith
  rw [pairShare, div_le_iff₀ hden]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- **The dominating series.** For `c > 0` and `n ≥ 2` the sparse weight of `k` cheaters is at
most `(c e^{|J|/2})^k / k!`, a bound free of `n`. -/
theorem sparseWeight_le (J : ℝ) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ‖sparseWeight J c n k‖ ≤ (c * exp (|J| / 2)) ^ k / k ! := by
  have hbound : 0 ≤ (c * exp (|J| / 2)) ^ k / k ! := by positivity
  rcases lt_or_ge n k with hnk | hkn
  · rw [sparseWeight, Nat.choose_eq_zero_of_lt hnk]
    simpa only [Nat.cast_zero, zero_mul, norm_zero] using hbound
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw : 0 ≤ sparseWeight J c n k := by unfold sparseWeight; positivity
  -- The binomial part is at most the Poisson weight `c^k / k!`.
  have hbin : (n.choose k : ℝ) * (c / n) ^ k ≤ c ^ k / k ! := by
    have hch := Nat.choose_le_pow_div (α := ℝ) k n
    calc (n.choose k : ℝ) * (c / n) ^ k ≤ (n : ℝ) ^ k / k ! * (c / n) ^ k :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = c ^ k / k ! := by rw [div_mul_eq_mul_div, pow_mul_div_pow c hnpos.ne' k]
  -- The coupling factor is at most `(e^{|J|/2})^k`.
  have hcoup : exp (J * pairShare n k) ≤ exp (|J| / 2) ^ k := by
    rw [← exp_natCast_mul]
    apply exp_le_exp.mpr
    have hps := pairShare_nonneg (by omega : 1 ≤ n) k
    have hhalf := pairShare_le_half hn hkn
    calc J * pairShare n k ≤ |J| * pairShare n k :=
          mul_le_mul_of_nonneg_right (le_abs_self J) hps
      _ ≤ |J| * ((k : ℝ) / 2) := mul_le_mul_of_nonneg_left hhalf (abs_nonneg J)
      _ = (k : ℝ) * (|J| / 2) := by ring
  rw [Real.norm_of_nonneg hw, sparseWeight, mul_pow, mul_div_right_comm]
  exact mul_le_mul hbin hcoup (exp_pos _).le (by positivity)

/-- **Each weight tends to its Poisson weight.** For fixed `k`, as `n → ∞` the sparse weight
tends to `c^k / k!`: the binomial part tends to the Poisson weight and the coupling factor
tends to `1`. -/
theorem tendsto_sparseWeight (J c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => sparseWeight J c n k) atTop (𝓝 (c ^ k / k !)) := by
  -- The binomial part: `C(n, k) ~ n^k / k!`, and `n^k / k! · (c / n)^k = c^k / k!` for `n ≠ 0`.
  have hequiv : (fun n : ℕ => (n.choose k : ℝ) * (c / n) ^ k) ~[atTop]
      fun n : ℕ => (n : ℝ) ^ k / k ! * (c / n) ^ k :=
    (isEquivalent_choose k).mul IsEquivalent.refl
  have hpoisson : Tendsto (fun n : ℕ => (n : ℝ) ^ k / k ! * (c / n) ^ k) atTop
      (𝓝 (c ^ k / k !)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [div_mul_eq_mul_div, pow_mul_div_pow c hn' k]
  have hbin := hequiv.symm.tendsto_nhds hpoisson
  -- The coupling factor: the pair share tends to `0`, since its denominator grows.
  have hden : Tendsto (fun n : ℕ => 2 * ((n : ℝ) - 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
      |>.congr fun n => by ring
  have hshare : Tendsto (fun n : ℕ => pairShare n k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hcoup : Tendsto (fun n : ℕ => exp (J * pairShare n k)) atTop (𝓝 1) := by
    simpa only [mul_zero, exp_zero] using (hshare.const_mul J).rexp
  simpa only [sparseWeight, mul_one] using hbin.mul hcoup

/-! ### The total weight and the hack rate -/

/-- **The total weight tends to `e^c`**, by Tannery's theorem with the dominating series of
`sparseWeight_le`. -/
theorem tendsto_sparseTotal (J : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (sparseTotal J c) atTop (𝓝 (exp c)) := by
  have hsum : Summable fun k : ℕ => (c * exp (|J| / 2)) ^ k / k ! :=
    Real.summable_pow_div_factorial _
  have hbound : ∀ᶠ n in atTop, ∀ k, ‖sparseWeight J c n k‖ ≤ (c * exp (|J| / 2)) ^ k / k ! := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact sparseWeight_le J hc hn
  have hlim := tendsto_tsum_of_dominated_convergence hsum (tendsto_sparseWeight J c) hbound
  have hexp : ∑' k : ℕ, c ^ k / (k ! : ℝ) = exp c := by
    rw [exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp] at hlim
  exact hlim.congr fun n => (sparseTotal_eq_tsum J c n).symm

/-- Dropping the terms `k = 0` and `k = 1` of a sum over `0, …, m + 1`. -/
theorem sum_range_ite_two_le (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range (m + 2), if 2 ≤ k then f k else 0) = (∑ k ∈ range (m + 2), f k) - f 0 - f 1 := by
  simp only [sum_range_succ' _ (m + 1), sum_range_succ' _ m]
  simp only [show ∀ i : ℕ, 2 ≤ i + 1 + 1 from fun i => by omega, ite_true,
    show ¬ 2 ≤ 0 + 1 from by omega, show ¬ 2 ≤ 0 from by omega, ite_false, zero_add]
  ring

/-- **The hack rate in the sparse regime.** For `c > 0` and `n ≥ 2` the weights of `0` and `1`
cheaters are `1` and `c`, so the Curie–Weiss hack rate with `q = 2` is
`1 − (1 + c) / (total weight)`. -/
theorem curieWeissTail_sparse_eq (J : ℝ) {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    curieWeissTail n (log (c / n)) J 2 = 1 - (1 + c) / sparseTotal J c n := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hpos : 0 < sparseTotal J c n := by
    have := curieWeissWeight_sum_pos n (log (c / n)) J
    simpa only [curieWeissWeight_sparse hc hn0, sparseTotal] using this
  have hw0 : sparseWeight J c n 0 = 1 := by
    simp only [sparseWeight, pairShare, Nat.choose_zero_right, Nat.cast_zero, zero_mul,
      zero_div, mul_zero, exp_zero, pow_zero, Nat.cast_one, mul_one]
  have hw1 : sparseWeight J c n 1 = c := by
    simp only [sparseWeight, pairShare, Nat.choose_one_right, Nat.cast_one, sub_self, mul_zero,
      zero_div, exp_zero, pow_one, mul_one]
    field_simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [curieWeissTail]
  simp only [curieWeissWeight_sparse hc hn0]
  rw [sum_range_ite_two_le, hw0, hw1, ← sparseTotal]
  field_simp
  ring

/-! ### The sparse limit -/

/-- **The coupling washes out in the sparse regime.** Fix any coupling `J` and `c > 0`, and let
the own log-odds fall as `θₙ = log(c / n)`. Then the Curie–Weiss hack rate with `q = 2` tends to
`1 − e^{−c} − c e^{−c}`, the limit of the independent benchmark. -/
theorem tendsto_curieWeissTail_sparse (J : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => curieWeissTail n (log (c / n)) J 2) atTop
      (𝓝 (1 - exp (-c) - c * exp (-c))) := by
  have hlim : Tendsto (fun n => 1 - (1 + c) / sparseTotal J c n) atTop
      (𝓝 (1 - (1 + c) / exp c)) :=
    (tendsto_const_nhds.div (tendsto_sparseTotal J hc) (exp_pos c).ne').const_sub 1
  have hvalue : 1 - (1 + c) / exp c = 1 - exp (-c) - c * exp (-c) := by
    rw [exp_neg]
    field_simp
    ring
  rw [← hvalue]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (curieWeissTail_sparse_eq J hc hn).symm

/-- **The open statement holds.** `CurieWeissSparseLimit` asks for the limit at every coupling
`J ≥ 0`; `tendsto_curieWeissTail_sparse` gives it at every real `J`. -/
theorem curieWeissSparseLimit : CurieWeissSparseLimit :=
  fun J _ _ hc => tendsto_curieWeissTail_sparse J hc

/-- **Sanity for the limit.** At `c = 1` the hypothesis `c > 0` holds, and at coupling `J = 1`
the hack rate tends to `1 − 2 / e`, a limit strictly between `0` and `1`. -/
theorem curieWeissSparse_sanity :
    Tendsto (fun n : ℕ => curieWeissTail n (log (1 / n)) 1 2) atTop (𝓝 (1 - 2 / exp 1)) ∧
      0 < 1 - 2 / exp 1 ∧ 1 - 2 / exp 1 < 1 := by
  have hlim := tendsto_curieWeissTail_sparse 1 one_pos
  have hvalue : 1 - exp (-1) - 1 * exp (-1) = 1 - 2 / exp 1 := by
    rw [exp_neg]
    ring
  have hpos := limit_pos one_pos
  rw [hvalue] at hlim hpos
  exact ⟨hlim, hpos, by linarith [div_pos two_pos (exp_pos 1)]⟩

end LeanInterp.SwarmCollusion
