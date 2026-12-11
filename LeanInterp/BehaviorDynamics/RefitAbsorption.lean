import LeanInterp.BehaviorDynamics.Refit

/-!
# A refit map that keeps point masses cannot stop collapse

A model is **collapsed** when one name has all the mass. Once a round samples one name only,
the refitted model is the point mass on that name. If the refit map `F` sends point masses to
point masses, the model stays collapsed forever: the point masses are absorbing.

This file shows that such a chain collapses with probability `1`, whatever else `F` does. The
proof needs one number. From any model `p`, one round samples a single name with probability
`∑ᵢ pᵢ^m`, and this is at least `n^{1-m}` by the power-mean inequality. The bound does not
depend on `p`, so it cannot be dodged by any choice of `F`.

## Main declarations

* `IsCollapsed`, `uncollapsed`: a collapsed model, and the indicator of the event that the model
  is not collapsed. `E[uncollapsed(p_k)]` is the probability that the chain survives `k` rounds.
* `sampledMessage_isCollapsed_iff`: the refit is collapsed exactly when the sample repeats one
  name.
* `sampleWeight_collapsed`, `sampleWeight_uncollapsed`: one round samples a single name with
  probability `∑ᵢ pᵢ^m`.
* `inv_pow_le_sum_pow`: `∑ᵢ pᵢ^m ≥ n^{1-m}` on probability vectors.
* `refit_uncollapsed_le`: **the survival probability after `k` rounds is at most
  `(1 - n^{1-m})^k`**, for every refit map that keeps probability vectors and point masses.
* `tendsto_refit_uncollapsed`, `refit_giniSimpson_le`: the chain collapses with probability `1`,
  and the expected Gini-Simpson index tends to `0`.
* `sum_refit_uncollapsed_le`: the expected number of rounds before collapse is at most
  `n^{m-1}`.
* `refitStep_uncollapsed_eq`: for a map that keeps the collapsed models exactly (a tilt does),
  the chance to collapse in one round is exactly `∑ᵢ pᵢ^m`, the same as for plain retraining.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Filter Topology LeanInterp LeanInterp.Homogenization

variable {n m : ℕ}

/-! ### Collapsed models -/

/-- **A collapsed model**: one name has all the mass. On a probability vector this is a point
mass. -/
def IsCollapsed (q : Fin n → ℝ) : Prop := ∃ i, q i = 1

open scoped Classical in
/-- **The indicator of survival**: `0` on a collapsed model and `1` otherwise. Its expectation
after `k` rounds is the probability that the chain has not collapsed by round `k`. -/
noncomputable def uncollapsed (q : Fin n → ℝ) : ℝ := if IsCollapsed q then 0 else 1

/-- The survival indicator vanishes on a collapsed model. -/
theorem uncollapsed_of_isCollapsed {q : Fin n → ℝ} (h : IsCollapsed q) : uncollapsed q = 0 := by
  simp [uncollapsed, h]

/-- The survival indicator is `1` on a model that is not collapsed. -/
theorem uncollapsed_of_not {q : Fin n → ℝ} (h : ¬ IsCollapsed q) : uncollapsed q = 1 := by
  simp [uncollapsed, h]

/-- The survival indicator lies in `[0, 1]`. -/
theorem uncollapsed_mem (q : Fin n → ℝ) : 0 ≤ uncollapsed q ∧ uncollapsed q ≤ 1 := by
  by_cases h : IsCollapsed q
  · simp [uncollapsed_of_isCollapsed h]
  · simp [uncollapsed_of_not h]

/-- On a collapsed probability vector every other name has mass `0`. -/
theorem eq_zero_of_eq_one_of_ne {q : Fin n → ℝ} (hq : IsProbabilityVector q) {i : Fin n}
    (hi : q i = 1) {j : Fin n} (hj : j ≠ i) : q j = 0 := by
  have hsplit := add_sum_erase univ q (mem_univ i)
  rw [hq.2, hi] at hsplit
  have hrest : ∑ k ∈ univ.erase i, q k = 0 := by linarith
  exact (sum_eq_zero_iff_of_nonneg fun k _ => hq.1 k).1 hrest j (mem_erase.2 ⟨hj, mem_univ j⟩)

/-- **A collapsed probability vector has `∑ᵢ qᵢ^m = 1`** for `m ≥ 1`. -/
theorem sum_pow_of_isCollapsed {q : Fin n → ℝ} (hq : IsProbabilityVector q) (h : IsCollapsed q)
    (hm : 0 < m) : ∑ i, q i ^ m = 1 := by
  obtain ⟨i, hi⟩ := h
  rw [sum_eq_single i (fun j _ hj => by rw [eq_zero_of_eq_one_of_ne hq hi hj, zero_pow hm.ne'])
    (fun h => absurd (mem_univ i) h), hi, one_pow]

/-- A collapsed probability vector has no diversity: `GS(q) = 0`. -/
theorem giniSimpson_of_isCollapsed {q : Fin n → ℝ} (hq : IsProbabilityVector q)
    (h : IsCollapsed q) : giniSimpson q = 0 := by
  rw [giniSimpson, sum_pow_of_isCollapsed hq h two_pos, sub_self]

/-- **The diversity is at most the survival indicator**: `0 ≤ GS(q) ≤ uncollapsed(q)` on
probability vectors. -/
theorem giniSimpson_le_uncollapsed {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    giniSimpson q ≤ uncollapsed q := by
  by_cases h : IsCollapsed q
  · rw [giniSimpson_of_isCollapsed hq h, uncollapsed_of_isCollapsed h]
  · rw [uncollapsed_of_not h, giniSimpson]
    linarith [sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (q i)]

/-! ### The chance to collapse in one round -/

/-- **The refit is collapsed exactly when the sample repeats one name.** -/
theorem sampledMessage_isCollapsed_iff (hm : 0 < m) (z : Fin m → Fin n) :
    IsCollapsed (sampledMessage z) ↔ ∃ i, z = fun _ => i := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun j => ?_⟩
    have hsum : ∑ j, (1 - (if z j = i then (1 : ℝ) else 0)) = 0 := by
      rw [sampledMessage, div_eq_one_iff_eq hmR] at hi
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hi, sub_self]
    have hj := (sum_eq_zero_iff_of_nonneg fun j _ => by split_ifs <;> norm_num).1 hsum j
      (mem_univ j)
    by_contra hne
    simp [hne] at hj
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    simp [sampledMessage, hmR]

/-- **One round samples a single name with probability `∑ᵢ pᵢ^m`**: the refit is collapsed
with that probability. -/
theorem sampleWeight_collapsed (hm : 0 < m) (p : Fin n → ℝ) :
    ∑ z : Fin m → Fin n, sampleWeight p z * (1 - uncollapsed (sampledMessage z)) =
      ∑ i, p i ^ m := by
  classical
  -- For a nonempty sample, at most one constant sequence equals `z`.
  have hind : ∀ z : Fin m → Fin n, 1 - uncollapsed (sampledMessage z) =
      ∑ i, if z = (fun _ => i) then 1 else 0 := fun z => by
    have hiff : IsCollapsed (sampledMessage z) ↔ z = fun _ => z ⟨0, hm⟩ := by
      rw [sampledMessage_isCollapsed_iff hm]
      exact ⟨fun ⟨i, hi⟩ => by rw [hi], fun h => ⟨_, h⟩⟩
    rw [sum_eq_single (z ⟨0, hm⟩)]
    · by_cases h : IsCollapsed (sampledMessage z)
      · rw [uncollapsed_of_isCollapsed h, ite_eq_left_iff.2 fun h' => absurd (hiff.1 h) h']
        norm_num
      · rw [uncollapsed_of_not h, ite_eq_right_iff.2 fun h' => absurd (hiff.2 h') h, sub_self]
    · intro i _ hi
      refine ite_eq_right_iff.2 fun hz => absurd ?_ hi
      rw [hz]
    · exact fun h => absurd (mem_univ _) h
  simp only [hind, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq']
  simp [sampleWeight]

/-- **One round survives plain refitting with probability `1 - ∑ᵢ pᵢ^m`**: the refit `p̂` is not
collapsed with that probability. -/
theorem sampleWeight_uncollapsed (hm : 0 < m) {p : Fin n → ℝ} (hp : ∑ i, p i = 1) :
    ∑ z : Fin m → Fin n, sampleWeight p z * uncollapsed (sampledMessage z) =
      1 - ∑ i, p i ^ m := by
  rw [← sampleWeight_collapsed hm p, ← sum_sampleWeight (b := m) hp, ← sum_sub_distrib,
    sum_sampleWeight hp]
  exact sum_congr rfl fun z _ => by ring

/-- **The power-mean bound**: `∑ᵢ pᵢ^m ≥ 1 / n^{m-1}` on probability vectors, for `m ≥ 1`. The
uniform distribution attains it. -/
theorem inv_pow_le_sum_pow {p : Fin n → ℝ} (hp : IsProbabilityVector p) (hm : 0 < m) :
    1 / (n : ℝ) ^ (m - 1) ≤ ∑ i, p i ^ m := by
  have h := pow_sum_div_card_le_sum_pow (s := univ) (fun i _ => hp.1 i) (m - 1)
  rw [Nat.sub_add_cancel hm, hp.2, one_pow, card_univ, Fintype.card_fin] at h
  exact h

/-- The survival probability per round, `1 - 1/n^{m-1}`, lies in `[0, 1)` when some
probability vector exists. -/
theorem survivalRate_mem {p : Fin n → ℝ} (hp : IsProbabilityVector p) (m : ℕ) :
    0 ≤ 1 - 1 / (n : ℝ) ^ (m - 1) ∧ 1 - 1 / (n : ℝ) ^ (m - 1) < 1 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := hp.2; simp at this
    · exact h
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (m - 1) := one_le_pow₀ hnR
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_one (by linarith)]; exact hpow
  · have : 0 < 1 / (n : ℝ) ^ (m - 1) := by positivity
    linarith

/-! ### Collapse with probability one -/

/-- **One round: the survival probability is at most `1 - ∑ᵢ pᵢ^m`.** Let `F` keep the
probability vectors and send collapsed models to collapsed models. -/
theorem refitStep_uncollapsed_le {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hfix : ∀ q, IsProbabilityVector q → IsCollapsed q → IsCollapsed (F q))
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    refitStep F m uncollapsed p ≤ 1 - ∑ i, p i ^ m := by
  have hpt : ∀ z : Fin m → Fin n,
      uncollapsed (F (sampledMessage z)) ≤ uncollapsed (sampledMessage z) := fun z => by
    by_cases h : IsCollapsed (sampledMessage z)
    · rw [uncollapsed_of_isCollapsed (hfix _ (isProbabilityVector_sampledMessage hm z) h),
        uncollapsed_of_isCollapsed h]
    · rw [uncollapsed_of_not h]; exact (uncollapsed_mem _).2
  rw [← sampleWeight_uncollapsed hm hp.2]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (sampleWeight_nonneg_of hp.1 z)

/-- **One round shrinks the survival indicator by the factor `1 - 1/n^{m-1}`**, from every
probability vector. On a collapsed model both sides are `0`. -/
theorem refitStep_uncollapsed_le_mul {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hfix : ∀ q, IsProbabilityVector q → IsCollapsed q → IsCollapsed (F q))
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    refitStep F m uncollapsed p ≤ (1 - 1 / (n : ℝ) ^ (m - 1)) * uncollapsed p := by
  have hstep := refitStep_uncollapsed_le hm hfix hp
  by_cases h : IsCollapsed p
  · rw [sum_pow_of_isCollapsed hp h hm, sub_self] at hstep
    rw [uncollapsed_of_isCollapsed h, mul_zero]
    exact hstep
  · rw [uncollapsed_of_not h, mul_one]
    linarith [inv_pow_le_sum_pow hp hm]

/-- **The chain collapses at a geometric rate.** Let the refit map `F` keep the probability
vectors and send collapsed models to collapsed models. From any model `p`, the probability of
surviving `k` rounds is at most `(1 - 1/n^{m-1})^k`. -/
theorem refit_uncollapsed_le {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q))
    (hfix : ∀ q, IsProbabilityVector q → IsCollapsed q → IsCollapsed (F q)) (k : ℕ)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    refitExpect F m k uncollapsed p ≤ (1 - 1 / (n : ℝ) ^ (m - 1)) ^ k * uncollapsed p := by
  have hr := (survivalRate_mem hp m).1
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hq := fun z : Fin m → Fin n => hF _ (isProbabilityVector_sampledMessage hm z)
    rw [refitExpect_succ]
    calc ∑ z : Fin m → Fin n,
          sampleWeight p z * refitExpect F m k uncollapsed (F (sampledMessage z))
        ≤ ∑ z : Fin m → Fin n, sampleWeight p z *
            ((1 - 1 / (n : ℝ) ^ (m - 1)) ^ k * uncollapsed (F (sampledMessage z))) :=
          sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (ih (hq z)) (sampleWeight_nonneg_of hp.1 z)
      _ = (1 - 1 / (n : ℝ) ^ (m - 1)) ^ k * refitStep F m uncollapsed p := by
          rw [refitStep, mul_sum]
          exact sum_congr rfl fun z _ => by ring
      _ ≤ (1 - 1 / (n : ℝ) ^ (m - 1)) ^ k * ((1 - 1 / (n : ℝ) ^ (m - 1)) * uncollapsed p) :=
          mul_le_mul_of_nonneg_left (refitStep_uncollapsed_le_mul hm hfix hp) (pow_nonneg hr k)
      _ = (1 - 1 / (n : ℝ) ^ (m - 1)) ^ (k + 1) * uncollapsed p := by ring

/-- **Collapse with probability one**: the survival probability tends to `0`. -/
theorem tendsto_refit_uncollapsed {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q))
    (hfix : ∀ q, IsProbabilityVector q → IsCollapsed q → IsCollapsed (F q))
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    Tendsto (fun k => refitExpect F m k uncollapsed p) atTop (𝓝 0) := by
  obtain ⟨hr0, hr1⟩ := survivalRate_mem hp m
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (uncollapsed p)
  rw [zero_mul] at hlim
  have hlow : ∀ k, 0 ≤ refitExpect F m k uncollapsed p := fun k =>
    refitExpect_nonneg hF hm k (fun q _ => (uncollapsed_mem q).1) p hp
  exact squeeze_zero hlow (fun k => refit_uncollapsed_le hm hF hfix k hp) hlim

/-- **The expected diversity vanishes at the same rate**: `E[GS(p_k)] ≤ (1 - 1/n^{m-1})^k`. -/
theorem refit_giniSimpson_le {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q))
    (hfix : ∀ q, IsProbabilityVector q → IsCollapsed q → IsCollapsed (F q)) (k : ℕ)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    refitExpect F m k giniSimpson p ≤ (1 - 1 / (n : ℝ) ^ (m - 1)) ^ k := by
  calc refitExpect F m k giniSimpson p
      ≤ refitExpect F m k uncollapsed p :=
        refitExpect_mono hF hm k (fun q hq => giniSimpson_le_uncollapsed hq) p hp
    _ ≤ (1 - 1 / (n : ℝ) ^ (m - 1)) ^ k * uncollapsed p := refit_uncollapsed_le hm hF hfix k hp
    _ ≤ (1 - 1 / (n : ℝ) ^ (m - 1)) ^ k :=
        mul_le_of_le_one_right (pow_nonneg (survivalRate_mem hp m).1 k) (uncollapsed_mem p).2

/-- **The expected time to collapse is at most `n^{m-1}` rounds.** The time `T` to collapse
satisfies `E[T] = ∑_k P(T > k)`, and every partial sum of the survival probabilities is at most
`n^{m-1}`. -/
theorem sum_refit_uncollapsed_le {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q))
    (hfix : ∀ q, IsProbabilityVector q → IsCollapsed q → IsCollapsed (F q)) (K : ℕ)
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    ∑ k ∈ range K, refitExpect F m k uncollapsed p ≤ (n : ℝ) ^ (m - 1) := by
  obtain ⟨hr0, hr1⟩ := survivalRate_mem hp m
  set r := 1 - 1 / (n : ℝ) ^ (m - 1)
  have hc : 0 < 1 - r := by linarith
  have hgeom : ∑ k ∈ range K, r ^ k ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ hc]
    have := geom_sum_mul r K
    nlinarith [pow_nonneg hr0 K]
  have hinv : 1 / (1 - r) = (n : ℝ) ^ (m - 1) := by simp [r]
  calc ∑ k ∈ range K, refitExpect F m k uncollapsed p
      ≤ ∑ k ∈ range K, r ^ k := sum_le_sum fun k _ =>
        (refit_uncollapsed_le hm hF hfix k hp).trans
          (mul_le_of_le_one_right (pow_nonneg hr0 k) (uncollapsed_mem p).2)
    _ ≤ (n : ℝ) ^ (m - 1) := hinv ▸ hgeom

/-- **The exact one-round collapse probability.** Let `F` keep the probability vectors and send
a probability vector to a collapsed model exactly when it was collapsed. Then one round
survives with probability exactly `1 - ∑ᵢ pᵢ^m`, whatever else `F` does. -/
theorem refitStep_uncollapsed_eq {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hcol : ∀ q, IsProbabilityVector q → (IsCollapsed (F q) ↔ IsCollapsed q))
    {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    refitStep F m uncollapsed p = 1 - ∑ i, p i ^ m := by
  have hpt : ∀ z : Fin m → Fin n,
      uncollapsed (F (sampledMessage z)) = uncollapsed (sampledMessage z) := fun z => by
    have hiff := hcol _ (isProbabilityVector_sampledMessage hm z)
    by_cases h : IsCollapsed (sampledMessage z)
    · rw [uncollapsed_of_isCollapsed (hiff.2 h), uncollapsed_of_isCollapsed h]
    · rw [uncollapsed_of_not (fun h' => h (hiff.1 h')), uncollapsed_of_not h]
  simp only [refitStep, hpt]
  exact sampleWeight_uncollapsed hm hp.2

end LeanInterp.BehaviorDynamics
