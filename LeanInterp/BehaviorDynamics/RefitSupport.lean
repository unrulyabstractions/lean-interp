import LeanInterp.BehaviorDynamics.RefitDrift
import LeanInterp.BehaviorDynamics.XenoCollapse

/-!
# Collapse passes through two names: a bound of order `2^{m-1}`

A model over `n` names is a probability vector. Each round draws `m` names from the model, takes
their empirical frequencies `p̂`, and applies a refit map `F` (`Refit.lean`). We call `p̂` the
**refit** of the sample; Lean writes it `sampledMessage z` for the sample `z`. A model is
**collapsed** when one name has all the mass. `notFixed q` is `1` when `q` is not collapsed and
`0` when it is, so `E[notFixed(p_k)]` is the probability that the run survives `k` rounds. A
**tilt** is the refit map `F(q)ᵢ ∝ qᵢ e^{β rᵢ(q)}` for a reward rule `r` and a strength `β`;
xeno-reproduction is the tilt by the stray reward (`XenoCollapse.lean`).

`RefitAbsorption.lean` bounds the expected time to collapse by `n^{m-1}`. That bound treats every
round as a fresh chance to collapse from the uniform model on all `n` names. This file gives a
much smaller bound for every refit map that **preserves the support**: `F(q)` gives mass to
exactly the names `q` gives mass to. Every tilt does so, whatever its reward
(`tiltRefit_preservesSupport`). The **support size** of a model is the number of names with
positive mass. Under such a map the support size never grows, since a round can only sample
names the model already has. Let the support have `k ≥ 3` names. Its smallest share is at most
`1/k`, and a round misses that name with probability at least `(1 - 1/k)^m`. So the run leaves
support size `k` within `(k/(k-1))^m` rounds on average. With two names left, a round collapses
with probability at least `2^{1-m}`, so this stage lasts at most `2^{m-1}` rounds on average.
Adding the stages bounds the expected time to collapse by the **support budget**

  `a(m, n) = 2^{m-1} + ∑_{j=3}^{n} (j/(j-1))^m ≤ 2^{m-1} + (n-2)(3/2)^m`   (for `n ≥ 2`).

For a fixed number of names this is `2^{m-1}(1 + o(1))` as `m` grows, far below `n^{m-1}`.

The proof is a drift argument. The potential `V(q) = a(m, supportSize q)` satisfies
`notFixed(q) + E[V(next model)] ≤ V(q)`, and such a potential bounds every partial sum of the
survival probabilities (`sum_refitExpect_le_of_drift` in `RefitDrift.lean`).

## Main declarations

* `supportSize`, `PreservesSupport`, `tiltRefit_preservesSupport`.
* `sum_sampleWeight_avoid`: a round misses name `i` with probability `(1 - pᵢ)^m`.
* `inv_supportSize_pow_le_sum_pow`: `∑ᵢ qᵢ^m ≥ k^{1-m}` at support size `k`; the left side is
  the chance that all `m` draws agree.
* `supportBudget`, `supportBudget_le_add`.
* `supportBudget_drift`: the potential drops by at least the survival indicator each round.
* `sum_refit_notFixed_le_supportBudget`: **the survival probabilities add up to at most
  `a(m, n)`**, for every support-preserving refit map and `m ≥ 1`. Informally `E[T] ≤ a(m, n)`.
* `sum_tiltRefit_notFixed_le_supportBudget`, `sum_xenoRefit_notFixed_le_supportBudget`: the same
  for every tilt, in particular for xeno-reproduction at every strength.
* `supportBudget_three_twelve`, `sum_xenoRefit_notFixed_le_example`: sanity checks on three
  names; at `m = 12` the budget is `2048 + (3/2)^{12} ≈ 2177.7`, against `3^{11} = 177147`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real LeanInterp LeanInterp.Homogenization LeanInterp.Bridges

variable {n m : ℕ}

/-! ### Support size -/

/-- **The support size** of a model: the number of names with nonzero mass. -/
noncomputable def supportSize (q : Fin n → ℝ) : ℕ := #{i | q i ≠ 0}

/-- **A refit map preserves the support** when, on probability vectors, it gives mass to
exactly the names the input gives mass to. -/
def PreservesSupport (F : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ q, IsProbabilityVector q → ∀ i, F q i = 0 ↔ q i = 0

/-- **Every tilt preserves the support**, whatever the reward rule and the strength. -/
theorem tiltRefit_preservesSupport (R : (Fin n → ℝ) → Fin n → ℝ) (β : ℝ) :
    PreservesSupport (tiltRefit R β) := fun q hq i =>
  ⟨fun h => by
    by_contra hne
    exact (tilt_pos hq (R q) β (lt_of_le_of_ne (hq.1 i) (Ne.symm hne))).ne' h,
   fun h => tilt_eq_zero_of_eq_zero h⟩

/-- A support-preserving map keeps the support size. -/
theorem supportSize_eq_of_preservesSupport {F : (Fin n → ℝ) → Fin n → ℝ}
    (hsupp : PreservesSupport F) {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    supportSize (F q) = supportSize q := by
  unfold supportSize
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, ne_eq, hsupp q hq i]

/-- The support size is at most the number of names. -/
theorem supportSize_le (q : Fin n → ℝ) : supportSize q ≤ n :=
  (card_filter_le _ _).trans (by simp)

/-- The mass of a probability vector sits on its support. -/
theorem sum_support_eq_one {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    ∑ i ∈ univ.filter (fun i => q i ≠ 0), q i = 1 := by
  rw [sum_filter_ne_zero, hq.2]

/-- A probability vector has at least one name in its support. -/
theorem supportSize_ne_zero {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    supportSize q ≠ 0 := by
  intro h
  have hs := sum_support_eq_one hq
  rw [supportSize, card_eq_zero] at h
  rw [h, sum_empty] at hs
  exact zero_ne_one hs

/-- A collapsed probability vector has support size at most `1`. -/
theorem supportSize_le_one_of_isPointMass {q : Fin n → ℝ} (hq : IsProbabilityVector q)
    (h : IsPointMass q) : supportSize q ≤ 1 := by
  obtain ⟨i, hi⟩ := h
  refine (card_le_card fun j hj => ?_).trans (card_singleton i).le
  rw [mem_singleton]
  by_contra hne
  exact (mem_filter.1 hj).2 (eq_zero_of_share_eq_one hq hi hne)

/-- A probability vector with support size `1` is collapsed. -/
theorem isPointMass_of_supportSize_eq_one {q : Fin n → ℝ} (hq : IsProbabilityVector q)
    (h : supportSize q = 1) : IsPointMass q := by
  obtain ⟨i, hi⟩ := card_eq_one.1 h
  have hs := sum_support_eq_one hq
  rw [hi, sum_singleton] at hs
  exact ⟨i, hs⟩

/-! ### Which names a round samples -/

/-- **A name gets no refitted mass exactly when the round never samples it.** -/
theorem sampledMessage_eq_zero_iff (z : Fin m → Fin n) (i : Fin n) :
    sampledMessage z i = 0 ↔ ∀ j, z j ≠ i := by
  rw [sampledMessage, sum_boole, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero,
    card_eq_zero, filter_eq_empty_iff]
  constructor
  · rintro (h | rfl)
    · exact fun j => h (mem_univ j)
    · exact fun j => j.elim0
  · exact fun h => Or.inl fun j _ => h j

/-- A sample of positive weight only contains names the model gives mass to. -/
theorem ne_zero_of_sampleWeight_ne_zero {q : Fin n → ℝ} {z : Fin m → Fin n}
    (hz : sampleWeight q z ≠ 0) (j : Fin m) : q (z j) ≠ 0 :=
  prod_ne_zero_iff.1 hz j (mem_univ j)

/-- The support of a refit lies inside the support of the model it was sampled from. -/
theorem support_sampledMessage_subset {q : Fin n → ℝ} {z : Fin m → Fin n}
    (hz : sampleWeight q z ≠ 0) :
    univ.filter (fun i => sampledMessage z i ≠ 0) ⊆ univ.filter (fun i => q i ≠ 0) := by
  intro i hi
  have hne := (mem_filter.1 hi).2
  rw [ne_eq, sampledMessage_eq_zero_iff] at hne
  push Not at hne
  obtain ⟨j, rfl⟩ := hne
  exact mem_filter.2 ⟨mem_univ _, ne_zero_of_sampleWeight_ne_zero hz j⟩

/-- **A round never enlarges the support.** -/
theorem supportSize_sampledMessage_le {q : Fin n → ℝ} {z : Fin m → Fin n}
    (hz : sampleWeight q z ≠ 0) : supportSize (sampledMessage z) ≤ supportSize q :=
  card_le_card (support_sampledMessage_subset hz)

/-- **A round that misses a name of the support shrinks the support.** -/
theorem supportSize_sampledMessage_lt {q : Fin n → ℝ} {z : Fin m → Fin n}
    (hz : sampleWeight q z ≠ 0) {i : Fin n} (hi : q i ≠ 0) (hmiss : ∀ j, z j ≠ i) :
    supportSize (sampledMessage z) < supportSize q := by
  refine card_lt_card ((ssubset_iff_of_subset (support_sampledMessage_subset hz)).2
    ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩, fun h => ?_⟩)
  exact (mem_filter.1 h).2 ((sampledMessage_eq_zero_iff z i).2 hmiss)

/-- **A round misses name `i` with probability `(1 - pᵢ)^m`.** -/
theorem sum_sampleWeight_avoid {p : Fin n → ℝ} (hp : ∑ k, p k = 1) (i : Fin n) :
    ∑ z : Fin m → Fin n, sampleWeight p z * (if ∀ j, z j ≠ i then 1 else 0) =
      (1 - p i) ^ m := by
  have hrow : ∑ l, p l * (if l ≠ i then (1 : ℝ) else 0) = 1 - p i := by
    have hl : ∀ l, p l * (if l ≠ i then (1 : ℝ) else 0) = p l - (if l = i then p l else 0) :=
      fun l => by by_cases h : l = i <;> simp [h]
    simp only [hl, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hp]
  have hz : ∀ z : Fin m → Fin n, sampleWeight p z * (if ∀ j, z j ≠ i then 1 else 0) =
      ∏ j, p (z j) * (if z j ≠ i then (1 : ℝ) else 0) := fun z => by
    simp only [prod_mul_distrib, Fintype.prod_boole, sampleWeight]
    congr 1
    split_ifs <;> rfl
  simp only [hz]
  rw [← Fintype.prod_sum (fun (_ : Fin m) l => p l * (if l ≠ i then (1 : ℝ) else 0)), hrow,
    prod_const, card_univ, Fintype.card_fin]

/-- **The power-mean bound on the support**: a probability vector with support size `k`
has `∑ᵢ qᵢ^m ≥ 1/k^{m-1}`, for `m ≥ 1`. So one round collapses with probability at least
`k^{1-m}`. -/
theorem inv_supportSize_pow_le_sum_pow {q : Fin n → ℝ} (hq : IsProbabilityVector q)
    (hm : 0 < m) : 1 / (supportSize q : ℝ) ^ (m - 1) ≤ ∑ i, q i ^ m := by
  have h := pow_sum_div_card_le_sum_pow (s := univ.filter fun i => q i ≠ 0)
    (fun i _ => hq.1 i) (m - 1)
  rw [Nat.sub_add_cancel hm, sum_support_eq_one hq, one_pow] at h
  refine h.trans (le_of_eq ?_)
  exact sum_filter_of_ne fun i _ hi h0 => hi (by rw [h0, zero_pow hm.ne'])

/-! ### The support budget -/

/-- **The support budget** `a(m, k)`: `0` for `k ≤ 1`, and
`2^{m-1} + ∑_{j=3}^{k} (j/(j-1))^m` for `k ≥ 2`. Under a support-preserving refit map it bounds
the expected time to collapse from a model with support size `k`
(`sum_refit_notFixed_le_supportBudget`). -/
noncomputable def supportBudget (m k : ℕ) : ℝ :=
  if k ≤ 1 then 0 else 2 ^ (m - 1) + ∑ j ∈ Icc 3 k, ((j : ℝ) / ((j : ℝ) - 1)) ^ m

/-- The budget of a collapsed model is `0`. -/
theorem supportBudget_of_le_one {k : ℕ} (hk : k ≤ 1) : supportBudget m k = 0 := by
  simp only [supportBudget, hk, ↓reduceIte]

/-- The budget with two names is `2^{m-1}`. -/
theorem supportBudget_two : supportBudget m 2 = 2 ^ (m - 1) := by
  simp [supportBudget]

/-- Each extra name adds `((k+1)/k)^m` to the budget, from `k ≥ 2` names on. -/
theorem supportBudget_succ {k : ℕ} (hk : 2 ≤ k) :
    supportBudget m (k + 1) = supportBudget m k + (((k : ℝ) + 1) / k) ^ m := by
  have h1 : ¬ k + 1 ≤ 1 := by omega
  have h2 : ¬ k ≤ 1 := by omega
  simp only [supportBudget, h1, h2, ↓reduceIte]
  rw [sum_Icc_succ_top (by omega)]
  push_cast
  ring_nf

/-- The budget is nonnegative. -/
theorem supportBudget_nonneg (m k : ℕ) : 0 ≤ supportBudget m k := by
  unfold supportBudget
  split_ifs
  · exact le_rfl
  · refine add_nonneg (by positivity) (sum_nonneg fun j hj => pow_nonneg (div_nonneg ?_ ?_) m)
    · positivity
    · have : (3 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
      linarith

/-- The budget grows with the support size. -/
theorem supportBudget_mono (m : ℕ) : Monotone (supportBudget m) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rw [supportBudget_of_le_one (by omega)]
    exact supportBudget_nonneg m _
  · rw [supportBudget_succ hk]
    exact le_add_of_nonneg_right (by positivity)

/-- The last step of the budget with `k ≥ 3` names is `(k/(k-1))^m`. -/
theorem supportBudget_sub_pred {k : ℕ} (hk : 3 ≤ k) :
    supportBudget m k - supportBudget m (k - 1) = ((k : ℝ) / ((k : ℝ) - 1)) ^ m := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, supportBudget_succ (by omega)]
  push_cast
  ring

/-- **The budget is `2^{m-1}` plus at most `(3/2)^m` per name beyond two.** -/
theorem supportBudget_le_add (hn : 2 ≤ n) :
    supportBudget m n ≤ 2 ^ (m - 1) + ((n - 2 : ℕ) : ℝ) * (3 / 2) ^ m := by
  have h2 : ¬ n ≤ 1 := by omega
  simp only [supportBudget, h2, ↓reduceIte]
  refine add_le_add le_rfl ?_
  have hterm : ∀ j ∈ Icc 3 n, ((j : ℝ) / ((j : ℝ) - 1)) ^ m ≤ (3 / 2) ^ m := fun j hj => by
    have h3 : (3 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
    refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ m
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  calc ∑ j ∈ Icc 3 n, ((j : ℝ) / ((j : ℝ) - 1)) ^ m
      ≤ ∑ _j ∈ Icc 3 n, ((3 : ℝ) / 2) ^ m := sum_le_sum hterm
    _ = ((n - 2 : ℕ) : ℝ) * (3 / 2) ^ m := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        congr 2

/-! ### The drift of the support budget -/

/-- The indicator that the refit of the sample `z` has a smaller support than `k`. -/
noncomputable def shrinks (k : ℕ) (z : Fin m → Fin n) : ℝ :=
  if supportSize (sampledMessage z) < k then 1 else 0

/-- **One sample, against the budget.** For a sample of positive weight, the budget after the
round is at most the full budget `a(m, k)`, minus the last step `a(m, k) - a(m, k-1)` when the
support shrinks. Here `k` is the support size of the model. -/
theorem sampleWeight_mul_supportBudget_le {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hsupp : PreservesSupport F) {q : Fin n → ℝ} (hq : IsProbabilityVector q)
    (z : Fin m → Fin n) :
    sampleWeight q z * supportBudget m (supportSize (F (sampledMessage z))) ≤
      sampleWeight q z * (supportBudget m (supportSize q) - (supportBudget m (supportSize q) -
        supportBudget m (supportSize q - 1)) * shrinks (supportSize q) z) := by
  rw [supportSize_eq_of_preservesSupport hsupp (sampledMessage_isProbabilityVector hm z)]
  by_cases hw : sampleWeight q z = 0
  · rw [hw, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sampleWeight_nonneg hq.1 z)
  have hle := supportSize_sampledMessage_le hw
  unfold shrinks
  split_ifs with hlt
  · rw [mul_one, sub_sub_cancel]
    exact supportBudget_mono m (by omega)
  · rw [mul_zero, sub_zero, le_antisymm hle (not_lt.1 hlt)]

/-- **The chance that a round shrinks the support**, from a model with two names, is at least
`2^{1-m}`: it is at least the chance to collapse. -/
theorem shrinks_two_ge {q : Fin n → ℝ} (hq : IsProbabilityVector q) (hm : 0 < m)
    (hk : supportSize q = 2) :
    1 / (2 : ℝ) ^ (m - 1) ≤ ∑ z : Fin m → Fin n, sampleWeight q z * shrinks (supportSize q) z := by
  have hpow := inv_supportSize_pow_le_sum_pow hq hm
  rw [hk, Nat.cast_ofNat, ← sampleWeight_pointMass hm q] at hpow
  rw [hk]
  refine hpow.trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (sampleWeight_nonneg
    hq.1 z))
  unfold shrinks
  by_cases h : IsPointMass (sampledMessage z)
  · have := supportSize_le_one_of_isPointMass (sampledMessage_isProbabilityVector hm z) h
    rw [notFixed_of_isPointMass h, sub_zero]
    simp only [show supportSize (sampledMessage z) < 2 by omega, ↓reduceIte, le_refl]
  · rw [notFixed_of_not_isPointMass h, sub_self]
    split_ifs <;> norm_num

/-- **The chance that a round shrinks the support**, from a model with support size `k ≥ 1`, is
at least `(1 - 1/k)^m`: some name of the support has share at most `1/k`, and the round misses it
with probability at least `(1 - 1/k)^m`. The drift argument uses it for `k ≥ 3`. -/
theorem shrinks_ge {q : Fin n → ℝ} (hq : IsProbabilityVector q) (hk : 1 ≤ supportSize q) :
    (1 - 1 / (supportSize q : ℝ)) ^ m ≤
      ∑ z : Fin m → Fin n, sampleWeight q z * shrinks (supportSize q) z := by
  set S := univ.filter fun i => q i ≠ 0
  have hS : S.Nonempty := card_pos.1 (by simpa [supportSize] using hk)
  have hkR : (0 : ℝ) < supportSize q := by exact_mod_cast hk
  obtain ⟨i, hiS, hi⟩ : ∃ i ∈ S, q i ≤ 1 / (supportSize q : ℝ) := by
    refine exists_le_of_sum_le hS ?_
    rw [sum_support_eq_one hq, sum_const, nsmul_eq_mul]
    simp only [supportSize, S] at hkR ⊢
    field_simp
    exact le_rfl
  have hqi : q i ≠ 0 := (mem_filter.1 hiS).2
  have hmiss : ∀ z : Fin m → Fin n,
      sampleWeight q z * (if ∀ j, z j ≠ i then 1 else 0) ≤
        sampleWeight q z * shrinks (supportSize q) z := fun z => by
    by_cases hw : sampleWeight q z = 0
    · rw [hw, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sampleWeight_nonneg hq.1 z)
    unfold shrinks
    split_ifs with h1 h2 <;> norm_num
    exact h2 (supportSize_sampledMessage_lt hw hqi h1)
  have hinv : 1 / (supportSize q : ℝ) ≤ 1 := by
    rw [div_le_one hkR]; exact_mod_cast hk
  calc (1 - 1 / (supportSize q : ℝ)) ^ m
      ≤ (1 - q i) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    _ = ∑ z : Fin m → Fin n, sampleWeight q z * (if ∀ j, z j ≠ i then 1 else 0) :=
        (sum_sampleWeight_avoid hq.2 i).symm
    _ ≤ _ := sum_le_sum fun z _ => hmiss z

/-- With support size `2`, the last step of the budget times the chance to shrink is at least
`1`. -/
theorem one_le_gap_mul_shrinks_two {q : Fin n → ℝ} (hq : IsProbabilityVector q) (hm : 0 < m)
    (hk : supportSize q = 2) :
    1 ≤ (supportBudget m (supportSize q) - supportBudget m (supportSize q - 1)) *
      ∑ z : Fin m → Fin n, sampleWeight q z * shrinks (supportSize q) z := by
  have hP := shrinks_two_ge hq hm hk
  have hgap : supportBudget m (supportSize q) - supportBudget m (supportSize q - 1) =
      2 ^ (m - 1) := by
    simp only [hk, supportBudget_two, supportBudget_of_le_one (show 2 - 1 ≤ 1 by omega),
      sub_zero]
  rw [hgap]
  calc (1 : ℝ) = 2 ^ (m - 1) * (1 / 2 ^ (m - 1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)

/-- With support size `k ≥ 3`, the last step of the budget times the chance to shrink is at least
`1`: `(k/(k-1))^m · (1 - 1/k)^m = 1`. -/
theorem one_le_gap_mul_shrinks_ge_three {q : Fin n → ℝ} (hq : IsProbabilityVector q)
    (hk : 3 ≤ supportSize q) :
    1 ≤ (supportBudget m (supportSize q) - supportBudget m (supportSize q - 1)) *
      ∑ z : Fin m → Fin n, sampleWeight q z * shrinks (supportSize q) z := by
  have hP := shrinks_ge (m := m) hq (by omega)
  have hk3R : (3 : ℝ) ≤ supportSize q := by exact_mod_cast hk
  have hgapnn : 0 ≤ ((supportSize q : ℝ) / ((supportSize q : ℝ) - 1)) ^ m :=
    pow_nonneg (div_nonneg (by linarith) (by linarith)) m
  rw [supportBudget_sub_pred hk]
  calc (1 : ℝ) = ((supportSize q : ℝ) / ((supportSize q : ℝ) - 1)) ^ m *
        (1 - 1 / (supportSize q : ℝ)) ^ m := by
        rw [← mul_pow]
        field_simp
        rw [div_self (by linarith), one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hgapnn

/-- **The last step of the budget pays for the survival indicator**:
`notFixed(q) ≤ (a(m, k) - a(m, k-1)) · P(the round shrinks the support)`, for support size `k`.
A collapsed model has `notFixed = 0`; otherwise one of the two lemmas above applies. -/
theorem notFixed_le_gap_mul_shrinks (hm : 0 < m) {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    notFixed q ≤ (supportBudget m (supportSize q) - supportBudget m (supportSize q - 1)) *
      ∑ z : Fin m → Fin n, sampleWeight q z * shrinks (supportSize q) z := by
  have hk0 := supportSize_ne_zero hq
  obtain hk1 | hk2 | hk3 : supportSize q = 1 ∨ supportSize q = 2 ∨ 3 ≤ supportSize q := by omega
  · rw [notFixed_of_isPointMass (isPointMass_of_supportSize_eq_one hq hk1), hk1,
      supportBudget_of_le_one le_rfl, supportBudget_of_le_one (Nat.zero_le 1), sub_self, zero_mul]
  · exact (notFixed_mem_Icc q).2.trans (one_le_gap_mul_shrinks_two hq hm hk2)
  · exact (notFixed_mem_Icc q).2.trans (one_le_gap_mul_shrinks_ge_three hq hk3)

/-- **The support budget drops by at least the survival indicator each round.** Let `F` keep
probability vectors and preserve supports. Then
`notFixed(q) + E[a(m, supportSize(next model)) | q] ≤ a(m, supportSize q)`. -/
theorem supportBudget_drift {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hsupp : PreservesSupport F) {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    notFixed q + refitStep F m (fun r => supportBudget m (supportSize r)) q ≤
      supportBudget m (supportSize q) := by
  set k := supportSize q with hkdef
  set gap := supportBudget m k - supportBudget m (k - 1)
  set P := ∑ z : Fin m → Fin n, sampleWeight q z * shrinks k z
  have hstep : refitStep F m (fun r => supportBudget m (supportSize r)) q ≤
      supportBudget m k - gap * P := by
    calc refitStep F m (fun r => supportBudget m (supportSize r)) q
        ≤ ∑ z : Fin m → Fin n, sampleWeight q z * (supportBudget m k - gap * shrinks k z) :=
          sum_le_sum fun z _ => sampleWeight_mul_supportBudget_le hm hsupp hq z
      _ = supportBudget m k - gap * P := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_sampleWeight hq.2, one_mul, P,
            mul_sum]
          exact congrArg _ (sum_congr rfl fun z _ => by ring)
  have hkey : notFixed q ≤ gap * P := notFixed_le_gap_mul_shrinks hm hq
  linarith

/-! ### The bound -/

/-- **Collapse within the support budget.** Let `m ≥ 1`, and let the refit map `F` keep
probability vectors and preserve supports. From a model `p` with support size `s`, every partial
sum of the survival probabilities is at most `a(m, s) = 2^{m-1} + ∑_{j=3}^{s} (j/(j-1))^m`.
Informally, the expected time to collapse is at most `a(m, s)` rounds. -/
theorem sum_refit_notFixed_le_supportBudget {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q))
    (hsupp : PreservesSupport F) (K : ℕ) {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    ∑ k ∈ range K, refitExpect F m k notFixed p ≤ supportBudget m (supportSize p) :=
  sum_refitExpect_le_of_drift hF hm (fun _ _ => supportBudget_nonneg m _)
    (fun _ hq => supportBudget_drift hm hsupp hq) K p hp

/-- **The same bound in terms of the number of names**: at most `a(m, n)`. For `n ≥ 2` this is
at most `2^{m-1} + (n-2)(3/2)^m` (`supportBudget_le_add`). -/
theorem sum_refit_notFixed_le_supportBudget_card {F : (Fin n → ℝ) → Fin n → ℝ} (hm : 0 < m)
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q))
    (hsupp : PreservesSupport F) (K : ℕ) {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    ∑ k ∈ range K, refitExpect F m k notFixed p ≤ supportBudget m n :=
  (sum_refit_notFixed_le_supportBudget hm hF hsupp K hp).trans
    (supportBudget_mono m (supportSize_le p))

/-- **Every tilt collapses within the support budget**, for every reward rule and strength. -/
theorem sum_tiltRefit_notFixed_le_supportBudget (hm : 0 < m) (R : (Fin n → ℝ) → Fin n → ℝ)
    (β : ℝ) (K : ℕ) {p : Fin n → ℝ} (hp : IsProbabilityVector p) :
    ∑ k ∈ range K, refitExpect (tiltRefit R β) m k notFixed p ≤ supportBudget m n :=
  sum_refit_notFixed_le_supportBudget_card hm (fun _ hq => tiltRefit_isProbabilityVector R β hq)
    (tiltRefit_preservesSupport R β) K hp

/-- **Xeno-reproduction collapses within the support budget**, for every behavior
characterization and every strength: the survival probabilities add up to at most
`2^{m-1} + (n-2)(3/2)^m`. -/
theorem sum_xenoRefit_notFixed_le_supportBudget {d : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    (B : BehaviorCharacterization (Fin n) d) (β : ℝ) (K : ℕ) {p : Fin n → ℝ}
    (hp : IsProbabilityVector p) :
    ∑ k ∈ range K, refitExpect (xenoRefit B β) m k notFixed p ≤
      2 ^ (m - 1) + ((n - 2 : ℕ) : ℝ) * (3 / 2) ^ m :=
  (sum_tiltRefit_notFixed_le_supportBudget hm (strayReward B) β K hp).trans
    (supportBudget_le_add hn)

/-! ### Sanity checks on three names -/

/-- **The budget on three names at `m = 12`** is `2048 + (3/2)^{12} ≈ 2177.7`, far below the bound
`3^{11} = 177147` of `sum_tiltRefit_notFixed_le`. For comparison, the best xeno strength gives
`E[T] ≈ 1931` here in floating point (`scripts/xeno_collapse_delay.py`, Part E; not proved). -/
theorem supportBudget_three_twelve :
    supportBudget 12 3 = 2048 + (3 / 2) ^ 12 ∧ supportBudget 12 3 < 3 ^ 11 := by
  have h : supportBudget 12 3 = 2048 + (3 / 2) ^ 12 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, supportBudget_succ le_rfl, supportBudget_two]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- The uniform model on three names. -/
noncomputable def uniformThree : Fin 3 → ℝ := fun _ => 1 / 3

/-- **The hypotheses of the support bound hold in a nondegenerate case**: xeno-reproduction on
three names under any characterization, from the uniform model, which has full support. So the
survival probabilities add up to at most `2048 + (3/2)^{12}` at `m = 12`. -/
theorem sum_xenoRefit_notFixed_le_example {d : ℕ} (B : BehaviorCharacterization (Fin 3) d)
    (β : ℝ) (K : ℕ) :
    IsProbabilityVector uniformThree ∧ supportSize uniformThree = 3 ∧
      ∑ k ∈ range K, refitExpect (xenoRefit B β) 12 k notFixed uniformThree ≤
        2048 + (3 / 2) ^ 12 := by
  have hp : IsProbabilityVector uniformThree :=
    ⟨fun _ => by norm_num [uniformThree], by simp [uniformThree]⟩
  refine ⟨hp, by simp [supportSize, uniformThree], ?_⟩
  rw [← supportBudget_three_twelve.1]
  exact sum_tiltRefit_notFixed_le_supportBudget (by norm_num) _ β K hp

end LeanInterp.BehaviorDynamics
