import LeanInterp.TextMagnitude.MagnitudeFormula
import LeanInterp.TextMagnitude.EntropyLimit
import LeanInterp.Homogenization.Profile

/-!
# Bridge: Hill numbers, the effective number of axes, and magnitude (Homogenization, Section 5;
Bradley and Vigneaux, Proposition 3.10)

Rios-Sialer reads `exp H` of the behavior profile as the **effective number of operating axes**,
"the Hill number of order one" (Section 5, citing Leinster's *Entropy and Diversity*). The
**Hill number of order `q`** of a probability vector `p` is
`D_q(p) = (∑ p_i^q)^(1/(1-q))` for `q ≠ 1`. It counts how many equally abundant species give
the same diversity. Bradley and Vigneaux show that the magnitude of a language model is a sum of
Tsallis entropies of its next-symbol distributions. Hill numbers are the same quantities in a
different scale, and this file proves the link.

## Main declarations

* `hillNumber`: `D_q(p) = (∑ p_i^q)^(1/(1-q))`.
* `hillNumber_eq_tsallis`: `D_q(p) = (1 + (1 - q) H_q(p))^(1/(1-q))`, with `H_q` the Tsallis
  entropy of `Common.Information`.
* `tendsto_hillNumber_one`: `D_q(p) → exp H(p)` as `q → 1`. So `exp H` is the order-one Hill
  number, the limit of the Tsallis-based family.
* `tendsto_hillNumber_profile`: for a default behavior `v`, `D_q(profile v) → effectiveAxes v`.
* `one_le_hillNumber_of_one_lt`, `hillNumber_le_card_of_one_lt` and the two statements for
  `0 < q < 1`: `1 ≤ D_q ≤ n`.
* `hillNumber_uniform`: the uniform distribution on `n` outcomes has `D_q = n` for every `q`.
* `magnitudeFunction_eq_card_add_sum_hill`: for `t > 0`, `t ≠ 1`, the magnitude of a language
  model is `#T(⊥) + ∑_{x non-terminal} (1 - D_t(p_x)^(1-t))`.

Not proved here: Leinster and Cobbold's similarity-sensitive diversity, and Leinster and
Meckes's theorem that the maximum of that diversity equals the magnitude of the underlying
metric space. We state no link between them and the magnitude `Mag(tM)` above beyond the shared
vocabulary. That link is an analogy and is listed as open.
-/

namespace LeanInterp.Bridges

open Finset Filter Topology Real LeanInterp LeanInterp.Homogenization

section Hill

variable {S : Type*} [Fintype S] {q : S → ℝ}

/-- **Hill number of order `q`** of a vector `p`: `(∑ p_i^q)^(1/(1-q))`. At `q = 1` the exponent
divides by zero and Lean gives `1`; the order-one number is the limit in
`tendsto_hillNumber_one`. -/
noncomputable def hillNumber (t : ℝ) (p : S → ℝ) : ℝ := (∑ s, p s ^ t) ^ (1 / (1 - t))

/-- The power sum of a probability vector is positive: some entry is positive. -/
theorem sum_rpow_pos (hq0 : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (t : ℝ) : 0 < ∑ s, q s ^ t := by
  by_contra hle
  push Not at hle
  have hall : ∀ s, q s ^ t = 0 := fun s =>
    le_antisymm ((single_le_sum (fun s _ => Real.rpow_nonneg (hq0 s) t) (mem_univ s)).trans hle)
      (Real.rpow_nonneg (hq0 s) t)
  have hz : ∀ s, q s = 0 := fun s => by
    have := hall s
    rcases (hq0 s).eq_or_lt with h | h
    · exact h.symm
    · exact absurd this (Real.rpow_pos_of_pos h t).ne'
  simp [hz] at hq1

/-- **Hill numbers are Tsallis entropies in another scale.** For `t ≠ 1`,
`D_t(p) = (1 + (1 - t) H_t(p))^(1/(1-t))`, because `(t - 1) H_t(p) = 1 - ∑ p_i^t`. -/
theorem hillNumber_eq_tsallis {t : ℝ} (ht : t ≠ 1) (p : S → ℝ) :
    hillNumber t p = (1 + (1 - t) * tsallisEntropy t p) ^ (1 / (1 - t)) := by
  have h := sub_one_mul_tsallisEntropy ht p
  unfold hillNumber
  congr 1
  linarith

/-- **`exp H` is the order-one Hill number** (Section 5). As `t → 1`, `D_t(p) → exp H(p)`, where
`H` is the Shannon entropy. The limit is over `t ≠ 1`. -/
theorem tendsto_hillNumber_one (hq0 : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) :
    Tendsto (fun t => hillNumber t q) (𝓝[≠] 1) (𝓝 (Real.exp (shannonEntropy q))) := by
  set Z : ℝ → ℝ := fun u => ∑ s, q s ^ u with hZ
  have hZ1 : Z 1 = 1 := by simp [hZ, hq1]
  have hd : HasDerivAt (fun u => Real.log (Z u)) (-shannonEntropy q / Z 1) 1 :=
    (TextMagnitude.hasDerivAt_sum_rpow_one hq0).log (show Z 1 ≠ 0 by rw [hZ1]; exact one_ne_zero)
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).neg
  rw [hZ1, div_one, neg_neg] at hslope
  refine ((Real.continuous_exp.tendsto _).comp hslope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 1 := ht
  have hpos := sum_rpow_pos hq0 hq1 t
  simp only [Function.comp, hillNumber, slope_def_field, hZ1, Real.log_one, sub_zero]
  rw [Real.rpow_def_of_pos hpos]
  congr 1
  have : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht')
  have : (t - 1) ≠ 0 := sub_ne_zero.2 ht'
  field_simp
  ring

/-- **The Hill numbers of the behavior profile tend to the effective number of axes.** For a
default behavior `v` with nonnegative entries and positive total, `D_t(profile v) →
effectiveAxes v` as `t → 1`. This is the paper's `exp H(⟨B̄⟩)` read as the order-one Hill
number of the profile. -/
theorem tendsto_hillNumber_profile {n : ℕ} {v : Fin n → ℝ} (h0 : ∀ i, 0 ≤ v i)
    (hs : 0 < ∑ j, v j) :
    Tendsto (fun t => hillNumber t (profile v)) (𝓝[≠] 1) (𝓝 (effectiveAxes v)) := by
  have hp := profile_isProbabilityVector h0 hs
  exact tendsto_hillNumber_one hp.1 hp.2

/-- **A uniform distribution on `n` outcomes has Hill number `n` for every order.** -/
theorem hillNumber_uniform [Nonempty S] {t : ℝ} (ht : t ≠ 1) :
    hillNumber t (uniformVector S) = Fintype.card S := by
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  unfold hillNumber
  have hsum : ∑ s, uniformVector S s ^ t = (Fintype.card S : ℝ) ^ (1 - t) := by
    simp only [uniformVector, sum_const, card_univ, nsmul_eq_mul]
    exact TextMagnitude.mul_one_div_rpow hn t
  rw [hsum, ← Real.rpow_mul hn.le]
  have : (1 - t) * (1 / (1 - t)) = 1 := by field_simp [sub_ne_zero.2 (Ne.symm ht)]
  rw [this, Real.rpow_one]

/-- **`D_t ≥ 1` for `t > 1`.** The power sum is at most `1` and the exponent is negative. -/
theorem one_le_hillNumber_of_one_lt {t : ℝ} (ht : 1 < t) (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) : 1 ≤ hillNumber t q :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sum_rpow_pos hq0 hq1 t)
    (TextMagnitude.sum_rpow_le_one ht.le hq0 hq1) (by
      apply div_nonpos_of_nonneg_of_nonpos zero_le_one; linarith)

/-- **`D_t ≤ n` for `t > 1`.** -/
theorem hillNumber_le_card_of_one_lt {t : ℝ} (ht : 1 < t) (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) : hillNumber t q ≤ Fintype.card S := by
  have hne := nonempty_of_sum_eq_one hq1
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  have hneg : 1 / (1 - t) ≤ 0 := by
    apply div_nonpos_of_nonneg_of_nonpos zero_le_one; linarith
  calc hillNumber t q ≤ ((Fintype.card S : ℝ) ^ (1 - t)) ^ (1 / (1 - t)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn _)
          (TextMagnitude.card_rpow_le_sum_rpow ht.le hq0 hq1) hneg
    _ = Fintype.card S := by
        rw [← Real.rpow_mul hn.le]
        have : (1 - t) * (1 / (1 - t)) = 1 := by field_simp [sub_ne_zero.2 (by linarith : 1 ≠ t)]
        rw [this, Real.rpow_one]

/-- **`D_t ≥ 1` for `0 < t < 1`.** The power sum is at least `1` and the exponent is positive. -/
theorem one_le_hillNumber_of_lt_one {t : ℝ} (ht0 : 0 < t) (ht : t < 1) (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) : 1 ≤ hillNumber t q :=
  Real.one_le_rpow (TextMagnitude.one_le_sum_rpow ht0 ht.le hq0 hq1)
    (div_nonneg zero_le_one (by linarith))

/-- **`D_t ≤ n` for `0 < t < 1`.** -/
theorem hillNumber_le_card_of_lt_one {t : ℝ} (ht0 : 0 < t) (ht : t < 1) (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) : hillNumber t q ≤ Fintype.card S := by
  have hne := nonempty_of_sum_eq_one hq1
  have hn : (0 : ℝ) < Fintype.card S := Nat.cast_pos.2 Fintype.card_pos
  have hpos : (0 : ℝ) ≤ 1 / (1 - t) := div_nonneg zero_le_one (by linarith)
  calc hillNumber t q ≤ ((Fintype.card S : ℝ) ^ (1 - t)) ^ (1 / (1 - t)) :=
        Real.rpow_le_rpow (sum_rpow_pos hq0 hq1 t).le
          (TextMagnitude.sum_rpow_le_card_rpow ht0.le ht.le hq0 hq1) hpos
    _ = Fintype.card S := by
        rw [← Real.rpow_mul hn.le]
        have : (1 - t) * (1 / (1 - t)) = 1 := by field_simp [sub_ne_zero.2 (by linarith : 1 ≠ t)]
        rw [this, Real.rpow_one]

/-- **Sanity: the hypotheses hold and the bounds are tight.** The uniform vector on two outcomes
is a probability vector, so the limit and the bounds apply. Its Hill number of order `2` is
exactly `2`, the top of the interval `[1, n]`. -/
theorem hill_sanity :
    Tendsto (fun t => hillNumber t (uniformVector (Fin 2))) (𝓝[≠] 1)
        (𝓝 (Real.exp (shannonEntropy (uniformVector (Fin 2))))) ∧
      1 ≤ hillNumber 2 (uniformVector (Fin 2)) ∧ hillNumber 2 (uniformVector (Fin 2)) = 2 := by
  have hu := uniformVector_isProbabilityVector (A := Fin 2)
  refine ⟨tendsto_hillNumber_one hu.1 hu.2, one_le_hillNumber_of_one_lt (by norm_num) hu.1 hu.2,
    ?_⟩
  rw [hillNumber_uniform (by norm_num)]
  simp

end Hill

/-! ### Magnitude as a sum of Hill-number deficits -/

section Magnitude

open TextMagnitude

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ} (p : LanguageModel A)

omit [DecidableEq A] in
/-- The next-symbol distribution after a prompt is a probability vector. -/
theorem next_isProbabilityVector (prompt : List A) :
    IsProbabilityVector (p.next prompt) :=
  ⟨p.next_nonneg prompt, p.sum_next prompt⟩

/-- **Magnitude as a sum of Hill-number deficits** (Bradley and Vigneaux, Proposition 3.10, in
Hill-number form). For `t > 0` and `t ≠ 1`, the magnitude function of a language model is
`Mag(tM) = #T(⊥) + ∑_{x non-terminal} (1 - D_t(p_x)^(1-t))`,
where `p_x` is the next-symbol distribution after `x` and `D_t` is its Hill number of order `t`.
Each term is `1 - ∑_a p_x(a)^t`. A prefix whose next symbol is certain contributes `0`. A prefix
with `n` equally likely next symbols contributes `1 - n^(1-t)`. -/
theorem magnitudeFunction_eq_card_add_sum_hill (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    p.magnitudeFunction (N := N) t =
      (Text.root hN : Text A N).terminatingStates.card +
        ∑ x ∈ (Text.nonterminal : Finset (Text A N)),
          (1 - hillNumber t (p.next x.body) ^ (1 - t)) := by
  rw [p.magnitudeFunction_eq_tsallis hN ht, mul_sum, add_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have hpv := next_isProbabilityVector p x.body
  have hpos := sum_rpow_pos hpv.1 hpv.2 t
  have hmul : hillNumber t (p.next x.body) ^ (1 - t) = ∑ c, p.next x.body c ^ t := by
    unfold hillNumber
    rw [← Real.rpow_mul hpos.le]
    have : 1 / (1 - t) * (1 - t) = 1 := by field_simp [sub_ne_zero.2 (Ne.symm ht1)]
    rw [this, Real.rpow_one]
  rw [hmul]
  exact (sub_one_mul_tsallisEntropy ht1 (p.next x.body)).symm ▸ rfl

end Magnitude

end LeanInterp.Bridges
