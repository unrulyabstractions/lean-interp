import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import LeanInterp.Coherence.Basic

/-!
# Our KL divergence and total variation against Mathlib's

`LeanInterp.klDiv` and `LeanInterp.totalVariationDist` (in `Common/Information.lean`) work on
vectors of weights. Mathlib defines both on measures: `InformationTheory.klDiv` and
`MeasureTheory.tvDist`. This file proves where they agree and where they differ.

Throughout, **`P ≪ Q`** (`P` is absolutely continuous with respect to `Q`) means that every
outcome ruled out by `Q` is ruled out by `P`: `Q(a) = 0` implies `P(a) = 0`. The statements
below write it as `∀ a, Q a = 0 → P a = 0`. `absolutelyContinuous_iff` shows that this is
Mathlib's `P ≪ Q` for the measures.

**KL divergence.** Mathlib's value lies in `[0, ∞]`. It is `∞` unless `P ≪ Q`. Ours is a real
number and uses Lean's `ln (p / 0) = ln 0 = 0`.

* `klDiv_toMeasure`: when `P ≪ Q`, Mathlib's KL is our KL, read in `[0, ∞]`.
* `klDiv_toMeasure_toReal`: the same in `ℝ`.
* `klDiv_weights_nonneg`: Gibbs' inequality for our KL under `P ≪ Q` alone. The repository's
  `klDiv_nonneg` asks for `q(a) > 0` at every outcome. Mathlib's Gibbs inequality removes that
  hypothesis.
* `klDiv_toMeasure_of_not_absCont`: without `P ≪ Q`, Mathlib's KL is `∞`.
* `klDiv_disagree`: an example where Mathlib's KL is `∞` and ours is `-(ln 2) / 2`, a negative
  number. Our formula is meaningful only under `P ≪ Q`.

**Total variation.** Mathlib's `tvDist` omits the factor `1/2`, so it ranges over `[0, 2]`.

* `tvDist_toMeasure`: Mathlib's `tvDist` is twice ours.
* `tvDist_disagree`: two point masses at different outcomes are at Mathlib distance `2` and at
  our distance `1`.
-/

namespace LeanInterp.Coherence

open MeasureTheory Finset

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-! ### KL divergence -/

/-- The ratio `P(a) / Q(a)` of two distributions, in `[0, ∞]`. It is the density of `P` with
respect to `Q` when `P ≪ Q`. -/
noncomputable def densityRatio (P Q : PMF A) (a : A) : ENNReal := P a / Q a

omit [Fintype A] in
/-- **`P` has density `P / Q` with respect to `Q`** when `P ≪ Q`. -/
theorem toMeasure_eq_withDensity [Finite A] {P Q : PMF A} (hPQ : ∀ a, Q a = 0 → P a = 0) :
    P.toMeasure = Q.toMeasure.withDensity (densityRatio P Q) := by
  refine Measure.ext_iff_singleton.2 fun a => ?_
  rw [withDensity_apply _ (measurableSet_singleton a), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac,
    PMF.toMeasure_apply_singleton Q a (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton P a (measurableSet_singleton a), densityRatio, smul_eq_mul]
  by_cases hQ : Q a = 0
  · rw [hQ, hPQ a hQ, zero_mul]
  · rw [ENNReal.mul_div_cancel hQ (Q.apply_ne_top a)]

omit [Fintype A] in
/-- When `P ≪ Q`, the log-likelihood ratio of `P` against `Q` at an outcome of positive
`P`-mass is `ln (P(a) / Q(a))`. Mathlib defines it from the density `dP/dQ`. That density is
`densityRatio P Q` up to `Q`-null sets, so the two agree at every point of positive mass. -/
theorem llr_apply_of_ne_zero [Finite A] {P Q : PMF A} (hPQ : ∀ a, Q a = 0 → P a = 0) {a : A}
    (ha : P a ≠ 0) :
    llr P.toMeasure Q.toMeasure a = Real.log (weights P a / weights Q a) := by
  have hQa : Q a ≠ 0 := fun h => ha (hPQ a h)
  have hdens :=
    Measure.rnDeriv_withDensity Q.toMeasure (Measurable.of_discrete (f := densityRatio P Q))
  rw [← toMeasure_eq_withDensity hPQ] at hdens
  have hmass : Q.toMeasure {a} ≠ 0 := by
    rwa [PMF.toMeasure_apply_singleton Q a (measurableSet_singleton a)]
  have hpoint : (P.toMeasure.rnDeriv Q.toMeasure a).toReal = (densityRatio P Q a).toReal :=
    eq_of_ae_eq_of_ne_zero (hdens.fun_comp ENNReal.toReal) hmass
  rw [llr, hpoint, densityRatio, ENNReal.toReal_div]
  rfl

/-- **The expected log-likelihood ratio is our KL divergence** when `P ≪ Q`. -/
theorem integral_llr_eq_klDiv {P Q : PMF A} (hPQ : ∀ a, Q a = 0 → P a = 0) :
    ∫ a, llr P.toMeasure Q.toMeasure a ∂P.toMeasure = klDiv (weights P) (weights Q) := by
  rw [integral_eq_sum_weights, klDiv]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : P a = 0
  · simp [weights, ha]
  · rw [llr_apply_of_ne_zero hPQ ha]

omit [Fintype A] in
/-- Mathlib's formula is `KL = ∫ llr dP + Q(univ) - P(univ)`. For probability measures the two
masses are `1` and cancel, leaving the expected log-likelihood ratio. -/
private theorem klDiv_toMeasure_eq_ofReal_integral [Finite A] (P Q : PMF A)
    (hac : P.toMeasure ≪ Q.toMeasure) :
    InformationTheory.klDiv P.toMeasure Q.toMeasure =
      ENNReal.ofReal (∫ a, llr P.toMeasure Q.toMeasure a ∂P.toMeasure) := by
  rw [InformationTheory.klDiv_of_ac_of_integrable hac (integrable_of_fintype _ _),
    probReal_univ, probReal_univ, add_sub_cancel_right]

/-- **Mathlib's KL divergence is ours** when `P ≪ Q`, that is, when every outcome ruled out by
`Q` is ruled out by `P`. Mathlib's value lies in `[0, ∞]`. Ours, embedded in `[0, ∞]` by
`ENNReal.ofReal`, is the same number. -/
theorem klDiv_toMeasure {P Q : PMF A} (hPQ : ∀ a, Q a = 0 → P a = 0) :
    InformationTheory.klDiv P.toMeasure Q.toMeasure =
      ENNReal.ofReal (klDiv (weights P) (weights Q)) := by
  rw [klDiv_toMeasure_eq_ofReal_integral P Q ((absolutelyContinuous_iff P Q).2 hPQ),
    integral_llr_eq_klDiv hPQ]

/-- **Gibbs' inequality under absolute continuity alone.** Our KL divergence of two
distributions is nonnegative when `P ≪ Q`. The repository's `klDiv_nonneg` needs `q(a) > 0` at
every outcome. This version follows from Mathlib's Gibbs inequality
`integral_llr_add_sub_measure_univ_nonneg`. -/
theorem klDiv_weights_nonneg {P Q : PMF A} (hPQ : ∀ a, Q a = 0 → P a = 0) :
    0 ≤ klDiv (weights P) (weights Q) := by
  have gibbs := InformationTheory.integral_llr_add_sub_measure_univ_nonneg
    ((absolutelyContinuous_iff P Q).2 hPQ) (integrable_of_fintype P _)
  rwa [probReal_univ, probReal_univ, add_sub_cancel_right, integral_llr_eq_klDiv hPQ] at gibbs

/-- **Mathlib's KL divergence is ours, in `ℝ`**, when `P ≪ Q`. -/
theorem klDiv_toMeasure_toReal {P Q : PMF A} (hPQ : ∀ a, Q a = 0 → P a = 0) :
    (InformationTheory.klDiv P.toMeasure Q.toMeasure).toReal = klDiv (weights P) (weights Q) := by
  rw [klDiv_toMeasure hPQ, ENNReal.toReal_ofReal (klDiv_weights_nonneg hPQ)]

/-- **KL of two probability vectors.** For probability vectors `p` and `q` with
`q(a) = 0 → p(a) = 0`, Mathlib's KL divergence of the induced measures is our `klDiv p q`. -/
theorem klDiv_toMeasure_of_isProbabilityVector {p q : A → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpq : ∀ a, q a = 0 → p a = 0) :
    InformationTheory.klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure = ENNReal.ofReal (klDiv p q) := by
  have hPQ : ∀ a, hq.toPMF a = 0 → hp.toPMF a = 0 := fun a h => by
    have hqa : q a = 0 := by rw [← hq.toPMF_toReal a, h, ENNReal.toReal_zero]
    rw [IsProbabilityVector.toPMF, PMF.ofFintype_apply, hpq a hqa, ENNReal.ofReal_zero]
  rw [klDiv_toMeasure hPQ, weights_toPMF, weights_toPMF]

omit [Fintype A] in
/-- **Without absolute continuity, Mathlib's KL divergence is `∞`.** Our formula then gives a
finite number. `klDiv_disagree` shows that this number can be negative. -/
theorem klDiv_toMeasure_of_not_absCont {P Q : PMF A} (h : ¬ ∀ a, Q a = 0 → P a = 0) :
    InformationTheory.klDiv P.toMeasure Q.toMeasure = ⊤ :=
  InformationTheory.klDiv_of_not_ac fun hac => h ((absolutelyContinuous_iff P Q).1 hac)

/-- The fair coin `(1/2, 1/2)` is a probability vector. -/
private theorem fairCoin_isProbabilityVector : IsProbabilityVector (![1/2, 1/2] : Fin 2 → ℝ) :=
  ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- The certain outcome `(1, 0)` is a probability vector. -/
private theorem certainCoin_isProbabilityVector : IsProbabilityVector (![1, 0] : Fin 2 → ℝ) :=
  ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]⟩

/-- **Where the two KL divergences disagree.** Let `p = (1/2, 1/2)` and `q = (1, 0)`. Then `q`
rules out an outcome that `p` allows, so Mathlib's KL is `∞`. Our formula drops the term with
`q = 0` and returns `-(ln 2) / 2 < 0`. -/
theorem klDiv_disagree :
    InformationTheory.klDiv fairCoin_isProbabilityVector.toPMF.toMeasure
        certainCoin_isProbabilityVector.toPMF.toMeasure = ⊤ ∧
      klDiv (![1/2, 1/2] : Fin 2 → ℝ) ![1, 0] = -(Real.log 2) / 2 ∧
      klDiv (![1/2, 1/2] : Fin 2 → ℝ) ![1, 0] < 0 := by
  have value : klDiv (![1/2, 1/2] : Fin 2 → ℝ) ![1, 0] = -(Real.log 2) / 2 := by
    simp only [klDiv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, div_zero, Real.log_zero, mul_zero, add_zero, div_one,
      one_div, Real.log_inv]
    ring
  refine ⟨klDiv_toMeasure_of_not_absCont fun h => ?_, value, ?_⟩
  · have hq : certainCoin_isProbabilityVector.toPMF 1 = 0 := by
      simp [IsProbabilityVector.toPMF, PMF.ofFintype_apply]
    have hp := h 1 hq
    simp [IsProbabilityVector.toPMF, PMF.ofFintype_apply] at hp
  · rw [value]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith

/-! ### Total variation -/

/-- The outcomes where `P` puts at most as much mass as `Q`. Inside this set `P ≤ Q`, and outside
it `Q ≤ P`. Mathlib calls such a set a Hahn decomposition for `P` and `Q`. -/
noncomputable def belowSet (P Q : PMF A) : Finset A := univ.filter fun a => P a ≤ Q a

/-- **`belowSet` is a Hahn decomposition.** On every event inside `belowSet`, `P` has at most
the mass of `Q`. On every event outside it, `Q` has at most the mass of `P`. -/
theorem isHahnDecomposition_belowSet (P Q : PMF A) :
    IsHahnDecomposition P.toMeasure Q.toMeasure (belowSet P Q : Set A) where
  measurableSet := Set.Finite.measurableSet (Set.toFinite _)
  le_on := Measure.le_iff.2 fun t ht => by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht, PMF.toMeasure_apply_fintype,
      PMF.toMeasure_apply_fintype]
    refine sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ t ∩ (belowSet P Q : Set A)
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      simpa [belowSet] using ha.2
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
  ge_on_compl := Measure.le_iff.2 fun t ht => by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht, PMF.toMeasure_apply_fintype,
      PMF.toMeasure_apply_fintype]
    refine sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ t ∩ (belowSet P Q : Set A)ᶜ
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      have : ¬ P a ≤ Q a := by simpa [belowSet] using ha.2
      exact (not_le.1 this).le
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- On `belowSet`, the weights of `P` are at most those of `Q`, as real numbers. -/
private theorem weights_le_of_mem {P Q : PMF A} {a : A} (ha : a ∈ belowSet P Q) :
    weights P a ≤ weights Q a :=
  ENNReal.toReal_mono (Q.apply_ne_top a) (by simpa [belowSet] using ha)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Off `belowSet`, the weights of `Q` are at most those of `P`, as real numbers. -/
private theorem weights_le_of_notMem {P Q : PMF A} {a : A} (ha : a ∉ belowSet P Q) :
    weights Q a ≤ weights P a := by
  have : Q a ≤ P a := (not_le.1 (by simpa [belowSet] using ha)).le
  exact ENNReal.toReal_mono (P.apply_ne_top a) this

/-- **Mathlib's total variation is twice ours.** Mathlib's `tvDist` omits the factor `1/2`. -/
theorem tvDist_toMeasure (P Q : PMF A) :
    tvDist P.toMeasure Q.toMeasure = 2 * totalVariationDist (weights P) (weights Q) := by
  classical
  set S := belowSet P Q
  have hS : ((S : Set A))ᶜ = ((Sᶜ : Finset A) : Set A) := (coe_compl S).symm
  rw [(isHahnDecomposition_belowSet P Q).tvDist_eq, hS, toMeasure_real_finset,
    toMeasure_real_finset, toMeasure_real_finset, toMeasure_real_finset, totalVariationDist,
    ← sum_add_sum_compl S fun a => |weights P a - weights Q a|]
  have below : ∑ a ∈ S, |weights P a - weights Q a| = ∑ a ∈ S, (weights Q a - weights P a) :=
    sum_congr rfl fun a ha => by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (weights_le_of_mem ha))]
  have above : ∑ a ∈ Sᶜ, |weights P a - weights Q a| = ∑ a ∈ Sᶜ, (weights P a - weights Q a) :=
    sum_congr rfl fun a ha => abs_of_nonneg (sub_nonneg.2
      (weights_le_of_notMem (mem_compl.1 ha)))
  rw [below, above, sum_sub_distrib, sum_sub_distrib]
  ring

/-- **Total variation of two probability vectors.** Mathlib's total variation of the induced
measures is `2 · TV(p, q)`. -/
theorem tvDist_toMeasure_of_isProbabilityVector {p q : A → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) :
    tvDist hp.toPMF.toMeasure hq.toPMF.toMeasure = 2 * totalVariationDist p q := by
  rw [tvDist_toMeasure, weights_toPMF, weights_toPMF]

/-- **Where the two total variations disagree.** Point masses at two different outcomes are at
Mathlib distance `2` and at our distance `1`. -/
theorem tvDist_disagree :
    tvDist (PMF.pure (0 : Fin 2)).toMeasure (PMF.pure 1).toMeasure = 2 ∧
      totalVariationDist (weights (PMF.pure (0 : Fin 2))) (weights (PMF.pure 1)) = 1 := by
  have ours : totalVariationDist (weights (PMF.pure (0 : Fin 2))) (weights (PMF.pure 1)) = 1 := by
    norm_num [totalVariationDist, weights, Fin.sum_univ_two, PMF.pure_apply]
  refine ⟨?_, ours⟩
  rw [tvDist_toMeasure, ours, mul_one]

/-! ### Sanity check: the bridge hypotheses hold in a non-degenerate case -/

/-- The KL bridge applies in a non-degenerate case. The witness is `p = (1/4, 3/4)` against the
fair coin: both KL divergences equal the same positive number. -/
theorem klDiv_toMeasure_nondegenerate :
    ∃ (p q : Fin 2 → ℝ) (hp : IsProbabilityVector p) (hq : IsProbabilityVector q),
      (∀ a, q a = 0 → p a = 0) ∧ 0 < klDiv p q ∧
      InformationTheory.klDiv hp.toPMF.toMeasure hq.toPMF.toMeasure =
        ENNReal.ofReal (klDiv p q) := by
  have hp : IsProbabilityVector (![1/4, 3/4] : Fin 2 → ℝ) :=
    ⟨fun a => by fin_cases a <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hq : ∀ a, (0 : ℝ) < (![1/2, 1/2] : Fin 2 → ℝ) a := fun a => by fin_cases a <;> norm_num
  have hpq : ∀ a, (![1/2, 1/2] : Fin 2 → ℝ) a = 0 → (![1/4, 3/4] : Fin 2 → ℝ) a = 0 :=
    fun a h => absurd h (hq a).ne'
  have hne : (![1/4, 3/4] : Fin 2 → ℝ) ≠ ![1/2, 1/2] := fun h => by
    have := congrFun h 0
    norm_num at this
  have mass := hp.2.trans fairCoin_isProbabilityVector.2.symm
  have pos := (klDiv_nonneg hp.1 hq mass).lt_of_ne fun h =>
    hne ((klDiv_eq_zero_iff hp.1 hq mass).1 h.symm)
  exact ⟨_, _, hp, fairCoin_isProbabilityVector, hpq, pos,
    klDiv_toMeasure_of_isProbabilityVector hp fairCoin_isProbabilityVector hpq⟩

end LeanInterp.Coherence
