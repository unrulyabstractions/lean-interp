import LeanInterp.Bridges.HomogenizationModularExamples
import LeanInterp.BehaviorDynamics.Pinsker

/-!
# Bridge: spillover through the base conditional mean (Section 8)

A reward `R = g ∘ T` of a targeted behavior `T` reweights all responses with the same targeted
value by the same factor `e^{β g(T)}`. So inside each **fiber** `{T = c}` the tilt keeps the
relative weights of the base model. Every mean under the tilt then depends on an observable `f`
only through its **conditional mean** `m_f(y) = E₀[f | T = T(y)]` under the base model
(`condMean`).

Notation. `P₀` is the base model and `P_β` its tilt at strength `β`; `E₀` and `E_β` are means
under them. A base has **full support** when every response has positive probability. The
**spillover** onto `f` is `E_β[f] − E₀[f]`. TV is the total variation distance and KL the
Kullback-Leibler divergence; Pinsker's inequality is `TV ≤ √(KL/2)`. We call `d` below the
**oscillation** of the conditional mean: the width of its range.

* `sum_mul_comp_mul_condMean`: inside the fibers, `f` and `m_f` have the same weighted sums.
* `sum_tilt_mul_eq_condMean`: `E_β[f] = E_β[m_f]` for every strength.
* `abs_sum_sub_le_of_mem_Icc`: a function with values in `[a, a + d]` has means under two
  probability vectors that differ by at most `d · TV`.
* `abs_expectation_tilt_sub_le_condMean`: **the spillover bound.** If `m_f` takes values in
  `[a, a + d]`, then `|E_β[f] − E₀[f]| ≤ d · TV(P_β, P₀) ≤ d √(KL(P_β ‖ P₀)/2)`. The spillover
  is at most the oscillation `d`, which measures how much the protected behavior depends on the
  targeted one, times the distance the reward moves the model.
* `condMean_eq_of_meanIndependent`, `meanIndependent_of_condMean_eq`,
  `behaviorIndependent_iff_condMean_const`: the oscillation is `0` for every function of `U`
  exactly when `U` and `T` are independent under a full-support base.
-/

namespace LeanInterp.Bridges

open Finset Real LeanInterp LeanInterp.Homogenization

variable {Y : Type*} [Fintype Y] {α γ : Type*} [DecidableEq γ]

/-! ### Fibers and conditional means -/

section Fibers

/-- **The fiber mass** `p(T = T(y))`: the total weight that `p` gives to the responses that share
the targeted value of `y`. -/
noncomputable def fiberMass (p : Y → ℝ) (T : Y → γ) (y : Y) : ℝ :=
  ∑ z ∈ univ.filter (fun z => T z = T y), p z

/-- **The conditional mean** `m_f(y) = E_p[f | T = T(y)]`: the `p`-weighted mean of `f` over the
responses that share the targeted value of `y`. When that fiber has zero mass the value is `0`,
because division by zero gives `0` in Lean. -/
noncomputable def condMean (p : Y → ℝ) (T : Y → γ) (f : Y → ℝ) (y : Y) : ℝ :=
  (∑ z ∈ univ.filter (fun z => T z = T y), p z * f z) / fiberMass p T y

/-- **Inside the fibers `f` and its conditional mean agree.** For nonnegative weights `p` and any
function `w` of the targeted value, `∑ p(y) w(T y) m_f(y) = ∑ p(y) w(T y) f(y)`. -/
theorem sum_mul_comp_mul_condMean {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (T : Y → γ) (f : Y → ℝ)
    (w : γ → ℝ) :
    ∑ y, p y * (w (T y) * condMean p T f y) = ∑ y, p y * (w (T y) * f y) := by
  have hmaps : ∀ y ∈ (univ : Finset Y), T y ∈ univ.image T := fun y _ => mem_image_of_mem T
    (mem_univ y)
  -- Split both sums by fiber. On the fiber `{T = c}`, `w (T y)` is the constant `w c` and the
  -- conditional mean is the constant `N / D`. A zero-mass fiber contributes zero to both sides.
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun c _ => ?_
  have hL : ∑ y ∈ univ.filter (fun y => T y = c), p y * (w (T y) * condMean p T f y) =
      ∑ y ∈ univ.filter (fun y => T y = c), p y * (w c *
        ((∑ z ∈ univ.filter (fun z => T z = c), p z * f z) /
          ∑ z ∈ univ.filter (fun z => T z = c), p z)) := sum_congr rfl fun y hy => by
    have hyc : T y = c := (mem_filter.1 hy).2
    simp only [condMean, fiberMass, hyc]
  have hR : ∑ y ∈ univ.filter (fun y => T y = c), p y * (w (T y) * f y) =
      w c * ∑ z ∈ univ.filter (fun z => T z = c), p z * f z := by
    rw [mul_sum]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]; ring
  rw [hL, hR, ← sum_mul]
  by_cases hD : ∑ z ∈ univ.filter (fun z => T z = c), p z = 0
  · have hzero : ∀ z ∈ univ.filter (fun z => T z = c), p z = 0 :=
      (sum_eq_zero_iff_of_nonneg fun z _ => hp z).1 hD
    have hN : ∑ z ∈ univ.filter (fun z => T z = c), p z * f z = 0 :=
      sum_eq_zero fun z hz => by rw [hzero z hz, zero_mul]
    rw [hD, hN]
    ring
  · field_simp

/-- **A tilt by a targeted reward sees `f` only through its conditional mean.** For every
strength, `E_β[f] = E_β[m_f]`. -/
theorem sum_tilt_mul_eq_condMean {p : Y → ℝ} (hp : IsProbabilityVector p) (T : Y → γ)
    (g : γ → ℝ) (β : ℝ) (f : Y → ℝ) :
    ∑ y, tilt p (fun y => g (T y)) β y * f y =
      ∑ y, tilt p (fun y => g (T y)) β y * condMean p T f y := by
  have h := sum_mul_comp_mul_condMean hp.1 T f fun c => exp (β * g c)
  simp only [tilt_eq, div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp only [← mul_assoc] at h
  exact h.symm

/-- The base mean of `f` is the base mean of its conditional mean. -/
theorem sum_mul_condMean {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (T : Y → γ) (f : Y → ℝ) :
    ∑ y, p y * condMean p T f y = ∑ y, p y * f y := by
  simpa only [one_mul] using sum_mul_comp_mul_condMean hp T f fun _ => 1

/-- **A conditional mean stays in the range of `f`.** Under positive weights, if `f` takes values
in `[lo, hi]`, so does its conditional mean. -/
theorem condMean_mem_Icc {p : Y → ℝ} (hpos : ∀ y, 0 < p y) (T : Y → γ) {f : Y → ℝ}
    {lo hi : ℝ} (hf : ∀ y, f y ∈ Set.Icc lo hi) (y : Y) :
    condMean p T f y ∈ Set.Icc lo hi := by
  have hD : 0 < fiberMass p T y :=
    sum_pos (fun z _ => hpos z) ⟨y, mem_filter.2 ⟨mem_univ y, rfl⟩⟩
  rw [condMean, Set.mem_Icc, le_div_iff₀ hD, div_le_iff₀ hD, fiberMass, mul_sum, mul_sum]
  exact ⟨sum_le_sum fun z _ => by nlinarith [(hf z).1, hpos z],
    sum_le_sum fun z _ => by nlinarith [(hf z).2, hpos z]⟩

end Fibers

/-! ### The spillover bound -/

section Bound

/-- **A bounded function has close means under close distributions.** If `h` takes values in
`[a, a + d]`, its means under `p` and `q` differ by at most `d · TV(q, p)`. -/
theorem abs_sum_sub_le_of_mem_Icc {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {h : Y → ℝ} {a d : ℝ} (hd : 0 ≤ d)
    (hh : ∀ y, h y ∈ Set.Icc a (a + d)) :
    |∑ y, q y * h y - ∑ y, p y * h y| ≤ d * totalVariationDist q p := by
  have hshift : ∀ s : Y → ℝ, ∑ y, s y = 1 →
      ∑ y, s y * h y = a + ∑ y, s y * (h y - a) := fun s hs => by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
    ring
  -- Shift `h` to start at `0`, rescale to `[0, 1]`, and apply the `[0, 1]` bound. The case
  -- `d = 0` means `h` is constant.
  rw [hshift q hq.2, hshift p hp.2, add_sub_add_left_eq_sub]
  rcases hd.lt_or_eq with hpos | hzero
  · have hb := abs_expect_sub_le_tv hp hq (b := fun y => (h y - a) / d)
      (fun y => div_nonneg (by linarith [(hh y).1]) hpos.le)
      (fun y => (div_le_one hpos).2 (by linarith [(hh y).2]))
    have hscale : ∀ s : Y → ℝ, ∑ y, s y * (h y - a) = d * ∑ y, s y * ((h y - a) / d) :=
      fun s => by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by field_simp
    rw [hscale q, hscale p, ← mul_sub, abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left hb hpos.le
  · have hconst : ∀ y, h y - a = 0 := fun y => by
      have := hh y
      rw [← hzero, add_zero] at this
      linarith [this.1, this.2]
    simp only [hconst, mul_zero, sum_const_zero, sub_self, abs_zero]
    exact mul_nonneg hd (totalVariationDist_nonneg _ _)

/-- **Spillover through the conditional mean.** Let `P₀` have full support and let the
conditional mean `m_f = E₀[f | T]` take values in `[a, a + d]`. For every targeted reward `g ∘ T`
and every strength `β`, the protected mean moves by at most `d` times the total variation between
the tilted and the base model, and so by at most `d √(KL/2)`. -/
theorem abs_expectation_tilt_sub_le_condMean (P : PMF Y) (hP : ∀ y, P y ≠ 0) (T : Y → γ)
    (g : γ → ℝ) (β : ℝ) (f : Y → ℝ) {a d : ℝ} (hd : 0 ≤ d)
    (hm : ∀ y, condMean (fun y => (P y).toReal) T f y ∈ Set.Icc a (a + d)) :
    |expectation (tiltPMF P (fun y => g (T y)) β) f - expectation P f| ≤
        d * totalVariationDist (tilt (fun y => (P y).toReal) (fun y => g (T y)) β)
          (fun y => (P y).toReal) ∧
      d * totalVariationDist (tilt (fun y => (P y).toReal) (fun y => g (T y)) β)
          (fun y => (P y).toReal) ≤
        d * √(klDiv (tilt (fun y => (P y).toReal) (fun y => g (T y)) β)
          (fun y => (P y).toReal) / 2) := by
  have hp := isProbabilityVector_pmf P
  have hq := tilt_isProbabilityVector hp (fun y => g (T y)) β
  refine ⟨?_, mul_le_mul_of_nonneg_left ?_ hd⟩
  · rw [expectation_tiltPMF, expectation_eq_sum, sum_tilt_mul_eq_condMean hp,
      ← sum_mul_condMean hp.1 T f]
    exact abs_sum_sub_le_of_mem_Icc hp hq hd hm
  · have hpin := pinsker_finite hp hq (pmf_toReal_pos hP)
    have habs := Real.abs_le_sqrt (x := totalVariationDist
      (tilt (fun y => (P y).toReal) (fun y => g (T y)) β) (fun y => (P y).toReal))
      (y := klDiv (tilt (fun y => (P y).toReal) (fun y => g (T y)) β)
        (fun y => (P y).toReal) / 2) (by linarith)
    rwa [abs_of_nonneg (totalVariationDist_nonneg _ _)] at habs

end Bound

/-! ### Zero oscillation is independence -/

section Zero

/-- **Mean independence makes the conditional mean constant.** Under a full-support base, if `f`
is mean independent of `T`, then `m_f(y) = E₀[f]` at every response. -/
theorem condMean_eq_of_meanIndependent (P : PMF Y) (hP : ∀ y, P y ≠ 0) {f : Y → ℝ} {T : Y → γ}
    (h : MeanIndependent P f T) (y : Y) :
    condMean (fun y => (P y).toReal) T f y = expectation P f := by
  have hc := h fun c => if c = T y then 1 else 0
  rw [covariance_eq_sub, sub_eq_zero] at hc
  simp only [expectation_eq_sum, mul_ite, mul_one, mul_zero] at hc
  rw [← sum_filter, ← sum_filter] at hc
  have hD : 0 < fiberMass (fun y => (P y).toReal) T y :=
    sum_pos' (fun z _ => ENNReal.toReal_nonneg)
      ⟨y, mem_filter.2 ⟨mem_univ y, rfl⟩, pmf_toReal_pos hP y⟩
  rw [condMean, div_eq_iff hD.ne', expectation_eq_sum]
  simpa only [fiberMass, mul_comm (f _)] using hc

/-- **A constant conditional mean gives mean independence.** If `m_f` takes one value `k` at
every response, then `f` is mean independent of `T`. -/
theorem meanIndependent_of_condMean_eq (P : PMF Y) {f : Y → ℝ} {T : Y → γ} {k : ℝ}
    (hk : ∀ y, condMean (fun y => (P y).toReal) T f y = k) : MeanIndependent P f T := by
  intro h
  have hp := isProbabilityVector_pmf P
  have hfh := sum_mul_comp_mul_condMean hp.1 T f h
  simp only [hk] at hfh
  have e1 : ∑ y, (P y).toReal * (f y * h (T y)) = k * ∑ y, (P y).toReal * h (T y) := by
    rw [show ∑ y, (P y).toReal * (f y * h (T y)) = ∑ y, (P y).toReal * (h (T y) * f y) from
      sum_congr rfl fun y _ => by ring, ← hfh, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have e2 : ∑ y, (P y).toReal * f y = k := by
    rw [← sum_mul_condMean hp.1 T f]
    simp only [hk, ← sum_mul, hp.2, one_mul]
  rw [covariance_eq_sub]
  simp only [expectation_eq_sum]
  rw [e1, e2]
  ring

/-- **Zero oscillation for every protected function is independence.** Under a full-support base,
`U` and `T` are independent exactly when, for every function `φ` of `U`, the conditional mean of
`φ ∘ U` given `T` is constant. -/
theorem behaviorIndependent_iff_condMean_const (P : PMF Y) (hP : ∀ y, P y ≠ 0) (U : Y → α)
    (T : Y → γ) :
    BehaviorIndependent P U T ↔
      ∀ φ : α → ℝ, ∃ k, ∀ y, condMean (fun y => (P y).toReal) T (fun y => φ (U y)) y = k := by
  rw [behaviorIndependent_iff_meanIndependent]
  exact ⟨fun h φ => ⟨_, condMean_eq_of_meanIndependent P hP (h φ)⟩,
    fun h φ => (h φ).elim fun _ hk => meanIndependent_of_condMean_eq P hk⟩

/-- **Sanity check for `condMean_eq_of_meanIndependent`.** For the two independent bits under the
uniform base, the conditional mean of the protected bit given the targeted bit is `1/2` at every
pair. -/
theorem pairBits_condMean (y : Fin 2 × Fin 2) :
    condMean (fun y => (uniformResponses (Fin 2 × Fin 2) y).toReal) targetedBit.score
      (fun y => protectedBit.score y 0) y = 1 / 2 := by
  rw [condMean_eq_of_meanIndependent _ uniformPairs_ne_zero
    ((behaviorIndependent_iff_meanIndependent _ _ _).1 pairBits_independent fun v => v 0) y,
    expectation_eq_sum, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, uniformPairs_toReal, protectedBit_score, bitScore]
  norm_num

/-- **Sanity check for `abs_expectation_tilt_sub_le_condMean`.** In the coupled example of
`HomogenizationModularExamples.lean` (scores `(0,0)`, `(0,1)`, `(1,1)`, uniform base) every
hypothesis holds with `a = 0` and `d = 1`: the base has full support and the conditional mean of
the protected score lies in `[0, 1]`. So the protected mean moves by at most the total variation
between the tilted and the base model. -/
theorem coupled_spillover_le_tv (β : ℝ) :
    |expectation (tiltPMF (uniformResponses (Fin 3)) (fun y => coupledTargeted.score y 0) β)
        (fun y => coupledProtected.score y 0) -
        expectation (uniformResponses (Fin 3)) (fun y => coupledProtected.score y 0)| ≤
      1 * totalVariationDist (tilt (fun y => (uniformResponses (Fin 3) y).toReal)
        (fun y => coupledTargeted.score y 0) β) (fun y => (uniformResponses (Fin 3) y).toReal) :=
  (abs_expectation_tilt_sub_le_condMean (uniformResponses (Fin 3)) uniformThree_ne_zero
    coupledTargeted.score (fun v => v 0) β _ zero_le_one fun y => by
      rw [zero_add]
      exact condMean_mem_Icc (pmf_toReal_pos uniformThree_ne_zero) _
        (fun z => coupledProtected.score_mem z 0) y).1

end Zero

end LeanInterp.Bridges
