import LeanInterp.Homogenization.PopulationsVariance

/-!
# Generalized deviance and the Rényi divergence (Rios-Sialer, Appendix B.6, Eqs. B.14 to B.17)

Appendix B.6 replaces the two choices behind the deviance. A **generalized orientation**
compares a response's behavior vector with the default through any function `orient`
(Eq. B.14). A **generalized deviance** summarizes it with any norm-like function (Eq. B.15).
Subtraction and the dimension-normalized norm give back the deviance of Eq. 11.

The paper then reads the departure as a relative entropy. It takes the Rényi divergence of
order `q` (Eq. B.16), summed over the support of its first argument. The **excess deviance**
compares the response's profile with the default's profile, and the **deficit deviance**
compares them the other way (Eq. B.17).

We prove the two limits the appendices use. As `q → 1` the Rényi divergence tends to the
Kullback-Leibler divergence (the reading of Eq. B.26). As `q → ∞` its exponential tends to the
largest ratio `pᵢ / rᵢ` over the support of `p` (the plain ratios below Eq. B.17). Both need
`r > 0` on the support of `p`. For the deficit this fails whenever the response profile is zero
on an axis where the default profile is positive, as for every one-hot response against a
default with two positive axes. In real arithmetic the deficit is then infinite for `q > 1`.
Lean's `0 ^ x = 0` for `x ≠ 0` would silently drop that term, so every theorem states the
hypothesis.

The paper also says `orient` maps into `[0, 1]^k`. Subtraction, which it names as the case
that recovers Eq. 11, takes negative values. We record this with a counterexample.

## Main declarations

* `generalizedOrientation`, `generalizedDeviance`: Eqs. B.14 and B.15.
* `generalizedDeviance_sub_rms`: subtraction and `rms` recover `deviance`.
* `orientation_not_mem_unitCube`: the subtraction orientation leaves `[0, 1]^n`.
* `renyiDivergence`, `excessDeviance`, `deficitDeviance`: Eqs. B.16 and B.17.
* `tendsto_renyiDivergence_one`: `H_q(p ‖ r) → KL(p ‖ r)` as `q → 1`.
* `tendsto_exp_renyiDivergence_atTop`: `exp H_q(p ‖ r) → max pᵢ / rᵢ` as `q → ∞`.
* `tendsto_excessDeviance_atTop`, `tendsto_deficitDeviance_atTop`: the plain ratios of B.17.
* `renyiDivergence_not_symm`: the divergence is not symmetric.
-/

namespace LeanInterp.Homogenization

open Finset Filter Topology Real

/-! ### Eqs. B.14 and B.15: generalized orientation and deviance -/

section Generalized

variable {Y : Type*} {n k : ℕ}

/-- **Generalized orientation** (Eq. B.14). The function `orient` compares the behavior vector
`B(y)` of a response with a reference `d`, usually the default behavior. -/
def generalizedOrientation (orient : (Fin n → ℝ) → (Fin n → ℝ) → Fin k → ℝ)
    (B : BehaviorCharacterization Y n) (d : Fin n → ℝ) (y : Y) : Fin k → ℝ :=
  orient (B.score y) d

/-- **Generalized deviance** (Eq. B.15). A function `size` turns the generalized orientation into
a nonnegative number. -/
def generalizedDeviance (orient : (Fin n → ℝ) → (Fin n → ℝ) → Fin k → ℝ)
    (size : (Fin k → ℝ) → ℝ) (B : BehaviorCharacterization Y n) (d : Fin n → ℝ) (y : Y) : ℝ :=
  size (generalizedOrientation orient B d y)

/-- **Subtraction and the dimension-normalized norm recover the deviance** (below Eq. B.15). -/
theorem generalizedDeviance_sub_rms (B : BehaviorCharacterization Y n) (d : Fin n → ℝ) (y : Y) :
    generalizedDeviance (fun u v => u - v) rms B d y = deviance B d y :=
  rfl

/-- **The subtraction orientation leaves `[0, 1]^n`.** The paper says `orient` maps into
`[0, 1]^k` and names subtraction as the choice that recovers Eq. 11. Take the two-name
characterization and the model that always picks the first name. Its default behavior is
`(1, 0)`. The second name has orientation `(-1, 1)`, whose first entry is negative. The range
of `orient` should read `[-1, 1]^k`. -/
theorem orientation_not_mem_unitCube :
    ∃ (P : PMF (Fin 2)) (y : Fin 2) (i : Fin 2),
      orientation twoNames (defaultBehavior P twoNames) y i ∉ Set.Icc (0 : ℝ) 1 := by
  refine ⟨PMF.pure 0, 1, 0, fun h => ?_⟩
  have hd : defaultBehavior (PMF.pure 0) twoNames 0 = 1 := by
    rw [defaultBehavior, expectation_eq_sum, Fin.sum_univ_two]
    simp [twoNames, PMF.pure_apply]
  have h0 := h.1
  rw [orientation, hd] at h0
  simp [twoNames] at h0
  linarith

end Generalized

/-! ### Eq. B.16: the Rényi divergence -/

section Renyi

variable {A : Type*} [Fintype A]

open Classical in
/-- **The support** of a vector: the entries that are not zero. -/
noncomputable def supp (p : A → ℝ) : Finset A := univ.filter fun i => p i ≠ 0

open Classical in
/-- **The Rényi divergence of order `q`** (Eq. B.16),
`H_q(p ‖ r) = (1/(q-1)) log ∑_{i ∈ supp p} pᵢ^q rᵢ^(1-q)`. At `q = 1` the formula divides by zero
and Lean returns `0`; the value there is the limit `tendsto_renyiDivergence_one`. -/
noncomputable def renyiDivergence (q : ℝ) (p r : A → ℝ) : ℝ :=
  (1 / (q - 1)) * log (∑ i ∈ supp p, p i ^ q * r i ^ (1 - q))

/-- The summand of Eq. B.16 in exponential form, valid when `pᵢ, rᵢ > 0`. -/
noncomputable def renyiTerm (p r : A → ℝ) (i : A) (q : ℝ) : ℝ :=
  exp (log (p i) * q + log (r i) * (1 - q))

omit [Fintype A] in
/-- On the support, the summand of Eq. B.16 is `renyiTerm`. -/
theorem rpow_mul_rpow_eq_renyiTerm {p r : A → ℝ} {i : A} (hp : 0 < p i) (hr : 0 < r i)
    (q : ℝ) : p i ^ q * r i ^ (1 - q) = renyiTerm p r i q := by
  rw [renyiTerm, rpow_def_of_pos hp, rpow_def_of_pos hr, ← exp_add]

/-- Standing hypotheses of the limits: `p` is a probability vector and `r` is positive on the
support of `p`. -/
structure RenyiHyp (p r : A → ℝ) : Prop where
  /-- `p` is a probability vector. -/
  prob : IsProbabilityVector p
  /-- `r` is positive wherever `p` is not zero. -/
  pos : ∀ i, p i ≠ 0 → 0 < r i

namespace RenyiHyp

variable {p r : A → ℝ} (h : RenyiHyp p r)
include h

/-- On the support, `p` is positive. -/
theorem pos_p {i : A} (hi : i ∈ supp p) : 0 < p i := by
  classical
  have hne : p i ≠ 0 := (mem_filter.1 hi).2
  exact lt_of_le_of_ne (h.prob.1 i) (Ne.symm hne)

/-- On the support, `r` is positive. -/
theorem pos_r {i : A} (hi : i ∈ supp p) : 0 < r i := by
  classical
  exact h.pos i (mem_filter.1 hi).2

/-- The mass of `p` lies on its support. -/
theorem sum_supp : ∑ i ∈ supp p, p i = 1 := by
  classical
  rw [supp, sum_filter_ne_zero, h.prob.2]

/-- The support of a probability vector is not empty. -/
theorem supp_nonempty : (supp p).Nonempty := by
  by_contra hne
  have := h.sum_supp
  rw [not_nonempty_iff_eq_empty.1 hne, sum_empty] at this
  exact zero_ne_one this

/-- The sum of Eq. B.16, in exponential form. -/
theorem sum_eq (q : ℝ) : ∑ i ∈ supp p, p i ^ q * r i ^ (1 - q) =
    ∑ i ∈ supp p, renyiTerm p r i q :=
  sum_congr rfl fun _ hi => rpow_mul_rpow_eq_renyiTerm (h.pos_p hi) (h.pos_r hi) q

end RenyiHyp

omit [Fintype A] in
/-- Derivative of one summand in `q`. -/
theorem hasDerivAt_renyiTerm (p r : A → ℝ) (i : A) (q : ℝ) :
    HasDerivAt (renyiTerm p r i) (renyiTerm p r i q * (log (p i) - log (r i))) q := by
  have hlin : HasDerivAt (fun q => log (p i) * q + log (r i) * (1 - q))
      (log (p i) - log (r i)) q := by
    have h1 := ((hasDerivAt_id q).const_mul (log (p i) - log (r i))).add_const (log (r i))
    rw [mul_one] at h1
    convert h1 using 1
    funext x
    simp only [id]
    ring
  exact hlin.exp

/-- **As `q → 1` the Rényi divergence tends to the Kullback-Leibler divergence** (Eq. B.16, and
the reading of Eq. B.26). Hypotheses: `p` is a probability vector and `r > 0` on the support of
`p`. The sum `∑ pᵢ^q rᵢ^(1-q)` equals `1` at `q = 1`, so `H_q` is the slope of its logarithm,
and the slope tends to the derivative `∑ pᵢ log(pᵢ / rᵢ)`. -/
theorem tendsto_renyiDivergence_one {p r : A → ℝ} (h : RenyiHyp p r) :
    Tendsto (fun q => renyiDivergence q p r) (𝓝[≠] 1) (𝓝 (klDiv p r)) := by
  set g : ℝ → ℝ := fun q => ∑ i ∈ supp p, renyiTerm p r i q with hg
  have hterm1 : ∀ i ∈ supp p, renyiTerm p r i 1 = p i := fun i hi => by
    simp [renyiTerm, exp_log (h.pos_p hi)]
  have hg1 : g 1 = 1 := by
    change ∑ i ∈ supp p, renyiTerm p r i 1 = 1
    rw [sum_congr rfl hterm1, h.sum_supp]
  have hkl : ∑ i ∈ supp p, renyiTerm p r i 1 * (log (p i) - log (r i)) = klDiv p r := by
    classical
    rw [klDiv, sum_congr rfl fun i hi => by rw [hterm1 i hi], supp, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [log_div hi (h.pos i hi).ne']
    · simp only [ne_eq, not_not] at hi
      simp [hi]
  have hderiv : HasDerivAt g (klDiv p r) 1 := by
    rw [← hkl]
    exact HasDerivAt.fun_sum fun i _ => hasDerivAt_renyiTerm p r i 1
  have hlog : HasDerivAt (fun q => log (g q)) (klDiv p r) 1 := by
    simpa [hg1] using hderiv.log (by rw [hg1]; exact one_ne_zero)
  refine (hasDerivAt_iff_tendsto_slope.1 hlog).congr fun q => ?_
  rw [slope_def_field, hg1, log_one, sub_zero, renyiDivergence, h.sum_eq q, one_div, inv_mul_eq_div]

/-! ### The limit `q → ∞` -/

omit [Fintype A] in
/-- **A weighted power mean tends to the largest value.** Let `w > 0` be weights summing to `1`
on a finite set `S`, and `ρ > 0` on `S` with largest value at `i₀`. Then
`(∑_S wᵢ ρᵢ^s)^(1/s) → ρ_{i₀}` as `s → ∞`. -/
theorem tendsto_weightedPowerMean_atTop {S : Finset A} {w ρ : A → ℝ}
    (hw : ∀ i ∈ S, 0 < w i) (hsum : ∑ i ∈ S, w i = 1) (hρ : ∀ i ∈ S, 0 < ρ i) {i₀ : A}
    (hi₀ : i₀ ∈ S) (hmax : ∀ i ∈ S, ρ i ≤ ρ i₀) :
    Tendsto (fun s : ℝ => (∑ i ∈ S, w i * ρ i ^ s) ^ (1 / s)) atTop (𝓝 (ρ i₀)) := by
  have hρ0 := (hρ i₀ hi₀).le
  have hlow : Tendsto (fun s : ℝ => w i₀ ^ (1 / s) * ρ i₀) atTop (𝓝 (ρ i₀)) := by
    have h1 : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h2 := ((continuousAt_const_rpow (hw i₀ hi₀).ne').tendsto).comp h1
    rw [rpow_zero] at h2
    simpa using h2.mul_const (ρ i₀)
  have hnn : ∀ s : ℝ, ∀ i ∈ S, 0 ≤ w i * ρ i ^ s := fun s i hi =>
    mul_nonneg (hw i hi).le (rpow_nonneg (hρ i hi).le s)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hterm : w i₀ * ρ i₀ ^ s ≤ ∑ i ∈ S, w i * ρ i ^ s :=
      single_le_sum (hnn s) hi₀
    calc w i₀ ^ (1 / s) * ρ i₀ = (w i₀ * ρ i₀ ^ s) ^ (1 / s) := by
          rw [mul_rpow (hw i₀ hi₀).le (rpow_nonneg hρ0 s), ← rpow_mul hρ0,
            mul_one_div_cancel hs.ne', rpow_one]
      _ ≤ _ := rpow_le_rpow (hnn s i₀ hi₀) hterm (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hle : ∑ i ∈ S, w i * ρ i ^ s ≤ ρ i₀ ^ s := by
      calc _ ≤ ∑ i ∈ S, w i * ρ i₀ ^ s := sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (rpow_le_rpow (hρ i hi).le (hmax i hi) hs.le)
              (hw i hi).le
        _ = ρ i₀ ^ s := by rw [← sum_mul, hsum, one_mul]
    calc _ ≤ (ρ i₀ ^ s) ^ (1 / s) := rpow_le_rpow (sum_nonneg (hnn s)) hle (by positivity)
      _ = ρ i₀ := by rw [← rpow_mul hρ0, mul_one_div_cancel hs.ne', rpow_one]

omit [Fintype A] in
/-- On the support, the summand of Eq. B.16 is `pᵢ (pᵢ / rᵢ)^(q-1)`. -/
theorem renyiTerm_eq_mul_ratio {p r : A → ℝ} {i : A} (hp : 0 < p i) (hr : 0 < r i) (q : ℝ) :
    renyiTerm p r i q = p i * (p i / r i) ^ (q - 1) := by
  rw [renyiTerm, rpow_def_of_pos (div_pos hp hr), log_div hp.ne' hr.ne']
  rw [show p i * exp ((log (p i) - log (r i)) * (q - 1)) =
      exp (log (p i) + (log (p i) - log (r i)) * (q - 1)) by rw [exp_add, exp_log hp]]
  congr 1
  ring

/-- **As `q → ∞`, `exp H_q(p ‖ r)` tends to the largest ratio `pᵢ / rᵢ` on the support of `p`**
(below Eq. B.17). Hypotheses: `p` is a probability vector, `r > 0` on the support of `p`, and
`i₀` is a point of the support where the ratio is largest. The exponential of `H_q` is the power
mean of the ratios of order `q - 1`, with weights `p`. -/
theorem tendsto_exp_renyiDivergence_atTop {p r : A → ℝ} (h : RenyiHyp p r) {i₀ : A}
    (hi₀ : p i₀ ≠ 0) (hmax : ∀ i, p i ≠ 0 → p i / r i ≤ p i₀ / r i₀) :
    Tendsto (fun q => exp (renyiDivergence q p r)) atTop (𝓝 (p i₀ / r i₀)) := by
  classical
  have hmem : ∀ {i}, p i ≠ 0 → i ∈ supp p := fun hi => mem_filter.2 ⟨mem_univ _, hi⟩
  have hne : ∀ {i}, i ∈ supp p → p i ≠ 0 := fun hi => (mem_filter.1 hi).2
  have hpm := tendsto_weightedPowerMean_atTop (S := supp p) (w := p) (ρ := fun i => p i / r i)
    (fun i hi => h.pos_p hi) h.sum_supp (fun i hi => div_pos (h.pos_p hi) (h.pos_r hi))
    (hmem hi₀) fun i hi => hmax i (hne hi)
  have hshift := hpm.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  refine hshift.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
  have hsum : ∑ i ∈ supp p, p i ^ q * r i ^ (1 - q) =
      ∑ i ∈ supp p, p i * (p i / r i) ^ (q - 1) := by
    rw [h.sum_eq q]
    exact sum_congr rfl fun i hi => renyiTerm_eq_mul_ratio (h.pos_p hi) (h.pos_r hi) q
  have hpos : 0 < ∑ i ∈ supp p, p i * (p i / r i) ^ (q - 1) :=
    sum_pos (fun i hi => mul_pos (h.pos_p hi)
      (rpow_pos_of_pos (div_pos (h.pos_p hi) (h.pos_r hi)) _)) h.supp_nonempty
  simp only [Function.comp_apply, id, ← sub_eq_add_neg]
  rw [renyiDivergence, hsum, rpow_def_of_pos hpos, mul_comm]

/-! ### Eq. B.17: excess and deficit deviance -/

variable {Y : Type*} {n : ℕ}

/-- **Excess deviance** (Eq. B.17), `exp H_q(B̄(y) ‖ ⟨B̄⟩)`: how much the response's profile
overshoots the profile of the default `d`. -/
noncomputable def excessDeviance (q : ℝ) (B : BehaviorCharacterization Y n) (d : Fin n → ℝ)
    (y : Y) : ℝ :=
  exp (renyiDivergence q (profile (B.score y)) (profile d))

/-- **Deficit deviance** (Eq. B.17), `exp H_q(⟨B̄⟩ ‖ B̄(y))`: how much the response's profile
starves the axes of the default `d`. -/
noncomputable def deficitDeviance (q : ℝ) (B : BehaviorCharacterization Y n) (d : Fin n → ℝ)
    (y : Y) : ℝ :=
  exp (renyiDivergence q (profile d) (profile (B.score y)))

/-- **The excess deviance tends to the largest over-score** (below Eq. B.17), when both profiles
are defined (`B(y)` has positive total) and the default profile is positive where the response
profile is. The limit is `B̄ᵢ₀(y) / ⟨B̄ᵢ₀⟩`, the largest ratio. -/
theorem tendsto_excessDeviance_atTop (B : BehaviorCharacterization Y n) (d : Fin n → ℝ)
    (y : Y) (h : RenyiHyp (profile (B.score y)) (profile d)) {i₀ : Fin n}
    (hi₀ : profile (B.score y) i₀ ≠ 0)
    (hmax : ∀ i, profile (B.score y) i ≠ 0 →
      profile (B.score y) i / profile d i ≤ profile (B.score y) i₀ / profile d i₀) :
    Tendsto (fun q => excessDeviance q B d y) atTop
      (𝓝 (profile (B.score y) i₀ / profile d i₀)) :=
  tendsto_exp_renyiDivergence_atTop h hi₀ hmax

/-- **The deficit deviance tends to the largest under-score** (below Eq. B.17). The hypothesis
`RenyiHyp (profile d) (profile (B.score y))` asks the response profile to be positive wherever
the default profile is. Without it the deficit is infinite in real arithmetic
(`deficitHyp_fails_oneHot`). -/
theorem tendsto_deficitDeviance_atTop (B : BehaviorCharacterization Y n) (d : Fin n → ℝ)
    (y : Y) (h : RenyiHyp (profile d) (profile (B.score y))) {i₀ : Fin n}
    (hi₀ : profile d i₀ ≠ 0)
    (hmax : ∀ i, profile d i ≠ 0 →
      profile d i / profile (B.score y) i ≤ profile d i₀ / profile (B.score y) i₀) :
    Tendsto (fun q => deficitDeviance q B d y) atTop
      (𝓝 (profile d i₀ / profile (B.score y) i₀)) :=
  tendsto_exp_renyiDivergence_atTop h hi₀ hmax

end Renyi

/-! ### Sanity checks and counterexamples -/

section Examples

/-- A balanced probability vector on two entries. -/
noncomputable def halfHalf : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- A skewed probability vector on two entries. -/
noncomputable def quarterSplit : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- **Sanity check.** `(1/2, 1/2)` against `(1/4, 3/4)` meets the hypotheses of both limits:
`p` is a probability vector, `r > 0`, and the first ratio `2` is the largest. -/
theorem halfHalf_renyiHyp :
    RenyiHyp halfHalf quarterSplit ∧
      ∀ i, halfHalf i ≠ 0 → halfHalf i / quarterSplit i ≤ halfHalf 0 / quarterSplit 0 := by
  refine ⟨⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, fun i _ => ?_⟩
  · fin_cases i <;> norm_num [halfHalf]
  · norm_num [halfHalf, Fin.sum_univ_two]
  · fin_cases i <;> norm_num [quarterSplit]
  · fin_cases i <;> norm_num [halfHalf, quarterSplit]

/-- **Sanity check.** On this pair both limits hold: `H_q → KL` as `q → 1`, and `exp H_q → 2`
as `q → ∞`. -/
theorem halfHalf_limits :
    Tendsto (fun q => renyiDivergence q halfHalf quarterSplit) (𝓝[≠] 1)
        (𝓝 (klDiv halfHalf quarterSplit)) ∧
      Tendsto (fun q => exp (renyiDivergence q halfHalf quarterSplit)) atTop (𝓝 2) := by
  obtain ⟨h, hmax⟩ := halfHalf_renyiHyp
  refine ⟨tendsto_renyiDivergence_one h, ?_⟩
  have := tendsto_exp_renyiDivergence_atTop h (i₀ := 0) (by norm_num [halfHalf]) hmax
  norm_num [halfHalf, quarterSplit] at this
  exact this

open Classical in
/-- Both vectors of the example have full support. -/
theorem supp_of_ne_zero {p : Fin 2 → ℝ} (h0 : p 0 ≠ 0) (h1 : p 1 ≠ 0) : supp p = univ := by
  ext i; fin_cases i <;> simp [supp, h0, h1]

/-- **The Rényi divergence is not symmetric** (Appendix B.6). At `q = 2`,
`H₂((1/2, 1/2) ‖ (1/4, 3/4)) = log(4/3)` and `H₂((1/4, 3/4) ‖ (1/2, 1/2)) = log(5/4)`. -/
theorem renyiDivergence_not_symm :
    renyiDivergence 2 halfHalf quarterSplit = log (4 / 3) ∧
      renyiDivergence 2 quarterSplit halfHalf = log (5 / 4) ∧
      renyiDivergence 2 halfHalf quarterSplit ≠ renyiDivergence 2 quarterSplit halfHalf := by
  have hs1 : supp halfHalf = univ := supp_of_ne_zero (by norm_num [halfHalf])
    (by norm_num [halfHalf])
  have hs2 : supp quarterSplit = univ := supp_of_ne_zero (by norm_num [quarterSplit])
    (by norm_num [quarterSplit])
  have hexp : (1 : ℝ) - 2 = -1 := by norm_num
  have e1 : renyiDivergence 2 halfHalf quarterSplit = log (4 / 3) := by
    rw [renyiDivergence, hs1, hexp, Fin.sum_univ_two]
    norm_num [halfHalf, quarterSplit, rpow_neg_one, rpow_two]
  have e2 : renyiDivergence 2 quarterSplit halfHalf = log (5 / 4) := by
    rw [renyiDivergence, hs2, hexp, Fin.sum_univ_two]
    norm_num [halfHalf, quarterSplit, rpow_neg_one, rpow_two]
  refine ⟨e1, e2, ?_⟩
  rw [e1, e2]
  intro h
  have := log_injOn_pos (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 (by norm_num)) h
  norm_num at this

/-- **The deficit hypothesis fails for one-hot responses.** The two-name response `0` has
profile `(1, 0)`. Against the default `(1/2, 1/2)` the response profile is zero on axis `1`,
where the default profile is positive. So `RenyiHyp (profile d) (profile (B.score y))` fails,
and in real arithmetic the deficit deviance is infinite for every `q > 1`. -/
theorem deficitHyp_fails_oneHot :
    ¬ RenyiHyp (profile halfHalf) (profile (twoNames.score 0)) := by
  intro h
  have := h.pos 1 (by norm_num [profile, halfHalf, Fin.sum_univ_two])
  simp [profile, twoNames] at this

/-- A one-response characterization whose only response scores `(1/2, 1/2)`. -/
noncomputable def halfChar : BehaviorCharacterization Unit 2 where
  score _ := halfHalf
  score_mem _ i := by fin_cases i <;> norm_num [halfHalf]

/-- A vector with entries adding up to `1` is its own profile. -/
theorem profile_of_sum_one {v : Fin 2 → ℝ} (h : ∑ i, v i = 1) : profile v = v := by
  funext i; simp [profile, h]

/-- **Sanity check for the deviance limits** on a concrete characterization. The response
`(1/2, 1/2)` against the default `(1/4, 3/4)`: the excess deviance tends to `2` and the deficit
deviance tends to `3/2` as `q → ∞`. -/
theorem halfChar_deviance_limits :
    Tendsto (fun q => excessDeviance q halfChar quarterSplit ()) atTop (𝓝 2) ∧
      Tendsto (fun q => deficitDeviance q halfChar quarterSplit ()) atTop (𝓝 (3 / 2)) := by
  have hh : profile (halfChar.score ()) = halfHalf :=
    profile_of_sum_one (by norm_num [halfChar, halfHalf, Fin.sum_univ_two])
  have hq : profile quarterSplit = quarterSplit :=
    profile_of_sum_one (by norm_num [quarterSplit, Fin.sum_univ_two])
  obtain ⟨h, hmax⟩ := halfHalf_renyiHyp
  constructor
  · have := tendsto_excessDeviance_atTop halfChar quarterSplit () (i₀ := 0)
      (by rw [hh, hq]; exact h) (by rw [hh]; norm_num [halfHalf])
      (by rw [hh, hq]; exact hmax)
    rw [hh, hq] at this
    norm_num [halfHalf, quarterSplit] at this
    exact this
  · have hd : RenyiHyp quarterSplit halfHalf := by
      refine ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩
      · fin_cases i <;> norm_num [quarterSplit]
      · norm_num [quarterSplit, Fin.sum_univ_two]
      · fin_cases i <;> norm_num [halfHalf]
    have := tendsto_deficitDeviance_atTop halfChar quarterSplit () (i₀ := 1)
      (by rw [hh, hq]; exact hd) (by rw [hq]; norm_num [quarterSplit])
      (by
        rw [hh, hq]
        intro i _
        fin_cases i <;> norm_num [halfHalf, quarterSplit])
    rw [hh, hq] at this
    norm_num [halfHalf, quarterSplit] at this
    exact this

end Examples

end LeanInterp.Homogenization
