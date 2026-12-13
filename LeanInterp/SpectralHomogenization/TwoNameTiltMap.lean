import LeanInterp.BehaviorDynamics.XenoTwoNames

/-!
# The iterated two-name tilt is the map `l ↦ l - β tanh(l/2)`

Take two names and the one-hot name axes. A model is `q = (q₀, q₁)`, and we read it through its
**log-odds** `l = ln(q₀/q₁)`. The default behavior is `q` itself, and the share gap is
`q₀ - q₁ = tanh(l/2)`.

The paper's trajectory tilt reweights each name by `exp(β ∂)`, where `∂` is the local deviance
from the model's own default (Eqs. A.7 and A.8). On two names `∂(y₀) = q₁` and `∂(y₁) = q₀`. So one
tilt adds `β (q₁ - q₀)` to the log-odds, and one round is the map

  `f_β(l) = l - β tanh(l/2)`   (`tilt_twoNames_logOdds_eq`).

Positive `β` is the xeno sign: it rewards the rarer name. Negative `β` is the normative sign.

* **Balance.** `l = 0` is fixed, with multiplier `1 - β/2` (`hasDerivAt_twoNameTiltMap_zero`).
* **Moderate xeno strength, `0 < β < 4`.** Every round shrinks `|l|`, and the log-odds tend to `0`
  from every start (`abs_twoNameTiltMap_lt`, `tendsto_twoNameTiltMap_zero`). The model returns to
  balance.
* **Strong xeno strength, `β > 4`.** Balance repels. There is exactly one `l* > 0` with
  `f_β(l*) = -l*`, so `±l*` is a period-two orbit (`exists_twoNameTilt_periodTwo`,
  `twoNameTilt_periodTwo_unique`). Uniqueness is among symmetric orbits only. That a model
  flips between two peaked states is conditional: it needs the open global attraction
  `TwoNameTiltGlobalAttraction`. A few starts land exactly on balance and stay there
  (`exists_twoNameTilt_orbit_to_balance`).

The normative sign is in `TwoNameTiltNormative.lean`.

## Main declarations

* `twoNameTiltMap`, `tilt_twoNames_logOdds_eq`, `xenoRefit_iterate_logOdds`.
* `hasDerivAt_twoNameTiltMap_zero`: the multiplier `1 - β/2`.
* `abs_twoNameTiltMap_lt`, `tendsto_twoNameTiltMap_zero`: target S10(b).
* `exists_twoNameTilt_periodTwo`, `twoNameTilt_periodTwo_unique`: target S10(c), without the
  global attraction, which is the open `TwoNameTiltGlobalAttraction`.
* `exists_twoNameTilt_orbit_to_balance`, `not_twoNameTilt_attraction_of_ne_zero`: some nonzero
  starts land on balance, so attraction from every nonzero start fails.
* `twoNameTiltMap_three_ten_pos`: the sign need not alternate from every start when
  `2 < β < 4`.
-/

namespace LeanInterp.SpectralHomogenization

open Finset Real Filter Topology Set LeanInterp LeanInterp.Homogenization
  LeanInterp.BehaviorDynamics LeanInterp.Bridges

/-! ### Facts about `tanh` -/

/-- `tanh x = (e^{2x} - 1) / (e^{2x} + 1)`. -/
theorem tanh_eq_exp_two_mul (x : ℝ) : tanh x = (exp (2 * x) - 1) / (exp (2 * x) + 1) := by
  have hx : exp (2 * x) = exp x * exp x := by rw [← exp_add]; ring_nf
  have hinv : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  rw [tanh_eq, hx]
  have hpos : 0 < exp x := exp_pos x
  field_simp
  rw [← hinv]
  ring

/-- `tanh(l/2) = (e^l - 1) / (e^l + 1)`. -/
theorem tanh_half_eq (l : ℝ) : tanh (l / 2) = (exp l - 1) / (exp l + 1) := by
  rw [tanh_eq_exp_two_mul]
  ring_nf

/-- `tanh` is positive on the positive reals. -/
theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_exp_two_mul]
  have : 1 < exp (2 * x) := one_lt_exp_iff.2 (by linarith)
  exact div_pos (by linarith) (by linarith)

/-- The derivative of `tanh` is `1 / cosh²`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have heq : (sinh / cosh : ℝ → ℝ) = tanh := funext fun y => (tanh_eq_sinh_div_cosh y).symm
  rw [heq] at h
  convert h using 1
  rw [← cosh_sq_sub_sinh_sq x]
  ring

/-- `tanh` is continuous. -/
theorem continuous_tanh : Continuous tanh :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh x).continuousAt

/-- **`tanh x < x` for `x > 0`.** The gap `x - tanh x` starts at `0` and has derivative
`1 - 1/cosh² x > 0`. -/
theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : tanh x < x := by
  have hderiv : ∀ y, HasDerivAt (fun y => y - tanh y) (1 - 1 / cosh y ^ 2) y :=
    fun y => (hasDerivAt_id y).sub (hasDerivAt_tanh y)
  have hmono : StrictMonoOn (fun y => y - tanh y) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hderiv y).deriv, sub_pos, div_lt_one (by positivity)]
    have h1 : 1 < cosh y := one_lt_cosh.2 (ne_of_gt hy)
    nlinarith
  have := hmono (mem_Ici.2 le_rfl) (le_of_lt hx) hx
  simp only [tanh_zero, sub_zero] at this
  linarith

/-- **A lower bound**: `x / (1 + x) ≤ tanh x` for `x ≥ 0`, from `e^{2x} ≥ 1 + 2x`. -/
theorem div_one_add_le_tanh {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ tanh x := by
  rw [tanh_eq_exp_two_mul]
  have hE : 1 + 2 * x ≤ exp (2 * x) := by linarith [add_one_le_exp (2 * x)]
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

/-- **An upper bound on the gap to `1`**: `1 - tanh x ≤ 2 e^{-2x}`. -/
theorem one_sub_tanh_le (x : ℝ) : 1 - tanh x ≤ 2 * exp (-(2 * x)) := by
  rw [tanh_eq_exp_two_mul, exp_neg]
  have hE : 0 < exp (2 * x) := exp_pos _
  rw [one_sub_div (by positivity), div_le_iff₀ (by positivity)]
  field_simp
  linarith

/-- **`tanh x / x` is strictly decreasing on the positive reals.** Its derivative has the sign of
`x - sinh x cosh x = x - sinh(2x)/2`, which is negative for `x > 0`. -/
theorem strictAntiOn_tanh_div : StrictAntiOn (fun x => tanh x / x) (Ioi 0) := by
  have hderiv : ∀ x, x ≠ 0 → HasDerivAt (fun x => tanh x / x)
      ((1 / cosh x ^ 2 * x - tanh x * 1) / x ^ 2) x :=
    fun x hx => (hasDerivAt_tanh x).div (hasDerivAt_id x) hx
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hderiv x (ne_of_gt hx)).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  have hx0 : (0 : ℝ) < x := hx
  rw [(hderiv x (ne_of_gt hx0)).deriv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have hc : 0 < cosh x := cosh_pos x
  have hsinh : 2 * x < sinh (2 * x) := by
    have := sinh_sub_id_strictMono (show (0 : ℝ) < 2 * x by linarith)
    simp only [sinh_zero, sub_zero] at this
    linarith
  rw [sinh_two_mul] at hsinh
  rw [tanh_eq_sinh_div_cosh, mul_one, div_mul_eq_mul_div, one_mul, div_sub_div _ _
    (by positivity) hc.ne', div_neg_iff]
  right
  refine ⟨?_, by positivity⟩
  nlinarith

/-! ### The map and its link to the tilt -/

/-- **One round of the two-name tilt in log-odds**: `f_β(l) = l - β tanh(l/2)`. -/
noncomputable def twoNameTiltMap (β l : ℝ) : ℝ := l - β * tanh (l / 2)

/-- The map is odd: `f_β(-l) = -f_β(l)`. -/
theorem twoNameTiltMap_neg (β l : ℝ) : twoNameTiltMap β (-l) = -twoNameTiltMap β l := by
  simp only [twoNameTiltMap, neg_div, Real.tanh_neg]
  ring

/-- The map is continuous. -/
theorem continuous_twoNameTiltMap (β : ℝ) : Continuous (twoNameTiltMap β) :=
  continuous_id.sub (continuous_const.mul (continuous_tanh.comp (continuous_id.div_const 2)))

/-- **The share gap is `tanh` of half the log-odds**: for a model with positive shares,
`q₀ - q₁ = tanh(ln(q₀/q₁)/2)`. -/
theorem share_gap_eq_tanh {q : Fin 2 → ℝ} (hq : IsProbabilityVector q) (h0 : 0 < q 0)
    (h1 : 0 < q 1) : q 0 - q 1 = tanh (log (q 0 / q 1) / 2) := by
  have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  rw [tanh_half_eq, exp_log (div_pos h0 h1)]
  field_simp
  rw [hsum, mul_one]

/-- **One tilt is one step of the map** (target S10, the identity). Let `q` have positive shares,
and let `q'` be the paper's deviance tilt of `q` with strength `β` (`xenoRefit twoNames β`). Then
`ln(q'₀/q'₁) = f_β(ln(q₀/q₁))`. -/
theorem tilt_twoNames_logOdds_eq {q : Fin 2 → ℝ} (hq : IsProbabilityVector q) (h0 : 0 < q 0)
    (h1 : 0 < q 1) (β : ℝ) :
    log (xenoRefit twoNames β q 0 / xenoRefit twoNames β q 1) =
      twoNameTiltMap β (log (q 0 / q 1)) := by
  have hr0 : strayReward twoNames q 0 = q 1 := by
    rw [strayReward_twoNames hq]
    have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
    linarith
  have hr1 : strayReward twoNames q 1 = q 0 := by
    rw [strayReward_twoNames hq]
    have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
    linarith
  have hZ := tiltNorm_pos hq (strayReward twoNames q) β
  have hratio : xenoRefit twoNames β q 0 / xenoRefit twoNames β q 1 =
      q 0 / q 1 * exp (β * (q 1 - q 0)) := by
    rw [xenoRefit, tiltRefit, tilt_eq, tilt_eq, hr0, hr1, mul_sub, exp_sub]
    field_simp
  rw [hratio, log_mul (div_pos h0 h1).ne' (exp_pos _).ne', log_exp, twoNameTiltMap,
    ← share_gap_eq_tanh hq h0 h1]
  ring

/-- The tilt keeps both shares positive. -/
theorem xenoRefit_pos {q : Fin 2 → ℝ} (hq : IsProbabilityVector q) (β : ℝ) {i : Fin 2}
    (hi : 0 < q i) : 0 < xenoRefit twoNames β q i := by
  rw [xenoRefit, tiltRefit, tilt_eq]
  exact div_pos (mul_pos hi (exp_pos _)) (tiltNorm_pos hq _ β)

/-- **Iterated tilts are iterates of the map**: after `t` tilts the log-odds are `f_β^t(l₀)`. -/
theorem xenoRefit_iterate_logOdds {q : Fin 2 → ℝ} (hq : IsProbabilityVector q) (h0 : 0 < q 0)
    (h1 : 0 < q 1) (β : ℝ) (t : ℕ) :
    IsProbabilityVector ((xenoRefit twoNames β)^[t] q) ∧ 0 < (xenoRefit twoNames β)^[t] q 0 ∧
      0 < (xenoRefit twoNames β)^[t] q 1 ∧
      log ((xenoRefit twoNames β)^[t] q 0 / (xenoRefit twoNames β)^[t] q 1) =
        (twoNameTiltMap β)^[t] (log (q 0 / q 1)) := by
  induction t with
  | zero => exact ⟨hq, h0, h1, rfl⟩
  | succ t ih =>
    obtain ⟨hqt, h0t, h1t, hlt⟩ := ih
    simp only [Function.iterate_succ_apply']
    refine ⟨tilt_isProbabilityVector hqt _ β, xenoRefit_pos hqt β h0t, xenoRefit_pos hqt β h1t,
      ?_⟩
    rw [tilt_twoNames_logOdds_eq hqt h0t h1t, hlt]

/-! ### Balance and its multiplier -/

/-- Balance is fixed: `f_β(0) = 0`. -/
@[simp] theorem twoNameTiltMap_zero (β : ℝ) : twoNameTiltMap β 0 = 0 := by
  simp [twoNameTiltMap]

/-- **The multiplier at balance is `1 - β/2`** (target S10(a)). It vanishes at `β = 2`, where
balance is superattracting, and it is below `-1` for `β > 4`, where balance repels. -/
theorem hasDerivAt_twoNameTiltMap_zero (β : ℝ) :
    HasDerivAt (twoNameTiltMap β) (1 - β / 2) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).sub
    (((hasDerivAt_tanh _).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const 2)).const_mul β)
  convert h using 1
  · funext y
    simp [twoNameTiltMap]
  · simp [div_eq_mul_inv]

/-- For `β > 4` the multiplier at balance has size above `1`: balance repels. -/
theorem one_lt_abs_multiplier {β : ℝ} (hβ : 4 < β) : 1 < |1 - β / 2| := by
  rw [abs_of_neg (by linarith)]
  linarith

/-! ### Moderate xeno strength: return to balance -/

/-- **Every round shrinks the log-odds** for `0 < β < 4` (target S10(b)): `|f_β(l)| < |l|` for
`l ≠ 0`. With `0 < tanh(l/2) < l/2` for `l > 0`, `f_β(l)` lies strictly between
`l (1 - β/2) > -l` and `l`. -/
theorem abs_twoNameTiltMap_lt {β : ℝ} (hβ0 : 0 < β) (hβ4 : β < 4) {l : ℝ} (hl : l ≠ 0) :
    |twoNameTiltMap β l| < |l| := by
  have hpos : ∀ x : ℝ, 0 < x → |twoNameTiltMap β x| < x := fun x hx => by
    have ht0 := tanh_pos_of_pos (half_pos hx)
    have ht1 := tanh_lt_self (half_pos hx)
    rw [abs_lt, twoNameTiltMap]
    constructor <;> nlinarith
  rcases lt_or_gt_of_ne hl with hneg | hpos'
  · have := hpos (-l) (neg_pos.2 hneg)
    rwa [twoNameTiltMap_neg, abs_neg, ← abs_of_neg hneg] at this
  · rw [abs_of_pos hpos']
    exact hpos l hpos'

/-- The size after one round depends only on the size before: `|f_β(|l|)| = |f_β(l)|`. -/
theorem abs_twoNameTiltMap_abs (β l : ℝ) : |twoNameTiltMap β (|l|)| = |twoNameTiltMap β l| := by
  rcases le_or_gt 0 l with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, twoNameTiltMap_neg, abs_neg]

/-- **The log-odds return to balance from every start** for `0 < β < 4` (target S10(b)):
`f_β^t(l₀) → 0`. The sizes `|l_t|` decrease to a limit `L` with `|f_β(L)| = L`, which forces
`L = 0`. -/
theorem tendsto_twoNameTiltMap_zero {β : ℝ} (hβ0 : 0 < β) (hβ4 : β < 4) (l₀ : ℝ) :
    Tendsto (fun t => (twoNameTiltMap β)^[t] l₀) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun t => |(twoNameTiltMap β)^[t] l₀| with ha
  have hstep : ∀ t, a (t + 1) = |twoNameTiltMap β (a t)| := fun t => by
    simp only [ha, Function.iterate_succ_apply', abs_twoNameTiltMap_abs]
  have hle : ∀ x : ℝ, 0 ≤ x → |twoNameTiltMap β x| ≤ x := fun x hx => by
    rcases eq_or_lt_of_le hx with h | h
    · simp [← h]
    · simpa [abs_of_pos h] using (abs_twoNameTiltMap_lt hβ0 hβ4 h.ne').le
  have hanti : Antitone a := antitone_nat_of_succ_le fun t => by
    rw [hstep]
    exact hle _ (abs_nonneg _)
  have hbdd : BddBelow (range a) := ⟨0, by rintro _ ⟨t, rfl⟩; exact abs_nonneg _⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ t, a t
  have hL0 : 0 ≤ L := le_ciInf fun t => abs_nonneg _
  have hcont : Continuous fun x => |twoNameTiltMap β x| :=
    continuous_abs.comp (continuous_twoNameTiltMap β)
  have hfix : |twoNameTiltMap β L| = L := by
    have h1 : Tendsto (fun t => a (t + 1)) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
    have h2 := (hcont.tendsto L).comp hlim
    exact tendsto_nhds_unique (h2.congr fun t => (hstep t).symm) h1
  have hL : L = 0 := by
    by_contra h
    have := abs_twoNameTiltMap_lt hβ0 hβ4 h
    rw [abs_of_nonneg hL0, hfix] at this
    exact lt_irrefl _ this
  rw [hL] at hlim
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hlim

/-- **The sign need not alternate from every start.** For `2 < β < 4` the multiplier at balance
is negative, so iterates near balance alternate in sign. Far from balance they do not: at
`β = 3` and `l = 10`, `f_β(l) > 7 > 0`. -/
theorem twoNameTiltMap_three_ten_pos : 7 < twoNameTiltMap 3 10 := by
  have := tanh_lt_one (10 / 2)
  rw [twoNameTiltMap]
  linarith

/-! ### Strong xeno strength: a period-two orbit -/

/-- **A symmetric period-two orbit exists** for `β > 4` (target S10(c)): some `l* > 0` has
`f_β(l*) = -l*`, so `f_β` swaps `l*` and `-l*`. Equivalently `2 l* = β tanh(l*/2)`. -/
theorem exists_twoNameTilt_periodTwo {β : ℝ} (hβ : 4 < β) :
    ∃ l, 0 < l ∧ twoNameTiltMap β l = -l ∧ twoNameTiltMap β (-l) = l := by
  set h : ℝ → ℝ := fun l => β * tanh (l / 2) - 2 * l with h_def
  have hcont : Continuous h :=
    (continuous_const.mul (continuous_tanh.comp (continuous_id.div_const 2))).sub
      (continuous_const.mul continuous_id)
  set x := (β / 4 - 1) / 2 with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  have hlow : 0 < h (2 * x) := by
    have hb := div_one_add_le_tanh hx0.le
    simp only [h_def, mul_div_cancel_left₀ x (two_ne_zero' ℝ)]
    have hdiv : β * (x / (1 + x)) - 2 * (2 * x) > 0 := by
      rw [mul_div_assoc', gt_iff_lt, sub_pos, lt_div_iff₀ (by linarith)]
      nlinarith
    nlinarith
  have hhigh : h β < 0 := by
    have := tanh_lt_one (β / 2)
    simp only [h_def]
    nlinarith
  have h2x : 2 * x ≤ β := by rw [hx]; linarith
  obtain ⟨l, ⟨hl1, -⟩, hl⟩ :=
    intermediate_value_Icc' h2x hcont.continuousOn ⟨hhigh.le, hlow.le⟩
  have hl0 : 0 < l := by linarith
  have hfl : twoNameTiltMap β l = -l := by
    simp only [h_def] at hl
    rw [twoNameTiltMap]
    linarith
  exact ⟨l, hl0, hfl, by rw [twoNameTiltMap_neg, hfl, neg_neg]⟩

/-- **The symmetric period-two orbit is unique** (target S10(c)): two positive `a`, `b` with
`f_β(a) = -a` and `f_β(b) = -b` are equal. Both satisfy `tanh(x)/x = 4/β` at `x = l/2`, and
`tanh(x)/x` is strictly decreasing. This says nothing about period-two orbits `a ↦ b ↦ a` with
`b ≠ -a`, and nothing about which orbits attract. -/
theorem twoNameTilt_periodTwo_unique {β a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hfa : twoNameTiltMap β a = -a) (hfb : twoNameTiltMap β b = -b) : a = b := by
  have key : ∀ l, 0 < l → twoNameTiltMap β l = -l → β * (tanh (l / 2) / (l / 2)) = 4 := by
    intro l hl hfl
    rw [twoNameTiltMap] at hfl
    field_simp
    linarith
  have hinj := strictAntiOn_tanh_div.injOn
  have heq : tanh (a / 2) / (a / 2) = tanh (b / 2) / (b / 2) := by
    have hβ : β ≠ 0 := by
      intro h0
      have := key a ha hfa
      rw [h0, zero_mul] at this
      norm_num at this
    exact mul_left_cancel₀ hβ ((key a ha hfa).trans (key b hb hfb).symm)
  have := hinj (show a / 2 ∈ Ioi (0 : ℝ) from half_pos ha)
    (show b / 2 ∈ Ioi (0 : ℝ) from half_pos hb) heq
  linarith

/-- **Some nonzero starts land on balance** (target S10(c)). For `β > 2` there is an `l₁ > 0`
with `f_β(l₁) = 0`. It solves `l₁ = β tanh(l₁/2)`. One tilt takes the model at log-odds `l₁`
exactly to balance. -/
theorem exists_twoNameTiltMap_eq_zero {β : ℝ} (hβ : 2 < β) :
    ∃ l₁, 0 < l₁ ∧ twoNameTiltMap β l₁ = 0 := by
  set h : ℝ → ℝ := fun l => β * tanh (l / 2) - l with h_def
  have hcont : Continuous h :=
    (continuous_const.mul (continuous_tanh.comp (continuous_id.div_const 2))).sub continuous_id
  set x := (β / 2 - 1) / 2 with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  have hlow : 0 < h (2 * x) := by
    have hb := div_one_add_le_tanh hx0.le
    simp only [h_def, mul_div_cancel_left₀ x (two_ne_zero' ℝ)]
    have hdiv : β * (x / (1 + x)) - 2 * x > 0 := by
      rw [mul_div_assoc', gt_iff_lt, sub_pos, lt_div_iff₀ (by linarith)]
      nlinarith
    nlinarith
  have hhigh : h β < 0 := by
    have := tanh_lt_one (β / 2)
    simp only [h_def]
    nlinarith
  have h2x : 2 * x ≤ β := by rw [hx]; linarith
  obtain ⟨l, ⟨hl1, -⟩, hl⟩ :=
    intermediate_value_Icc' h2x hcont.continuousOn ⟨hhigh.le, hlow.le⟩
  refine ⟨l, by linarith, ?_⟩
  simp only [h_def] at hl
  rw [twoNameTiltMap]
  linarith

/-- **A start that lands on balance stays there** (target S10(c)). For `β > 2` there is a start
`l₁ > 0` whose orbit is `0` from the first round on. So `|f_β^t(l₁)|` tends to `0`, even when
balance repels (`β > 4`). Global attraction to `±l*` must therefore exclude such starts. -/
theorem exists_twoNameTilt_orbit_to_balance {β : ℝ} (hβ : 2 < β) :
    ∃ l₁, 0 < l₁ ∧ (∀ t, (twoNameTiltMap β)^[t + 1] l₁ = 0) ∧
      Tendsto (fun t => |(twoNameTiltMap β)^[t] l₁|) atTop (𝓝 0) := by
  obtain ⟨l₁, hl₁, hf⟩ := exists_twoNameTiltMap_eq_zero hβ
  have hzero : ∀ t, (twoNameTiltMap β)^[t + 1] l₁ = 0 := fun t => by
    induction t with
    | zero => simpa using hf
    | succ t ih => rw [Function.iterate_succ_apply', ih, twoNameTiltMap_zero]
  refine ⟨l₁, hl₁, hzero, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [hzero, abs_zero]
  exact tendsto_const_nhds

/-- **Attraction from every nonzero start fails** (target S10(c) as the design states it). The
design claims that for `β > 4` every `l₀ ≠ 0` has `|f_β^t(l₀)| → l*` for some `l* > 0` on the
period-two orbit. At `β = 5` the start of `exists_twoNameTilt_orbit_to_balance` is a
counterexample: its orbit sits at balance, and `l* > 0`. -/
theorem not_twoNameTilt_attraction_of_ne_zero :
    ¬ ∀ β : ℝ, 4 < β → ∀ l₀ : ℝ, l₀ ≠ 0 → ∃ l, 0 < l ∧ twoNameTiltMap β l = -l ∧
      Tendsto (fun t => |(twoNameTiltMap β)^[t] l₀|) atTop (𝓝 l) := by
  intro h
  obtain ⟨l₁, hl₁, -, h0⟩ := exists_twoNameTilt_orbit_to_balance (β := 5) (by norm_num)
  obtain ⟨l, hl, -, hT⟩ := h 5 (by norm_num) l₁ hl₁.ne'
  have := tendsto_nhds_unique hT h0
  linarith

/-- **Open: global attraction to the period-two orbit** (target S10(c), restated). For `β > 4`,
every start `l₀` whose orbit never reaches balance has `|f_β^t(l₀)| → l*`, where `l* > 0` solves
`2 l* = β tanh(l*/2)`. The orbit condition is needed: some nonzero starts land on balance and
stay there (`not_twoNameTilt_attraction_of_ne_zero`). Those starts form the backward orbit of
`0`, a countable set. We checked the restated claim numerically for `β` from `4.05` to `20`, on
random starts and on starts near a preimage of balance. The multiplier of the orbit tends to `1`
as `β` grows, so the attraction becomes slow for large `β`. -/
def TwoNameTiltGlobalAttraction : Prop :=
  ∀ β : ℝ, 4 < β → ∀ l₀ : ℝ, (∀ t, (twoNameTiltMap β)^[t] l₀ ≠ 0) →
    ∃ l, 0 < l ∧ twoNameTiltMap β l = -l ∧
      Tendsto (fun t => |(twoNameTiltMap β)^[t] l₀|) atTop (𝓝 l)

/-! ### Sanity check -/

/-- **Sanity check for the hypotheses**: the model `(3/4, 1/4)` has positive shares and is a
probability vector, so `tilt_twoNames_logOdds_eq` applies to it. The strengths `β = 3` and
`β = 5` meet `0 < β < 4` and `β > 4` respectively. -/
theorem twoNameTiltMap_hypotheses :
    IsProbabilityVector threeQuarterModel ∧ 0 < threeQuarterModel 0 ∧
      0 < threeQuarterModel 1 ∧ ((0 : ℝ) < 3 ∧ (3 : ℝ) < 4) ∧ (4 : ℝ) < 5 := by
  refine ⟨⟨fun i => ?_, ?_⟩, ?_, ?_, by norm_num, by norm_num⟩
  · fin_cases i <;> norm_num [threeQuarterModel]
  · norm_num [threeQuarterModel, Fin.sum_univ_two]
  · norm_num [threeQuarterModel]
  · norm_num [threeQuarterModel]

end LeanInterp.SpectralHomogenization
