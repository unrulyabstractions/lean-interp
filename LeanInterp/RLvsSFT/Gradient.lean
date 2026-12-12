import LeanInterp.RLvsSFT.Representation
import LeanInterp.RLvsSFT.SFT

/-!
# Gradients on the representation: when RL and SFT stop moving it

The model maps an input to a vector `φ ∈ ℝ^d`, called the **representation** ("repr" in names).
Each output `y` has a fixed vector `w_y = W y`, its **readout** (`RLvsSFT.Representation`). The
**logit** of `y` is `⟨w_y, φ⟩`, and the model's law `π` is the softmax of the logits. In code `π`
is the argument `p`. If `φ` moves along a direction `v`, the logit of `y` changes at rate
`g_v(y) = ⟨w_y, v⟩`. We compute the two training signals along `v`. We write
`Cov_π(f, g) = E_π[f g] − E_π[f] E_π[g]`.

**RL.** REINFORCE estimates the gradient of the expected reward from one sampled output `y` as
`(A(y) − b) ∇ ln π(y)`. Here `A` is the reward of the output, and the constant `b` is the
**baseline**; `A − b` is the advantage. The mean estimate in direction `v` is
`E_π[(A − b)(g_v − E_π g_v)] = Cov_π(A, g_v)`, whatever `b` (`reinforceGradient_eq_cov`). It is
the true derivative (`hasDerivAt_reprReturn`). It vanishes when `A` is constant on the support of
`π` (`reinforceGradient_eq_zero_of_const`). So a constant reward drives no representation change
(`reprReturn_deriv_eq_zero`).

**SFT.** Supervised fine-tuning minimizes the **cross-entropy** `CE(Q, π) = −∑_y Q(y) ln π(y)`
against a data law `Q`. Its derivative in direction `v` is
`E_π[g_v] − E_Q[g_v]` (`hasDerivAt_reprCrossEntropy`). It vanishes in every direction exactly when
the readout means agree, `∑ π(y) w_y = ∑ Q(y) w_y` (`sftGradient_eq_zero_iff`). The readouts are
**affinely independent** when no nonzero weights `c_y` summing to `0` give `∑ c_y w_y = 0`; three
readouts on one line fail this. With affinely independent readouts the gradient vanishes only at
`π = Q` (`sftGradient_eq_zero_iff_eq`). Without that
hypothesis SFT can stall at `π ≠ Q` (`sft_stalls`).

A deeper network computes `φ = φ_ψ(x)` from parameters `ψ`. By the chain rule its parameter
gradient is the Jacobian transpose applied to the representation gradient, so it vanishes with it.
We prove the statements for the representation itself.

## Main declarations

* `logitsOf_line`, `hasDerivAt_reprReturn`: the RL derivative along a representation direction.
* `reinforceGradient`, `reinforceGradient_eq_cov`, `reinforceGradient_eq_zero_of_const`.
* `reprReturn_deriv_eq_zero`: a constant reward moves no representation.
* `hasDerivAt_reprCrossEntropy`, `sftGradient_eq_zero_iff`, `sftGradient_eq_zero_iff_eq`.
* `sft_stalls`: **counterexample** without affine independence.
-/

namespace LeanInterp.RLvsSFT

open Finset Real Matrix LeanInterp LeanInterp.RLForLLM

variable {Y : Type*} [Fintype Y] {d : ℕ}

omit [Fintype Y] in
/-- Moving the representation along `v` moves the logits along `g_v = ⟨w_·, v⟩`. -/
theorem logitsOf_line (W : Y → Fin d → ℝ) (φ v : Fin d → ℝ) (s : ℝ) :
    logitsOf W (φ + s • v) = logitsOf W φ + s • logitsOf W v := by
  funext y
  simp only [logitsOf, dotProduct_add, dotProduct_smul, Pi.add_apply, Pi.smul_apply]

/-! ### RL -/

/-- **The mean REINFORCE estimate** of the gradient along a direction with logit change `g`:
`E_π[(A − b)(g − E_π g)]`, for a law `π`, an advantage `A` and a constant baseline `b`. The factor
`g(y) − E_π g` is the derivative of `ln π(y)` (`RLForLLM.softmaxScore`). -/
def reinforceGradient (p A : Y → ℝ) (b : ℝ) (g : Y → ℝ) : ℝ :=
  ∑ y, p y * ((A y - b) * (g y - ∑ z, p z * g z))

/-- **The REINFORCE gradient is a covariance**: `E_π[(A − b)(g − E_π g)] = Cov_π(A, g)`, for every
baseline `b`. -/
theorem reinforceGradient_eq_cov {p : Y → ℝ} (hp : IsProbabilityVector p) (A : Y → ℝ) (b : ℝ)
    (g : Y → ℝ) :
    reinforceGradient p A b g = ∑ y, p y * (A y * g y) - (∑ y, p y * A y) * ∑ y, p y * g y := by
  have term : ∀ y, p y * ((A y - b) * (g y - ∑ z, p z * g z)) =
      p y * (A y * g y) - (∑ z, p z * g z) * (p y * A y) - b * (p y * g y) +
        (b * ∑ z, p z * g z) * p y := fun y => by ring
  rw [reinforceGradient, sum_congr rfl fun y _ => term y, sum_add_distrib, sum_sub_distrib,
    sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hp.2]
  ring

/-- **A constant advantage gives no gradient.** If `A = c` on the support of `π`, the mean
REINFORCE estimate vanishes in every direction and for every baseline. -/
theorem reinforceGradient_eq_zero_of_const {p A : Y → ℝ} (hp : IsProbabilityVector p) {c : ℝ}
    (hA : ∀ y, p y ≠ 0 → A y = c) (b : ℝ) (g : Y → ℝ) : reinforceGradient p A b g = 0 := by
  have hcongr : ∀ f : Y → ℝ, ∑ y, p y * (A y * f y) = c * ∑ y, p y * f y := fun f => by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : p y = 0
    · simp [hy]
    · rw [hA y hy]; ring
  have hmean : ∑ y, p y * A y = c := by
    have := hcongr fun _ => 1
    simpa [hp.2] using this
  rw [reinforceGradient_eq_cov hp, hcongr g, hmean, sub_self]

variable [Nonempty Y]

/-- **The RL derivative along a representation direction** is the mean REINFORCE estimate. At the
softmax policy `π = softmax ⟨w_y, φ⟩`, the expected reward `E_π[A]` has derivative
`reinforceGradient π A b g_v` along `φ + s v`, for every baseline `b`. -/
theorem hasDerivAt_reprReturn (A : Y → ℝ) (W : Y → Fin d → ℝ) (φ v : Fin d → ℝ) (b : ℝ) :
    HasDerivAt (fun s : ℝ => softmaxReturn A (logitsOf W (φ + s • v)))
      (reinforceGradient (softmaxPolicy (logitsOf W φ)) A b (logitsOf W v)) 0 := by
  have h := hasDerivAt_softmaxReturn A (logitsOf W φ) (logitsOf W v) 0
  simp only [zero_smul, add_zero] at h
  rw [← softmax_baseline A (logitsOf W φ) (logitsOf W v) b] at h
  simp only [logitsOf_line]
  exact h

/-- **A constant reward moves no representation.** If the reward takes the same value at every
output, the expected reward has derivative `0` along every direction of the representation. -/
theorem reprReturn_deriv_eq_zero {A : Y → ℝ} {c : ℝ} (hA : ∀ y, A y = c) (W : Y → Fin d → ℝ)
    (φ v : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => softmaxReturn A (logitsOf W (φ + s • v))) 0 0 := by
  have h := hasDerivAt_reprReturn A W φ v 0
  rwa [reinforceGradient_eq_zero_of_const (softmaxPolicy_isProbabilityVector _)
    (fun y _ => hA y)] at h

/-! ### SFT -/

/-- The log of a softmax probability is the logit minus the log normalizer. -/
theorem log_softmaxPolicy (θ : Y → ℝ) (y : Y) :
    log (softmaxPolicy θ y) = θ y - log (∑ k, exp (θ k)) := by
  rw [softmaxPolicy, log_div (exp_pos _).ne' (softmax_denominator_pos θ).ne', log_exp]

/-- The cross-entropy of a softmax policy: `CE(Q, softmax θ) = ln ∑ exp θ − E_Q θ`. -/
theorem crossEntropy_softmax {Q : Y → ℝ} (hQ : IsProbabilityVector Q) (θ : Y → ℝ) :
    crossEntropy Q (softmaxPolicy θ) = log (∑ k, exp (θ k)) - ∑ y, Q y * θ y := by
  simp only [crossEntropy, log_softmaxPolicy, mul_sub, sum_sub_distrib, ← sum_mul, hQ.2, one_mul]
  ring

/-- **The SFT derivative along a representation direction** is `E_π[g_v] − E_Q[g_v]`, with
`π = softmax ⟨w_y, φ⟩` and `g_v(y) = ⟨w_y, v⟩`. -/
theorem hasDerivAt_reprCrossEntropy {Q : Y → ℝ} (hQ : IsProbabilityVector Q)
    (W : Y → Fin d → ℝ) (φ v : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => crossEntropy Q (softmaxPolicy (logitsOf W (φ + s • v))))
      (∑ y, softmaxPolicy (logitsOf W φ) y * logitsOf W v y - ∑ y, Q y * logitsOf W v y) 0 := by
  set θ := logitsOf W φ
  set g := logitsOf W v
  have hfun : (fun s : ℝ => crossEntropy Q (softmaxPolicy (logitsOf W (φ + s • v)))) =
      fun s => log (∑ k, exp (θ k + s * g k)) - ∑ y, Q y * (θ y + s * g y) := by
    funext s
    rw [logitsOf_line, crossEntropy_softmax hQ]
    rfl
  have hD : HasDerivAt (fun s : ℝ => ∑ k, exp (θ k + s * g k)) (∑ k, exp (θ k + 0 * g k) * g k) 0 :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_exp_line (θ k) (g k) 0
  have hpos : 0 < ∑ k, exp (θ k + 0 * g k) := by
    simpa using softmax_denominator_pos θ
  have hlin : HasDerivAt (fun s : ℝ => ∑ y, Q y * (θ y + s * g y)) (∑ y, Q y * g y) 0 := by
    refine HasDerivAt.fun_sum fun y _ => ?_
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (g y)).const_add (θ y)).const_mul (Q y)
  rw [hfun]
  convert (hD.log hpos.ne').sub hlin using 2
  simp only [zero_mul, add_zero, softmaxPolicy, div_mul_eq_mul_div, ← sum_div]

omit [Nonempty Y] in
/-- The readout mean `∑ p(y) w_y` against `v` is the mean of `g_v`. -/
theorem sum_mul_logitsOf (p : Y → ℝ) (W : Y → Fin d → ℝ) (v : Fin d → ℝ) :
    ∑ y, p y * logitsOf W v y = (∑ y, p y • W y) ⬝ᵥ v := by
  simp only [logitsOf, sum_dotProduct, smul_dotProduct, smul_eq_mul]

omit [Nonempty Y] in
/-- **The SFT gradient vanishes exactly at matching readout means.** The difference of the means
of `g_v` under `π` and `Q` is zero for every direction `v` exactly when
`∑ π(y) w_y = ∑ Q(y) w_y`. -/
theorem sftGradient_eq_zero_iff (p Q : Y → ℝ) (W : Y → Fin d → ℝ) :
    (∀ v, ∑ y, p y * logitsOf W v y - ∑ y, Q y * logitsOf W v y = 0) ↔
      ∑ y, p y • W y = ∑ y, Q y • W y := by
  simp only [sum_mul_logitsOf, ← sub_dotProduct]
  constructor
  · intro h
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (h _))
  · intro h v
    rw [h, sub_self, zero_dotProduct]

omit [Nonempty Y] in
/-- **With affinely independent readouts, the SFT gradient vanishes only at `π = Q`.** -/
theorem sftGradient_eq_zero_iff_eq {p Q : Y → ℝ} (hp : IsProbabilityVector p)
    (hQ : IsProbabilityVector Q) {W : Y → Fin d → ℝ} (hW : AffinelyIndependent' W) :
    (∀ v, ∑ y, p y * logitsOf W v y - ∑ y, Q y * logitsOf W v y = 0) ↔ p = Q := by
  rw [sftGradient_eq_zero_iff]
  constructor
  · intro h
    have hc := hW (fun y => p y - Q y) (by rw [sum_sub_distrib, hp.2, hQ.2, sub_self])
      (by simp only [sub_smul, sum_sub_distrib, h, sub_self])
    funext y
    exact sub_eq_zero.1 (congrFun hc y)
  · rintro rfl
    rfl

/-- Readout values `0, 1, 2` on a line: three outputs, one feature. They are not affinely
independent. -/
def lineReadout : Fin 3 → Fin 1 → ℝ := ![![0], ![1], ![2]]

/-- The data law `(1/4, 1/2, 1/4)`. Its readout mean is `1`, like that of the uniform law. -/
noncomputable def quarterHalfQuarter : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]

/-- **Counterexample: SFT can stall away from the data law.** With the collinear readout
`w = (0, 1, 2)` and the representation `φ = 0`, the model is uniform. The data law
`(1/4, 1/2, 1/4)` differs from it, has full support, and has the same readout mean `1`. So the
cross-entropy has derivative `0` along every direction of the representation. -/
theorem sft_stalls :
    softmaxPolicy (logitsOf lineReadout 0) ≠ quarterHalfQuarter ∧
    (∀ y, 0 < quarterHalfQuarter y) ∧
    ∀ v, HasDerivAt
      (fun s : ℝ =>
        crossEntropy quarterHalfQuarter (softmaxPolicy (logitsOf lineReadout (0 + s • v))))
      0 0 := by
  have hQ : IsProbabilityVector quarterHalfQuarter :=
    ⟨fun y => by fin_cases y <;> norm_num [quarterHalfQuarter], by
      simp only [quarterHalfQuarter, Fin.sum_univ_three]; norm_num⟩
  have hunif : softmaxPolicy (logitsOf lineReadout 0) = fun _ => 1 / 3 := by
    funext y
    simp [softmaxPolicy, logitsOf]
  refine ⟨fun h => ?_, fun y => by fin_cases y <;> norm_num [quarterHalfQuarter], fun v => ?_⟩
  · have := congrFun h 0
    rw [hunif] at this
    norm_num [quarterHalfQuarter] at this
  · have h := hasDerivAt_reprCrossEntropy hQ lineReadout 0 v
    have hzero : ∑ y, softmaxPolicy (logitsOf lineReadout 0) y * logitsOf lineReadout v y -
        ∑ y, quarterHalfQuarter y * logitsOf lineReadout v y = 0 := by
      rw [hunif]
      simp only [logitsOf, lineReadout, quarterHalfQuarter, Fin.sum_univ_three, dotProduct,
        Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      ring
    rwa [hzero] at h

/-- **Sanity check: the RL gradient is nonzero for a nonconstant reward.** With the line readout,
`φ = 0` and the reward `A = (0, 0, 1)`, the derivative along `v = 1` is `Cov(A, g) = 1/3`, so a
reward the model does not already satisfy moves the representation. -/
theorem reinforce_sanity :
    reinforceGradient (softmaxPolicy (logitsOf lineReadout 0)) ![0, 0, 1] 0
      (logitsOf lineReadout ![1]) = 1 / 3 := by
  have hunif : softmaxPolicy (logitsOf lineReadout 0) = fun _ => 1 / 3 := by
    funext y
    simp [softmaxPolicy, logitsOf]
  rw [hunif]
  simp only [reinforceGradient, logitsOf, lineReadout, Fin.sum_univ_three, dotProduct,
    Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  norm_num

end LeanInterp.RLvsSFT
