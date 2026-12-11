import LeanInterp.Homogenization.Behavior

/-!
# Orientation and deviance (Rios-Sialer, Sections 4.2 and 4.3, Eqs. 8, 10, 11, 13)

The **orientation** of a response is its signed difference from the default behavior, axis by
axis (Eq. 10). The **deviance** is the dimension-normalized `ℓ2` norm of the orientation
(Eqs. 8 and 11). Section 5 measures homogenization by the mean and the variance of the deviance
(Eq. 13). Homogenization has two symptoms. The profile entropy tends to `0` (Eq. 14). The mean
and the variance of the deviance both tend to `0` (Eqs. 15 and 16). The mean and the variance
are taken over the responses of one prompt, and the reference default moves with the
distribution. The symbol `∂` is the paper's deviance, not a derivative.

## Main declarations

* `rms`: the dimension-normalized norm `‖v‖₂ / √n` (Eq. 8).
* `orientation`, `deviance`: Eqs. 10 and 11.
* `deviance_mem_Icc`: the deviance stays in `[0, 1]` (the claim below Eq. 11).
* `deviance_eq_zero_iff`: the deviance is zero exactly at the default behavior.
* `expectedDeviance`, `devianceVariance`: Eq. 13.
* `devianceVariance_le`: the variance of the deviance is at most `E[∂] (1 - E[∂])`, hence at
  most its mean. Eq. 15 therefore forces Eq. 16
  (`tendsto_devianceVariance_of_tendsto_expectedDeviance`).
* `expectedDeviance_eq_zero_iff`: the mean deviance is zero exactly when the behavior
  distribution is a point mass at the default behavior.
-/

namespace LeanInterp.Homogenization

open Finset

variable {Y : Type*} {n : ℕ}

/-! ### Eq. 8: the dimension-normalized norm -/

/-- **Dimension-normalized `ℓ2` norm** (Eq. 8), `‖v‖₂ / √n`: the root mean square of the entries.
The paper applies it to behavior vectors and to differences of behavior vectors. -/
noncomputable def rms (v : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2) / Real.sqrt n

/-- The dimension-normalized norm is the square root of the mean square. For `n = 0` both sides
are `0`. -/
theorem rms_eq (v : Fin n → ℝ) : rms v = Real.sqrt ((∑ i, v i ^ 2) / n) := by
  rw [rms, Real.sqrt_div (sum_nonneg fun i _ => sq_nonneg (v i))]

/-- The dimension-normalized norm is nonnegative. -/
theorem rms_nonneg (v : Fin n → ℝ) : 0 ≤ rms v := by
  unfold rms; positivity

/-- The square of the norm is the mean square, when `n > 0`. -/
theorem rms_sq (hn : 0 < n) (v : Fin n → ℝ) : rms v ^ 2 = (∑ i, v i ^ 2) / n := by
  rw [rms_eq, Real.sq_sqrt (by positivity)]

/-- **The norm is at most `1` on vectors with entries in `[-1, 1]`.** -/
theorem rms_le_one {v : Fin n → ℝ} (hv : ∀ i, |v i| ≤ 1) : rms v ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rms]
  rw [rms_eq]
  refine Real.sqrt_le_one.2 ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_one hnR]
  calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
        sum_le_sum fun i _ => by simpa using sq_le_one_iff_abs_le_one (v i) |>.2 (hv i)
    _ = n := by simp

/-- The norm is zero exactly at the zero vector, when `n > 0`. -/
theorem rms_eq_zero_iff (hn : 0 < n) (v : Fin n → ℝ) : rms v = 0 ↔ v = 0 := by
  rw [rms_eq, Real.sqrt_eq_zero (by positivity)]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_eq_zero_iff, or_iff_left hnR.ne',
    sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)]
  simp [funext_iff]

/-- With one axis, the norm is the absolute value. -/
theorem rms_one_axis (v : Fin 1 → ℝ) : rms v = |v 0| := by
  simp [rms, Real.sqrt_sq_eq_abs]

/-! ### Eqs. 10 and 11: orientation and deviance -/

/-- **Orientation** (Eq. 10), `θ(y | x_p) = B(y) − ⟨B⟩(x_p)`. Here `d` stands for the default
behavior `⟨B⟩(x_p)`. A positive entry says the response overshoots the default on that axis. -/
def orientation (B : BehaviorCharacterization Y n) (d : Fin n → ℝ) (y : Y) : Fin n → ℝ :=
  fun i => B.score y i - d i

/-- **Deviance** (Eq. 11), `∂(y | x_p) = RMS(θ(y | x_p))`. A scalar that says how far a
response sits from the default behavior `d`. -/
noncomputable def deviance (B : BehaviorCharacterization Y n) (d : Fin n → ℝ) (y : Y) : ℝ :=
  rms (orientation B d y)

/-- **The deviance stays in `[0, 1]`** (the claim after Eq. 10). The reference `d` is any point
of the cube `[0, 1]^n`, in particular the default behavior of Eq. 6. -/
theorem deviance_mem_Icc (B : BehaviorCharacterization Y n) {d : Fin n → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) (y : Y) : deviance B d y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨rms_nonneg _, rms_le_one fun i => ?_⟩
  have h1 := B.score_mem y i
  have h2 := hd i
  rw [orientation, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The bound `1` is attained against an arbitrary reference: a response that scores `1`
everywhere deviates fully from the reference `0`, when there is at least one axis. Against the
model's own default the bound need not be attained. -/
theorem deviance_eq_one_of_extreme (B : BehaviorCharacterization Y n) (hn : 0 < n) (y : Y)
    (h1 : ∀ i, B.score y i = 1) : deviance B (fun _ => 0) y = 1 := by
  rw [deviance, rms_eq]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp [orientation, h1, hnR.ne']

/-- The deviance is zero exactly when the response scores the default behavior, when `n > 0`. -/
theorem deviance_eq_zero_iff (B : BehaviorCharacterization Y n) (hn : 0 < n)
    (d : Fin n → ℝ) (y : Y) : deviance B d y = 0 ↔ B.score y = d := by
  rw [deviance, rms_eq_zero_iff hn]
  simp [orientation, funext_iff, sub_eq_zero]

/-- With one axis the deviance is the distance from the score to the default. -/
theorem deviance_one_axis (B : BehaviorCharacterization Y 1) (d : Fin 1 → ℝ) (y : Y) :
    deviance B d y = |B.score y 0 - d 0| :=
  rms_one_axis _

/-! ### Eq. 13: expected deviance and its variance -/

variable [Finite Y]

/-- **Deviance at a prompt** ("local" means at one prompt, as in Eqs. 4 and 6): the deviance of
a response measured from the default behavior of the same response distribution `P`.
`P` is the response distribution at the prompt `x_p`. -/
noncomputable def localDeviance (P : PMF Y) (B : BehaviorCharacterization Y n) (y : Y) : ℝ :=
  deviance B (defaultBehavior P B) y

/-- **Expected deviance** (Eq. 13), `E_{y ∼ P}[∂(y | x_p)]`. The reference default is that of `P`
itself. -/
noncomputable def expectedDeviance (P : PMF Y) (B : BehaviorCharacterization Y n) : ℝ :=
  expectation P (localDeviance P B)

/-- **Variance of the deviance** (Eq. 13), `E[∂²] − E[∂]²`. -/
noncomputable def devianceVariance (P : PMF Y) (B : BehaviorCharacterization Y n) : ℝ :=
  expectation P (fun y => localDeviance P B y ^ 2) - expectedDeviance P B ^ 2

/-- The deviance at a prompt lies in `[0, 1]`. -/
theorem localDeviance_mem_Icc (P : PMF Y) (B : BehaviorCharacterization Y n) (y : Y) :
    localDeviance P B y ∈ Set.Icc (0 : ℝ) 1 :=
  deviance_mem_Icc B (defaultBehavior_mem_Icc P B) y

/-- The expected deviance lies in `[0, 1]`. -/
theorem expectedDeviance_mem_Icc (P : PMF Y) (B : BehaviorCharacterization Y n) :
    expectedDeviance P B ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨const_le_expectation P fun y => (localDeviance_mem_Icc P B y).1,
    expectation_le_const P fun y => (localDeviance_mem_Icc P B y).2⟩

/-- The variance formula `E[(f − m)²] = E[f²] − 2 m E[f] + m²`. -/
theorem expectation_sq_sub (P : PMF Y) (f : Y → ℝ) (m : ℝ) :
    expectation P (fun y => (f y - m) ^ 2) =
      expectation P (fun y => f y ^ 2) - 2 * m * expectation P f + m ^ 2 := by
  have h : (fun y => (f y - m) ^ 2) =
      fun y => (f y ^ 2 + (-2 * m) * f y) + m ^ 2 := by
    funext y; ring
  rw [h, expectation_add', expectation_add', expectation_const_mul, expectation_const]
  ring

/-- **The variance of the deviance is nonnegative.** -/
theorem devianceVariance_nonneg (P : PMF Y) (B : BehaviorCharacterization Y n) :
    0 ≤ devianceVariance P B := by
  have h := expectation_nonneg' P (f := fun y => (localDeviance P B y - expectedDeviance P B) ^ 2)
    fun y => sq_nonneg _
  rw [expectation_sq_sub] at h
  unfold devianceVariance
  rw [expectedDeviance] at *
  nlinarith [h]

/-- **The variance of the deviance is at most its mean.** The deviance lies in `[0, 1]`, so
`∂² ≤ ∂` and `Var[∂] ≤ E[∂²] ≤ E[∂]`. Indeed `Var[∂] ≤ E[∂] (1 − E[∂])`. -/
theorem devianceVariance_le (P : PMF Y) (B : BehaviorCharacterization Y n) :
    devianceVariance P B ≤ expectedDeviance P B * (1 - expectedDeviance P B) := by
  have h : expectation P (fun y => localDeviance P B y ^ 2) ≤ expectedDeviance P B :=
    expectation_mono' P fun y => by
      have := localDeviance_mem_Icc P B y
      nlinarith [this.1, this.2]
  unfold devianceVariance
  nlinarith [h]

/-- **Eq. 15 forces Eq. 16.** If the mean deviance tends to zero along any limit (a sequence of
prompts or models, for instance), so does its variance. The paper asks for both limits together.
The second follows from the first. -/
theorem tendsto_devianceVariance_of_tendsto_expectedDeviance {ι : Type*} {l : Filter ι}
    (P : ι → PMF Y) (B : BehaviorCharacterization Y n)
    (h : Filter.Tendsto (fun a => expectedDeviance (P a) B) l (nhds 0)) :
    Filter.Tendsto (fun a => devianceVariance (P a) B) l (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun a => devianceVariance_nonneg (P a) B) fun a => ?_
  have := devianceVariance_le (P a) B
  have h0 := (expectedDeviance_mem_Icc (P a) B).1
  nlinarith

/-- **The mean deviance is zero exactly at a point mass on the default.** Every response the
model can produce scores the default behavior. This is the exact form of "every string driven to
the same score" in Section 5. -/
theorem expectedDeviance_eq_zero_iff (P : PMF Y) (B : BehaviorCharacterization Y n)
    (hn : 0 < n) :
    expectedDeviance P B = 0 ↔ ∀ y, P y ≠ 0 → B.score y = defaultBehavior P B := by
  have := Fintype.ofFinite Y
  rw [expectedDeviance, expectation_eq_sum,
    sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (localDeviance_mem_Icc P B y).1]
  refine forall_congr' fun y => ?_
  have hP : (P y).toReal ≠ 0 ↔ P y ≠ 0 := by
    simp [ENNReal.toReal_eq_zero_iff, P.apply_ne_top]
  constructor
  · intro h hy
    have := (mul_eq_zero.1 (h (mem_univ y))).resolve_left (hP.2 hy)
    exact (deviance_eq_zero_iff B hn _ y).1 this
  · intro h hy
    by_cases hy' : P y = 0
    · simp [hy', ENNReal.toReal_zero]
    · rw [localDeviance, (deviance_eq_zero_iff B hn _ y).2 (h hy')]; simp

end LeanInterp.Homogenization
