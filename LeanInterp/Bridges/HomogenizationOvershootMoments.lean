import LeanInterp.Bridges.HomogenizationOvershoot
import LeanInterp.Homogenization.PopulationsVariance

/-!
# Bridge: no disruption, no overshoot (Rios-Sialer, Appendix A, Eqs. A.2, A.3, A.7, A.8)

Reweight a base model `P₀` by `exp(β r)`, where `r` is the stray reward of Eq. A.7, the deviance
from the base default. Call the result `P_β`. The notation is that of
`HomogenizationOvershoot.lean`. Here an overshoot is a fall of the mean square deviance `E_β[∂_β²]`
from the moving default.

The mean square distance to the new default equals the mean square distance to the old default
minus the squared shift of the default (the parallel-axis identity `meanSq_reoriented_eq`):

  `E_β[∂_β²] = E_β[r²] − ρ_s(P_β)²`,

where the disruption `ρ_s(P_β)` (Eq. A.2) is the distance from the reweighted default to the base
default. We show that the first term never falls. So the mean square deviance can fall only
through the disruption.

* `tiltExpectation_monotone`: for any `f` that rises with `r` (`r y ≤ r z → f y ≤ f z`), the
  mean `E_β[f]` is nondecreasing in `β`. In particular `E_β[r²]` is
  (`strayReward_sq_mean_monotone`). The proof pairs responses, as in `tiltMean_mono`.
* `meanSqDeviance_tilt_monotoneOn`: on any set of strengths where the disruption does not rise,
  `E_β[∂_β²]` does not fall. With zero disruption it is nondecreasing
  (`meanSqDeviance_tilt_monotoneOn_of_disruption_eq_zero`).
* `meanSqDeviance_lt_iff`: for any two models, `E[∂²]` is lower under the second exactly when
  `ρ_s²` rises by more than `E[r²]` does.
* `disruption_lt_of_meanSqDeviance_tilt_lt`: along the reweighting with `β₁ ≤ β₂`, a fall of
  `E[∂²]` forces the disruption to rise strictly.
* Sanity instances: three responses symmetric about the base default (`symThree`), where the
  disruption is `0` at every `β` and `E_β[∂_β²]` rises strictly (`symThree_meanSq_strictMono`);
  and the binary example `baseTenth`, where `E[∂²]` falls and the disruption rises
  (`tenth_disruption_rises`).
-/

namespace LeanInterp.Bridges

open Finset Real LeanInterp LeanInterp.Homogenization

/-! ### Means of comonotone functions rise under the tilt -/

section Comonotone

variable {Y : Type*} [Fintype Y]

/-- The exponential cross term `e^{t₂ a + t₁ b} − e^{t₂ b + t₁ a}` is nonnegative when `t₁ ≤ t₂`
and `b ≤ a`: its exponents differ by `(t₂ − t₁)(a − b) ≥ 0`. -/
theorem exp_cross_sub_nonneg {t₁ t₂ a b : ℝ} (ht : t₁ ≤ t₂) (hab : b ≤ a) :
    0 ≤ exp (t₂ * a + t₁ * b) - exp (t₂ * b + t₁ * a) := by
  refine sub_nonneg.2 (exp_le_exp.2 ?_)
  nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hab)]

omit [Fintype Y] in
/-- The pair term of the monotonicity proof is nonnegative for a function `f` that rises with
`r`: both factors have the sign of `r y − r z`. -/
theorem comonotone_pair_nonneg {r f : Y → ℝ} (hf : ∀ y z, r y ≤ r z → f y ≤ f z) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (y z : Y) :
    0 ≤ (f y - f z) * (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y)) := by
  rcases le_total (r y) (r z) with h | h
  · have hexp := exp_cross_sub_nonneg ht h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf y z h)) (by linarith)
  · exact mul_nonneg (sub_nonneg.2 (hf z y h)) (exp_cross_sub_nonneg ht h)

/-- The numerator `∑ P(y) f(y) e^{t r(y)}` of the tilted mean of `f`. -/
noncomputable def tiltNumFun (P r f : Y → ℝ) (t : ℝ) : ℝ := ∑ y, P y * f y * exp (t * r y)

/-- The tilted mean of `f` is its numerator over the normalizer. -/
theorem tilt_sum_mul_eq (P r f : Y → ℝ) (t : ℝ) :
    ∑ y, tilt P r t y * f y = tiltNumFun P r f t / tiltNorm P r t := by
  simp only [tilt_eq, tiltNumFun, sum_div]
  exact sum_congr rfl fun y _ => by ring

/-- The cross term `N₂ Z₁ − N₁ Z₂` for the mean of `f`, with `Nᵢ = tiltNumFun P r f tᵢ` and
`Zᵢ = tiltNorm P r tᵢ`, is half of a double sum of pair terms.
This generalizes `cross_term_eq` from `f = r` to any `f`. -/
theorem cross_term_eq_fun (P r f : Y → ℝ) (t₁ t₂ : ℝ) :
    ∑ y, ∑ z, P y * P z * ((f y - f z) *
        (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y))) =
      2 * (tiltNumFun P r f t₂ * tiltNorm P r t₁ - tiltNumFun P r f t₁ * tiltNorm P r t₂) := by
  unfold tiltNumFun tiltNorm
  have hterm : ∀ y z, P y * P z * ((f y - f z) *
        (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y))) =
      (P y * f y * exp (t₂ * r y)) * (P z * exp (t₁ * r z))
        - (P y * f y * exp (t₁ * r y)) * (P z * exp (t₂ * r z))
        - (P y * exp (t₂ * r y)) * (P z * f z * exp (t₁ * r z))
        + (P y * exp (t₁ * r y)) * (P z * f z * exp (t₂ * r z)) := by
    intro y z
    simp only [exp_add]
    ring
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← sum_mul_sum]
  rw [mul_comm (∑ y, P y * exp (t₂ * r y)), mul_comm (∑ y, P y * exp (t₁ * r y))]
  ring

/-- **The tilted mean of a comonotone function rises with the strength.** If `f` rises with the
reward (`r y ≤ r z → f y ≤ f z`), then `t ↦ ∑ tilt(t) f` is nondecreasing. -/
theorem tilt_sum_mul_mono {P : Y → ℝ} (hP : IsProbabilityVector P) {r f : Y → ℝ}
    (hf : ∀ y z, r y ≤ r z → f y ≤ f z) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ∑ y, tilt P r t₁ y * f y ≤ ∑ y, tilt P r t₂ y * f y := by
  have hZ₁ := tiltNorm_pos hP r t₁
  have hZ₂ := tiltNorm_pos hP r t₂
  have hcross := cross_term_eq_fun P r f t₁ t₂
  have hnn : 0 ≤ ∑ y, ∑ z, P y * P z * ((f y - f z) *
      (exp (t₂ * r y + t₁ * r z) - exp (t₂ * r z + t₁ * r y))) :=
    sum_nonneg fun y _ => sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hP.1 y) (hP.1 z)) (comonotone_pair_nonneg hf ht y z)
  rw [tilt_sum_mul_eq, tilt_sum_mul_eq, div_le_div_iff₀ hZ₁ hZ₂]
  linarith

/-- **Comonotone means rise under xeno-reproduction.** For any `f` that rises with
the reward `r`, the mean `E_β[f]` under the reweighted model `P₀ exp(β r) / Z` is nondecreasing
in `β`. -/
theorem tiltExpectation_monotone (P : PMF Y) {r f : Y → ℝ} (hf : ∀ y z, r y ≤ r z → f y ≤ f z) :
    Monotone fun t => expectation (tiltPMF P r t) f := fun t₁ t₂ ht => by
  simp only [expectation_tiltPMF]
  exact tilt_sum_mul_mono (isProbabilityVector_pmf P) hf ht

/-- The mean of `g ∘ r` rises with `β` for every nondecreasing `g`. -/
theorem tiltExpectation_comp_monotone (P : PMF Y) (r : Y → ℝ) {g : ℝ → ℝ} (hg : Monotone g) :
    Monotone fun t => expectation (tiltPMF P r t) fun y => g (r y) :=
  tiltExpectation_monotone P fun _ _ h => hg h

variable {n : ℕ}

/-- **The mean square stray reward rises with `β`.** The stray reward is nonnegative, so its
square rises with it. -/
theorem strayReward_sq_mean_monotone (P : PMF Y) (B : BehaviorCharacterization Y n) :
    Monotone fun β => expectation (tiltPMF P (localDeviance P B) β)
      fun y => localDeviance P B y ^ 2 :=
  tiltExpectation_monotone P fun y _ h => pow_le_pow_left₀ (localDeviance_mem_Icc P B y).1 h 2

end Comonotone

/-! ### The mean square deviance falls only through the disruption -/

section NoOvershoot

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- **No disruption growth, no overshoot.** On any set `I` of strengths where the
disruption `ρ_s(P_β)` does not rise, the mean square deviance `E_β[∂_β²]` from the moving
default does not fall. Proof: `E_β[∂_β²] = E_β[r²] − ρ_s(P_β)²`, the first term rises
(`strayReward_sq_mean_monotone`) and the second does not. -/
theorem meanSqDeviance_tilt_monotoneOn (P : PMF Y) (B : BehaviorCharacterization Y n)
    {I : Set ℝ}
    (hρ : AntitoneOn (fun β => disruptionScore P (tiltPMF P (localDeviance P B) β) B) I) :
    MonotoneOn (fun β => meanSqDeviance (tiltPMF P (localDeviance P B) β) B) I := by
  intro a ha b hb hab
  simp only [meanSqDeviance, meanSq_reoriented_eq P _ B]
  have hr := strayReward_sq_mean_monotone P B hab
  have hρab := hρ ha hb hab
  have h0 := disruptionScore_nonneg P (tiltPMF P (localDeviance P B) b) B
  simp only at hr hρab
  nlinarith

/-- **No disruption, no overshoot.** If the default never moves on `I` (`ρ_s(P_β) = 0` for every
`β ∈ I`), then `E_β[∂_β²]` is nondecreasing on `I`. -/
theorem meanSqDeviance_tilt_monotoneOn_of_disruption_eq_zero (P : PMF Y)
    (B : BehaviorCharacterization Y n) {I : Set ℝ}
    (hρ : ∀ β ∈ I, disruptionScore P (tiltPMF P (localDeviance P B) β) B = 0) :
    MonotoneOn (fun β => meanSqDeviance (tiltPMF P (localDeviance P B) β) B) I :=
  meanSqDeviance_tilt_monotoneOn P B fun a ha b hb _ => by simp only [hρ a ha, hρ b hb, le_refl]

omit [Fintype Y] in
/-- **When the mean square deviance falls.** Let `r = localDeviance P B` be the stray reward
of the base model `P`. For any two models `Q₁`, `Q₂`, `E_{Q₂}[∂²] < E_{Q₁}[∂²]` exactly when
the squared disruption rises by more than the mean square stray reward:
`E_{Q₂}[r²] − E_{Q₁}[r²] < ρ_s(Q₂)² − ρ_s(Q₁)²`. -/
theorem meanSqDeviance_lt_iff [Finite Y] (P Q₁ Q₂ : PMF Y) (B : BehaviorCharacterization Y n) :
    meanSqDeviance Q₂ B < meanSqDeviance Q₁ B ↔
      expectation Q₂ (fun y => localDeviance P B y ^ 2) -
          expectation Q₁ (fun y => localDeviance P B y ^ 2) <
        disruptionScore P Q₂ B ^ 2 - disruptionScore P Q₁ B ^ 2 := by
  rw [meanSqDeviance, meanSqDeviance, meanSq_reoriented_eq P Q₁ B, meanSq_reoriented_eq P Q₂ B]
  constructor <;> intro h <;> linarith

/-- **A fall in the mean square deviance needs a rise in the disruption.** Let `β₁ ≤ β₂` and let
`E_{β₂}[∂²] < E_{β₁}[∂²]`. Then the squared disruption rises by more than the mean square stray
reward, which itself does not fall. In particular `ρ_s(P_{β₁}) < ρ_s(P_{β₂})`. -/
theorem disruption_lt_of_meanSqDeviance_tilt_lt (P : PMF Y) (B : BehaviorCharacterization Y n)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (h : meanSqDeviance (tiltPMF P (localDeviance P B) β₂) B <
      meanSqDeviance (tiltPMF P (localDeviance P B) β₁) B) :
    0 ≤ expectation (tiltPMF P (localDeviance P B) β₂) (fun y => localDeviance P B y ^ 2) -
        expectation (tiltPMF P (localDeviance P B) β₁) (fun y => localDeviance P B y ^ 2) ∧
      expectation (tiltPMF P (localDeviance P B) β₂) (fun y => localDeviance P B y ^ 2) -
          expectation (tiltPMF P (localDeviance P B) β₁) (fun y => localDeviance P B y ^ 2) <
        disruptionScore P (tiltPMF P (localDeviance P B) β₂) B ^ 2 -
          disruptionScore P (tiltPMF P (localDeviance P B) β₁) B ^ 2 ∧
      disruptionScore P (tiltPMF P (localDeviance P B) β₁) B <
        disruptionScore P (tiltPMF P (localDeviance P B) β₂) B := by
  have hgap := (meanSqDeviance_lt_iff P _ _ B).1 h
  have hr := strayReward_sq_mean_monotone P B hβ
  simp only at hr
  refine ⟨sub_nonneg.2 hr, hgap, ?_⟩
  have h2 := disruptionScore_nonneg P (tiltPMF P (localDeviance P B) β₂) B
  have hsq : disruptionScore P (tiltPMF P (localDeviance P B) β₁) B ^ 2 <
      disruptionScore P (tiltPMF P (localDeviance P B) β₂) B ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 h2 hsq

end NoOvershoot

/-! ### Sanity instance: zero disruption, rising mean square deviance -/

section SymThree

/-- **Three responses symmetric about the base default**, scoring `0`, `1/2` and `1` on one
axis. Under the uniform base model the default is `1/2`, and the two outer responses have the
same stray reward. -/
noncomputable def symThree : BehaviorCharacterization (Fin 3) 1 where
  score y _ := ![0, 1 / 2, 1] y
  score_mem y _ := by fin_cases y <;> norm_num

/-- Each response has probability `1/3` under the uniform base model. -/
theorem uniformThree_toReal (y : Fin 3) : (uniformResponses (Fin 3) y).toReal = 1 / 3 := by
  rw [uniformResponses, IsProbabilityVector.toPMF_toReal, uniformVector]
  norm_num

/-- The base default of the symmetric example is `1/2`. -/
theorem symThree_default : defaultBehavior (uniformResponses (Fin 3)) symThree 0 = 1 / 2 := by
  simp only [defaultBehavior, expectation_uniformResponses, symThree, Fin.sum_univ_three]
  norm_num

/-- The stray rewards of the symmetric example are `1/2`, `0` and `1/2`. -/
theorem symThree_stray (y : Fin 3) :
    localDeviance (uniformResponses (Fin 3)) symThree y = ![1 / 2, 0, 1 / 2] y := by
  rw [localDeviance, deviance_one_axis, symThree_default]
  fin_cases y <;> norm_num [symThree]

/-- The reweighted symmetric model at strength `β`. -/
noncomputable def symTilt (β : ℝ) : PMF (Fin 3) :=
  tiltPMF (uniformResponses (Fin 3)) (localDeviance (uniformResponses (Fin 3)) symThree) β

/-- The reweighted probabilities: with `a = e^{β/2}`, the outer responses get `a / (2a + 1)` and
the middle one `1 / (2a + 1)`. -/
theorem symTilt_toReal (β : ℝ) (y : Fin 3) :
    (symTilt β y).toReal = ![exp (β / 2), 1, exp (β / 2)] y / (2 * exp (β / 2) + 1) := by
  have ha := exp_pos (β / 2)
  have hr : ∀ z, exp (β * localDeviance (uniformResponses (Fin 3)) symThree z) =
      ![exp (β / 2), 1, exp (β / 2)] z := fun z => by
    rw [symThree_stray]
    fin_cases z <;> simp [div_eq_mul_inv]
  rw [symTilt, tiltPMF_toReal, tilt_eq, tiltNorm, Fin.sum_univ_three]
  simp only [uniformThree_toReal, hr]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- The reweighted default stays at `1/2`: the outer responses gain the same mass. -/
theorem symTilt_default (β : ℝ) : defaultBehavior (symTilt β) symThree 0 = 1 / 2 := by
  have ha := exp_pos (β / 2)
  rw [defaultBehavior, expectation_eq_sum, Fin.sum_univ_three]
  simp only [symTilt_toReal, symThree]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- **The disruption of the symmetric example is `0` at every strength.** -/
theorem symTilt_disruption (β : ℝ) :
    disruptionScore (uniformResponses (Fin 3)) (symTilt β) symThree = 0 := by
  rw [disruptionScore, rms_one_axis, symTilt_default, symThree_default, sub_self, abs_zero]

/-- The mean square deviance of the symmetric example is `a / (2 (2a + 1))` with `a = e^{β/2}`. -/
theorem symTilt_meanSq (β : ℝ) :
    meanSqDeviance (symTilt β) symThree = exp (β / 2) / (2 * (2 * exp (β / 2) + 1)) := by
  have ha := exp_pos (β / 2)
  rw [meanSqDeviance, meanSq_reoriented_eq (uniformResponses (Fin 3)) _ symThree,
    symTilt_disruption, expectation_eq_sum, Fin.sum_univ_three]
  simp only [symTilt_toReal, symThree_stray]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- **Sanity check for `meanSqDeviance_tilt_monotoneOn_of_disruption_eq_zero`.** The symmetric
example meets its hypothesis on all of `ℝ`: the disruption is `0` at every `β`. Its mean square
deviance is not constant: it rises strictly with `β`. -/
theorem symThree_meanSq_strictMono :
    (∀ β, disruptionScore (uniformResponses (Fin 3)) (symTilt β) symThree = 0) ∧
      StrictMono fun β => meanSqDeviance (symTilt β) symThree := by
  refine ⟨symTilt_disruption, fun a b hab => ?_⟩
  simp only [symTilt_meanSq]
  have hea := exp_pos (a / 2)
  have hab' : exp (a / 2) < exp (b / 2) := exp_lt_exp.2 (by linarith)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The same example through the general theorem. Its hypothesis holds on all of `ℝ`, so it gives
that `E_β[∂_β²]` is nondecreasing. The direct computation `symThree_meanSq_strictMono` shows
more. -/
theorem symThree_meanSq_monotone :
    Monotone fun β => meanSqDeviance (symTilt β) symThree := by
  have h := meanSqDeviance_tilt_monotoneOn_of_disruption_eq_zero (uniformResponses (Fin 3))
    symThree (I := Set.univ) fun β _ => symTilt_disruption β
  exact fun a b hab => h (Set.mem_univ a) (Set.mem_univ b) hab

end SymThree

/-! ### Sanity instance: the mean square deviance falls and the disruption rises -/

section TenthFall

variable {Y : Type*} [Finite Y]

/-- **The mean square deviance of a binary axis is `μ (1 − μ)`**, with `μ = defaultBehavior P B 0`.
It is half the expected deviance. -/
theorem meanSqDeviance_binary (P : PMF Y) (B : BehaviorCharacterization Y 1)
    (hB : IsBinaryAxis B) :
    meanSqDeviance P B = defaultBehavior P B 0 * (1 - defaultBehavior P B 0) := by
  rw [meanSqDeviance_eq_variance_add_sq, devianceVariance_binary P B hB,
    expectedDeviance_binary P B hB]
  ring

/-- The binary share at the strong tilt of `reoriented_deviance_not_mono` is `81/82`. -/
theorem binaryShare_tenth_strongTilt : binaryShare (1 / 10) strongTilt = 81 / 82 := by
  have h : strongTilt * (1 - 2 * (1 / 10)) = 4 / 5 * strongTilt := by ring
  rw [binaryShare, h, exp_strongTilt]
  norm_num

/-- **Sanity check for `disruption_lt_of_meanSqDeviance_tilt_lt`.** In the binary example
`baseTenth`, take `β₁ = 0` and `β₂ = strongTilt`. The mean square deviance falls from `9/100`
to `81/6724`, so the hypotheses hold, and the disruption rises strictly. -/
theorem tenth_disruption_rises :
    meanSqDeviance (tiltPMF baseTenth (localDeviance baseTenth evenSplit) 0) evenSplit =
        9 / 100 ∧
      meanSqDeviance (tiltPMF baseTenth (localDeviance baseTenth evenSplit) strongTilt)
        evenSplit = 81 / 6724 ∧
      disruptionScore baseTenth (tiltPMF baseTenth (localDeviance baseTenth evenSplit) 0)
          evenSplit <
        disruptionScore baseTenth
          (tiltPMF baseTenth (localDeviance baseTenth evenSplit) strongTilt) evenSplit := by
  have hshare : ∀ β, defaultBehavior (tiltPMF baseTenth (localDeviance baseTenth evenSplit) β)
      evenSplit 0 = binaryShare (1 / 10) β := fun β => by
    rw [defaultBehavior_tilt_binary _ _ evenSplit_binary, baseTenth_default]
  have h0 : meanSqDeviance (tiltPMF baseTenth (localDeviance baseTenth evenSplit) 0)
      evenSplit = 9 / 100 := by
    rw [meanSqDeviance_binary _ _ evenSplit_binary, hshare, binaryShare_zero]; norm_num
  have h1 : meanSqDeviance (tiltPMF baseTenth (localDeviance baseTenth evenSplit) strongTilt)
      evenSplit = 81 / 6724 := by
    rw [meanSqDeviance_binary _ _ evenSplit_binary, hshare, binaryShare_tenth_strongTilt]
    norm_num
  have hpos : (0 : ℝ) ≤ strongTilt := by
    unfold strongTilt; have := log_nonneg (by norm_num : (1 : ℝ) ≤ 729); positivity
  refine ⟨h0, h1, (disruption_lt_of_meanSqDeviance_tilt_lt baseTenth evenSplit hpos ?_).2.2⟩
  rw [h0, h1]
  norm_num

end TenthFall

end LeanInterp.Bridges
