import LeanInterp.Bridges.HomogenizationAnchored

/-!
# Bridge: anchored xeno-reproduction can lower the mean square deviance (Rios-Sialer, App. A)

The name `crossFour` refers to the two pairs of responses, which sit on crossing diagonals of the
score square.

Under anchored xeno-reproduction the default does not move, so the expected deviance `E_β[∂_β]`
is the mean stray reward and rises with `β` (`anchored_no_overshoot`). The mean square deviance
`E_β[∂_β²]` is the mean square stray reward (`anchored_meanSqDeviance_eq`). It need not rise:
the anchored maximizer is not a plain tilt by `r`, so `meanSqDeviance_tilt_monotoneOn` does not
apply. This file gives a counterexample with two axes and four responses.

The base default is `(1/2, 1/2)`. The responses score `(7/10, 3/10)`, `(3/10, 7/10)`,
`(2/5, 2/5)` and `(1, 1)`, with stray rewards `1/5`, `1/5`, `1/10` and `1/2`. The base is
`P₀ = (1/4, 1/4, 5/12, 1/12)`. The anchored distributions form one segment: a mass `s`
splits evenly on the first two responses, and `1 − s` splits `5 : 1` on the last two. Along the
segment `E[r] = 1/6 + s/30` rises with `s` and `E[r²] = 1/20 − s/100` falls with `s`. The first
pair has the larger mean stray reward and the smaller mean square.

* `crossFourVec_eq_anchoredTilt`: anchored xeno-reproduction is the anchored tilt with
  multiplier `ν = (−β/3, −β/3)`. With `e = exp(β/30)` its share is `s = e / (e + 1)`.
* `crossFour_meanSq_strictAnti`: along it, the disruption is `0`, `E_β[∂_β]` rises strictly and
  `E_β[∂_β²]` falls strictly, at every `β`.
* `tendsto_crossFourVec`: as `β → ∞` it tends to `(1/2, 1/2, 0, 0)`, the end of the segment with
  the largest mean stray reward.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM

section Cross

/-- **Four responses on two axes**: `(7/10, 3/10)`, `(3/10, 7/10)`, `(2/5, 2/5)` and `(1, 1)`. -/
noncomputable def crossFour : BehaviorCharacterization (Fin 4) 2 where
  score y i := ![![7 / 10, 3 / 10], ![3 / 10, 7 / 10], ![2 / 5, 2 / 5], ![1, 1]] y i
  score_mem y i := by fin_cases y <;> fin_cases i <;> norm_num

/-- The base probabilities `(1/4, 1/4, 5/12, 1/12)`. -/
noncomputable def baseFourVec : Fin 4 → ℝ := ![1 / 4, 1 / 4, 5 / 12, 1 / 12]

/-- The base probabilities form a distribution. -/
theorem baseFourVec_isProbabilityVector : IsProbabilityVector baseFourVec :=
  ⟨fun y => by fin_cases y <;> norm_num [baseFourVec], by
    simp only [baseFourVec, Fin.sum_univ_four]; norm_num⟩

/-- **The base model** of the counterexample. -/
noncomputable def baseFour : PMF (Fin 4) := baseFourVec_isProbabilityVector.toPMF

/-- The base model gives back its probabilities. -/
theorem baseFour_toReal (y : Fin 4) : (baseFour y).toReal = baseFourVec y :=
  IsProbabilityVector.toPMF_toReal _ y

/-- Every response has positive base probability. -/
theorem baseFour_pos (y : Fin 4) : 0 < (baseFour y).toReal := by
  rw [baseFour_toReal]; fin_cases y <;> norm_num [baseFourVec]

/-- The base default is `(1/2, 1/2)`. -/
theorem baseFour_default : defaultBehavior baseFour crossFour = fun _ => 1 / 2 := by
  funext i
  simp only [defaultBehavior, expectation_eq_sum, Fin.sum_univ_four, baseFour_toReal]
  fin_cases i <;> norm_num [baseFourVec, crossFour]

/-- The square root of a square of a nonnegative number. -/
theorem sqrt_eq_of_sq {x c : ℝ} (hc : 0 ≤ c) (h : x = c ^ 2) : Real.sqrt x = c := by
  rw [h, Real.sqrt_sq hc]

/-- The stray rewards are `1/5`, `1/5`, `1/10` and `1/2`. -/
theorem baseFour_stray (y : Fin 4) :
    localDeviance baseFour crossFour y = ![1 / 5, 1 / 5, 1 / 10, 1 / 2] y := by
  rw [localDeviance, deviance, rms_eq, baseFour_default, Fin.sum_univ_two]
  simp only [orientation]
  fin_cases y <;> exact sqrt_eq_of_sq (by norm_num) (by norm_num [crossFour])

end Cross

/-! ### Anchored xeno-reproduction in closed form -/

section Closed

/-- **The anchored model** with `e = exp(β/30)`:
`(e / (2(e + 1)), e / (2(e + 1)), 5 / (6(e + 1)), 1 / (6(e + 1)))`. -/
noncomputable def crossFourVec (β : ℝ) (y : Fin 4) : ℝ :=
  ![exp (β / 30) / (2 * (exp (β / 30) + 1)), exp (β / 30) / (2 * (exp (β / 30) + 1)),
    5 / (6 * (exp (β / 30) + 1)), 1 / (6 * (exp (β / 30) + 1))] y

/-- The weight `exp(β r + ν · B)` with `ν = (−β/3, −β/3)` equals `(e, e, 1, 1) · exp(−β/6)`,
where `e = exp(β/30)`. -/
theorem crossFour_exp (β : ℝ) (y : Fin 4) :
    exp (β * localDeviance baseFour crossFour y +
        ∑ i, (fun _ => -(β / 3)) i * crossFour.score y i) =
      ![exp (β / 30), exp (β / 30), 1, 1] y * exp (-(β / 6)) := by
  rw [baseFour_stray, Fin.sum_univ_two]
  fin_cases y <;> simp [crossFour, ← exp_add] <;> ring_nf

/-- **The closed form is the anchored tilt** with multiplier `ν = (−β/3, −β/3)`, for `β ≠ 0`. -/
theorem crossFourVec_eq_anchoredTilt {β : ℝ} (hβ : β ≠ 0) :
    anchoredTilt (fun y => (baseFour y).toReal) (localDeviance baseFour crossFour)
      crossFour.score β (fun _ => -(β / 3)) = crossFourVec β := by
  funext y
  have he := exp_pos (β / 30)
  have hu := exp_pos (-(β / 6))
  rw [anchoredTilt_eq _ _ _ hβ, crossFour_exp]
  simp only [crossFour_exp, Fin.sum_univ_four, baseFour_toReal, crossFourVec]
  fin_cases y <;> simp [baseFourVec] <;> field_simp <;> ring

/-- The anchored model is a distribution. -/
theorem crossFourVec_isProbabilityVector (β : ℝ) : IsProbabilityVector (crossFourVec β) := by
  have he := exp_pos (β / 30)
  refine ⟨fun y => ?_, ?_⟩
  · fin_cases y <;>
      simp only [crossFourVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      positivity
  · simp only [crossFourVec, Fin.sum_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring

/-- **The anchored model keeps the default at `(1/2, 1/2)`.** -/
theorem crossFourVec_isAnchored (β : ℝ) :
    IsAnchored crossFour.score (defaultBehavior baseFour crossFour) (crossFourVec β) := by
  have he := exp_pos (β / 30)
  intro i
  rw [baseFour_default, Fin.sum_univ_four]
  simp only [crossFourVec]
  fin_cases i <;> simp [crossFour] <;> field_simp <;> ring

/-- The anchored model as a `PMF`. -/
noncomputable def crossFourPMF (β : ℝ) : PMF (Fin 4) :=
  (crossFourVec_isProbabilityVector β).toPMF

/-- The `PMF` gives back the closed form. -/
theorem crossFourPMF_apply (β : ℝ) (y : Fin 4) : (crossFourPMF β y).toReal = crossFourVec β y :=
  IsProbabilityVector.toPMF_toReal _ y

/-- The `PMF` meets the anchor constraint. -/
theorem crossFourPMF_isAnchored (β : ℝ) :
    IsAnchored crossFour.score (defaultBehavior baseFour crossFour)
      (fun y => (crossFourPMF β y).toReal) := by
  simp only [crossFourPMF_apply]
  exact crossFourVec_isAnchored β

/-- **The closed form is anchored xeno-reproduction** at every `β > 0`. -/
theorem crossFour_isAnchoredXeno {β : ℝ} (hβ : 0 < β) :
    IsAnchoredXeno baseFour crossFour β (crossFourPMF β) := by
  unfold IsAnchoredXeno
  have hvec : (fun y => (crossFourPMF β y).toReal) = crossFourVec β :=
    funext (crossFourPMF_apply β)
  rw [hvec, ← crossFourVec_eq_anchoredTilt hβ.ne']
  refine anchoredTilt_isAnchoredMaximizer (isProbabilityVector_pmf _) baseFour_pos _ _ _ hβ _ ?_
  rw [crossFourVec_eq_anchoredTilt hβ.ne']
  exact crossFourVec_isAnchored β

/-- The expected deviance is `(6e + 5) / (30 (e + 1))`. -/
theorem crossFour_expectedDeviance (β : ℝ) :
    expectedDeviance (crossFourPMF β) crossFour =
      (6 * exp (β / 30) + 5) / (30 * (exp (β / 30) + 1)) := by
  have he := exp_pos (β / 30)
  rw [expectedDeviance_eq_of_isAnchored (crossFourPMF_isAnchored β), Fin.sum_univ_four]
  simp only [crossFourPMF_apply, crossFourVec, baseFour_stray]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- The mean square deviance is `(4e + 5) / (100 (e + 1))`. -/
theorem crossFour_meanSqDeviance (β : ℝ) :
    meanSqDeviance (crossFourPMF β) crossFour =
      (4 * exp (β / 30) + 5) / (100 * (exp (β / 30) + 1)) := by
  have he := exp_pos (β / 30)
  rw [anchored_meanSqDeviance_eq (crossFourPMF_isAnchored β), Fin.sum_univ_four]
  simp only [crossFourPMF_apply, crossFourVec, baseFour_stray]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- **Anchoring can lower the mean square deviance**.
In the four-response example, anchored xeno-reproduction exists at every `β > 0`, its
disruption is `0`, and its expected deviance rises strictly with `β`. Its mean square deviance
falls strictly with `β`. So with two axes `E_β[∂_β²]` can fall along the anchored family even
though the default never moves. -/
theorem crossFour_meanSq_strictAnti :
    (∀ β, 0 < β → IsAnchoredXeno baseFour crossFour β (crossFourPMF β)) ∧
      (∀ β, disruptionScore baseFour (crossFourPMF β) crossFour = 0) ∧
      StrictMono (fun β => expectedDeviance (crossFourPMF β) crossFour) ∧
      StrictAnti (fun β => meanSqDeviance (crossFourPMF β) crossFour) := by
  refine ⟨fun β hβ => crossFour_isAnchoredXeno hβ,
    fun β => disruptionScore_eq_zero_of_isAnchored (crossFourPMF_isAnchored β),
    fun a b hab => ?_, fun a b hab => ?_⟩ <;>
  · have ha := exp_pos (a / 30)
    have hb := exp_pos (b / 30)
    have hlt : exp (a / 30) < exp (b / 30) := exp_lt_exp.2 (by linarith)
    simp only [crossFour_expectedDeviance, crossFour_meanSqDeviance]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **The large-`β` limit of the counterexample.** The anchored model tends to
`(1/2, 1/2, 0, 0)`: all mass moves to the pair with the larger mean stray reward. -/
theorem tendsto_crossFourVec (y : Fin 4) :
    Tendsto (fun β => crossFourVec β y) atTop (𝓝 (![1 / 2, 1 / 2, 0, 0] y)) := by
  have h1 : Tendsto (fun β : ℝ => β / 30) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have ht : Tendsto (fun β : ℝ => (exp (β / 30) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_exp_atTop.comp h1))
  have hlim : ∀ c : ℝ, Tendsto (fun β => c - c * (exp (β / 30) + 1)⁻¹) atTop (𝓝 c) := fun c => by
    have h := (tendsto_const_nhds (x := c)).sub (ht.const_mul c)
    rwa [mul_zero, sub_zero] at h
  have hhalf : Tendsto (fun β => exp (β / 30) / (2 * (exp (β / 30) + 1))) atTop (𝓝 (1 / 2)) :=
    (hlim (1 / 2)).congr fun β => by
      have he := exp_pos (β / 30)
      field_simp
      ring
  have hfrac : ∀ c : ℝ, Tendsto (fun β => c / (6 * (exp (β / 30) + 1))) atTop (𝓝 0) := fun c => by
    have h := ht.const_mul (c / 6)
    rw [mul_zero] at h
    refine h.congr fun β => ?_
    have he := exp_pos (β / 30)
    field_simp
  fin_cases y
  · exact hhalf
  · exact hhalf
  · exact hfrac 5
  · exact hfrac 1

end Closed

end LeanInterp.Bridges
