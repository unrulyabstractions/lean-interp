import LeanInterp.Bridges.HomogenizationAnchored
import LeanInterp.Bridges.HomogenizationOvershootLimit

/-!
# Bridge: anchoring stops the overshoot, an example (Rios-Sialer, Appendix A)

One axis, three responses `y₀, y₁, y₂` with scores `0`, `1/10` and `1`, and the base
`P₀ = (9/20, 1/2, 1/20)`. The base default is `1/10`, as in the binary example `baseTenth`, and
the stray rewards are `1/10`, `0` and `9/10`. Unlike the binary case, three responses on one
axis leave room to move (`exists_anchored_ne_base`).

* **Anchored.** With `a = exp(9β/50)`, anchored xeno-reproduction is
  `Q_β = (9a, 10, a) / (10a + 10)`. It is the anchored tilt with multiplier `ν = −4β/5`
  (`anchorThreeVec_eq_anchoredTilt`), so it is the unique anchored maximizer
  (`anchorThree_isAnchoredXeno`). Its expected deviance is `9a / (50 (a + 1))`, which rises
  strictly at every `β` (`anchorThree_expectedDeviance_strictMono`), and so does its mean square
  deviance `9a / (100 (a + 1))`.
* **Plain.** The plain tilt concentrates on `y₂`, the only response of largest stray reward. Its
  default runs to `1` and its expected deviance tends to `0`, below the base value `9/100`
  (`anchorThree_plain_overshoot`).
* **Limit.** As `β → ∞`, `Q_β` tends to `(9/10, 0, 1/10)` (`tendsto_anchorThreeVec`). This is the
  unique solution of the linear program `max E_q[r]` over anchored distributions
  (`anchorThree_lp`). The expected deviance tends to its value `9/50`
  (`anchorThree_tendsto_expectedDeviance`).
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.RLForLLM

/-! ### The base model -/

section Base

/-- **Three responses on one axis**, scoring `0`, `1/10` and `1`. -/
noncomputable def anchorThree : BehaviorCharacterization (Fin 3) 1 where
  score y _ := ![0, 1 / 10, 1] y
  score_mem y _ := by fin_cases y <;> norm_num

/-- The base probabilities `(9/20, 1/2, 1/20)`. -/
noncomputable def baseThreeVec : Fin 3 → ℝ := ![9 / 20, 1 / 2, 1 / 20]

/-- The base probabilities form a distribution. -/
theorem baseThreeVec_isProbabilityVector : IsProbabilityVector baseThreeVec :=
  ⟨fun y => by fin_cases y <;> norm_num [baseThreeVec], by
    simp only [baseThreeVec, Fin.sum_univ_three]; norm_num⟩

/-- **The base model** of the example, with default `1/10`. -/
noncomputable def baseThree : PMF (Fin 3) := baseThreeVec_isProbabilityVector.toPMF

/-- The base model gives back its probabilities. -/
theorem baseThree_toReal (y : Fin 3) : (baseThree y).toReal = baseThreeVec y :=
  IsProbabilityVector.toPMF_toReal _ y

/-- Every response has positive base probability. -/
theorem baseThree_pos (y : Fin 3) : 0 < (baseThree y).toReal := by
  rw [baseThree_toReal]; fin_cases y <;> norm_num [baseThreeVec]

/-- The base model has full support. -/
theorem baseThree_ne_zero (y : Fin 3) : baseThree y ≠ 0 := by
  intro h
  have := baseThree_pos y
  rw [h, ENNReal.toReal_zero] at this
  exact lt_irrefl 0 this

/-- The base default is `1/10`. -/
theorem baseThree_default : defaultBehavior baseThree anchorThree 0 = 1 / 10 := by
  simp only [defaultBehavior, expectation_eq_sum, Fin.sum_univ_three, baseThree_toReal]
  norm_num [baseThreeVec, anchorThree]

/-- The stray rewards are `1/10`, `0` and `9/10`. -/
theorem baseThree_stray (y : Fin 3) :
    localDeviance baseThree anchorThree y = ![1 / 10, 0, 9 / 10] y := by
  rw [localDeviance, deviance_one_axis, baseThree_default]
  fin_cases y <;> norm_num [anchorThree]

/-- The base expected deviance is `9/100`. -/
theorem baseThree_expectedDeviance : expectedDeviance baseThree anchorThree = 9 / 100 := by
  simp only [expectedDeviance, expectation_eq_sum, Fin.sum_univ_three, baseThree_toReal,
    baseThree_stray]
  norm_num [baseThreeVec]

end Base

/-! ### Anchored xeno-reproduction in closed form -/

section Anchored

/-- **The anchored model** `Q_β = (9a, 10, a) / (10a + 10)` with `a = exp(9β/50)`. -/
noncomputable def anchorThreeVec (β : ℝ) (y : Fin 3) : ℝ :=
  ![9 * exp (9 * β / 50), 10, exp (9 * β / 50)] y / (10 * exp (9 * β / 50) + 10)

/-- The weight `exp(β r + ν φ)` with `ν = −4β/5` equals `(a, 1, a) · exp(−2β/25)`, where
`a = exp(9β/50)`. -/
theorem anchorThree_exp (β : ℝ) (y : Fin 3) :
    exp (β * localDeviance baseThree anchorThree y +
        ∑ i, (fun _ => -(4 * β / 5)) i * anchorThree.score y i) =
      ![exp (9 * β / 50), 1, exp (9 * β / 50)] y * exp (-(2 * β / 25)) := by
  rw [baseThree_stray]
  fin_cases y <;> simp [anchorThree, ← exp_add] <;> ring_nf

/-- **The closed form is the anchored tilt** with multiplier `ν = −4β/5`, for `β ≠ 0`. -/
theorem anchorThreeVec_eq_anchoredTilt {β : ℝ} (hβ : β ≠ 0) :
    anchoredTilt (fun y => (baseThree y).toReal) (localDeviance baseThree anchorThree)
      anchorThree.score β (fun _ => -(4 * β / 5)) = anchorThreeVec β := by
  funext y
  have ha := exp_pos (9 * β / 50)
  have hu := exp_pos (-(2 * β / 25))
  rw [anchoredTilt_eq _ _ _ hβ, anchorThree_exp]
  simp only [anchorThree_exp, Fin.sum_univ_three, baseThree_toReal, anchorThreeVec]
  fin_cases y <;> simp [baseThreeVec] <;> field_simp <;> ring

/-- The anchored model is a distribution. -/
theorem anchorThreeVec_isProbabilityVector (β : ℝ) :
    IsProbabilityVector (anchorThreeVec β) := by
  have ha := exp_pos (9 * β / 50)
  refine ⟨fun y => ?_, ?_⟩
  · fin_cases y <;>
      simp only [anchorThreeVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      positivity
  · simp only [anchorThreeVec, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring

/-- **The anchored model keeps the default at `1/10`.** -/
theorem anchorThreeVec_isAnchored (β : ℝ) :
    IsAnchored anchorThree.score (defaultBehavior baseThree anchorThree) (anchorThreeVec β) := by
  have ha := exp_pos (9 * β / 50)
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [baseThree_default, Fin.sum_univ_three]
  simp only [anchorThreeVec, anchorThree]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- The anchored model as a `PMF`. -/
noncomputable def anchorThreePMF (β : ℝ) : PMF (Fin 3) :=
  (anchorThreeVec_isProbabilityVector β).toPMF

/-- The `PMF` gives back the closed form. -/
theorem anchorThreePMF_toReal (β : ℝ) :
    (fun y => (anchorThreePMF β y).toReal) = anchorThreeVec β :=
  funext fun y => IsProbabilityVector.toPMF_toReal _ y

/-- The `PMF` gives back the closed form, pointwise. -/
theorem anchorThreePMF_apply (β : ℝ) (y : Fin 3) :
    (anchorThreePMF β y).toReal = anchorThreeVec β y :=
  IsProbabilityVector.toPMF_toReal _ y

/-- **The closed form is anchored xeno-reproduction** at every `β > 0`. This is the sanity check
for `anchoredTilt_isUniqueMaximizer`: its hypotheses hold with `ν = −4β/5 ≠ 0`, and the maximizer
differs from the plain tilt. -/
theorem anchorThree_isAnchoredXeno {β : ℝ} (hβ : 0 < β) :
    IsAnchoredXeno baseThree anchorThree β (anchorThreePMF β) := by
  unfold IsAnchoredXeno
  rw [anchorThreePMF_toReal, ← anchorThreeVec_eq_anchoredTilt hβ.ne']
  refine anchoredTilt_isAnchoredMaximizer (isProbabilityVector_pmf _) baseThree_pos _ _ _ hβ _ ?_
  rw [anchorThreeVec_eq_anchoredTilt hβ.ne']
  exact anchorThreeVec_isAnchored β

/-- **The anchored expected deviance** is `9a / (50 (a + 1))` with `a = exp(9β/50)`. -/
theorem anchorThree_expectedDeviance (β : ℝ) :
    expectedDeviance (anchorThreePMF β) anchorThree =
      9 * exp (9 * β / 50) / (50 * (exp (9 * β / 50) + 1)) := by
  have ha := exp_pos (9 * β / 50)
  have h := anchorThreeVec_isAnchored β
  rw [← anchorThreePMF_toReal] at h
  rw [expectedDeviance_eq_of_isAnchored h, Fin.sum_univ_three]
  simp only [anchorThreePMF_apply, anchorThreeVec, baseThree_stray]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- **The anchored mean square deviance** is `9a / (100 (a + 1))`. -/
theorem anchorThree_meanSqDeviance (β : ℝ) :
    meanSqDeviance (anchorThreePMF β) anchorThree =
      9 * exp (9 * β / 50) / (100 * (exp (9 * β / 50) + 1)) := by
  have ha := exp_pos (9 * β / 50)
  have h := anchorThreeVec_isAnchored β
  rw [← anchorThreePMF_toReal] at h
  rw [anchored_meanSqDeviance_eq h, Fin.sum_univ_three]
  simp only [anchorThreePMF_apply, anchorThreeVec, baseThree_stray]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- For `c, d > 0` the map `β ↦ c a / (d (a + 1))` with `a = exp(9β/50)` is strictly
increasing: `a` rises with `β`, and `a / (a + 1)` rises with `a`. -/
theorem anchorThree_ratio_strictMono {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    StrictMono fun β : ℝ => c * exp (9 * β / 50) / (d * (exp (9 * β / 50) + 1)) := by
  intro a b hab
  have ha := exp_pos (9 * a / 50)
  have hb := exp_pos (9 * b / 50)
  have hlt : exp (9 * a / 50) < exp (9 * b / 50) := exp_lt_exp.2 (by linarith)
  simp only
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hlt (mul_pos hc hd)]

/-- **Anchoring removes the overshoot**. The expected deviance of anchored
xeno-reproduction rises strictly with `β`, and so does its mean square deviance. At `β = 0` it
is the base value `9/100`. -/
theorem anchorThree_expectedDeviance_strictMono :
    StrictMono (fun β => expectedDeviance (anchorThreePMF β) anchorThree) ∧
      StrictMono (fun β => meanSqDeviance (anchorThreePMF β) anchorThree) ∧
      expectedDeviance (anchorThreePMF 0) anchorThree = 9 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [anchorThree_expectedDeviance]
    exact anchorThree_ratio_strictMono (by norm_num) (by norm_num)
  · simp only [anchorThree_meanSqDeviance]
    exact anchorThree_ratio_strictMono (by norm_num) (by norm_num)
  · rw [anchorThree_expectedDeviance]; norm_num

/-- **Sanity check for `anchored_no_overshoot`.** The example meets every hypothesis: the base
has full support and `Q_β` is anchored xeno-reproduction at every `β > 0`. So the disruption is
`0`, and the expected deviance never falls below `9/100` and never falls as `β` rises. -/
theorem anchorThree_no_overshoot :
    (∀ β, 0 < β → disruptionScore baseThree (anchorThreePMF β) anchorThree = 0) ∧
    (∀ β, 0 < β → expectedDeviance baseThree anchorThree ≤
      expectedDeviance (anchorThreePMF β) anchorThree) ∧
    MonotoneOn (fun β => expectedDeviance (anchorThreePMF β) anchorThree) (Set.Ioi 0) :=
  anchored_no_overshoot baseThree baseThree_ne_zero anchorThree
    fun _ hβ => anchorThree_isAnchoredXeno hβ

end Anchored

/-! ### The plain tilt overshoots -/

section Plain

/-- **The plain tilt overshoots** in the same example. Only `y₂` has the largest
stray reward `9/10`, so the plain tilt concentrates on it, its expected deviance tends to `0`,
and at some `β > 0` it is below the base value `9/100`. The anchored model stays above `9/100`
at every `β > 0` (`anchorThree_expectedDeviance_strictMono`). -/
theorem anchorThree_plain_overshoot :
    Tendsto (fun β => expectedDeviance
        (tiltPMF baseThree (localDeviance baseThree anchorThree) β) anchorThree) atTop (𝓝 0) ∧
      ∃ β, 0 < β ∧ expectedDeviance
        (tiltPMF baseThree (localDeviance baseThree anchorThree) β) anchorThree <
          expectedDeviance baseThree anchorThree := by
  have hM : ∀ y, localDeviance baseThree anchorThree y ≤ 9 / 10 := fun y => by
    rw [baseThree_stray]; fin_cases y <;> norm_num
  have hA : ∃ y, localDeviance baseThree anchorThree y = 9 / 10 :=
    ⟨2, by rw [baseThree_stray]; norm_num⟩
  have honly : ∀ y, localDeviance baseThree anchorThree y = 9 / 10 → y = 2 := fun y hy => by
    rw [baseThree_stray] at hy
    fin_cases y <;> first | rfl | norm_num at hy
  have hlim := tendsto_expectedDeviance_xeno_atTop baseThree baseThree_ne_zero anchorThree hM hA
  rw [(xeno_limit_expectedDeviance_eq_zero_iff baseThree baseThree_ne_zero anchorThree
    one_pos hA).2 fun y z hy hz => by rw [honly y hy, honly z hz]] at hlim
  refine ⟨hlim, ?_⟩
  rw [baseThree_expectedDeviance]
  exact ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 9 / 100))).and
    (eventually_gt_atTop 0)).exists.imp fun β h => ⟨h.2, h.1⟩

end Plain

/-! ### The large-`β` limit is a linear program -/

section Limit

/-- The solution of the linear program, `(9/10, 0, 1/10)`. -/
noncomputable def anchorThreeLP : Fin 3 → ℝ := ![9 / 10, 0, 1 / 10]

/-- **The linear program**. Among distributions `q` that keep the default at `1/10`,
the mean stray reward is `9 (1 − q₁) / 50`. So it is at most `9/50`, with equality exactly at
`(9/10, 0, 1/10)`: the mass leaves the response at the default and splits between the two ends
in the ratio that keeps the mean. -/
theorem anchorThree_lp {q : Fin 3 → ℝ} (hq : IsProbabilityVector q)
    (hqa : IsAnchored anchorThree.score (defaultBehavior baseThree anchorThree) q) :
    ∑ y, q y * localDeviance baseThree anchorThree y = 9 * (1 - q 1) / 50 ∧
      (∑ y, q y * localDeviance baseThree anchorThree y = 9 / 50 ↔ q = anchorThreeLP) := by
  have hm := hqa 0
  have hs := hq.2
  rw [baseThree_default, Fin.sum_univ_three] at hm
  rw [Fin.sum_univ_three] at hs
  simp only [anchorThree, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hm
  have hval : ∑ y, q y * localDeviance baseThree anchorThree y = 9 * (1 - q 1) / 50 := by
    rw [Fin.sum_univ_three]
    simp only [baseThree_stray, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  refine ⟨hval, ?_⟩
  rw [hval]
  constructor
  · intro h
    have h1 : q 1 = 0 := by linarith
    funext y
    fin_cases y <;> simp [anchorThreeLP] <;> linarith
  · intro h
    rw [h]
    norm_num [anchorThreeLP]

/-- The linear program solution keeps the default at `1/10`. -/
theorem anchorThreeLP_isAnchored :
    IsProbabilityVector anchorThreeLP ∧
      IsAnchored anchorThree.score (defaultBehavior baseThree anchorThree) anchorThreeLP := by
  refine ⟨⟨fun y => by fin_cases y <;> norm_num [anchorThreeLP], ?_⟩, fun i => ?_⟩
  · simp only [anchorThreeLP, Fin.sum_univ_three]; norm_num
  · have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [baseThree_default, Fin.sum_univ_three]
    norm_num [anchorThreeLP, anchorThree]

/-- `(10 a + 10)⁻¹ → 0` as `β → ∞`, with `a = exp(9β/50)`. -/
theorem tendsto_anchorThree_inv :
    Tendsto (fun β : ℝ => (10 * exp (9 * β / 50) + 10)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => 9 * β / 50) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 9)).atTop_div_const (by norm_num)
  have h2 := (tendsto_exp_atTop.comp h1).const_mul_atTop (by norm_num : (0 : ℝ) < 10)
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 10 h2)

/-- **The anchored model tends to the linear program solution** as `β → ∞`. -/
theorem tendsto_anchorThreeVec (y : Fin 3) :
    Tendsto (fun β => anchorThreeVec β y) atTop (𝓝 (anchorThreeLP y)) := by
  have ht := tendsto_anchorThree_inv
  have hform : ∀ β, anchorThreeVec β y =
      ![9 / 10 * (1 - 10 * (10 * exp (9 * β / 50) + 10)⁻¹),
        10 * (10 * exp (9 * β / 50) + 10)⁻¹,
        1 / 10 * (1 - 10 * (10 * exp (9 * β / 50) + 10)⁻¹)] y := fun β => by
    have ha := exp_pos (9 * β / 50)
    fin_cases y <;> simp [anchorThreeVec] <;> field_simp <;> ring
  simp only [hform]
  fin_cases y
  · have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul 10)).const_mul (9 / 10)
    simpa [anchorThreeLP] using h
  · simpa [anchorThreeLP] using ht.const_mul 10
  · have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_mul 10)).const_mul (1 / 10)
    simpa [anchorThreeLP] using h

/-- **The expected deviance tends to the linear program value `9/50`.** This is the sanity check
for `tendsto_anchoredMean`: every hypothesis holds in the example, with the anchored maximizers
`Q_β` and the linear program optimum `(9/10, 0, 1/10)`. -/
theorem anchorThree_tendsto_expectedDeviance :
    Tendsto (fun β => expectedDeviance (anchorThreePMF β) anchorThree) atTop (𝓝 (9 / 50)) := by
  have hQ : ∀ β, 0 < β → IsAnchoredMaximizer (fun y => (baseThree y).toReal)
      (localDeviance baseThree anchorThree) anchorThree.score
      (defaultBehavior baseThree anchorThree) β (anchorThreeVec β) := fun β hβ => by
    have h := anchorThree_isAnchoredXeno hβ
    unfold IsAnchoredXeno at h
    rwa [anchorThreePMF_toReal] at h
  have hlim := tendsto_anchoredMean (isProbabilityVector_pmf baseThree) baseThree_pos hQ
    anchorThreeLP_isAnchored.1 anchorThreeLP_isAnchored.2
    fun q hq hqa => by
      rw [(anchorThree_lp hq hqa).1,
        (anchorThree_lp anchorThreeLP_isAnchored.1 anchorThreeLP_isAnchored.2).1]
      have := hq.1 1
      norm_num [anchorThreeLP]
      linarith
  rw [((anchorThree_lp anchorThreeLP_isAnchored.1 anchorThreeLP_isAnchored.2).2).2 rfl] at hlim
  refine hlim.congr fun β => ?_
  have h := anchorThreeVec_isAnchored β
  rw [← anchorThreePMF_toReal] at h
  rw [expectedDeviance_eq_of_isAnchored h]
  simp only [anchorThreePMF_apply]

end Limit

end LeanInterp.Bridges
