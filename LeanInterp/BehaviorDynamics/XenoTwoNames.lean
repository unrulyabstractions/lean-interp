import LeanInterp.BehaviorDynamics.XenoCollapseSharp
import LeanInterp.BehaviorDynamics.RefitSupport

/-!
# Two names: which tilts attain the bound `2^{m-1}`

On two names a model is fixed by its first share, and a round draws `m` names. The **refit** of
a round is the empirical frequency vector `p̂` of its sample. From any model a round collapses
with probability at least `2^{1-m}`; for `m ≥ 2` equality holds exactly at the uniform model
`(1/2, 1/2)`. So every refit map that keeps point masses has expected time to collapse at most
`2^{m-1}` (`sum_refit_notFixed_le` in `RefitAbsorption.lean` at `n = 2`; for tilts
`sum_tiltRefit_notFixed_le` in `XenoCollapse.lean`). This file asks which refit maps attain that
bound from the uniform start.

A refit map attains it if it sends every refit that is not collapsed back to the uniform model.
Then every round restarts from `(1/2, 1/2)`, the run survives `k` rounds with probability
exactly `(1 - 2^{1-m})^k`, and the expected time is exactly `2^{m-1}`
(`survival_of_recenters`, `tendsto_expectedTime_of_recenters`).

* **The flattening tilt** rewards each name by `-log qᵢ`. It sends every model to the uniform
  model on its support (`flattenRefit_apply`), so on two names it attains `2^{m-1}` for every
  `m` (`flattenRefit_survival`, `tendsto_flattenRefit_expectedTime`). So the bound `2^{m-1}` is
  sharp on two names for every `m`, within the tilt family.
* **The xeno tilt** has a single strength `β`. It sends the refit `q` to `(1/2, 1/2)` exactly when
  `q₀ e^{β q₁} = q₁ e^{β q₀}` (`xenoRefit_eq_half_iff`). With `m = 2` every refit that is not
  collapsed is already uniform (`xenoTwoSamples_survival`). With `m = 3` the strength
  `β = 3 ln 2` recenters both refits `(1/3, 2/3)` and `(2/3, 1/3)` (`xenoThree_survival`,
  `tendsto_xenoThree_expectedTime`). With `m = 4` the strength `2 ln 3` does
  (`XenoCollapseSharp.lean`). From `m = 5` on no strength does
  (`XenoTwoNamesStrict.lean`).

## Main declarations

* `sampledMessage_first_share`, `countModel`: a refit on two names is `(c/m, 1 - c/m)`.
* `survival_of_recenters`, `tendsto_expectedTime_of_recenters`.
* `flattenReward`, `flattenRefit`, `flattenRefit_apply`, `flattenRefit_survival`,
  `tendsto_flattenRefit_expectedTime`.
* `xenoRefit_eq_half_iff`, `xenoTwoSamples_survival`, `xenoThree_survival`,
  `tendsto_xenoThree_expectedTime`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization LeanInterp.Bridges

variable {n m : ℕ}

/-! ### Refits on two names -/

/-- The first share of a refit to `m` samples on two names is a count over `m`. -/
theorem sampledMessage_first_share (z : Fin m → Fin 2) :
    ∃ c : ℕ, c ≤ m ∧ sampledMessage z 0 = c / m := by
  classical
  refine ⟨(univ.filter fun j => z j = 0).card, (card_filter_le _ _).trans (by simp), ?_⟩
  rw [sampledMessage, sum_boole]

/-- **The refit of a count**: the model `(c/m, 1 - c/m)` on two names. -/
noncomputable def countModel (m c : ℕ) : Fin 2 → ℝ := ![c / m, 1 - c / m]

/-- A refit on two names is the model of its count. -/
theorem exists_countModel (hm : 0 < m) (z : Fin m → Fin 2) :
    ∃ c : ℕ, c ≤ m ∧ sampledMessage z = countModel m c := by
  obtain ⟨c, hc, hval⟩ := sampledMessage_first_share z
  refine ⟨c, hc, ?_⟩
  rw [eq_of_first_share (sampledMessage_isProbabilityVector hm z), hval, countModel]

/-! ### Refit maps that recenter every refit -/

/-- The uniform model on two names is not collapsed. -/
theorem notFixed_halfModel : notFixed halfModel = 1 := by
  refine notFixed_of_not_isPointMass ?_
  rintro ⟨i, hi⟩
  fin_cases i <;> norm_num [halfModel] at hi

/-- **From the uniform model, one round survives with probability `1 - 2^{1-m}`**, for every
refit map that is collapsed exactly when its input is. -/
theorem refitStep_notFixed_halfModel {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hm : 0 < m)
    (hcol : ∀ q, IsProbabilityVector q → (IsPointMass (F q) ↔ IsPointMass q)) :
    refitStep F m notFixed halfModel = 1 - 1 / ((2 : ℕ) : ℝ) ^ (m - 1) := by
  rw [refitStep_notFixed_eq hm hcol halfModel_isProbabilityVector]
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  simp only [halfModel, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.add_sub_cancel, Nat.cast_ofNat, div_pow, one_pow, pow_succ]
  field_simp
  ring

/-- **A refit map that recenters every refit attains the bound.** Let `F` keep probability
vectors, be collapsed exactly when its input is, and send every refit of `m` samples that is not
collapsed to `(1/2, 1/2)`. From the uniform model the run survives `k` rounds with probability
exactly `(1 - 2^{1-m})^k`. -/
theorem survival_of_recenters {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hm : 0 < m)
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q))
    (hcol : ∀ q, IsProbabilityVector q → (IsPointMass (F q) ↔ IsPointMass q))
    (hrec : ∀ z : Fin m → Fin 2,
      IsPointMass (F (sampledMessage z)) ∨ F (sampledMessage z) = halfModel) (k : ℕ) :
    refitExpect F m k notFixed halfModel = (1 - 1 / ((2 : ℕ) : ℝ) ^ (m - 1)) ^ k := by
  have hfix : ∀ q, IsProbabilityVector q → IsPointMass q → IsPointMass (F q) := fun q hq =>
    (hcol q hq).2
  induction k with
  | zero => simpa using notFixed_halfModel
  | succ k ih =>
    have hpt : ∀ z : Fin m → Fin 2, refitExpect F m k notFixed (F (sampledMessage z)) =
        (1 - 1 / ((2 : ℕ) : ℝ) ^ (m - 1)) ^ k * notFixed (F (sampledMessage z)) := fun z => by
      rcases hrec z with h | h
      · rw [refitExpect_notFixed_of_isPointMass hm hF hfix k
          (hF _ (sampledMessage_isProbabilityVector hm z)) h, notFixed_of_isPointMass h,
          mul_zero]
      · rw [h, ih, notFixed_halfModel, mul_one]
    rw [refitExpect_succ]
    simp only [hpt, mul_left_comm (sampleWeight halfModel _), ← mul_sum]
    rw [← refitStep, refitStep_notFixed_halfModel hm hcol, pow_succ]

/-- **The expected time to collapse is then exactly `2^{m-1}`**: the partial sums of the
survival probabilities tend to `2^{m-1}`. -/
theorem tendsto_expectedTime_of_recenters {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hm : 0 < m)
    (hF : ∀ q, IsProbabilityVector q → IsProbabilityVector (F q))
    (hcol : ∀ q, IsProbabilityVector q → (IsPointMass (F q) ↔ IsPointMass q))
    (hrec : ∀ z : Fin m → Fin 2,
      IsPointMass (F (sampledMessage z)) ∨ F (sampledMessage z) = halfModel) :
    Tendsto (fun K => ∑ k ∈ range K, refitExpect F m k notFixed halfModel) atTop
      (𝓝 (2 ^ (m - 1))) := by
  have hpos : (0 : ℝ) < 1 / ((2 : ℕ) : ℝ) ^ (m - 1) := by positivity
  have hle : 1 / ((2 : ℕ) : ℝ) ^ (m - 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hsum := hasSum_geometric_of_lt_one (r := 1 - 1 / ((2 : ℕ) : ℝ) ^ (m - 1))
    (by linarith) (by linarith)
  have hlim : (1 - (1 - 1 / ((2 : ℕ) : ℝ) ^ (m - 1)))⁻¹ = 2 ^ (m - 1) := by simp
  rw [hlim] at hsum
  refine hsum.tendsto_sum_nat.congr fun K => sum_congr rfl fun k _ => ?_
  exact (survival_of_recenters hm hF hcol hrec k).symm

/-! ### The flattening tilt -/

/-- **The flattening reward** `rᵢ = -log qᵢ`. Tilting by it at strength `1` multiplies each
positive share by its own inverse. Lean sets `log 0 = 0`, and a name with share `0` keeps
share `0` under every tilt. -/
noncomputable def flattenReward (q : Fin n → ℝ) (i : Fin n) : ℝ := -log (q i)

/-- **The flattening tilt**: the tilt refit by the flattening reward at strength `1`. -/
noncomputable def flattenRefit : (Fin n → ℝ) → Fin n → ℝ := tiltRefit flattenReward 1

/-- A share times its flattening weight is `1` on the support and `0` off it. -/
theorem mul_exp_flattenReward {q : Fin n → ℝ} (hq : IsProbabilityVector q) (i : Fin n) :
    q i * exp (1 * flattenReward q i) = if q i = 0 then 0 else 1 := by
  split_ifs with h
  · rw [h, zero_mul]
  · have hpos : 0 < q i := lt_of_le_of_ne (hq.1 i) (Ne.symm h)
    rw [one_mul, flattenReward, exp_neg, exp_log hpos, mul_inv_cancel₀ h]

/-- **The flattening tilt sends a model to the uniform model on its support.** -/
theorem flattenRefit_apply {q : Fin n → ℝ} (hq : IsProbabilityVector q) (i : Fin n) :
    flattenRefit q i = (if q i = 0 then 0 else 1) / supportSize q := by
  have hZ : tiltNorm q (flattenReward q) 1 = supportSize q := by
    have hite : ∀ j, (if q j = 0 then (0 : ℝ) else 1) = if q j ≠ 0 then 1 else 0 := fun j => by
      by_cases h : q j = 0 <;> simp [h]
    simp only [tiltNorm, mul_exp_flattenReward hq, hite, sum_boole, supportSize]
  rw [flattenRefit, tiltRefit, tilt_eq, hZ, mul_exp_flattenReward hq]

/-- On two names the flattening tilt sends every model that is not collapsed to `(1/2, 1/2)`. -/
theorem flattenRefit_twoNames {q : Fin 2 → ℝ} (hq : IsProbabilityVector q)
    (h : ¬ IsPointMass q) : flattenRefit q = halfModel := by
  have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  have h0 : q 0 ≠ 0 := fun h0 => h ⟨1, by linarith⟩
  have h1 : q 1 ≠ 0 := fun h1 => h ⟨0, by linarith⟩
  have hsize : supportSize q = 2 := by
    have : univ.filter (fun i => q i ≠ 0) = univ := by
      ext i; fin_cases i <;> simp [h0, h1]
    simp only [supportSize, this, card_univ, Fintype.card_fin]
  funext i
  rw [flattenRefit_apply hq, hsize]
  fin_cases i <;> simp [h0, h1, halfModel]

/-- The flattening tilt of a probability vector is collapsed exactly when the vector is. -/
theorem flattenRefit_isPointMass_iff {q : Fin n → ℝ} (hq : IsProbabilityVector q) :
    IsPointMass (flattenRefit q) ↔ IsPointMass q :=
  tilt_isPointMass_iff hq _ _

/-- **The flattening tilt recenters every refit on two names.** -/
theorem flattenRefit_recenters (hm : 0 < m) (z : Fin m → Fin 2) :
    IsPointMass (flattenRefit (sampledMessage z)) ∨
      flattenRefit (sampledMessage z) = halfModel := by
  by_cases h : IsPointMass (sampledMessage z)
  · exact Or.inl ((flattenRefit_isPointMass_iff (sampledMessage_isProbabilityVector hm z)).2 h)
  · exact Or.inr (flattenRefit_twoNames (sampledMessage_isProbabilityVector hm z) h)

/-- **The flattening tilt attains the bound on two names for every `m`**: from the uniform model
the run survives `k` rounds with probability exactly `(1 - 2^{1-m})^k`. -/
theorem flattenRefit_survival (hm : 0 < m) (k : ℕ) :
    refitExpect flattenRefit m k notFixed halfModel = (1 - 1 / ((2 : ℕ) : ℝ) ^ (m - 1)) ^ k :=
  survival_of_recenters hm (fun _ hq => tiltRefit_isProbabilityVector _ _ hq)
    (fun _ hq => flattenRefit_isPointMass_iff hq) (flattenRefit_recenters hm) k

/-- **From the uniform model on two names, the flattening tilt has expected time to collapse
exactly `2^{m-1}`**: the partial sums of the survival probabilities tend to `2^{m-1}`. -/
theorem tendsto_flattenRefit_expectedTime (hm : 0 < m) :
    Tendsto (fun K => ∑ k ∈ range K, refitExpect flattenRefit m k notFixed halfModel) atTop
      (𝓝 (2 ^ (m - 1))) :=
  tendsto_expectedTime_of_recenters hm (fun _ hq => tiltRefit_isProbabilityVector _ _ hq)
    (fun _ hq => flattenRefit_isPointMass_iff hq) (flattenRefit_recenters hm)

/-! ### The xeno tilt on two names -/

/-- **When the xeno tilt recenters.** On two names the xeno refit sends the model `q` to
`(1/2, 1/2)` exactly when `q₀ e^{β q₁} = q₁ e^{β q₀}`. The stray reward of each name is the
share of the other one (`strayReward_twoNames`). -/
theorem xenoRefit_eq_half_iff {q : Fin 2 → ℝ} (hq : IsProbabilityVector q) (β : ℝ) :
    xenoRefit twoNames β q = halfModel ↔ q 0 * exp (β * q 1) = q 1 * exp (β * q 0) := by
  have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  have hr0 : strayReward twoNames q 0 = q 1 := by rw [strayReward_twoNames hq]; linarith
  have hr1 : strayReward twoNames q 1 = q 0 := by rw [strayReward_twoNames hq]; linarith
  have hZ : tiltNorm q (strayReward twoNames q) β =
      q 0 * exp (β * q 1) + q 1 * exp (β * q 0) := by
    rw [tiltNorm, Fin.sum_univ_two, hr0, hr1]
  have hZpos := tiltNorm_pos hq (strayReward twoNames q) β
  have h0 : xenoRefit twoNames β q 0 = q 0 * exp (β * q 1) / tiltNorm q
      (strayReward twoNames q) β := by rw [xenoRefit, tiltRefit, tilt_eq, hr0]
  have h1 : xenoRefit twoNames β q 1 = q 1 * exp (β * q 0) / tiltNorm q
      (strayReward twoNames q) β := by rw [xenoRefit, tiltRefit, tilt_eq, hr1]
  constructor
  · intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    rw [h0] at e0
    rw [h1] at e1
    simp only [halfModel, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    rw [div_eq_iff hZpos.ne'] at e0 e1
    linarith
  · intro h
    have hA : 0 < q 0 * exp (β * q 1) := by rw [hZ, ← h] at hZpos; linarith
    have hhalf : ∀ x : ℝ, x ≠ 0 → x / (x + x) = 1 / 2 := fun x hx => by field_simp; ring
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, h0, hZ, halfModel, Matrix.cons_val_zero]
      rw [← h]
      exact hhalf _ hA.ne'
    · simp only [Fin.mk_one, h1, hZ, halfModel, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← h]
      exact hhalf _ hA.ne'

/-- **Two samples: every strength attains the bound.** A refit of two samples that is not
collapsed is `(1/2, 1/2)`, which the xeno tilt keeps. From the uniform model the run survives
`k` rounds with probability exactly `(1/2)^k`. -/
theorem xenoTwoSamples_survival (β : ℝ) (k : ℕ) :
    refitExpect (xenoRefit twoNames β) 2 k notFixed halfModel =
      (1 - 1 / ((2 : ℕ) : ℝ) ^ (2 - 1)) ^ k := by
  refine survival_of_recenters (by norm_num) (fun _ hq => tiltRefit_isProbabilityVector _ _ hq)
    (fun q hq => tilt_isPointMass_iff hq _ _) (fun z => ?_) k
  have hq := sampledMessage_isProbabilityVector (by norm_num) z
  have hcol := tilt_isPointMass_iff hq (strayReward twoNames (sampledMessage z)) β
  obtain ⟨c, hc, hz⟩ := exists_countModel (by norm_num) z
  rw [hz] at hcol ⊢
  interval_cases c
  · exact Or.inl (hcol.2 ⟨1, by norm_num [countModel]⟩)
  · right
    rw [show countModel 2 1 = halfModel by
      funext i; fin_cases i <;> norm_num [countModel, halfModel]]
    exact xenoRefit_halfModel β
  · exact Or.inl (hcol.2 ⟨0, by norm_num [countModel]⟩)

/-- The strength `β = 3 ln 2` that recenters the refits of three samples. -/
noncomputable def recenterStrengthThree : ℝ := 3 * log 2

/-- At `β = 3 ln 2` the stray weights of `(1/3, 2/3)` balance: `(1/3) e^{2β/3} = (2/3) e^{β/3}`. -/
theorem recenterStrengthThree_balance :
    (1 / 3 : ℝ) * exp (recenterStrengthThree * (2 / 3)) =
      (2 / 3) * exp (recenterStrengthThree * (1 / 3)) := by
  have e1 : exp (recenterStrengthThree * (1 / 3)) = 2 := by
    rw [recenterStrengthThree, show 3 * log 2 * (1 / 3) = log 2 by ring, exp_log (by norm_num)]
  have e2 : exp (recenterStrengthThree * (2 / 3)) = 4 := by
    rw [show recenterStrengthThree * (2 / 3) = recenterStrengthThree * (1 / 3) +
      recenterStrengthThree * (1 / 3) by ring, exp_add, e1]
    norm_num
  rw [e1, e2]
  norm_num

/-- **Three samples: the strength `3 ln 2` recenters every refit.** It sends both refits
`(1/3, 2/3)` and `(2/3, 1/3)` to `(1/2, 1/2)`; the other two refits are collapsed. -/
theorem xenoThree_recenters (z : Fin 3 → Fin 2) :
    IsPointMass (xenoRefit twoNames recenterStrengthThree (sampledMessage z)) ∨
      xenoRefit twoNames recenterStrengthThree (sampledMessage z) = halfModel := by
  have hq := sampledMessage_isProbabilityVector (by norm_num) z
  have hcol := tilt_isPointMass_iff hq (strayReward twoNames (sampledMessage z))
    recenterStrengthThree
  obtain ⟨c, hc, hz⟩ := exists_countModel (by norm_num) z
  rw [hz] at hq hcol ⊢
  have hb := recenterStrengthThree_balance
  interval_cases c
  · exact Or.inl (hcol.2 ⟨1, by norm_num [countModel]⟩)
  · refine Or.inr ((xenoRefit_eq_half_iff hq _).2 ?_)
    norm_num [countModel] at hb ⊢
    linarith
  · refine Or.inr ((xenoRefit_eq_half_iff hq _).2 ?_)
    norm_num [countModel] at hb ⊢
    linarith
  · exact Or.inl (hcol.2 ⟨0, by norm_num [countModel]⟩)

/-- **Three samples: the strength `3 ln 2` attains the bound.** From the uniform model the run
survives `k` rounds with probability exactly `(3/4)^k = (1 - 2^{1-3})^k`. -/
theorem xenoThree_survival (k : ℕ) :
    refitExpect (xenoRefit twoNames recenterStrengthThree) 3 k notFixed halfModel =
      (1 - 1 / ((2 : ℕ) : ℝ) ^ (3 - 1)) ^ k :=
  survival_of_recenters (by norm_num) (fun _ hq => tiltRefit_isProbabilityVector _ _ hq)
    (fun q hq => tilt_isPointMass_iff hq _ _) xenoThree_recenters k

/-- **Three samples: from the uniform model the expected time to collapse is exactly
`4 = 2^{3-1}`.** -/
theorem tendsto_xenoThree_expectedTime :
    Tendsto (fun K => ∑ k ∈ range K,
        refitExpect (xenoRefit twoNames recenterStrengthThree) 3 k notFixed halfModel)
      atTop (𝓝 4) := by
  have h := tendsto_expectedTime_of_recenters (m := 3) (by norm_num)
    (fun _ hq => tiltRefit_isProbabilityVector _ _ hq)
    (fun q hq => tilt_isPointMass_iff hq _ _) xenoThree_recenters
  norm_num at h
  exact h

end LeanInterp.BehaviorDynamics
