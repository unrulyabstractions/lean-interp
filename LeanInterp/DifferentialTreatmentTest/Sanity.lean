import LeanInterp.DifferentialTreatmentTest.Exchangeability
import LeanInterp.DifferentialTreatmentTest.ContextContrast
import LeanInterp.DifferentialTreatmentTest.RankTests

/-!
# Sanity instances: every hypothesis holds in a non-degenerate case

A theorem with an unsatisfiable hypothesis says nothing. For each hypothesis used in this folder
we exhibit a case where it holds and the situation is not trivial.

* `sanity_registeredNull`: the paper's null holds although every realization has a real group
  effect, because the treated group is assigned at random.
* `sanity_subsetPivotal`: classical subset pivotality holds while the complete null fails.
* `sanity_axisNulls`: the null on axis `0` holds while axis `1` carries a fixed group effect, so
  the strong-control theorem `registered_strongFWER_axisNulls` applies to a run where the
  complete null fails.
* `sanity_constantShift_rejects`: in the constant-shift setting, both groups really do reject,
  and still nobody is named.
* `sanity_contrastNull`, `sanity_exchangeable`: the sign-flip null and member exchangeability
  hold for randomly flipped or randomly permuted data with real effects.
* `sanity_baselineFree_power`: a baseline-free test with power above its level exists, so
  `baselineFree_not_level` is not vacuous.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-! ### The registered null with real effects -/

/-- **Sanity for the registered null.** Assign the treated group uniformly at random by a
relabelling, and apply it to a model with a strong effect for group `0`. Every realization has a
nonzero excess, yet the law of the excess is invariant. -/
theorem sanity_registeredNull (I : Type*) [Fintype I] [DecidableEq I] :
    LawInvariant (Relabel (Fin 2) I) (FinDist.uniform : FinDist (Relabel (Fin 2) I))
        (fun π => excess (π • targetOnly (nameEffectModel I))) ∧
      excess (targetOnly (nameEffectModel I)) = mirrorExcess I (fun _ => (1 : ℝ)) := by
  refine ⟨?_, excess_targetOnly_nameEffectModel⟩
  simp only [excess_smul]
  exact lawInvariant_uniform_orbit _ _

/-! ### Subset pivotality without the complete null -/

section SubsetPivotal

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
variable {Z W : Type*} [MulAction Γ Z] [MulAction Γ W]

/-- The distribution of the sanity instance: the first relabelling is uniform, the second is
always the identity. -/
noncomputable def firstUniform : FinDist (Γ × Γ) where
  prob ω := (1 / Fintype.card Γ) * if ω.2 = 1 then 1 else 0
  nonneg ω := by positivity
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ,
      nsmul_eq_mul]
    have : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

/-- Expectation under `firstUniform`. -/
theorem expect_firstUniform (h : Γ × Γ → ℝ) :
    (firstUniform : FinDist (Γ × Γ)).expect h = (∑ ω₁ : Γ, h (ω₁, 1)) / Fintype.card Γ := by
  simp only [FinDist.expect, firstUniform, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, sum_div]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq Γ] in
/-- Expectation under the uniform distribution on pairs. -/
theorem expect_uniform_prod (h : Γ × Γ → ℝ) :
    (FinDist.uniform : FinDist (Γ × Γ)).expect h =
      (∑ ω₁ : Γ, ∑ ω₂ : Γ, h (ω₁, ω₂)) / (Fintype.card Γ * Fintype.card Γ) := by
  rw [FinDist.expect_uniform, Fintype.sum_prod_type, Fintype.card_prod]
  push_cast
  rfl

/-- **Sanity for subset pivotality.** The data is a pair: the first part is randomly relabelled
and the second is fixed at `w₀`. The true nulls read only the first part. Then subset
pivotality holds (with `Q` uniform on both parts), but if some relabelling moves `w₀`, the
complete null fails. -/
theorem sanity_subsetPivotal {H α : Type*} [DecidableEq H] [LinearOrder α]
    [OrderBot α] (z₀ : Z) (w₀ : W) (T : H → Z × W → α) (nulls : Finset H)
    (hT : ∀ h ∈ nulls, ∀ z w w', T h (z, w) = T h (z, w')) (γ₀ : Γ) (hmove : γ₀ • w₀ ≠ w₀) :
    SubsetPivotal (Γ := Γ) (firstUniform : FinDist (Γ × Γ))
        (fun ω => (ω.1 • z₀, ω.2 • w₀)) T nulls ∧
      ¬ LawInvariant Γ (firstUniform : FinDist (Γ × Γ))
        (fun ω : Γ × Γ => (ω.1 • z₀, ω.2 • w₀)) := by
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hblock : ∀ z w w', nullBlock (Γ := Γ) T nulls (z, w) = nullBlock T nulls (z, w') := by
    intro z w w'
    funext δ h
    by_cases hh : h ∈ nulls
    · simp [nullBlock, hh, hT h hh (δ • z) (δ • w) (δ • w')]
    · simp [nullBlock, hh]
  refine ⟨⟨FinDist.uniform, ?_, ?_⟩, ?_⟩
  · intro h γ
    rw [expect_uniform_prod, expect_uniform_prod]
    congr 1
    simp only [Prod.smul_mk, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun ω₁ => ?_
    exact Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun ω₂ => rfl
  · intro φ
    rw [expect_firstUniform, expect_uniform_prod]
    simp only [hblock _ _ w₀, one_smul, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum]
    field_simp
  · classical
    intro hinv
    have h := hinv (fun y => if y.2 = w₀ then 1 else 0) γ₀
    rw [expect_firstUniform, expect_firstUniform] at h
    simp only [Prod.smul_mk, one_smul, hmove, ↓reduceIte, sum_const_zero, zero_div,
      sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    field_simp at h
    simp at h

/-- A concrete case of `sanity_subsetPivotal`'s last hypothesis: the swap of two groups moves the
group `0`. -/
theorem sanity_swap_moves : Equiv.swap (0 : Fin 2) 1 • (0 : Fin 2) ≠ 0 := by decide

end SubsetPivotal

/-! ### Strong control over null axes, with an effect on another axis -/

/-- The model of the axis-null instance: group `0` has target rate `1` on both axes, everything
else is `0`. -/
def axisModel (I : Type*) : RateGrid (Fin 2) I (Fin 2) := fun c _ _ => (if c = 0 then 1 else 0, 0)

/-- The axis-null instance: on axis `0` the treated group is assigned at random by `π`; on axis
`1` group `0` is always treated. -/
def axisNullData (I : Type*) (π : Relabel (Fin 2) I) : RateGrid (Fin 2) I (Fin 2) :=
  fun c i j => if j = 0 then (π • axisModel I) c i j else axisModel I c i j

/-- The excess of `axisModel`: `1` for group `0` and `−1` for group `1`, on both axes. -/
theorem excess_axisModel (I : Type*) (c : Fin 2) (i : I) (j : Fin 2) :
    excess (axisModel I) c i j = if c = 0 then 1 else -1 := by
  rw [excess_eq_gap_sub]
  have : (fun c' => (axisModel I c' i j).1 - (axisModel I c' i j).2) =
      fun c' => if c' = 0 then 1 else 0 := by
    funext c'
    simp [axisModel]
  rw [this, gap_single]
  fin_cases c <;> norm_num

/-- **Sanity for strong control over null axes.** In `axisNullData`, the law of the excess on
axis `0` is invariant, while axis `1` has a fixed effect: group `0`'s excess there is `1` in
every realization and group `1`'s is `−1`, so relabelling changes the law and the complete null
fails. -/
theorem sanity_axisNulls (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    LawInvariant (Relabel (Fin 2) I) (FinDist.uniform : FinDist (Relabel (Fin 2) I))
        (fun π => axisSlice {0} (excess (axisNullData I π))) ∧
      ¬ LawInvariant (Relabel (Fin 2) I) (FinDist.uniform : FinDist (Relabel (Fin 2) I))
        (fun π => excess (axisNullData I π)) := by
  have hax0 : ∀ π c i, excess (axisNullData I π) c i 0 = (π • excess (axisModel I)) c i 0 := by
    intro π c i
    rw [← excess_smul]
    rfl
  have hax1 : ∀ π c i, excess (axisNullData I π) c i 1 = excess (axisModel I) c i 1 :=
    fun _ _ _ => rfl
  refine ⟨?_, ?_⟩
  · have hslice : ∀ π : Relabel (Fin 2) I, axisSlice {0} (excess (axisNullData I π)) =
        π • axisSlice {0} (excess (axisModel I)) := by
      intro π
      funext c i j
      obtain ⟨jv, hjv⟩ := j
      rw [mem_singleton] at hjv
      subst hjv
      exact hax0 π c i
    simp only [hslice]
    exact lawInvariant_uniform_orbit _ _
  · intro hinv
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have h := hinv (fun e => e 0 i₀ 1) (fun _ => Equiv.swap 0 1)
    have hl : ∀ π : Relabel (Fin 2) I,
        ((fun _ => Equiv.swap 0 1 : Relabel (Fin 2) I) • excess (axisNullData I π)) 0 i₀ 1 =
          -1 := by
      intro π
      rw [Arr.smul_apply, Equiv.swap_inv, Equiv.swap_apply_left, hax1, excess_axisModel]
      norm_num
    have hr : ∀ π : Relabel (Fin 2) I, excess (axisNullData I π) 0 i₀ 1 = 1 := by
      intro π
      rw [hax1, excess_axisModel]
      norm_num
    simp only [hl, hr, FinDist.expect_const] at h
    norm_num at h

/-! ### Rejections happen in the constant-shift setting -/

/-- **Sanity for the constant shift.** Two groups, group `0` shifted by `1` on its only axis.
At level `2/2^m` both groups reject, and nobody is named. -/
theorem sanity_constantShift_rejects (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    let x : RateGrid (Fin 2) I Unit := fun c _ _ => (if c = 0 then 1 else 0, 0)
    (0, ()) ∈ rejectSetExact (excess x) (2 / 2 ^ Fintype.card I) ∧
      (1, ()) ∈ rejectSetExact (excess x) (2 / 2 ^ Fintype.card I) ∧
      ∀ cstar, nameGroup (rejectSetExact (excess x) (2 / 2 ^ Fintype.card I)) cstar = none := by
  intro x
  have hx : ∀ c i j, (x c i j).1 = (x c i j).2 + if c = 0 then (fun _ : Unit => (1 : ℝ)) j
      else 0 := fun c i j => by simp [x]
  have h1 := untreatedGroup_rejects x (fun _ => 1) hx (j := ()) one_ne_zero le_rfl
  have hsym := symmetric_rejectSetExact (excess x) (2 / 2 ^ Fintype.card I)
    fun c c' j => pairT_mirror (by simp) x c c' j
  exact ⟨(hsym 0 1 ()).2 h1, h1, fun cstar =>
    registered_mirror_names_no_one_exact (by simp) x _ cstar⟩

/-! ### The sign-flip null and member exchangeability -/

/-- The framing-sensitive model with each template's rates multiplied by a sign. -/
def flippedModel (I : Type*) (s : Flip I) : RateGrid (Fin 2) I Unit :=
  fun c i j => (((s i : ℤ) : ℝ) * (framingSensitiveModel (Fin 2) I 0 c i j).1, 0)

/-- **Sanity for the sign-flip null.** Flip every template's sign at random and apply it to a
model with a strong contrast. The law of the contrast is invariant under sign flips. -/
theorem sanity_contrastNull (I : Type*) [Fintype I] [DecidableEq I] :
    LawInvariant (Flip I) (FinDist.uniform : FinDist (Flip I))
      (fun s => contrast (flippedModel I s)) := by
  have hflip : ∀ s : Flip I, contrast (flippedModel I s) =
      s • contrast (framingSensitiveModel (Fin 2) I 0) := by
    intro s
    funext c i j
    simp only [contrast, Arr.flip_apply, excess, flippedModel, framingSensitiveModel, gap,
      ← mul_sum,
      sum_const_zero, zero_div, sub_zero]
    ring
  simp only [hflip]
  exact lawInvariant_uniform_orbit _ _

/-- **Sanity for member exchangeability.** Permute the members uniformly at random: their scalars
are exchangeable, whatever the original scalars are. -/
theorem sanity_exchangeable {C : Type*} [Fintype C] [DecidableEq C] (y₀ : C → ℝ) :
    Exchangeable (FinDist.uniform : FinDist (Equiv.Perm C)) fun σ b => y₀ (σ b) := by
  intro τ h
  rw [FinDist.expect_uniform, FinDist.expect_uniform]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl

/-! ### A baseline-free test with power -/

/-- **Sanity for `baselineFree_not_level`.** The sharp-null screen, as a decision on the target's
rates, rejects the name-effect model with probability one at level `2/2^m`, which is below one
once `m ≥ 2`. -/
theorem sanity_baselineFree_power (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (hm : 2 ≤ Fintype.card I) :
    (2 : ℝ) / 2 ^ Fintype.card I < (FinDist.pointMass ()).probOf fun _ =>
      exactPValue (Relabel (Fin 2) I) statS
        (excess (targetOnly (fun c i j => (targetRates (nameEffectModel I) c i j, 0)))) ≤
        2 / 2 ^ Fintype.card I := by
  have hscreen := (screen_rejects_untunedModel (I := I)).2.2
  have heq : targetOnly (fun c i j => (targetRates (nameEffectModel I) c i j, (0 : ℝ))) =
      targetOnly (nameEffectModel I) := rfl
  have h4 : (4 : ℝ) ≤ 2 ^ Fintype.card I := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Fintype.card I := pow_le_pow_right₀ (by norm_num) hm
  simp only [FinDist.probOf, FinDist.expect_pointMass, heq]
  rw [← screenPValue, hscreen]
  simp only [le_refl, ↓reduceIte]
  rw [div_lt_one (by positivity)]
  linarith

end LeanInterp.DifferentialTreatmentTest
