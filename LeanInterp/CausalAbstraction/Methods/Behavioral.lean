import LeanInterp.CausalAbstraction.Interchange

/-!
# Behavioral methods (Geiger et al., Section 3.3)

Behavioral methods look only at inputs and outputs. The paper shows that two of them are
special cases of causal abstraction.

**LIME** (Section 3.3.1, Definition 49) scores an interpretable model `H` against a black box `L`
by the average distance between their outputs on a finite neighborhood `Δₓ` of inputs. This is an
approximation score (Definition 41): the distribution is uniform on `Δₓ`, the statistic is the
expectation, and the similarity compares outputs (`lime_eq_approximationScore`).

**Integrated gradients** (Section 3.3.2, Definition 50) attributes the change of an output to the
coordinates of a hidden vector. We prove its **completeness axiom** for every continuously
differentiable output function (`sum_integratedGradient`): the attributions add up to the change
of output. Remark 51 follows (`remark51`): with an interchange intervention as the baseline, the
attributions compute the output of the interchange intervention.
-/

namespace CausalAbstraction

universe u v u' v'

/-! ## LIME (Definition 49) -/

section LIME

variable {VL : Type u} {ValL : VL → Type v} {VH : Type u'} {ValH : VH → Type v'}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)] {ι Out : Type*}

/-- **LIME fidelity** (Definition 49): the average distance between the outputs of `L` and `H` on
the inputs of a finite neighborhood `Δ`. Each input `x` is given to `L` as the intervention
`inL x` and to `H` as `inH x`. -/
noncomputable def limeFidelity (L : CausalModel ValL) (H : CausalModel ValH)
    (inL : ι → PartialSetting ValL) (inH : ι → PartialSetting ValH) (outL : TotalSetting ValL → Out)
    (outH : TotalSetting ValH → Out) (distance : Out → Out → ℝ) (Δ : Finset ι) : ℝ :=
  (∑ x ∈ Δ, distance (outL (L.intervene (hard (inL x))).solve)
    (outH (H.intervene (hard (inH x))).solve)) / Δ.card

/-- The similarity of Section 3.3.1: compare the outputs of the two settings. -/
noncomputable def outputDistance (outH : TotalSetting ValH → Out) (distance : Out → Out → ℝ)
    (a : Option (TotalSetting ValH)) (b : TotalSetting ValH) : ℝ :=
  (a.map fun a ↦ distance (outH a) (outH b)).getD 0

/-- **LIME is an approximate transformation** (Section 3.3.1). Take the uniform distribution on
the neighborhood, the expectation as statistic, and the output distance as similarity. If the map
`τ` carries the output of `L` to the output of `H` (for example, `τ` is the identity on inputs and
outputs), the approximation score is the LIME fidelity. -/
theorem lime_eq_approximationScore (L : CausalModel ValL) (H : CausalModel ValH)
    (inL : ι → PartialSetting ValL) (inH : ι → PartialSetting ValH) (outL : TotalSetting ValL → Out)
    (outH : TotalSetting ValH → Out) (distance : Out → Out → ℝ) (Δ : Finset ι) (hΔ : Δ.Nonempty)
    (τ : TotalSetting ValL → Option (TotalSetting ValH))
    (hτ : ∀ v, (τ v).map outH = some (outL v)) [DecidableEq ι] :
    approximationScore expectation (uniformPMF Δ hΔ) (outputDistance outH distance) τ L H
        (fun x ↦ hard (inL x)) (fun x ↦ hard (inH x)) =
      limeFidelity L H inL inH outL outH distance Δ := by
  unfold approximationScore limeFidelity
  rw [expectation_uniformPMF]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold outputDistance
  have h := hτ (L.intervene (hard (inL x))).solve
  obtain ⟨w, hw, hwo⟩ := Option.map_eq_some_iff.1 h
  rw [hw]
  simp [hwo]

end LIME

/-! ## Integrated gradients (Definition 50, Remark 51) -/

section IntegratedGradients

open intervalIntegral

variable {n : ℕ}

/-- The straight path `δ y + (1 - δ) y'` from the baseline `y'` to `y`. -/
def igPath (y y' : Fin n → ℝ) (δ : ℝ) : Fin n → ℝ := δ • y + (1 - δ) • y'

/-- **Integrated gradients** (Definition 50). The attribution of coordinate `i` of a hidden vector
with value `y` against the baseline `y'`, where `f` maps the hidden vector to the output:

  `IGᵢ(y, y') = (yᵢ - y'ᵢ) · ∫₀¹ ∂f(δ y + (1 - δ) y') / ∂yᵢ dδ`. -/
noncomputable def integratedGradient (f : (Fin n → ℝ) → ℝ) (y y' : Fin n → ℝ) (i : Fin n) : ℝ :=
  (y i - y' i) * ∫ δ in (0 : ℝ)..1, fderiv ℝ f (igPath y y' δ) (Pi.single i 1)

/-- The straight path from `y'` to `y` moves with constant velocity `y - y'`. -/
theorem hasDerivAt_igPath (y y' : Fin n → ℝ) (δ : ℝ) :
    HasDerivAt (igPath y y') (y - y') δ := by
  have h1 := (hasDerivAt_id δ).smul_const y
  have h2 := ((hasDerivAt_const δ (1 : ℝ)).sub (hasDerivAt_id δ)).smul_const y'
  convert h1.add h2 using 1
  · funext δ
    simp [igPath]
  · simp [sub_eq_add_neg]

/-- The straight path is continuous. -/
theorem continuous_igPath (y y' : Fin n → ℝ) : Continuous (igPath y y') := by
  unfold igPath
  fun_prop

/-- **Completeness of integrated gradients** (Section 3.3.2). For a continuously differentiable
output function, the attributions add up to the change of output from the baseline to `y`. -/
theorem sum_integratedGradient {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (y y' : Fin n → ℝ) :
    ∑ i, integratedGradient f y y' i = f y - f y' := by
  have hcont : ∀ e, Continuous fun δ ↦ fderiv ℝ f (igPath y y' δ) e := fun e ↦
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_igPath y y')).clm_apply continuous_const
  have hderiv : ∀ δ, HasDerivAt (f ∘ igPath y y') (fderiv ℝ f (igPath y y' δ) (y - y')) δ :=
    fun δ ↦ ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt δ (hasDerivAt_igPath y y' δ)
  have hftc : ∫ δ in (0 : ℝ)..1, fderiv ℝ f (igPath y y' δ) (y - y') = f y - f y' := by
    rw [integral_eq_sub_of_hasDerivAt (fun δ _ ↦ hderiv δ)
      ((hcont _).intervalIntegrable _ _)]
    simp [igPath]
  rw [← hftc]
  have hsplit : ∀ δ, fderiv ℝ f (igPath y y' δ) (y - y') =
      ∑ i, (y i - y' i) * fderiv ℝ f (igPath y y' δ) (Pi.single i 1) := by
    intro δ
    conv_lhs => rw [pi_eq_sum_univ (y - y')]
    simp only [map_sum, map_smul, smul_eq_mul, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  simp_rw [hsplit]
  rw [integral_finsetSum (f := fun i δ ↦ (y i - y' i) * fderiv ℝ f (igPath y y' δ) (Pi.single i 1))
    fun i _ ↦ (continuous_const.mul (hcont _)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integratedGradient, integral_const_mul]

/-- **Remark 51 (integrated gradients can compute interventions).** The output at the baseline
`y'` is the output at `y` minus the sum of the attributions. With `y` the value of the hidden
vector on the base input and `y'` its value on a source input, the left side is the output of the
interchange intervention `IntInv(M, ⟨x'⟩, ⟨Y⟩)`. -/
theorem remark51 {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (y y' : Fin n → ℝ) :
    f y' = f y - ∑ i, integratedGradient f y y' i := by
  rw [sum_integratedGradient hf]
  ring

end IntegratedGradients

end CausalAbstraction
