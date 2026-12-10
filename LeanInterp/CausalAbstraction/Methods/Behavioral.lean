import LeanInterp.CausalAbstraction.Methods.Patching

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
of output. Remark 51 follows. First for the output as a function of the hidden vector
(`remark51`). Then for a network given as a causal model (`remark51_interchange`): with the hidden
vector of a source input as the baseline, the base output minus the attributions is the output of
the interchange intervention `IntInv(M, ⟨x'⟩, ⟨Y⟩)` on the base input.

## Main declarations

* `limeFidelity`, `lime_eq_approximationScore`: Definition 49 and Section 3.3.1.
* `integratedGradient`, `sum_integratedGradient`: Definition 50 and its completeness axiom.
* `remark51`, `remark51_interchange`: Remark 51.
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
    fun δ ↦ ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt δ
      (hasDerivAt_igPath y y' δ)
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

/-! ## Remark 51 for a network -/

section Network

variable {V : Type u} (M : CausalModel fun _ : V ↦ ℝ) (hidden : Fin n → V)

open Classical in
/-- Fix the hidden vector `Y` (the neurons `hidden i`) to the values `y`. -/
noncomputable def hiddenSetting (y : Fin n → ℝ) : PartialSetting fun _ : V ↦ ℝ :=
  fun X ↦ if h : ∃ i, hidden i = X then some (y h.choose) else none

/-- Read the hidden vector `Proj_Y` off a total setting. -/
def hiddenVector (v : TotalSetting fun _ : V ↦ ℝ) : Fin n → ℝ := fun i ↦ v (hidden i)

/-- The output of the network on the input `x` when the hidden vector is fixed to `y`: the
function `y ↦ Proj_{X_Out}(M_{x ∪ y})` that Definition 50 differentiates. -/
noncomputable def patchedOutput (out : TotalSetting (fun _ : V ↦ ℝ) → ℝ)
    (x : PartialSetting fun _ : V ↦ ℝ) (y : Fin n → ℝ) : ℝ :=
  out (M.intervene (hard (x * hiddenSetting hidden y))).solve

/-- Fixing the hidden vector to the values it has in a setting agrees with that setting. -/
theorem hiddenSetting_agreesWith (v : TotalSetting fun _ : V ↦ ℝ) :
    (hiddenSetting hidden (hiddenVector hidden v)).AgreesWith v := by
  intro X x hX
  simp only [hiddenSetting] at hX
  split_ifs at hX with h
  cases hX
  simp only [hiddenVector]
  rw [h.choose_spec]

/-- The interchange intervention `IntInv(M, ⟨x'⟩, ⟨Y⟩)` fixes the hidden vector to its value on
the source input `x'`. -/
theorem interchange_eq_hiddenSetting (x' : PartialSetting fun _ : V ↦ ℝ) :
    interchangeIntervention M (fun _ ↦ x') (singleTarget (Set.range hidden)) =
      hiddenSetting hidden (hiddenVector hidden (M.intervene (hard x')).solve) := by
  classical
  funext X
  by_cases h : ∃ i, hidden i = X
  · simp only [interchangeIntervention, singleTarget, Set.mem_range, h, ite_true, Option.map_some,
      hiddenSetting, dite_true, hiddenVector]
    rw [h.choose_spec]
  · simp [interchangeIntervention, singleTarget, Set.mem_range, h, hiddenSetting]

/-- **Remark 51 (integrated gradients compute interchange interventions).** Let `M` be a recursive
network, `x` a base input and `x'` a source input. Take as baseline the hidden vector `y'` of the
source run. If the output is continuously differentiable in the hidden vector, the output of the
interchange intervention `IntInv(M, ⟨x'⟩, ⟨Y⟩)` on the base input is the base output minus the
integrated gradients of the base hidden vector against `y'`. -/
theorem remark51_interchange (hM : M.IsRecursive) (out : TotalSetting (fun _ : V ↦ ℝ) → ℝ)
    (x x' : PartialSetting fun _ : V ↦ ℝ) (hf : ContDiff ℝ 1 (patchedOutput M hidden out x)) :
    out (M.intervene (hard
        (x * interchangeIntervention M (fun _ ↦ x') (singleTarget (Set.range hidden))))).solve =
      out (M.intervene (hard x)).solve -
        ∑ i, integratedGradient (patchedOutput M hidden out x)
          (hiddenVector hidden (M.intervene (hard x)).solve)
          (hiddenVector hidden (M.intervene (hard x')).solve) i := by
  have hbase : out (M.intervene (hard x)).solve =
      patchedOutput M hidden out x (hiddenVector hidden (M.intervene (hard x)).solve) := by
    rw [patchedOutput, solve_hard_mul_of_agreesWith (hM.hard x).existsUnique_solution
      (hM.hard _).existsUnique_solution (hiddenSetting_agreesWith hidden _)]
  rw [interchange_eq_hiddenSetting, hbase]
  exact remark51 hf _ _

/-! ### A concrete network -/

/-- A three-neuron network: the input `0` defaults to `0`, the hidden neuron `1` copies it and the
output `2` squares the hidden neuron. -/
def squareNet : CausalModel fun _ : Fin 3 ↦ ℝ :=
  ⟨fun X v ↦ match X with
    | 0 => 0
    | 1 => v 0
    | 2 => v 1 * v 1⟩

/-- The run of `squareNet` under a hard intervention. -/
def squareRun (i : PartialSetting fun _ : Fin 3 ↦ ℝ) : TotalSetting fun _ : Fin 3 ↦ ℝ :=
  let a := (i 0).getD 0
  let b := (i 1).getD a
  let c := (i 2).getD (b * b)
  fun X ↦ match X with
    | 0 => a
    | 1 => b
    | 2 => c

/-- `squareNet` is recursive along the order of `Fin 3`. -/
theorem squareNet_isRecursive : squareNet.IsRecursive := by
  refine ⟨(· < ·), (measure Fin.val).wf, fun X v w h ↦ ?_⟩
  match X with
  | 0 => rfl
  | 1 => exact h 0 (by decide)
  | 2 => change v 1 * v 1 = w 1 * w 1; rw [h 1 (by decide)]

/-- The run solves `squareNet`. -/
theorem solve_squareNet (i : PartialSetting fun _ : Fin 3 ↦ ℝ) :
    (squareNet.intervene (hard i)).solve = squareRun i := by
  refine CausalModel.solve_eq _ (squareNet_isRecursive.hard i).existsUnique_solution ?_
  rw [mem_solutions_hard]
  refine ⟨fun X x hX ↦ ?_, fun X hX ↦ ?_⟩ <;>
    match X with
    | 0 | 1 | 2 => simp [squareRun, hX, squareNet]

/-- **Sanity check for Remark 51.** In `squareNet`, with the hidden neuron `1` and the output
neuron `2`, the output on an input `x` that does not fix the output is `y²` as a function of the
hidden value `y`, which is continuously differentiable. So `remark51_interchange` applies. -/
theorem squareNet_contDiff (x : PartialSetting fun _ : Fin 3 ↦ ℝ) (hx : x 2 = none) :
    ContDiff ℝ 1 (patchedOutput squareNet (fun _ : Fin 1 ↦ (1 : Fin 3)) (fun v ↦ v 2) x) := by
  have : patchedOutput squareNet (fun _ : Fin 1 ↦ (1 : Fin 3)) (fun v ↦ v 2) x =
      fun y ↦ y 0 * y 0 := by
    funext y
    have hy : ∀ a : Fin 1, y a = y 0 := fun a ↦ by rw [Subsingleton.elim a 0]
    simp [patchedOutput, solve_squareNet, squareRun, hiddenSetting, PartialSetting.mul_apply, hx,
      hy]
  rw [this]
  fun_prop

end Network

end IntegratedGradients

end CausalAbstraction
