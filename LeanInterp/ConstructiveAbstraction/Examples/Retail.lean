import LeanInterp.ConstructiveAbstraction.Linear

/-!
# The motivating example: category sales and revenue (Zhu, Garrido Mejia and Janzing, Section 4)

A retailer sells two products. Their sales volumes are `X₁` and `X₂`, at unit prices `α₁ = 1` and
`α₂ = 2`. Revenue is `Y = α₁ X₁ + α₂ X₂ + N_Y`. The stakeholder tracks total category sales
`X̄ = X₁ + X₂` and revenue `Ȳ = Y`, and asks: "what happens if category sales go up by one?"

**Without a macro noise the question is ill-defined.** Selling one more unit of product 1 raises
revenue by `α₁ = 1`. Selling one more unit of product 2 raises it by `α₂ = 2`. Both realize the
same macro shift (`naive_ill_defined`).

**With the macro noise of Equation (3) it is well-defined.** We commit to a macro coefficient
`β = 3/2` (the average price) and take the macro model `Ȳ = β X̄ + n̄`. The macro noise `q` then
records the part of revenue not explained by `β X̄`, and an implementation must keep it fixed.
Selling half a unit more of each product is such an implementation (`half_half_isImplementation`).
Selling one more unit of product 1 is not (`product_one_not_implementation`). Every
implementation raises revenue by exactly `β` (`every_implementation_raises_revenue_by_beta`).

The micro state is `(X₁, X₂, Y)` and the macro state is `(X̄, Ȳ)`, as vectors in `ℝ³` and `ℝ²`.
Section 5 of the paper revisits this example ("Motivating example revisited"); this file follows
that reading.
-/

namespace ConstructiveAbstraction.Examples.Retail

open Linear Matrix

/-- The micro states `(X₁, X₂, Y)`. -/
abbrev Micro := Fin 3 → ℝ

/-- The macro states `(X̄, Ȳ)`. -/
abbrev Macro := Fin 2 → ℝ

/-- The micro causal map: `Y` reads `X₁ + 2 X₂`; the sales volumes are exogenous. -/
noncomputable def microMap : Micro →ₗ[ℝ] Micro := Matrix.toLin' !![0, 0, 0; 0, 0, 0; 1, 2, 0]

/-- The aggregation: `X̄ = X₁ + X₂` and `Ȳ = Y`. -/
noncomputable def aggregation : Micro →ₗ[ℝ] Macro := Matrix.toLin' !![1, 1, 0; 0, 0, 1]

/-- The macro causal map chosen by the practitioner: `Ȳ` reads `β X̄` with `β = 3/2`. -/
noncomputable def macroMap : Macro →ₗ[ℝ] Macro := Matrix.toLin' !![0, 0; 3 / 2, 0]

/-- The micro causal map, computed. -/
theorem microMap_apply (x : Micro) : microMap x = ![0, 0, x 0 + 2 * x 1] := by
  ext i; fin_cases i <;> simp [microMap, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The aggregation, computed. -/
theorem aggregation_apply (x : Micro) : aggregation x = ![x 0 + x 1, x 2] := by
  ext i; fin_cases i <;> simp [aggregation, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The macro causal map, computed. -/
theorem macroMap_apply (x : Macro) : macroMap x = ![0, 3 / 2 * x 0] := by
  ext i; fin_cases i <;> simp [macroMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The micro graph has one layer of edges, so `I - A` is invertible: Assumption 1 holds. -/
theorem micro_bijective : Function.Bijective (identityMinus microMap) :=
  identityMinus_bijective_of_comp_self fun x ↦ by
    rw [microMap_apply, microMap_apply]; ext i; fin_cases i <;> simp

/-- The macro graph has one edge, so `I - Ā` is invertible. -/
theorem macro_injective : Function.Injective (identityMinus macroMap) :=
  (identityMinus_bijective_of_comp_self fun x ↦ by
    rw [macroMap_apply, macroMap_apply]; ext i; fin_cases i <;> simp).1

/-- The macro intervention "raise category sales by one": the macro shift by `(1, 0)`. -/
noncomputable def raiseSales : Macro → Macro := shiftIntervention ![1, 0]

/-- The micro shift `(I - A)⁻¹ δ` that results from shifting the micro mechanism by `δ`, for
`δ = e₁`: selling one more unit of product 1 also adds `1` to revenue. -/
theorem shift_productOne :
    (LinearEquiv.ofBijective _ micro_bijective).symm ![1, 0, 0] = ![1, 0, 1] := by
  rw [LinearEquiv.symm_apply_eq]
  change ![1, 0, 0] = identityMinus microMap ![1, 0, 1]
  rw [identityMinus_apply, microMap_apply]; ext i; fin_cases i <;> norm_num

/-- For `δ = e₂`: selling one more unit of product 2 adds `2` to revenue. -/
theorem shift_productTwo :
    (LinearEquiv.ofBijective _ micro_bijective).symm ![0, 1, 0] = ![0, 1, 2] := by
  rw [LinearEquiv.symm_apply_eq]
  change ![0, 1, 0] = identityMinus microMap ![0, 1, 2]
  rw [identityMinus_apply, microMap_apply]; ext i; fin_cases i <;> norm_num

/-- For `δ = (1/2, 1/2, 0)`: half a unit more of each product adds `3/2` to revenue. -/
theorem shift_halfHalf :
    (LinearEquiv.ofBijective _ micro_bijective).symm ![1 / 2, 1 / 2, 0] =
      ![1 / 2, 1 / 2, 3 / 2] := by
  rw [LinearEquiv.symm_apply_eq]
  change ![1 / 2, 1 / 2, 0] = identityMinus microMap ![1 / 2, 1 / 2, 3 / 2]
  rw [identityMinus_apply, microMap_apply]; ext i; fin_cases i <;> norm_num

/-! ## Without a macro noise: an ill-defined macro intervention -/

/-- The trivial macro noise: it records nothing, so every intervention preserves it. -/
def trivialNoise : Micro → Micro → Macro := fun _ _ ↦ 0

/-- A micro shift `δ` with `P δ = (1, 0)` implements "raise category sales by one" when the macro
noise records nothing. -/
theorem trivial_isImplementation {δ : Micro} (hδ : aggregation δ = ![1, 0]) :
    IsImplementation (linearSCM microMap) aggregation trivialNoise raiseSales
      (shiftIntervention δ) where
  solvable := uniquelySolvable_shift micro_bijective δ
  macro_target x := by simp [raiseSales, hδ]
  noise_preservation _ := rfl

/-- Selling one more unit of product 1 and selling one more unit of product 2 lead to different
macro states, for every noise value: revenue goes up by `1` in the first case and by `2` in the
second. -/
theorem productOne_productTwo_differ (n : Micro) :
    aggregation (((linearSCM microMap).intervene (shiftIntervention ![1, 0, 0])).solution n) ≠
      aggregation (((linearSCM microMap).intervene (shiftIntervention ![0, 1, 0])).solution n) := by
  intro heq
  have := congrFun heq 1
  rw [solution_shift_eq micro_bijective, solution_shift_eq micro_bijective, shift_productOne,
    shift_productTwo, map_add, map_add, aggregation_apply ![1, 0, 1],
    aggregation_apply ![0, 1, 2]] at this
  norm_num at this

/-- **The macro intervention is ill-defined without `q`.** Selling one more unit of product 1 and
selling one more unit of product 2 both implement "raise category sales by one" when the macro
noise is trivial, yet they lead to different macro states: revenue differs. So the macro
intervention is not well-defined (Definition 4). -/
theorem naive_ill_defined :
    ¬ IsWellDefinedIntervention (linearSCM microMap) aggregation trivialNoise raiseSales := by
  intro h
  have h1 := trivial_isImplementation (δ := ![1, 0, 0]) (by
    rw [aggregation_apply]; ext i; fin_cases i <;> simp)
  have h2 := trivial_isImplementation (δ := ![0, 1, 0]) (by
    rw [aggregation_apply]; ext i; fin_cases i <;> simp)
  exact productOne_productTwo_differ 0 (h.effect_unique _ _ h1 h2 0)

/-! ## With the macro noise of Equation (3): a well-defined macro intervention -/

/-- Half a unit more of each product implements "raise category sales by one" with respect to the
canonical macro noise: it raises `X̄` by one and keeps `q` fixed (Equations 9 and 10). -/
theorem half_half_isImplementation :
    IsImplementation (linearSCM microMap) aggregation (macroNoise microMap aggregation macroMap)
      raiseSales (shiftIntervention ![1 / 2, 1 / 2, 0]) := by
  rw [raiseSales, isImplementation_shift_iff micro_bijective]
  refine ⟨?_, ?_⟩
  · rw [aggregation_apply]; ext i; fin_cases i <;> norm_num
  · rw [noiseShiftMap_apply, shift_halfHalf, microMap_apply, aggregation_apply, aggregation_apply,
      macroMap_apply]
    ext i; fin_cases i <;> norm_num

/-- One more unit of product 1 is **not** an implementation with respect to the canonical macro
noise: it raises revenue by `1` instead of `β = 3/2`, and the difference changes `q`. -/
theorem product_one_not_implementation :
    ¬ IsImplementation (linearSCM microMap) aggregation (macroNoise microMap aggregation macroMap)
      raiseSales (shiftIntervention ![1, 0, 0]) := by
  rw [raiseSales, isImplementation_shift_iff micro_bijective]
  rintro ⟨-, h10⟩
  have := congrFun h10 1
  rw [noiseShiftMap_apply, shift_productOne, microMap_apply, aggregation_apply, aggregation_apply,
    macroMap_apply] at this
  norm_num at this

/-- **Every implementation raises revenue by `β`.** With the canonical macro noise, every
implementation of "raise category sales by one" moves the macro state from `P s(n)` to
`P s(n) + (1, 3/2)`: category sales go up by one and revenue by `β = 3/2`. -/
theorem every_implementation_raises_revenue_by_beta {i : Micro → Micro}
    (hi : IsImplementation (linearSCM microMap) aggregation
      (macroNoise microMap aggregation macroMap) raiseSales i) (n : Micro) :
    aggregation (((linearSCM microMap).intervene i).solution n) =
      aggregation ((linearSCM microMap).solution n) + ![1, 3 / 2] := by
  have h := theorem2_shift_effect micro_bijective hi n
  rw [← sub_eq_iff_eq_add']
  apply macro_injective
  rw [h, identityMinus_apply, macroMap_apply]
  ext i; fin_cases i <;> norm_num

/-- **The macro intervention is well-defined with `q`** (Theorems 2 and 3 in this example). -/
theorem raiseSales_wellDefined :
    IsWellDefinedIntervention (linearSCM microMap) aggregation
      (macroNoise microMap aggregation macroMap) raiseSales where
  exists_implementation := ⟨_, half_half_isImplementation⟩
  effect_unique _ _ hi hi' n := by
    rw [every_implementation_raises_revenue_by_beta hi n,
      every_implementation_raises_revenue_by_beta hi' n]

end ConstructiveAbstraction.Examples.Retail
