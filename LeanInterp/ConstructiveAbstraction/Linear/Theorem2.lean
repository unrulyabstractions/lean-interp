import LeanInterp.ConstructiveAbstraction.Linear.Basic

/-!
# The linear case: Theorem 2 (Section 5)

With the canonical macro noise of Equation (3), every implementation of a macro intervention has
the macro effect that the macro model predicts. As for Theorem 4, the proof needs the intervened
macro equation to have at most one solution. For shift interventions this holds when `I - Ā` is
injective, and the macro effect is `(I - Ā) x̄ = q(s(n), n) + c̄` (`theorem2_shift`). Without
macro uniqueness the conclusion fails, already for a linear model (`Theorem2Counterexample`).

## Main declarations

* `identityMinus`, `solution_linearSCM`: the solution `(I - A)⁻¹ n` of the linear model.
* `linear_factorization`, `theorem2`, `theorem2_wellDefined`, `theorem2_shift`: Theorem 2.
* `Theorem2Counterexample.theorem2_needs_macro_uniqueness`: Theorem 2 fails without macro
  uniqueness.
-/

namespace ConstructiveAbstraction

namespace Linear

open LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable {A : V →ₗ[K] V} {P : V →ₗ[K] W} {Abar : W →ₗ[K] W}

/-! ## Solutions of the linear model -/

omit [AddCommGroup W] [Module K W] in
/-- The linear map `I - A`, the identity minus `A`. The linear model `x = A x + n` has the unique
solution `(I - A)⁻¹ n` when it is a bijection. It is the map `I - A` of the shared linear model
`LeanInterp.LinearSCM`. -/
abbrev identityMinus (A : V →ₗ[K] V) : V →ₗ[K] V := (⟨A⟩ : LeanInterp.LinearSCM K V).identityMinus

omit [AddCommGroup W] [Module K W] in
/-- `(I - A) x = x - A x`. -/
@[simp] theorem identityMinus_apply (A : V →ₗ[K] V) (x : V) : identityMinus A x = x - A x := rfl

/-- A solution `x` of the shifted linear model `x = A x + n + δ` satisfies `(I - A) x = n + δ`. -/
theorem identityMinus_eq_of_isSolution {δ n x : V}
    (h : ((linearSCM A).intervene (shiftIntervention δ)).IsSolution n x) :
    identityMinus A x = n + δ := by
  change x = A x + n + δ at h
  rw [add_assoc] at h
  exact sub_eq_of_eq_add' h

/-- If `A ∘ A = 0`, then `I - A` is a bijection with inverse `I + A`. This covers every linear
model whose causal graph has a single layer of edges, such as the motivating example. -/
theorem identityMinus_bijective_of_comp_self (hA : ∀ x, A (A x) = 0) :
    Function.Bijective (identityMinus A) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x ↦ x + A x, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [map_sub, hA]
  · simp [hA]

/-- Assumption 1 for a linear model. If `I - A` is a bijection, then `x = A x + n + δ` has exactly
one solution for every `n` and every shift `δ`. -/
theorem uniquelySolvable_shift (hA : Function.Bijective (identityMinus A)) (δ : V) :
    ((linearSCM A).intervene (shiftIntervention δ)).UniquelySolvable := by
  intro n
  obtain ⟨x, hx⟩ := hA.2 (n + δ)
  refine ⟨x, ?_, fun y hy ↦ hA.1 ?_⟩
  · change x = A x + n + δ
    simp only [identityMinus_apply] at hx
    rw [add_assoc, ← hx]; abel
  · rw [hx]
    exact identityMinus_eq_of_isSolution hy

/-- Assumption 1 for the linear micro model without intervention. -/
theorem uniquelySolvable_linearSCM (hA : Function.Bijective (identityMinus A)) :
    (linearSCM A).UniquelySolvable := by
  simpa using uniquelySolvable_shift hA 0

/-- The solution of the shifted linear model is `(I - A)⁻¹ (n + δ)`, written here as: `(I - A)`
sends it to `n + δ`. -/
theorem solution_shift (hA : Function.Bijective (identityMinus A)) (δ n : V) :
    (identityMinus A) (((linearSCM A).intervene (shiftIntervention δ)).solution n) = n + δ := by
  exact identityMinus_eq_of_isSolution (SCM.solution_isSolution (uniquelySolvable_shift hA δ) n)

/-- The solution of the linear micro model is `(I - A)⁻¹ n`, written here as: `(I - A)` sends it
to `n`. -/
theorem solution_linearSCM (hA : Function.Bijective (identityMinus A)) (n : V) :
    (identityMinus A) ((linearSCM A).solution n) = n := by
  simpa using solution_shift hA 0 n

/-! ## Theorem 2 -/

/-- Equation (4) holds for the linear model with the canonical macro noise of Equation (3) and
the linear macro model `x̄ = Ā x̄ + n̄`. -/
theorem linear_factorization :
    MacroFactorization (linearSCM A) P (macroNoise A P Abar) (linearSCM Abar) := by
  intro x n
  simp only [linearSCM_mechanism, macroNoise_apply, map_add]
  abel

/-- **Theorem 2 (all macro interventions are well-defined).** In the linear model with the macro
noise of Equation (3), every implementation `i` of a macro intervention `ī` has the macro effect
that the macro model predicts: `P s⁽ⁱ⁾(n) = s̄⁽ⁱ̄⁾(q(s(n), n))`.

As in Theorem 4 we assume that the intervened macro equation `x̄ = ī(Ā x̄ + n̄)` has at most one
solution at the macro noise (`hU`). The paper writes `s̄⁽ⁱ̄⁾ = (I - Ā)⁻¹`, which is the solution map
only for `ī = id`. For shifts see `theorem2_shift`. Without `hU` the conclusion can fail
(`Theorem2Counterexample.theorem2_needs_macro_uniqueness`). -/
theorem theorem2 {ibar : W → W} {i : V → V}
    (hi : IsImplementation (linearSCM A) P (macroNoise A P Abar) ibar i) (n : V)
    (hU : MacroUnique (linearSCM Abar) ibar (macroNoise A P Abar ((linearSCM A).solution n) n)) :
    P (((linearSCM A).intervene i).solution n) =
      ((linearSCM Abar).intervene ibar).solution
        (macroNoise A P Abar ((linearSCM A).solution n) n) :=
  macroEffect_eq_macroSolution linear_factorization hi n hU

/-- For a macro shift `x̄ ↦ x̄ + c̄`, the intervened macro equation `x̄ = Ā x̄ + n̄ + c̄` has at
most one solution when `I - Ā` is injective. -/
theorem macroUnique_shift (hAbar : Function.Injective (identityMinus Abar)) (cbar nbar : W) :
    MacroUnique (linearSCM Abar) (shiftIntervention cbar) nbar := by
  intro x y hx hy
  exact hAbar ((identityMinus_eq_of_isSolution hx).trans (identityMinus_eq_of_isSolution hy).symm)

/-- **Theorem 2 for macro shifts.** Every implementation `i` of the macro shift `x̄ ↦ x̄ + c̄` moves
the macro state to the solution of `(I - Ā) x̄ = q(s(n), n) + c̄`. When `I - Ā` is injective this
pins down the macro effect, so all implementations agree. -/
theorem theorem2_shift {cbar : W} {i : V → V}
    (hi : IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention cbar) i)
    (n : V) :
    (identityMinus Abar) (P (((linearSCM A).intervene i).solution n)) =
      macroNoise A P Abar ((linearSCM A).solution n) n + cbar := by
  exact identityMinus_eq_of_isSolution (macroImage_isSolution linear_factorization hi n)

/-- **Theorem 2, in the language of Definition 4.** In the linear model with the macro noise of
Equation (3), a macro intervention `ī` with at least one implementation is well-defined, provided
the intervened macro equation `x̄ = ī(Ā x̄ + n̄)` has at most one solution at every macro noise
value (`hU`). -/
theorem theorem2_wellDefined {ibar : W → W}
    (hex : ∃ i, IsImplementation (linearSCM A) P (macroNoise A P Abar) ibar i)
    (hU : ∀ nbar, MacroUnique (linearSCM Abar) ibar nbar) :
    IsWellDefinedIntervention (linearSCM A) P (macroNoise A P Abar) ibar :=
  isWellDefinedIntervention_of_factorization linear_factorization hex hU

/-! ### Theorem 2 needs macro uniqueness, already in the linear case

The micro model is `x₀ = x₁ + n₀`, `x₁ = n₁`, so `A (a, b) = (b, 0)` and `I - A` is a
bijection. The aggregation is `P x = x₀` and the macro model is `x̄ = x̄ + n̄`, so `Ā = I` and
`I - Ā = 0`. The canonical macro noise is `q(x, n) = x₁ - x₀ + n₀`. It is `0` at every micro
solution, and every macro state solves `x̄ = x̄ + 0`. For each `c`, the micro intervention
`(x₀, x₁) ↦ (x₀, x₁ + c)` implements the identity macro intervention, and its macro effect is
`n₀ + n₁ + c`. So the identity macro intervention is not well-defined, and the conclusion of
Theorem 2 fails for it. -/

namespace Theorem2Counterexample

/-- The micro causal map `A (a, b) = (b, 0)`. -/
def microMap : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := (snd ℚ ℚ ℚ).prod 0

/-- The aggregation `P x = x₀`. -/
def aggregation : ℚ × ℚ →ₗ[ℚ] ℚ := fst ℚ ℚ ℚ

/-- The macro causal map `Ā = I`. -/
def macroMap : ℚ →ₗ[ℚ] ℚ := LinearMap.id

/-- The micro intervention `(x₀, x₁) ↦ (x₀, x₁ + c)`, a shift of the second coordinate. -/
def shiftSecond (c : ℚ) : ℚ × ℚ → ℚ × ℚ := fun x ↦ (x.1, x.2 + c)

/-- Under `shiftSecond c` the micro model has the single solution `(n₀ + n₁ + c, n₁ + c)`. -/
theorem isSolution_iff (c : ℚ) (n x : ℚ × ℚ) :
    ((linearSCM microMap).intervene (shiftSecond c)).IsSolution n x ↔
      x = (n.1 + n.2 + c, n.2 + c) := by
  obtain ⟨x₀, x₁⟩ := x
  simp only [SCM.isSolution_intervene, linearSCM_mechanism, shiftSecond, microMap,
    LinearMap.prod_apply, Function.prod, snd_apply, LinearMap.zero_apply, Prod.fst_add,
    Prod.snd_add, Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨?_, ?_⟩ <;> linarith

/-- The unintervened micro model has the single solution `(n₀ + n₁, n₁)`. -/
theorem isSolution_iff_zero (n x : ℚ × ℚ) :
    (linearSCM microMap).IsSolution n x ↔ x = (n.1 + n.2, n.2) := by
  have h := isSolution_iff 0 n x
  have e : shiftSecond 0 = id := funext fun x ↦ by simp [shiftSecond]
  rw [e, SCM.intervene_id] at h
  simpa using h

/-- The intervened micro model is uniquely solvable, and its solution is
`(n₀ + n₁ + c, n₁ + c)`. -/
theorem solvable (c : ℚ) :
    ((linearSCM microMap).intervene (shiftSecond c)).UniquelySolvable ∧
      ∀ n, ((linearSCM microMap).intervene (shiftSecond c)).solution n =
        (n.1 + n.2 + c, n.2 + c) := by
  have hU : ((linearSCM microMap).intervene (shiftSecond c)).UniquelySolvable :=
    fun n ↦ ⟨_, (isSolution_iff c n _).2 rfl, fun x hx ↦ (isSolution_iff c n x).1 hx⟩
  exact ⟨hU, fun n ↦ (isSolution_iff c n _).1 (SCM.solution_isSolution hU n)⟩

/-- The unintervened micro model is uniquely solvable, and its solution is `(n₀ + n₁, n₁)`. -/
theorem solution_eq (n : ℚ × ℚ) : (linearSCM microMap).solution n = (n.1 + n.2, n.2) := by
  have hU : (linearSCM microMap).UniquelySolvable :=
    fun n ↦ ⟨_, (isSolution_iff_zero n _).2 rfl, fun x hx ↦ (isSolution_iff_zero n x).1 hx⟩
  exact (isSolution_iff_zero n _).1 (SCM.solution_isSolution hU n)

/-- For every `c`, `shiftSecond c` implements the identity macro intervention. -/
theorem isImplementation (c : ℚ) :
    IsImplementation (linearSCM microMap) aggregation (macroNoise microMap aggregation macroMap)
      id (shiftSecond c) where
  solvable := (solvable c).1
  macro_target _ := rfl
  noise_preservation n := by
    rw [(solvable c).2 n, solution_eq n]
    simp [aggregation, microMap, macroMap]

/-- **The failure.** `shiftSecond 0` and `shiftSecond 1` both implement the identity macro
intervention, yet their macro effects differ at the noise `0`. So the identity macro intervention
is not well-defined. -/
theorem theorem2_needs_macro_uniqueness :
    Function.Bijective (identityMinus microMap) ∧
      IsImplementation (linearSCM microMap) aggregation
        (macroNoise microMap aggregation macroMap) id (shiftSecond 0) ∧
      IsImplementation (linearSCM microMap) aggregation
        (macroNoise microMap aggregation macroMap) id (shiftSecond 1) ∧
      aggregation (((linearSCM microMap).intervene (shiftSecond 0)).solution 0) ≠
        aggregation (((linearSCM microMap).intervene (shiftSecond 1)).solution 0) ∧
      ¬ IsWellDefinedIntervention (linearSCM microMap) aggregation
        (macroNoise microMap aggregation macroMap) id := by
  have hne : aggregation (((linearSCM microMap).intervene (shiftSecond 0)).solution 0) ≠
      aggregation (((linearSCM microMap).intervene (shiftSecond 1)).solution 0) := by
    rw [(solvable 0).2, (solvable 1).2]
    simp [aggregation]
  refine ⟨identityMinus_bijective_of_comp_self fun x ↦ ?_, isImplementation 0, isImplementation 1,
    hne, fun h ↦ hne (h.effect_unique _ _ (isImplementation 0) (isImplementation 1) 0)⟩
  simp [microMap]

end Theorem2Counterexample

end Linear

end ConstructiveAbstraction
