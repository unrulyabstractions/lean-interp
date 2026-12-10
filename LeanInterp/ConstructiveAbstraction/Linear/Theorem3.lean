import LeanInterp.ConstructiveAbstraction.Linear.Theorem2

/-!
# The linear case: Theorem 3 and Remark 2 (Section 5)

**Theorem 3.** Under Assumption 4, every macro shift has an implementation that is a micro shift.
We prove it under the literal reading of Assumption 4 (all `2 k̄` rows independent, `theorem3`) and
under a weaker reading (the two row spaces meet only in zero, `theorem3_of_disjoint`). Assumption 3
(`k ≥ 2 k̄`) is not needed: it follows from the literal Assumption 4
(`assumption4_implies_assumption3`).

**Remark 2.** Theorems 2 and 3 make the linear macro model a well-defined macro causal model for
the class of shift interventions (`remark2`).

## Main declarations

* `isImplementation_shift_iff`: Equations (9) and (10).
* `theorem2_shift_effect`: the macro effect of a shift implementation.
* `Assumption4`, `Assumption4Weak`, `theorem3`, `theorem3_of_disjoint`,
  `assumption4_implies_assumption3`: Theorem 3.
* `remark2`: Remark 2.
-/

namespace ConstructiveAbstraction

namespace Linear

open LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable {A : V →ₗ[K] V} {P : V →ₗ[K] W} {Abar : W →ₗ[K] W}

/-! ## Theorem 3 -/

/-- The linear map `(P A - Ā P)(I - A)⁻¹` of Equation (10). A micro shift by `δ` moves the micro
solution by `(I - A)⁻¹ δ`, and this map gives the resulting change of the macro noise. -/
noncomputable def noiseShiftMap (hA : Function.Bijective (identityMinus A)) (P : V →ₗ[K] W)
    (Abar : W →ₗ[K] W) : V →ₗ[K] W :=
  (P ∘ₗ A - Abar ∘ₗ P) ∘ₗ ((LinearEquiv.ofBijective _ hA).symm : V →ₗ[K] V)

/-- `(P A - Ā P)(I - A)⁻¹ δ`, computed. -/
theorem noiseShiftMap_apply (hA : Function.Bijective (identityMinus A)) (δ : V) :
    noiseShiftMap hA P Abar δ =
      P (A ((LinearEquiv.ofBijective _ hA).symm δ)) -
        Abar (P ((LinearEquiv.ofBijective _ hA).symm δ)) :=
  rfl

/-- Moving the state by `y` moves the canonical macro noise by `(P A - Ā P) y`. -/
theorem macroNoise_add (x y n : V) :
    macroNoise A P Abar (x + y) n = macroNoise A P Abar x n + (P (A y) - Abar (P y)) := by
  simp only [macroNoise_apply, map_add]
  abel

/-- The micro shift by `δ` moves the micro solution by `(I - A)⁻¹ δ`. -/
theorem solution_shift_eq (hA : Function.Bijective (identityMinus A)) (δ n : V) :
    ((linearSCM A).intervene (shiftIntervention δ)).solution n =
      (linearSCM A).solution n + (LinearEquiv.ofBijective _ hA).symm δ := by
  apply hA.1
  rw [solution_shift hA, map_add, solution_linearSCM hA]
  congr 1
  exact ((LinearEquiv.ofBijective _ hA).apply_symm_apply δ).symm

/-- **Equations (9) and (10).** The micro shift `x ↦ x + δ` implements the macro shift
`x̄ ↦ x̄ + c̄` exactly when `P δ = c̄` (Equation 9) and `(P A - Ā P)(I - A)⁻¹ δ = 0`
(Equation 10). -/
theorem isImplementation_shift_iff (hA : Function.Bijective (identityMinus A)) (cbar : W)
    (δ : V) :
    IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention cbar)
        (shiftIntervention δ) ↔
      P δ = cbar ∧ noiseShiftMap hA P Abar δ = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h.macro_target 0
    · have := h.noise_preservation 0
      rw [solution_shift_eq hA, macroNoise_add] at this
      rw [noiseShiftMap_apply]
      exact add_eq_left.mp this
  · rintro ⟨h9, h10⟩
    refine ⟨uniquelySolvable_shift hA δ, fun x ↦ by simp [h9], fun n ↦ ?_⟩
    rw [solution_shift_eq hA, macroNoise_add, ← noiseShiftMap_apply, h10, add_zero]

/-- **The macro effect of a macro shift.** Every implementation `i` of the macro shift
`x̄ ↦ x̄ + c̄` changes the macro state by a `Δ` with `(I - Ā) Δ = c̄`. So with `I - Ā` injective,
all implementations change the macro state by the same amount, `(I - Ā)⁻¹ c̄`. This is the
"intervention effect" of the macro model, read off the micro model. -/
theorem theorem2_shift_effect (hA : Function.Bijective (identityMinus A)) {cbar : W} {i : V → V}
    (hi : IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention cbar) i)
    (n : V) :
    identityMinus Abar (P (((linearSCM A).intervene i).solution n) - P ((linearSCM A).solution n))
      = cbar := by
  have h0 : IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention 0)
      (shiftIntervention 0) :=
    (isImplementation_shift_iff hA 0 0).2 ⟨map_zero P, map_zero _⟩
  have e0 := theorem2_shift h0 n
  rw [shiftIntervention_zero, SCM.intervene_id] at e0
  rw [map_sub, theorem2_shift hi n, e0]
  abel

/-- **Assumption 4 (literal reading).** The `2 k̄` rows of `P` and of `(P A - Ā P)(I - A)⁻¹` are
linearly independent together. For linear maps this says that the stacked map
`δ ↦ (P δ, (P A - Ā P)(I - A)⁻¹ δ)` is onto. -/
def Assumption4 (hA : Function.Bijective (identityMinus A)) (P : V →ₗ[K] W)
    (Abar : W →ₗ[K] W) : Prop :=
  Function.Surjective (P.prod (noiseShiftMap hA P Abar))

/-- **Theorem 3 (existence of macro shift interventions).** Under the literal Assumption 4, every
macro shift `x̄ ↦ x̄ + c̄` is implemented by some micro shift `x ↦ x + δ`. Assumption 3 is not used
(and follows from Assumption 4, see `assumption4_implies_assumption3`). -/
theorem theorem3 (hA : Function.Bijective (identityMinus A)) (h4 : Assumption4 hA P Abar)
    (cbar : W) :
    ∃ δ, IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention cbar)
      (shiftIntervention δ) := by
  obtain ⟨δ, hδ⟩ := h4 (cbar, 0)
  simp only [LinearMap.prod_apply, Function.prod, Prod.mk.injEq] at hδ
  exact ⟨δ, (isImplementation_shift_iff hA cbar δ).2 hδ⟩

/-- **Assumption 4 implies Assumption 3.** If the stacked map `V → W × W` is onto, then
`2 k̄ ≤ k`, where `k` and `k̄` are the dimensions of the micro and macro spaces. -/
theorem assumption4_implies_assumption3 [FiniteDimensional K V]
    (hA : Function.Bijective (identityMinus A)) (h4 : Assumption4 hA P Abar) :
    2 * Module.finrank K W ≤ Module.finrank K V := by
  have hle := LinearMap.finrank_range_le (P.prod (noiseShiftMap hA P Abar))
  rw [LinearMap.range_eq_top.2 h4, finrank_top] at hle
  have : FiniteDimensional K (W × W) := Module.Finite.of_surjective _ h4
  have : FiniteDimensional K W := Module.Finite.of_surjective (LinearMap.fst K W W)
    Prod.fst_surjective
  rw [Module.finrank_prod] at hle
  omega

/-- **Assumption 4 (weak reading).** `P` has full row rank, and no nonzero combination of the rows
of `P` is a combination of the rows of `(P A - Ā P)(I - A)⁻¹`. For linear maps, rows are dual
vectors: the row space of `P` is the range of the dual map `Pᵀ`. -/
def Assumption4Weak (hA : Function.Bijective (identityMinus A)) (P : V →ₗ[K] W)
    (Abar : W →ₗ[K] W) : Prop :=
  Function.Surjective P ∧
    range P.dualMap ⊓ range (noiseShiftMap hA P Abar).dualMap = ⊥

omit [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] in
/-- The linear algebra behind the weak reading. If `P` is onto and the row spaces of `P` and `Q`
meet only in zero, then `P` stays onto when restricted to the kernel of `Q`. Otherwise a nonzero
functional `φ` would vanish on `P (ker Q)`. Then `φ ∘ P` vanishes on `ker Q`, so it is a combination
of rows of `Q`, and it is a combination of rows of `P`. Hence `φ ∘ P = 0` and `φ = 0`. -/
theorem map_ker_eq_top {E F G : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F]
    [Module K F] [AddCommGroup G] [Module K G] {P : E →ₗ[K] F} {Q : E →ₗ[K] G}
    (hP : Function.Surjective P) (hdisj : range P.dualMap ⊓ range Q.dualMap = ⊥) :
    (ker Q).map P = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
  have hψQ : P.dualMap φ ∈ range Q.dualMap := by
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro w hw
    have : φ (P w) ∈ ((ker Q).map P).map φ :=
      Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hw)
    rw [hmap] at this
    simpa using this
  have hψ : P.dualMap φ = 0 := by
    have : P.dualMap φ ∈ range P.dualMap ⊓ range Q.dualMap := ⟨mem_range_self _ _, hψQ⟩
    rw [hdisj] at this
    simpa using this
  apply hφ
  ext w
  obtain ⟨e, rfl⟩ := hP w
  simpa using LinearMap.congr_fun hψ e

/-- **Theorem 3 under the weak reading of Assumption 4.** If `P` is onto and the row spaces of `P`
and `(P A - Ā P)(I - A)⁻¹` meet only in zero, every macro shift has a micro shift implementation.
This reading does not ask the rows of `(P A - Ā P)(I - A)⁻¹` to be independent among themselves,
so it also covers `Ā` with `P A = Ā P`, where that map is zero. -/
theorem theorem3_of_disjoint (hA : Function.Bijective (identityMinus A))
    (h4 : Assumption4Weak hA P Abar) (cbar : W) :
    ∃ δ, IsImplementation (linearSCM A) P (macroNoise A P Abar) (shiftIntervention cbar)
      (shiftIntervention δ) := by
  have hmem : cbar ∈ (ker (noiseShiftMap hA P Abar)).map P := by
    rw [map_ker_eq_top h4.1 h4.2]; trivial
  obtain ⟨δ, hδ, hPδ⟩ := hmem
  exact ⟨δ, (isImplementation_shift_iff hA cbar δ).2 ⟨hPδ, hδ⟩⟩

/-- The literal reading of Assumption 4 implies the weak one. -/
theorem assumption4Weak_of_assumption4 (hA : Function.Bijective (identityMinus A))
    (h4 : Assumption4 hA P Abar) : Assumption4Weak hA P Abar := by
  refine ⟨fun w ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ⟩ := h4 (w, 0)
    exact ⟨δ, congrArg Prod.fst hδ⟩
  · rw [eq_bot_iff]
    rintro ψ ⟨⟨φ₁, rfl⟩, ⟨φ₂, hφ₂⟩⟩
    -- The functional `(a, b) ↦ φ₁ a - φ₂ b` vanishes on the range of the stacked map.
    have hzero : ∀ w : W, φ₁ w = 0 := by
      intro w
      obtain ⟨δ, hδ⟩ := h4 (w, 0)
      simp only [LinearMap.prod_apply, Function.prod, Prod.mk.injEq] at hδ
      have := LinearMap.congr_fun hφ₂ δ
      simp only [dualMap_apply] at this
      rw [← hδ.1, ← this, hδ.2, map_zero]
    simp only [Submodule.mem_bot]
    ext δ
    simp [hzero]

/-! ## Remark 2 -/

/-- **Remark 2.** Theorems 2 and 3 make the linear macro model `x̄ = Ā x̄ + n̄`, with the macro
noise of Equation (3), a well-defined macro causal model (Definition 5) for the class of macro
shift interventions. Hypotheses: `I - A` is a bijection (Assumption 1 for the micro model and its
shifts), `I - Ā` is injective (unique macro solutions under shifts, which Theorem 2 needs), and the
weak reading of Assumption 4. -/
theorem remark2 (hA : Function.Bijective (identityMinus A))
    (hAbar : Function.Injective (identityMinus Abar)) (h4 : Assumption4Weak hA P Abar) :
    IsWellDefinedMacroModel (linearSCM A) P (macroNoise A P Abar) (linearSCM Abar)
      (Set.range shiftIntervention) := by
  refine isWellDefinedMacroModel_of_factorization linear_factorization ?_ ?_
  · rintro _ ⟨cbar, rfl⟩ nbar
    exact macroUnique_shift hAbar cbar nbar
  · intro xbar xbar'
    obtain ⟨δ, hδ⟩ := theorem3_of_disjoint hA h4 (xbar' - xbar)
    exact ⟨_, ⟨xbar' - xbar, rfl⟩, ⟨_, hδ⟩, by simp⟩

end Linear

end ConstructiveAbstraction
