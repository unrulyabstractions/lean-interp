import LeanInterp.Bridges.CausalModelsCLCA

/-!
# Sanity checks for the CLCA bridge to Geiger et al.

The theorems of `CausalModelsCLCA.lean` have hypotheses: a Stiefel embedding, the commuting
condition `Vᵀ A = Ā Vᵀ`, and recursive (acyclic) models. This file shows that all of them hold
together in non-degenerate cases, so that the theorems are not vacuous.

* `CLCASanity.clca`: a CLCA from three variables to two that merges `X₀` and `X₁` into `Y₀` with
  the weights `3/5` and `4/5`, while `X₂` reads both merged variables.
* `CLCASanity.clca_isConstructiveAbstraction`: it is a Geiger constructive abstraction at every
  noise value.
* `CLCASanity.lowMCM`, `CLCASanity.highMCM`, `CLCASanity.mcm_sanity`: two linear MCMs whose
  activation variable switches the strength of the cross-cell edge; every configuration is a
  Geiger constructive abstraction at every noise value.
-/

/-! ## Sanity check: a CLCA from three to two variables -/

namespace Bridges.CausalModels.CLCASanity

open CausalAbstraction AbstractionNetworks Matrix

/-- The low-level model: `X₀ := N₀`, `X₁ := N₁`, `X₂ := (6/5) X₀ + (8/5) X₁ + N₂`. The edges into
`X₂` cross from the first cell to the second. -/
noncomputable def aLow : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 6/5, 8/5, 0]

/-- The high-level model: `Y₀ := M₀`, `Y₁ := 2 Y₀ + M₁`. -/
def aHigh : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 2, 0]

/-- The CLCA with cells `{X₀, X₁} ↦ Y₀` and `{X₂} ↦ Y₁`: `Y₀ = (3/5) X₀ + (4/5) X₁`, `Y₁ = X₂`. -/
noncomputable def clca : AbstractionNetworks.CLCA 3 2 where
  cell := ![0, 0, 1]
  cell_surjective j := by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  embedding := !![3/5, 0; 4/5, 0; 0, 1]
  support i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The embedding is Stiefel. -/
theorem clca_isStiefel : IsStiefel clca.embedding := by
  unfold IsStiefel LeanInterp.IsStiefel
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clca, Matrix.mul_apply, Fin.sum_univ_succ]
  norm_num

/-- The CLCA commutes with the mechanisms: `Vᵀ A = Ā Vᵀ`. -/
theorem clca_commutes : clca.StructurallyCommutes aLow aHigh := by
  unfold AbstractionNetworks.CLCA.StructurallyCommutes
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clca, aLow, aHigh, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- Both models are recursive along `<`, at every noise value. -/
theorem recursive_low (n : Fin 3 → ℝ) : (matrixModel aLow n).IsRecursive :=
  ⟨_, isRecursiveFor_ofMatrix wellFounded_lt (fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [aLow]) n⟩

/-- The high-level model is recursive along `<`, at every noise value. -/
theorem recursive_high (m : Fin 2 → ℝ) : (matrixModel aHigh m).IsRecursive :=
  ⟨_, isRecursiveFor_ofMatrix wellFounded_lt (fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [aHigh]) m⟩

/-- **Sanity for `isConstructiveAbstraction_iff_structurallyCommutes`.** A CLCA that merges two
variables into one, with a causal edge across cells, meets every hypothesis, and so is a Geiger
constructive abstraction at every noise value. -/
theorem clca_isConstructiveAbstraction (n : Fin 3 → ℝ) :
    IsConstructiveAbstraction (matrixModel aLow n) (matrixModel aHigh (clca.abstract n))
      (clca.toAlignment clca_isStiefel) :=
  (CLCA.isConstructiveAbstraction_iff_structurallyCommutes recursive_low recursive_high).2
    clca_commutes n

/-! ### A linear MCM with two mechanism strengths -/

/-- The low-level coefficients with strength `k`: `X₂ := k ((3/5) X₀ + (4/5) X₁) + N₂`. For `k = 2`
this is `aLow`. -/
noncomputable def lowAt (k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 0; k * (3/5), k * (4/5), 0]

/-- The high-level coefficients with strength `k`: `Y₁ := k Y₀ + M₁`. -/
def highAt (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; k, 0]

/-- The CLCA commutes with the mechanisms at every strength. -/
theorem clca_commutes_at (k : ℝ) : clca.StructurallyCommutes (lowAt k) (highAt k) := by
  unfold AbstractionNetworks.CLCA.StructurallyCommutes
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clca, lowAt, highAt, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The strength chosen by the value `h` of the local activation variable: `1` or `2`. -/
def strength (h : Fin 2) : ℝ := h.val + 1

/-- The fair coin on the two values of the local activation variable. -/
noncomputable def fairCoin : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

/-- A low-level MCM in the paper's CMM form: one causal graph (`Xᵢ` reads only `Xⱼ` with `j < i`),
one local activation variable with two equally likely values, and linear assignments whose
strength the activation variable switches. -/
noncomputable def lowMCM : MixtureCausalModel (fun _ : Fin 3 ↦ ℝ) fun _ ↦ ℝ where
  numGraphs := 1
  graphWeight := PMF.pure 0
  numLocal := 1
  localCard _ := 2
  localWeight _ := fairCoin
  localOf _ := 0
  localOf_surjective j := ⟨0, Subsingleton.elim _ _⟩
  parent _ Y X := Y < X
  parent_wellFounded _ := wellFounded_lt
  assignment _ X h v z := (lowAt (strength h) *ᵥ v) X + z
  assignment_reads_parents _ X h v v' z hvv' := by
    rw [mulVec_apply_congr (r := (· < ·)) (fun i j hij ↦ ?_) X hvv']
    fin_cases i <;> fin_cases j <;> simp_all [lowAt]

/-- The matching high-level MCM on two variables. -/
noncomputable def highMCM : MixtureCausalModel (fun _ : Fin 2 ↦ ℝ) fun _ ↦ ℝ where
  numGraphs := 1
  graphWeight := PMF.pure 0
  numLocal := 1
  localCard _ := 2
  localWeight _ := fairCoin
  localOf _ := 0
  localOf_surjective j := ⟨0, Subsingleton.elim _ _⟩
  parent _ Y X := Y < X
  parent_wellFounded _ := wellFounded_lt
  assignment _ X h v z := (highAt (strength h) *ᵥ v) X + z
  assignment_reads_parents _ X h v v' z hvv' := by
    rw [mulVec_apply_congr (r := (· < ·)) (fun i j hij ↦ ?_) X hvv']
    fin_cases i <;> fin_cases j <;> simp_all [highAt]

/-- **Sanity for `isConstructiveAbstraction_of_mechanismCLCA`.** The two MCMs are linear, the CLCA
commutes with the mechanisms of both configurations, and the two configurations have different
mechanisms. So every hypothesis holds, and every configuration is a Geiger constructive
abstraction at every noise value. -/
theorem mcm_sanity :
    lowMCM.IsLinearWith (fun c ↦ lowAt (strength (c.2 (lowMCM.localOf 0)))) ∧
      highMCM.IsLinearWith (fun c ↦ highAt (strength (c.2 (highMCM.localOf 0)))) ∧
      lowAt (strength 0) ≠ lowAt (strength 1) ∧
      ∀ (c : lowMCM.Config) (z : Fin 3 → ℝ),
        IsConstructiveAbstraction (lowMCM.configModel c z)
          (highMCM.configModel c (clca.abstract z)) (clca.toAlignment clca_isStiefel) := by
  have hL : lowMCM.IsLinearWith (fun c ↦ lowAt (strength (c.2 (lowMCM.localOf 0)))) :=
    fun _ _ _ _ ↦ rfl
  have hH : highMCM.IsLinearWith (fun c ↦ highAt (strength (c.2 (highMCM.localOf 0)))) :=
    fun _ _ _ _ ↦ rfl
  refine ⟨hL, hH, fun h ↦ ?_, MixtureCausalModel.isConstructiveAbstraction_of_mechanismCLCA hL hH
    clca_isStiefel (fun c ↦ c) fun c ↦ clca_commutes_at _⟩
  have := congrFun (congrFun h 2) 0
  norm_num [lowAt, strength] at this

end Bridges.CausalModels.CLCASanity
