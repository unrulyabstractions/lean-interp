import LeanInterp.Bridges.CausalModelsLinear
import LeanInterp.CausalAbstraction.Approximate
import LeanInterp.CausalAbstraction.ConstructiveAbstraction
import LeanInterp.AbstractionNetworks.Bridge
import LeanInterp.AbstractionNetworks.MCM

/-!
# Bridge: a CLCA at the level of mechanisms is a Geiger constructive abstraction

D'Acunto, Di Lorenzo and Barbarossa relate two linear models by a **constructive linear causal
abstraction** (CLCA): a partition of the low-level variables into cells, one per high-level
variable, and a Stiefel matrix `V` whose transpose reads each high-level value from its cell. The
paper checks a CLCA on observational laws (`CLCA.AbstractsMixture`). `ReversedChain` shows that
laws alone do not fix interventions.

Geiger et al. (Definitions 31 and 33) relate two causal models by an **alignment**: a partition of
the low-level variables into cells, with one map per cell. The high-level model is a
**constructive abstraction** when every hard intervention on whole cells commutes with reading
the cells (Equation 3).

This file shows that the two notions meet once the CLCA is asked of the mechanisms.

* **A CLCA is an alignment.** Each cell map reads the high-level value `(Vᵀ x)_j` from the cell
  of `j`. It is onto because `Vᵀ V = I` (`CLCA.toAlignment`).
* **The precise condition.** Let both linear models be frozen at noise values, the high-level
  noise being the CLCA image `Vᵀ n` of the low-level noise. This is Beckers and Halpern's
  constructive abstraction, which also maps the exogenous variables, as the paper recalls.
  Then the high-level model is a Geiger constructive abstraction of the low-level one at every
  noise value exactly when `Vᵀ A = Ā Vᵀ` (`isConstructiveAbstraction_iff_structurallyCommutes`).
  Sufficiency needs both models recursive (acyclic), as in the paper's MCMs. Necessity needs
  nothing: already the empty intervention forces `Vᵀ A = Ā Vᵀ`.
* **Mixture causal models.** For an MCM whose structural assignments are linear with additive
  noise (the paper's CMM case), every configuration is such a frozen linear model. A CLCA that
  commutes with the mechanisms of every configuration makes every configuration a Geiger
  constructive abstraction, at every noise value
  (`MixtureCausalModel.isConstructiveAbstraction_of_mechanismCLCA`), and the converse holds.
  This is the bridge from D'Acunto et al. to Geiger et al.
* **Laws are not enough.** The reversed chain satisfies the paper's CLCA on laws, yet no choice
  of high-level noise makes it a Geiger constructive abstraction
  (`ReversedChain.not_isConstructiveAbstraction`).

## Main declarations

* `CLCA.abstract_congr`, `CLCA.toAlignment`, `CLCA.toAlignment_tau`.
* `CLCA.abstract_mem_solutions_hard`: abstracting sends intervened solutions to intervened
  solutions.
* `CLCA.isConstructiveAbstraction_of_structurallyCommutes`,
  `CLCA.structurallyCommutes_of_isConstructiveAbstraction`,
  `CLCA.isConstructiveAbstraction_iff_structurallyCommutes`.
* `MixtureCausalModel.IsLinearWith`, `MixtureCausalModel.configModel_eq_toCausalModel`,
  `MixtureCausalModel.isConstructiveAbstraction_of_mechanismCLCA`,
  `MixtureCausalModel.isConstructiveAbstraction_iff_mechanismCLCA`.
* `ReversedChain.not_isConstructiveAbstraction`.
* `CausalModelsCLCASanity.lean` checks that every hypothesis can hold in non-degenerate cases.
-/

namespace Bridges.CausalModels

open CausalAbstraction

/-- The Geiger model of the matrix model `x = A x + n` with the noise frozen at `n`. -/
abbrev matrixModel {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (n : Fin ℓ → ℝ) :
    CausalModel fun _ : Fin ℓ ↦ ℝ :=
  toCausalModel (LeanInterp.LinearSCM.ofMatrix A) n

end Bridges.CausalModels

/-! The bridge theorems about a CLCA and about an MCM extend the namespaces of D'Acunto et al.'s
formalization, so that field notation such as `α.toAlignment` works. -/

namespace AbstractionNetworks.CLCA

open CausalAbstraction Bridges.CausalModels Matrix

variable {ℓ h : ℕ} (α : CLCA ℓ h)

/-- The abstraction reads the high-level variable `j` from the cell of `j` only: two low-level
settings that agree on that cell have the same value at `j`. -/
theorem abstract_congr {v w : Fin ℓ → ℝ} {j : Fin h} (hvw : ∀ i, α.cell i = j → v i = w i) :
    α.abstract v j = α.abstract w j := by
  rw [α.abstract_apply, α.abstract_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hvw i (Finset.mem_filter.1 hi).2]

/-- **A CLCA is a Geiger alignment** (Definition 31). The cell of a low-level variable is its
CLCA cell; there is no forgotten cell, since every low-level variable is relevant. The map of the
cell of `j` reads `(Vᵀ x)_j`. It is onto: `Vᵀ` undoes the Stiefel embedding `V`. -/
noncomputable def toAlignment (hα : IsStiefel α.embedding) :
    Alignment (fun _ : Fin ℓ ↦ ℝ) (fun _ : Fin h ↦ ℝ) where
  cell i := some (α.cell i)
  cell_nonempty j := (α.cell_surjective j).imp fun _ hi ↦ by rw [hi]
  map j v := some (α.abstract v j)
  map_local j v w hvw := congrArg some (α.abstract_congr fun i hi ↦ hvw i (by rw [hi]))
  map_surjective j x := ⟨α.embedding *ᵥ Pi.single j x, by
    simp only [abstract]
    rw [hα.transpose_mulVec_mulVec, Pi.single_eq_same]⟩

variable {α} {hα : IsStiefel α.embedding}

/-- The map `τ^π` of the CLCA alignment is the CLCA abstraction `x ↦ Vᵀ x`. -/
theorem toAlignment_tau (v : Fin ℓ → ℝ) : (α.toAlignment hα).tau v = some (α.abstract v) :=
  (α.toAlignment hα).tau_eq_some.2 fun _ ↦ rfl

open Classical in
/-- An aligned low-level intervention fixes the whole cell of `j` exactly when the high-level
intervention `ω^π` fixes `j`; then `ω^π` fixes `j` to the value read from the cell. -/
theorem interventionMap_eq_some {xL : PartialSetting fun _ : Fin ℓ ↦ ℝ}
    {xH : PartialSetting fun _ : Fin h ↦ ℝ} (hx : (α.toAlignment hα).interventionMap xL = some xH) :
    (α.toAlignment hα).IsAligned xL ∧ ∀ j, xH j =
      if (α.toAlignment hα).FixesCell xL j then
        some (α.abstract (xL.overwrite fun _ ↦ Classical.arbitrary ℝ) j) else none := by
  unfold Alignment.interventionMap at hx
  split_ifs at hx with hal
  cases hx
  exact ⟨hal, fun _ ↦ rfl⟩

/-- If a partial setting fixes every variable of a cell, a setting that agrees with it reads the
same high-level value on that cell as the partial setting filled with any values. -/
theorem abstract_eq_of_fixesCell {xL : PartialSetting fun _ : Fin ℓ ↦ ℝ} {j : Fin h}
    (hfix : (α.toAlignment hα).FixesCell xL j) {v : Fin ℓ → ℝ} (hv : xL.AgreesWith v)
    (w : Fin ℓ → ℝ) : α.abstract v j = α.abstract (xL.overwrite w) j := by
  refine α.abstract_congr fun i hi ↦ ?_
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hfix i (by rw [← hi]; rfl))
  rw [hv i c hc]
  simp [PartialSetting.overwrite, hc]

/-- **Abstracting sends intervened solutions to intervened solutions.** Assume `Vᵀ A = Ā Vᵀ`. If
`v` solves the low-level model at the noise `n` under an aligned hard intervention `x_L`, then
`Vᵀ v` solves the high-level model at the noise `Vᵀ n` under `ω^π(x_L)`. On a fixed cell this is
the value `ω^π` reads. On a free cell, the solution equations of the cell are summed with the
weights of `Vᵀ`, and `Vᵀ A = Ā Vᵀ` turns the sum into the high-level equation. -/
theorem abstract_mem_solutions_hard {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {Abar : Matrix (Fin h) (Fin h) ℝ} (hc : α.StructurallyCommutes A Abar) (n : Fin ℓ → ℝ)
    {xL : PartialSetting fun _ : Fin ℓ ↦ ℝ} {xH : PartialSetting fun _ : Fin h ↦ ℝ}
    (hx : (α.toAlignment hα).interventionMap xL = some xH) {v : Fin ℓ → ℝ}
    (hv : v ∈ ((matrixModel A n).intervene (hard xL)).solutions) :
    α.abstract v ∈ ((matrixModel Abar (α.abstract n)).intervene (hard xH)).solutions := by
  obtain ⟨hal, hxH⟩ := interventionMap_eq_some hx
  rw [mem_solutions_hard] at hv ⊢
  obtain ⟨hagree, hfree⟩ := hv
  refine ⟨fun j c hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hxH j] at hj
    split_ifs at hj with hfix
    cases hj
    exact abstract_eq_of_fixesCell hfix hagree _
  · have hnot : ¬ (α.toAlignment hα).FixesCell xL j := fun hfix ↦ by
      rw [hxH j, ite_eq_left hfix] at hj
      cases hj
    have havoid := ((hal.2.2 j).1.resolve_left hnot)
    have hcell : α.abstract v j = α.abstract (A *ᵥ v + n) j :=
      α.abstract_congr fun i hi ↦ hfree i (havoid i (by rw [← hi]; rfl))
    rw [hcell, toCausalModel_mech]
    simp only [abstract, mulVec_add, mulVec_mulVec, LeanInterp.LinearSCM.ofMatrix_coeff_apply,
      Pi.add_apply]
    rw [show α.embeddingᵀ * A = Abar * α.embeddingᵀ from hc]

/-- **A mechanism-level CLCA is a Geiger constructive abstraction** (Definition 33). Assume
`Vᵀ A = Ā Vᵀ`, and that the low-level model at the noise `n` and the high-level model at the noise
`Vᵀ n` are recursive (for example, acyclic). Then every hard intervention on whole cells commutes
with the CLCA: abstracting the low-level intervened solution gives the high-level intervened
solution. -/
theorem isConstructiveAbstraction_of_structurallyCommutes {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {Abar : Matrix (Fin h) (Fin h) ℝ} (hc : α.StructurallyCommutes A Abar) (n : Fin ℓ → ℝ)
    (hL : (matrixModel A n).IsRecursive) (hH : (matrixModel Abar (α.abstract n)).IsRecursive) :
    IsConstructiveAbstraction (matrixModel A n) (matrixModel Abar (α.abstract n))
      (α.toAlignment hα) := by
  intro xL xH hx
  have huL := (hL.hard xL).existsUnique_solution
  have huH := (hH.hard xH).existsUnique_solution
  rw [solutionsCorrespond_iff_of_unique huL huH, toAlignment_tau, Option.some_inj]
  exact ((matrixModel Abar (α.abstract n)).intervene (hard xH)).solve_eq huH
    (abstract_mem_solutions_hard hc n hx (CausalModel.solve_mem _ huL.exists)) |>.symm

/-- The empty low-level intervention is aligned, and `ω^π` sends it to the empty high-level
intervention. -/
theorem interventionMap_one :
    (α.toAlignment hα).interventionMap 1 = some 1 := by
  have hfix : ∀ j, ¬ (α.toAlignment hα).FixesCell 1 j := fun j hfix ↦ by
    obtain ⟨i, hi⟩ := α.cell_surjective j
    exact hfix i (by rw [← hi]; rfl) rfl
  have hal : (α.toAlignment hα).IsAligned 1 :=
    ⟨by simp [PartialSetting.support, PartialSetting.one_apply], fun _ _ ↦ rfl,
      fun j ↦ ⟨Or.inr fun _ _ ↦ rfl, fun h ↦ absurd h (hfix j)⟩⟩
  unfold Alignment.interventionMap
  rw [ite_eq_left hal]
  congr 1
  funext j
  rw [ite_eq_right (hfix j)]
  rfl

/-- **The empty intervention already forces the mechanism-level CLCA.** If, at every noise value
`n`, the high-level model at `Vᵀ n` is a Geiger constructive abstraction of the low-level model at
`n`, then `Vᵀ A = Ā Vᵀ`. Every state `x` solves the low-level model for the noise `(I - A) x`, and
the empty intervention sends it to a high-level solution; that is the commuting condition
(`LeanInterp.LinearSCM.commutes_iff_isSolution`). No acyclicity is needed. -/
theorem structurallyCommutes_of_isConstructiveAbstraction {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {Abar : Matrix (Fin h) (Fin h) ℝ}
    (h : ∀ n, IsConstructiveAbstraction (matrixModel A n) (matrixModel Abar (α.abstract n))
      (α.toAlignment hα)) :
    α.StructurallyCommutes A Abar := by
  rw [α.structurallyCommutes_iff_commutes, LeanInterp.LinearSCM.commutes_iff_isSolution]
  intro n x hx
  have hsq := h n 1 1 interventionMap_one
  simp only [hard_one, SolutionsCorrespond, CausalModel.intervene_one] at hsq
  have hmem : (α.toAlignment hα).tau x ∈ (α.toAlignment hα).tau '' (matrixModel A n).solutions :=
    ⟨x, (mem_solutions_toCausalModel _ n x).2 hx, rfl⟩
  rw [hsq, toAlignment_tau] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  cases Option.some_injective _ hyx
  exact (mem_solutions_toCausalModel _ _ _).1 hy

/-- **The precise condition.** Let the low-level and high-level linear models be recursive at
every noise value. The high-level model, frozen at the CLCA image `Vᵀ n` of the low-level noise,
is a Geiger constructive abstraction of the low-level model frozen at `n`, for every `n`, exactly
when the CLCA commutes with the mechanisms: `Vᵀ A = Ā Vᵀ`. -/
theorem isConstructiveAbstraction_iff_structurallyCommutes {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {Abar : Matrix (Fin h) (Fin h) ℝ} (hL : ∀ n, (matrixModel A n).IsRecursive)
    (hH : ∀ m, (matrixModel Abar m).IsRecursive) :
    (∀ n, IsConstructiveAbstraction (matrixModel A n) (matrixModel Abar (α.abstract n))
      (α.toAlignment hα)) ↔ α.StructurallyCommutes A Abar :=
  ⟨structurallyCommutes_of_isConstructiveAbstraction,
    fun hc n ↦ isConstructiveAbstraction_of_structurallyCommutes hc n (hL n) (hH _)⟩

end AbstractionNetworks.CLCA

/-! ## Mixture causal models -/

namespace AbstractionNetworks.MixtureCausalModel

open CausalAbstraction Bridges.CausalModels Matrix

variable {d d' : ℕ} (M : MixtureCausalModel (fun _ : Fin d ↦ ℝ) fun _ ↦ ℝ)
  (M' : MixtureCausalModel (fun _ : Fin d' ↦ ℝ) fun _ ↦ ℝ)

/-- The MCM is **linear with additive noise**, with the coefficient matrix `A c` in the
configuration `c` (the paper's CMM case after Definition 1): the structural assignment of `X` is
`(A_c v)_X + z_X`. -/
def IsLinearWith (A : M.Config → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ c X v z, M.assignment c.1 X (c.2 (M.localOf X)) v z = (A c *ᵥ v) X + z

variable {M M'}

/-- **Each configuration of a linear MCM is a frozen linear model.** The Geiger model of the
configuration `c` at the noise `z` is the matrix model of `A c` frozen at `z`. -/
theorem configModel_eq_toCausalModel {A : M.Config → Matrix (Fin d) (Fin d) ℝ}
    (hA : M.IsLinearWith A) (c : M.Config) (z : Fin d → ℝ) :
    M.configModel c z = matrixModel (A c) z := by
  ext X v
  exact hA c X v (z X)

/-- The frozen matrix model of a configuration is recursive, along the causal graph `D_r`. -/
theorem matrixModel_isRecursive {A : M.Config → Matrix (Fin d) (Fin d) ℝ}
    (hA : M.IsLinearWith A) (c : M.Config) (z : Fin d → ℝ) :
    (matrixModel (A c) z).IsRecursive :=
  ⟨_, configModel_eq_toCausalModel hA c z ▸ M.configModel_isRecursiveFor c z⟩

/-- **A CLCA at the level of mechanisms gives Geiger constructive abstractions.** Let `M` and `M'`
be linear MCMs with coefficient matrices `A c` and `A' c'`, let `κ` send each low-level
configuration to a high-level one, and let the CLCA `α` commute with the mechanisms of every
configuration: `Vᵀ A_c = A'_{κ c} Vᵀ`. Then, in every configuration `c` and at every noise value
`z`, the high-level configuration `κ c` at the noise `Vᵀ z` is a Geiger constructive abstraction of
the low-level configuration `c` at `z`, with the alignment of `α`. -/
theorem isConstructiveAbstraction_of_mechanismCLCA {A : M.Config → Matrix (Fin d) (Fin d) ℝ}
    {A' : M'.Config → Matrix (Fin d') (Fin d') ℝ} (hA : M.IsLinearWith A)
    (hA' : M'.IsLinearWith A') {α : CLCA d d'} (hα : IsStiefel α.embedding)
    (κ : M.Config → M'.Config) (hc : ∀ c, α.StructurallyCommutes (A c) (A' (κ c)))
    (c : M.Config) (z : Fin d → ℝ) :
    IsConstructiveAbstraction (M.configModel c z) (M'.configModel (κ c) (α.abstract z))
      (α.toAlignment hα) := by
  rw [configModel_eq_toCausalModel hA, configModel_eq_toCausalModel hA']
  exact CLCA.isConstructiveAbstraction_of_structurallyCommutes (hc c) z
    (matrixModel_isRecursive hA c z) (matrixModel_isRecursive hA' (κ c) _)

/-- **The mechanism-level CLCA is the precise condition.** For linear MCMs, the configuration
`κ c` at `Vᵀ z` is a Geiger constructive abstraction of the configuration `c` at `z`, for every
configuration and every noise value, exactly when `Vᵀ A_c = A'_{κ c} Vᵀ` for every
configuration. -/
theorem isConstructiveAbstraction_iff_mechanismCLCA {A : M.Config → Matrix (Fin d) (Fin d) ℝ}
    {A' : M'.Config → Matrix (Fin d') (Fin d') ℝ} (hA : M.IsLinearWith A)
    (hA' : M'.IsLinearWith A') {α : CLCA d d'} (hα : IsStiefel α.embedding)
    (κ : M.Config → M'.Config) :
    (∀ c z, IsConstructiveAbstraction (M.configModel c z)
        (M'.configModel (κ c) (α.abstract z)) (α.toAlignment hα)) ↔
      ∀ c, α.StructurallyCommutes (A c) (A' (κ c)) := by
  refine ⟨fun h c ↦ CLCA.structurallyCommutes_of_isConstructiveAbstraction (hα := hα) fun z ↦ ?_,
    fun hc ↦ isConstructiveAbstraction_of_mechanismCLCA hA hA' hα κ hc⟩
  have := h c z
  rwa [configModel_eq_toCausalModel hA, configModel_eq_toCausalModel hA'] at this

/-- **The mixing functions commute with the CLCA.** Under the mechanism-level CLCA, abstracting
the mixing function `M_{r,h}` of a low-level configuration gives the mixing function of its
high-level configuration at the abstracted noise. This is the empty intervention in
`isConstructiveAbstraction_of_mechanismCLCA`. It gives the paper's CLCA on observational data,
configuration by configuration. -/
theorem abstract_mixingFunction {A : M.Config → Matrix (Fin d) (Fin d) ℝ}
    {A' : M'.Config → Matrix (Fin d') (Fin d') ℝ} (hA : M.IsLinearWith A)
    (hA' : M'.IsLinearWith A') {α : CLCA d d'} (κ : M.Config → M'.Config)
    (hc : ∀ c, α.StructurallyCommutes (A c) (A' (κ c))) (c : M.Config) (z : Fin d → ℝ) :
    α.abstract (M.mixingFunction c z) = M'.mixingFunction (κ c) (α.abstract z) := by
  have hsol : M.mixingFunction c z ∈ (matrixModel (A c) z).solutions := by
    rw [← configModel_eq_toCausalModel hA]
    exact M.mixingFunction_spec c z
  have habs := (α.structurallyCommutes_iff_commutes.1 (hc c)).isSolution
    ((mem_solutions_toCausalModel _ _ _).1 hsol)
  have hmem : α.abstract (M.mixingFunction c z) ∈
      (M'.configModel (κ c) (α.abstract z)).solutions := by
    rw [configModel_eq_toCausalModel hA', mem_solutions_toCausalModel]
    exact habs
  exact M'.eq_mixingFunction (κ c) (α.abstract z) hmem

end AbstractionNetworks.MixtureCausalModel

/-! ## Laws are not enough: the reversed chain -/

namespace Bridges.CausalModels.ReversedChain

open CausalAbstraction AbstractionNetworks AbstractionNetworks.ReversedChain Matrix

/-- The identity embedding is Stiefel. -/
theorem identity_isStiefel : IsStiefel identity.embedding := IsStiefel.one

/-- The intervention `do(X₀ = c)` as a Geiger partial setting on two variables. -/
def fixFirst (c : ℝ) : PartialSetting fun _ : Fin 2 ↦ ℝ := ![some c, none]

/-- Under the identity CLCA, `do(X₀ = c)` is aligned and `ω^π` sends it to `do(Y₀ = c)`. -/
theorem interventionMap_fixFirst (c : ℝ) :
    (identity.toAlignment identity_isStiefel).interventionMap (fixFirst c) = some (fixFirst c) := by
  have hcell : ∀ i j, (identity.toAlignment identity_isStiefel).cell i = some j ↔ i = j := by
    intro i j; simp [CLCA.toAlignment, identity]
  have hfix0 : (identity.toAlignment identity_isStiefel).FixesCell (fixFirst c) 0 := by
    intro i hi; rw [(hcell i 0).1 hi]; simp [fixFirst]
  have hfix1 : ¬ (identity.toAlignment identity_isStiefel).FixesCell (fixFirst c) 1 :=
    fun h ↦ h 1 ((hcell 1 1).2 rfl) (by simp [fixFirst])
  have hal : (identity.toAlignment identity_isStiefel).IsAligned (fixFirst c) := by
    refine ⟨Set.toFinite _, fun i hi ↦ by simp [CLCA.toAlignment] at hi, fun j ↦ ?_⟩
    refine ⟨?_, fun _ ↦ rfl⟩
    fin_cases j
    · exact Or.inl hfix0
    · refine Or.inr fun i hi ↦ ?_
      rw [(hcell i 1).1 hi]; rfl
  have hfix : ∀ j, (identity.toAlignment identity_isStiefel).FixesCell (fixFirst c) j ↔ j = 0 := by
    intro j
    fin_cases j
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hfix0⟩
    · exact ⟨fun h ↦ absurd h hfix1, fun h ↦ absurd h (by decide)⟩
  unfold Alignment.interventionMap
  rw [ite_eq_left hal]
  congr 1
  funext j
  simp only [hfix]
  fin_cases j
  · simp [CLCA.toAlignment, fixFirst, AbstractionNetworks.CLCA.abstract, identity,
      PartialSetting.overwrite]
  · rfl

/-- **The reversed chain is no Geiger constructive abstraction, whatever the noise.** The identity
CLCA relates the observational laws of the chain `X₀ → X₁` and of the reversed chain
(`AbstractionNetworks.ReversedChain.abstractsMixture`). Yet for every low-level noise `n` and every
high-level noise `m`, the reversed chain at `m` is not a Geiger constructive abstraction of the
chain at `n`: under `do(X₀ = c)` the low-level `X₁` is `c + n₁`, the high-level `Y₁` is `m₁`, and
the two cannot agree for both `c = 0` and `c = 1`. -/
theorem not_isConstructiveAbstraction (n m : Fin 2 → ℝ) :
    ¬ IsConstructiveAbstraction (matrixModel aLow n) (matrixModel aHigh m)
      (identity.toAlignment identity_isStiefel) := by
  intro h
  have second : ∀ c : ℝ, c + n 1 = m 1 := by
    intro c
    have hsq := h _ _ (interventionMap_fixFirst c)
    have hlow : ![c, c + n 1] ∈ ((matrixModel aLow n).intervene (hard (fixFirst c))).solutions := by
      rw [toCausalModel_hard _ _ (fixFirst c), mem_solutions_toCausalModel,
        LeanInterp.LinearSCM.isSolution_hard_iff _ (fixFirst c)]
      intro i
      fin_cases i <;> simp [fixFirst, aLow]
    have hmem : (identity.toAlignment identity_isStiefel).tau ![c, c + n 1] ∈
        some '' ((matrixModel aHigh m).intervene (hard (fixFirst c))).solutions :=
      hsq ▸ ⟨_, hlow, rfl⟩
    rw [CLCA.toAlignment_tau] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    rw [mem_solutions_hard] at hy
    have hy1 := hy.2 1 (by simp [fixFirst])
    have hval := congrFun (Option.some_injective _ hyx) 1
    simp only [AbstractionNetworks.CLCA.abstract, identity, transpose_one, one_mulVec] at hval
    rw [hval] at hy1
    simpa [aHigh, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hy1
  have h0 := second 0
  have h1 := second 1
  linarith

end Bridges.CausalModels.ReversedChain
