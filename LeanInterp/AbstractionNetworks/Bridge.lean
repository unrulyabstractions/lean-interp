import LeanInterp.AbstractionNetworks.CLCA
import LeanInterp.ConstructiveAbstraction.Linear

/-!
# Bridges between CLCA and the linear constructive abstraction of Zhu et al.

D'Acunto, Di Lorenzo and Barbarossa, Sections 4 and 5.

A **constructive linear causal abstraction** (CLCA) of the paper abstracts the values of `ℓ`
low-level variables to `h` high-level variables through `Vᵀ`, where `V` is a Stiefel matrix whose
entries respect a partition. The paper defines CLCA between mixture causal models through their
**laws**: the high-level Gaussian mixture is the pushforward of the low-level one by `Vᵀ`
(`CLCA.AbstractsMixture`). Zhu, Garrido Mejia and Janzing study the abstraction of a linear SCM
`x = A x + n` by a linear map `P` through **structural equations**: the macro model is
`x̄ = Ā x̄ + n̄` with the macro noise of their Equation (3). Both use the shared linear model
`LeanInterp.LinearSCM` and the shared Stiefel matrices `LeanInterp.IsStiefel`. The structural
condition below is the shared commuting condition `LeanInterp.LinearSCM.Commutes` for `P = Vᵀ`
(`structurallyCommutes_iff_commutes`). The bridges to Geiger et al.'s causal models are in
`LeanInterp/Bridges/CausalModels*.lean`.

We connect the two.

* **The CLCA abstraction is a valid aggregation for Zhu et al.** With a Stiefel embedding, the
  abstraction `P = Vᵀ` is onto (`abstract_surjective`), the full-rank assumption of their
  Section 5.
* **Structural CLCA gives Zhu's canonical noise.** If `Vᵀ A = Ā Vᵀ`, the canonical macro noise of
  Zhu's Equation (3) is the CLCA abstraction of the micro noise, `n̄ = Vᵀ n`
  (`macroNoise_eq_abstract`).
* **Structural CLCA implies the paper's CLCA.** If moreover `I - A` and `I - Ā` are invertible,
  solving commutes with abstracting, `Vᵀ (I - A)⁻¹ = (I - Ā)⁻¹ Vᵀ` (`abstract_solution`). So if the
  noise mixtures are related by the CLCA, the observational state mixtures are related by the same
  CLCA (`abstractsMixture_solution`).
* **The converse fails.** The paper's CLCA constrains only observational laws. Two linear SCMs
  with opposite causal directions can have the same Gaussian law, so that the identity CLCA relates
  them, while the intervention `do(X₁ = c)` moves `X₂` in one model and not in the other
  (`ReversedChain`). So the paper's CLCA does not determine interventional behaviour, unlike the
  structural notions of Geiger et al. and Zhu et al.

## Main declarations

* `CLCA.abstract_surjective`, `CLCA.abstractLin`.
* `CLCA.StructurallyCommutes`, `CLCA.structurallyCommutes_iff_commutes`,
  `CLCA.macroNoise_eq_abstract`.
* `isSolution_iff`, `CLCA.abstract_solution`, `CLCA.abstractsMixture_solution`.
* `ReversedChain.abstractsMixture`, `ReversedChain.interventions_differ`,
  `ReversedChain.not_structurallyCommutes`.
-/

namespace AbstractionNetworks

open Matrix ConstructiveAbstraction

namespace CLCA

variable {ℓ h : ℕ} (α : CLCA ℓ h)

/-- The abstraction `x ↦ Vᵀ x` as a linear map. -/
def abstractLin : (Fin ℓ → ℝ) →ₗ[ℝ] (Fin h → ℝ) := Matrix.toLin' α.embeddingᵀ

/-- The linear abstraction map acts as `abstract`. -/
@[simp] theorem abstractLin_apply (x : Fin ℓ → ℝ) : α.abstractLin x = α.abstract x := rfl

/-- **The CLCA abstraction is onto.** With a Stiefel embedding, `Vᵀ (V y) = y`. This is the
full-rank condition that Zhu et al. impose on the aggregation map `P` in Section 5. -/
theorem abstract_surjective (hα : IsStiefel α.embedding) : Function.Surjective α.abstract :=
  LeanInterp.IsStiefel.transpose_mulVec_surjective hα

/-- The **structural commuting condition** `Vᵀ A = Ā Vᵀ` between a low-level linear SCM
`x = A x + n` and a high-level one `x̄ = Ā x̄ + n̄`. -/
def StructurallyCommutes (A : Matrix (Fin ℓ) (Fin ℓ) ℝ) (Abar : Matrix (Fin h) (Fin h) ℝ) :
    Prop :=
  α.embeddingᵀ * A = Abar * α.embeddingᵀ

/-- The structural commuting condition is the shared commuting condition
`LeanInterp.LinearSCM.Commutes` for the abstraction map `Vᵀ` and the matrix models of `A` and
`Ā`. -/
theorem structurallyCommutes_iff_commutes {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {Abar : Matrix (Fin h) (Fin h) ℝ} :
    α.StructurallyCommutes A Abar ↔
      LeanInterp.LinearSCM.Commutes α.abstractLin (LeanInterp.LinearSCM.ofMatrix A)
        (LeanInterp.LinearSCM.ofMatrix Abar) :=
  (LeanInterp.LinearSCM.commutes_ofMatrix_iff _ A Abar).symm

/-- **Zhu et al.'s canonical macro noise is the CLCA abstraction of the noise.** Under the
structural commuting condition, the macro noise `q(x, n) = (P A - Ā P) x + P n` of their
Equation (3), with `P = Vᵀ`, is `Vᵀ n`. This is `Linear.macroNoise_eq_of_commutes` for `P = Vᵀ`. -/
theorem macroNoise_eq_abstract {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} {Abar : Matrix (Fin h) (Fin h) ℝ}
    (hc : α.StructurallyCommutes A Abar) (x n : Fin ℓ → ℝ) :
    Linear.macroNoise (Matrix.toLin' A) α.abstractLin (Matrix.toLin' Abar) x n = α.abstract n :=
  Linear.macroNoise_eq_of_commutes (α.structurallyCommutes_iff_commutes.1 hc) x n

end CLCA

/-- The solutions of the linear SCM `x = A x + n` of Zhu et al.: when `I - A` is invertible, `x`
solves the model for the noise `n` exactly when `x = (I - A)⁻¹ n`. This is the shared
`LeanInterp.LinearSCM.isSolution_ofMatrix_iff`. -/
theorem isSolution_iff {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : IsUnit (1 - A).det)
    (n x : Fin ℓ → ℝ) :
    (Linear.linearSCM (Matrix.toLin' A)).IsSolution n x ↔ x = (1 - A)⁻¹ *ᵥ n :=
  LeanInterp.LinearSCM.isSolution_ofMatrix_iff hA n x

namespace CLCA

variable {ℓ h : ℕ} (α : CLCA ℓ h)

/-- **Solving commutes with abstracting.** Under the structural commuting condition, and with
`I - A`, `I - Ā` invertible, `Vᵀ (I - A)⁻¹ = (I - Ā)⁻¹ Vᵀ`. In words: abstracting the solution of
the low-level model for the noise `n` gives the solution of the high-level model for the noise
`Vᵀ n`. -/
theorem abstract_solution {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} {Abar : Matrix (Fin h) (Fin h) ℝ}
    (hc : α.StructurallyCommutes A Abar) (hA : IsUnit (1 - A).det)
    (hAbar : IsUnit (1 - Abar).det) :
    α.embeddingᵀ * (1 - A)⁻¹ = (1 - Abar)⁻¹ * α.embeddingᵀ :=
  LeanInterp.LinearSCM.mul_inv_eq_of_commutes hc hA hAbar

/-- **Structural CLCA implies the paper's CLCA on observational laws.** Let the low-level noise be
a Gaussian mixture `χn`, and the high-level noise its CLCA abstraction `χn.map Vᵀ`. Under the
structural commuting condition, the high-level state mixture `(χn.map Vᵀ).map (I - Ā)⁻¹` is the CLCA
abstraction of the low-level state mixture `χn.map (I - A)⁻¹`. -/
theorem abstractsMixture_solution {S : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {Abar : Matrix (Fin h) (Fin h) ℝ} (hc : α.StructurallyCommutes A Abar)
    (hA : IsUnit (1 - A).det) (hAbar : IsUnit (1 - Abar).det) (χn : GaussianMixture ℓ S) :
    α.AbstractsMixture (χn.map (1 - A)⁻¹) ((χn.map α.embeddingᵀ).map (1 - Abar)⁻¹) := by
  unfold AbstractsMixture
  rw [GaussianMixture.map_map, GaussianMixture.map_map, α.abstract_solution hc hA hAbar]

end CLCA

/-! ## The paper's CLCA does not determine interventions -/

namespace ReversedChain

/-- The low-level chain `X₁ := N₁`, `X₂ := X₁ + N₂`. -/
def aLow : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- The high-level chain in the opposite direction: `Y₁ := Y₂ / 2 + M₁`, `Y₂ := M₂`. -/
noncomputable def aHigh : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1/2; 0, 0]

/-- The solution map `(I - A_low)⁻¹ = [[1, 0], [1, 1]]`. -/
def solLow : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]

/-- The solution map `(I - A_high)⁻¹ = [[1, 1/2], [0, 1]]`. -/
noncomputable def solHigh : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 0, 1]

/-- The low-level noise covariance: independent standard noises. -/
def covLow : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]

/-- The high-level noise covariance: independent noises with variances `1/2` and `2`. -/
noncomputable def covHigh : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1/2, 2]

/-- `solLow` inverts `I - A_low`. -/
theorem solLow_spec : (1 - aLow) * solLow = 1 := by
  rw [Matrix.one_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [aLow, solLow, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `solHigh` inverts `I - A_high`. -/
theorem solHigh_spec : (1 - aHigh) * solHigh = 1 := by
  rw [Matrix.one_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [aHigh, solHigh, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **The observational laws agree.** Both models give the state covariance
`[[1, 1], [1, 2]]`, so the identity CLCA relates their (centred Gaussian) observational laws. -/
theorem same_covariance :
    solLow * covLow * solLowᵀ = solHigh * covHigh * solHighᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [solLow, solHigh, covLow, covHigh, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.vecMul, dotProduct, Matrix.diagonal_apply] <;> norm_num

/-- A centred Gaussian on `ℝ²` with a diagonal covariance, as a one-component mixture. -/
noncomputable def centredGaussian (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i) : GaussianMixture 2 1 where
  weight _ := 1
  weight_nonneg _ := zero_le_one
  weight_sum := by simp
  componentMean _ := 0
  componentCov _ := Matrix.diagonal v
  componentCov_posSemidef _ := Matrix.posSemidef_diagonal_iff.2 hv

/-- The low-level noise law `N(0, covLow)`. -/
noncomputable def noiseLow : GaussianMixture 2 1 :=
  centredGaussian ![1, 1] (by intro i; fin_cases i <;> simp)

/-- The high-level noise law `N(0, covHigh)`. -/
noncomputable def noiseHigh : GaussianMixture 2 1 :=
  centredGaussian ![1/2, 2] (by intro i; fin_cases i <;> norm_num)

/-- The identity CLCA on two variables. -/
def identity : CLCA 2 2 where
  cell := id
  cell_surjective := Function.surjective_id
  embedding := 1
  support i j h := by
    by_contra hij
    exact h (Matrix.one_apply_ne hij)

/-- **The paper's CLCA holds.** The identity CLCA relates the observational state laws of the two
models: the low-level law `noiseLow.map (I - A_low)⁻¹` and the high-level law
`noiseHigh.map (I - A_high)⁻¹` are the same Gaussian. -/
theorem abstractsMixture :
    identity.AbstractsMixture (noiseLow.map solLow) (noiseHigh.map solHigh) := by
  unfold CLCA.AbstractsMixture
  have hc := same_covariance
  simp only [identity, Matrix.transpose_one, GaussianMixture.map_one]
  simp only [GaussianMixture.map, noiseLow, noiseHigh, centredGaussian, Matrix.mulVec_zero]
  congr 1
  funext _
  exact hc.symm

/-- The intervention `do(X₁ = c)` as a map on states. -/
def doFirst (c : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![c, x 1]

/-- In the low-level model, `do(X₁ = c)` at zero noise gives the state `(c, c)`. -/
theorem low_intervened (c : ℝ) :
    ((Linear.linearSCM (Matrix.toLin' aLow)).intervene (doFirst c)).IsSolution 0 ![c, c] := by
  change ![c, c] = doFirst c (aLow *ᵥ ![c, c] + 0)
  ext i; fin_cases i <;> simp [doFirst, aLow]

/-- In the high-level model, `do(Y₁ = c)` at zero noise gives the state `(c, 0)`. -/
theorem high_intervened (c : ℝ) :
    ((Linear.linearSCM (Matrix.toLin' aHigh)).intervene (doFirst c)).IsSolution 0 ![c, 0] := by
  change ![c, 0] = doFirst c (aHigh *ᵥ ![c, 0] + 0)
  ext i; fin_cases i <;> simp [doFirst, aHigh]

/-- Each intervened model has exactly one solution at zero noise. -/
theorem low_intervened_unique (c : ℝ) {x : Fin 2 → ℝ}
    (hx : ((Linear.linearSCM (Matrix.toLin' aLow)).intervene (doFirst c)).IsSolution 0 x) :
    x = ![c, c] := by
  change x = doFirst c (aLow *ᵥ x + 0) at hx
  have h0 : x 0 = c := by simpa [doFirst] using congrFun hx 0
  have h1 : x 1 = x 0 := by
    simpa [doFirst, aLow, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hx 1
  ext i; fin_cases i
  · simp [h0]
  · simp [h1, h0]

/-- The high-level intervened model has exactly one solution at zero noise. -/
theorem high_intervened_unique (c : ℝ) {x : Fin 2 → ℝ}
    (hx : ((Linear.linearSCM (Matrix.toLin' aHigh)).intervene (doFirst c)).IsSolution 0 x) :
    x = ![c, 0] := by
  change x = doFirst c (aHigh *ᵥ x + 0) at hx
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  simp [doFirst, aHigh] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

/-- **The interventions differ.** For `c ≠ 0`, the two models have the same observational law
(`same_covariance`), but under `do(X₁ = c)` at zero noise the second variable is `c` in the
low-level model and `0` in the high-level model. Their structural matrices do not commute with the
identity abstraction (`aLow ≠ aHigh`). -/
theorem interventions_differ {c : ℝ} (hc : c ≠ 0) {x y : Fin 2 → ℝ}
    (hx : ((Linear.linearSCM (Matrix.toLin' aLow)).intervene (doFirst c)).IsSolution 0 x)
    (hy : ((Linear.linearSCM (Matrix.toLin' aHigh)).intervene (doFirst c)).IsSolution 0 y) :
    x ≠ y := by
  rw [low_intervened_unique c hx, high_intervened_unique c hy]
  intro h
  exact hc (by simpa using congrFun h 1)

/-- The structural commuting condition fails for the identity CLCA. -/
theorem not_structurallyCommutes : ¬ identity.StructurallyCommutes aLow aHigh := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [identity, aLow, aHigh] at this

end ReversedChain

end AbstractionNetworks
