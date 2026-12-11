import LeanInterp.AbstractionNetworks.Learning

/-!
# The Wasserstein discrepancy between Gaussian mixtures and Problem (P2)

D'Acunto, Di Lorenzo and Barbarossa, Section 7, Equations (43) and (44) and Problem (P2).

To learn whether one agent's mixture abstracts another's, the paper compares the two mixtures
with a number that is zero when they match.

* **Equation (43)** gives the squared 2-Wasserstein distance between two Gaussians in closed form:
  `‖m₁ - m₂‖² + Tr(C₁ + C₂ - 2 (C₂^{1/2} C₁ C₂^{1/2})^{1/2})`. We define the number by this formula,
  with the matrix square root of Mathlib's continuous functional calculus. We do not derive it
  from optimal transport, and we do not build the Gaussian measures.
* **Equation (44)** compares two mixtures through an embedding `V`. Component `p` of the fine
  mixture is pushed forward by `Vᵀ`, component `q` of the coarse mixture stays, and a coupling `Ω`
  of the two weight vectors pairs them. The discrepancy `MPW₂` is the infimum, over couplings and
  Stiefel embeddings, of `Σ_{p,q} ω_pq W₂²(...)`. We take the infimum in the extended reals, where
  it always exists.
* **Problem (P2)** keeps the candidate edges whose discrepancy is at most a tolerance `τ`. As for
  Problem (P1), the constraint is one inequality per edge, so the feasible edges form the unique
  largest feasible set (`p2_solution`).

What we prove about the formula: it vanishes on equal Gaussians (`gaussianW2Sq_self`), and for
isotropic covariances `a I` and `b I` it is `‖m₁ - m₂‖² + d (√a - √b)²`
(`gaussianW2Sq_isotropic`). An exact abstraction has discrepancy at most zero
(`mpw2_le_zero_of_eq_map`), so its edge meets every tolerance `τ ≥ 0` (`p2_feasible_of_eq_map`).

## Main declarations

* `gaussianW2Sq`: Equation (43).
* `mpwCost`, `mpw2`: Equation (44).
* `P2Feasible`, `p2_solution`: Problem (P2).
* `TwoNodesMixture.mpw2_le_zero`, `TwoNodesMixture.p2_feasible`: non-degenerate instances of the
  hypotheses.
-/

namespace AbstractionNetworks

open Matrix
open scoped MatrixOrder NNReal

/-! ## Equation (43) -/

section Gaussian

variable {d : ℕ}

/-- **Equation (43).** The squared 2-Wasserstein distance between the Gaussians `N(m₁, C₁)` and
`N(m₂, C₂)`, by its closed form `‖m₁ - m₂‖² + Tr(C₁ + C₂ - 2 (C₂^{1/2} C₁ C₂^{1/2})^{1/2})`. The
square root is the one of Mathlib's continuous functional calculus; it is the usual positive
square root on positive semidefinite matrices. This is a definition by the paper's formula. -/
noncomputable def gaussianW2Sq (m₁ : Fin d → ℝ) (C₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : Fin d → ℝ)
    (C₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (m₁ - m₂) ⬝ᵥ (m₁ - m₂) +
    trace (C₁ + C₂ - (2 : ℝ) • CFC.sqrt (CFC.sqrt C₂ * C₁ * CFC.sqrt C₂))

/-- The square root of a positive semidefinite `C` satisfies `C^{1/2} C C^{1/2} = C C`. -/
theorem sqrt_mul_mul_sqrt {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef) :
    CFC.sqrt C * C * CFC.sqrt C = C * C := by
  have hnonneg : 0 ≤ C := hC.nonneg
  have hroot : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C
  calc CFC.sqrt C * C * CFC.sqrt C
      = CFC.sqrt C * (CFC.sqrt C * CFC.sqrt C) * CFC.sqrt C := by rw [hroot]
    _ = (CFC.sqrt C * CFC.sqrt C) * (CFC.sqrt C * CFC.sqrt C) := by noncomm_ring
    _ = C * C := by rw [hroot]

/-- **Equation (43) vanishes on equal Gaussians.** For a positive semidefinite `C`,
`W₂²(N(m, C), N(m, C)) = 0`: the cross term `(C^{1/2} C C^{1/2})^{1/2}` is `C` itself. -/
theorem gaussianW2Sq_self (m : Fin d → ℝ) {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef) :
    gaussianW2Sq m C m C = 0 := by
  have hnonneg : 0 ≤ C := hC.nonneg
  have hcross : CFC.sqrt (CFC.sqrt C * C * CFC.sqrt C) = C := by
    rw [sqrt_mul_mul_sqrt hC, CFC.sqrt_mul_self C]
  rw [gaussianW2Sq, hcross, sub_self, zero_dotProduct, zero_add, two_smul, sub_self, trace_zero]

/-- The square root of the scalar matrix `c I` is `√c I`. -/
theorem sqrt_smul_one (c : ℝ≥0) :
    CFC.sqrt ((c : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) = (NNReal.sqrt c : ℝ) • 1 := by
  have h := CFC.sqrt_algebraMap (A := Matrix (Fin d) (Fin d) ℝ) (r := c)
  simpa [Algebra.algebraMap_eq_smul_one, NNReal.smul_def] using h

/-- **Equation (43) for isotropic Gaussians.** With covariances `a I` and `b I`, the formula is
`‖m₁ - m₂‖² + d (√a - √b)²`: the familiar distance between the means plus the distance between
the standard deviations, once per coordinate. -/
theorem gaussianW2Sq_isotropic (m₁ m₂ : Fin d → ℝ) (a b : ℝ≥0) :
    gaussianW2Sq m₁ ((a : ℝ) • 1) m₂ ((b : ℝ) • 1) =
      (m₁ - m₂) ⬝ᵥ (m₁ - m₂) + d * (NNReal.sqrt a - NNReal.sqrt b) ^ 2 := by
  have hprod : (NNReal.sqrt b : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) * ((a : ℝ) • 1) *
      ((NNReal.sqrt b : ℝ) • 1) = ((a * b : ℝ≥0) : ℝ) • 1 := by
    rw [smul_mul_smul, smul_mul_smul, Matrix.one_mul, Matrix.one_mul]
    congr 1
    have hb : (NNReal.sqrt b : ℝ) * NNReal.sqrt b = b := by
      rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
    rw [NNReal.coe_mul]
    linear_combination (a : ℝ) * hb
  have hsqrt : NNReal.sqrt (a * b) = NNReal.sqrt a * NNReal.sqrt b := NNReal.sqrt_mul a b
  have ha : (NNReal.sqrt a : ℝ) ^ 2 = a := by rw [← NNReal.coe_pow, NNReal.sq_sqrt]
  have hb : (NNReal.sqrt b : ℝ) ^ 2 = b := by rw [← NNReal.coe_pow, NNReal.sq_sqrt]
  rw [gaussianW2Sq, sqrt_smul_one, hprod, sqrt_smul_one, hsqrt]
  simp only [trace_sub, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
    NNReal.coe_mul]
  rw [← ha, ← hb]
  ring

end Gaussian

/-! ## Equation (44) -/

section Mixture

variable {di dj I J : ℕ}

/-- The squared Wasserstein distance of Equation (43) between component `p` of the mixture `χ` and
component `q` of the mixture `ψ`. -/
noncomputable def componentW2Sq {d : ℕ} (χ : GaussianMixture d I) (ψ : GaussianMixture d J)
    (p : Fin I) (q : Fin J) : ℝ :=
  gaussianW2Sq (χ.componentMean p) (χ.componentCov p) (ψ.componentMean q) (ψ.componentCov q)

/-- The objective of **Equation (44)** for a coupling `Ω` and an embedding `V`:
`Σ_{p,q} ω_pq W₂²((V_ijᵀ)_# X_i^p, X_j^q)`. Component `p` of the fine mixture is pushed forward by
the abstraction `Vᵀ`. -/
noncomputable def mpwCost (χi : GaussianMixture di I) (χj : GaussianMixture dj J)
    (Ω : Matrix (Fin I) (Fin J) ℝ) (V : Matrix (Fin di) (Fin dj) ℝ) : ℝ :=
  ∑ p, ∑ q, Ω p q * componentW2Sq (χi.map Vᵀ) χj p q

/-- **Equation (44), the mixture projection Wasserstein discrepancy** `MPW₂(χ_i, χ_j)`: the
infimum of `mpwCost` over the couplings `Ω ∈ Π(w_i, w_j)` (Equation 12) and the Stiefel
embeddings `V ∈ St(d_i, d_j)`. We take the infimum in the extended reals, where it always exists. -/
noncomputable def mpw2 (χi : GaussianMixture di I) (χj : GaussianMixture dj J) : EReal :=
  ⨅ (Ω : Matrix (Fin I) (Fin J) ℝ) (_ : Ω ∈ Coupling χi.weight χj.weight)
    (V : Matrix (Fin di) (Fin dj) ℝ) (_ : IsStiefel V), (mpwCost χi χj Ω V : EReal)

/-- The diagonal coupling `diag(w)` couples a weight vector with itself. -/
theorem diagonal_mem_coupling {w : Fin I → ℝ} (hw : ∀ p, 0 ≤ w p) :
    diagonal w ∈ Coupling w w := by
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_, fun q ↦ ?_⟩
  · by_cases h : p = q
    · subst h; simpa using hw p
    · simp [h]
  · simp [diagonal_apply]
  · simp [diagonal_apply]

/-- With the diagonal coupling, the objective of Equation (44) pairs each component with the
component of the same index. -/
theorem mpwCost_diagonal (χi : GaussianMixture di I) (χj : GaussianMixture dj I)
    (V : Matrix (Fin di) (Fin dj) ℝ) :
    mpwCost χi χj (diagonal χi.weight) V =
      ∑ p, χi.weight p * componentW2Sq (χi.map Vᵀ) χj p p := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp [diagonal_apply_ne _ (Ne.symm hq)])
    (by simp), diagonal_apply_eq]

/-- **An exact abstraction has discrepancy at most zero.** If the coarse mixture is the
pushforward of the fine mixture along `Vᵀ` for a Stiefel `V`, then `MPW₂(χ_i, χ_j) ≤ 0`: the
diagonal coupling and `V` make every term of Equation (44) vanish. -/
theorem mpw2_le_zero_of_eq_map {χi : GaussianMixture di I} {χj : GaussianMixture dj I}
    {V : Matrix (Fin di) (Fin dj) ℝ} (hV : IsStiefel V) (hχ : χj = χi.map Vᵀ) :
    mpw2 χi χj ≤ 0 := by
  have hzero : mpwCost χi χj (diagonal χi.weight) V = 0 := by
    rw [mpwCost_diagonal]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [hχ, componentW2Sq, gaussianW2Sq_self _ ((χi.map Vᵀ).componentCov_posSemidef p),
      mul_zero]
  have hmem : diagonal χi.weight ∈ Coupling χi.weight χj.weight := by
    rw [hχ]
    exact diagonal_mem_coupling χi.weight_nonneg
  calc mpw2 χi χj ≤ (mpwCost χi χj (diagonal χi.weight) V : EReal) :=
        (iInf₂_le _ hmem).trans (iInf₂_le V hV)
    _ = 0 := by rw [hzero, EReal.coe_zero]

end Mixture

/-! ## Problem (P2) -/

section P2

variable {N : Type*} {d S : N → ℕ}

/-- **Problem (P2).** Each agent `i` holds a Gaussian mixture `χ i` in `ℝ^{d i}` with `S i`
components. An edge set `E` is **feasible** for the candidate set `F` and the tolerance `τ` when
`E ⊆ F` and every edge `(i, j)` of `E` has `MPW₂(χ_i, χ_j) ≤ τ`. The paper's double infimum over
`Ω` and `V` in (P2) is already part of `MPW₂` (Equation 44). -/
def P2Feasible (χ : ∀ i, GaussianMixture (d i) (S i)) (F : Finset (N × N)) (τ : EReal)
    (E : Finset (N × N)) : Prop :=
  E ⊆ F ∧ ∀ e ∈ E, mpw2 (χ e.1) (χ e.2) ≤ τ

/-- **(P2) decomposes into edge-local problems.** The candidate edges that meet the tolerance form
a feasible set, every feasible set is contained in it, and so it has the largest size. -/
theorem p2_solution (χ : ∀ i, GaussianMixture (d i) (S i)) (F : Finset (N × N))
    (τ : EReal) :
    P2Feasible χ F τ (F.filter fun e ↦ mpw2 (χ e.1) (χ e.2) ≤ τ) ∧
      ∀ E, P2Feasible χ F τ E →
        E ⊆ F.filter (fun e ↦ mpw2 (χ e.1) (χ e.2) ≤ τ) ∧
          E.card ≤ (F.filter fun e ↦ mpw2 (χ e.1) (χ e.2) ≤ τ).card := by
  refine ⟨⟨Finset.filter_subset _ _, fun e he ↦ (Finset.mem_filter.1 he).2⟩, fun E hE ↦ ?_⟩
  have hsub : E ⊆ F.filter (fun e ↦ mpw2 (χ e.1) (χ e.2) ≤ τ) :=
    fun e he ↦ Finset.mem_filter.2 ⟨hE.1 he, hE.2 e he⟩
  exact ⟨hsub, Finset.card_le_card hsub⟩

/-- **An exact CLCA meets every nonnegative tolerance.** If the coarse mixture of the edge
`(i, j)` is the pushforward of the fine one along `Vᵀ` for a Stiefel `V`, the edge alone is
feasible for (P2) with any `τ ≥ 0`. -/
theorem p2_feasible_of_eq_map {S' : ℕ} {χ : ∀ i, GaussianMixture (d i) S'} {i j : N}
    {τ : EReal} (hτ : 0 ≤ τ) {V : Matrix (Fin (d i)) (Fin (d j)) ℝ} (hV : IsStiefel V)
    (hχ : χ j = (χ i).map Vᵀ) : P2Feasible (S := fun _ ↦ S') χ {(i, j)} τ {(i, j)} := by
  refine ⟨subset_rfl, fun e he ↦ ?_⟩
  rw [Finset.mem_singleton.1 he]
  exact (mpw2_le_zero_of_eq_map hV hχ).trans hτ

end P2

/-! ## A non-degenerate instance -/

namespace TwoNodesMixture

/-- A Gaussian in `ℝ²` with mean `(1, 2)` and identity covariance, as a one-component mixture. -/
noncomputable def fineMixture : GaussianMixture 2 1 where
  weight _ := 1
  weight_nonneg _ := zero_le_one
  weight_sum := by simp
  componentMean _ := ![1, 2]
  componentCov _ := 1
  componentCov_posSemidef _ := PosSemidef.one

/-- The embedding `(3/5, 4/5)ᵀ ∈ St(2, 1)`. -/
noncomputable def embedding : Matrix (Fin 2) (Fin 1) ℝ := !![3/5; 4/5]

/-- The embedding is Stiefel. -/
theorem embedding_isStiefel : IsStiefel embedding := by
  unfold IsStiefel LeanInterp.IsStiefel embedding
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_succ]
  norm_num

/-- **Sanity for `mpw2_le_zero_of_eq_map`.** The fine mixture `N((1, 2), I)` and its abstraction
`N(11/5, 1)` along `(3/5, 4/5)ᵀ` have discrepancy at most zero, so the edge is feasible for (P2)
with tolerance `0`. -/
theorem mpw2_le_zero : mpw2 fineMixture (fineMixture.map embeddingᵀ) ≤ 0 :=
  mpw2_le_zero_of_eq_map embedding_isStiefel rfl

/-- The dimensions of two agents: the fine agent `false` has two variables, the coarse agent `true`
has one. -/
def dims : Bool → ℕ
  | false => 2
  | true => 1

/-- The mixtures at the two agents: `fineMixture` and its abstraction along `embedding`. -/
noncomputable def mixtures : ∀ b, GaussianMixture (dims b) 1
  | false => fineMixture
  | true => fineMixture.map embeddingᵀ

/-- **Sanity for `p2_feasible_of_eq_map`.** The edge from the fine to the coarse agent is feasible
for (P2) with tolerance `0`. -/
theorem p2_feasible :
    P2Feasible (S := fun _ ↦ 1) mixtures {(false, true)} 0 {(false, true)} :=
  p2_feasible_of_eq_map le_rfl (V := embedding) embedding_isStiefel rfl

end TwoNodesMixture

end AbstractionNetworks
