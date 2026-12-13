import Mathlib

/-!
# Fed modes: per-mode variance and correlated supply (merged model M7, M8)

The amplitude module of the merged model tracks a vector `z` of mode amplitudes. One step is

  `z' = A z + ξ`,   `A = diag(a_k)`,   `Cov ξ = Q`.

Each `a_k = ρ_k + g_k - γ_k` combines persistence, amplification and suppression. The supply `ξ`
feeds every mode, and supplies to different modes may correlate.

**Stationary covariance (M7, LT6).** A stationary covariance `Σ` solves the discrete Lyapunov
equation `Σ = A Σ Aᵀ + Q`. For diagonal `A` with `a_i a_j ≠ 1` it has exactly one solution,
`Σ_ij = Q_ij / (1 - a_i a_j)` (`diagLyapunov_iff`, `diagLyapunov_existsUnique`). The variance of
mode `k` is `Q_kk / (1 - a_k²)` (`diagLyapunovSolution_diag`). A slow mode, with `a_k` near `1`,
holds a large variance from a small supply.

**Correlated supply breaks detailed balance (M8, LT7).** A stationary Gaussian chain is
reversible exactly when its lag-one covariance `Cov(z_{t+1}, z_t) = A Σ` is symmetric. That
equivalence is standard and we do not formalize it. We prove the matrix criterion: with `Σ` the
solution above and `Q` symmetric, `A Σ` is symmetric iff `Q_ij (a_i - a_j) = 0` for all `i, j`
(`lagCovariance_symm_iff`). So supply that is shared between two modes which relax at different
rates makes the chain irreversible, with no coupling between the modes at all. The same holds in
continuous time with `B Σ + Σ Bᵀ = 2D`: reversibility iff `D_ij (b_i - b_j) = 0`
(`ouLagCovariance_symm_iff`).

This corrects a claim of the earlier designs that independent modes stay in detailed balance however
strongly they are fed. Reading the correlation as hapticality, feeling through others, is our
interpretation. A covariance is not feeling through others.

## Main declarations

* `diagonal_mul_mul_transpose_apply`, `diagLyapunovSolution`, `diagLyapunov_iff`,
  `diagLyapunov_existsUnique`, `diagLyapunovSolution_diag` (LT6).
* `lagCovariance_symm_iff` (LT7).
* `ouLyapunovSolution`, `ouLyapunov_iff`, `ouLagCovariance_symm_iff`: the continuous analogue.
* `lyapunov_hypotheses`: a non-degenerate instance.
-/

namespace LeanInterp.QueerSpectral.Surround

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Discrete time: the stationary covariance -/

/-- Entry `(i, j)` of `diag(a) S diag(a)ᵀ` is `a_i S_ij a_j`. -/
theorem diagonal_mul_mul_transpose_apply (a : ι → ℝ) (S : Matrix ι ι ℝ) (i j : ι) :
    (diagonal a * S * (diagonal a)ᵀ) i j = a i * S i j * a j := by
  rw [diagonal_transpose, mul_diagonal, diagonal_mul]

/-- **The stationary covariance** `Σ_ij = Q_ij / (1 - a_i a_j)`. -/
noncomputable def diagLyapunovSolution (a : ι → ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Q i j / (1 - a i * a j)

/-- **The Lyapunov equation, solved entry by entry** (LT6). For diagonal `A = diag(a)` with
`a_i a_j ≠ 1` for all `i, j`, `Σ = A Σ Aᵀ + Q` holds iff `Σ_ij = Q_ij / (1 - a_i a_j)` for all
`i, j`. -/
theorem diagLyapunov_iff {a : ι → ℝ} (ha : ∀ i j, a i * a j ≠ 1) (Q S : Matrix ι ι ℝ) :
    S = diagonal a * S * (diagonal a)ᵀ + Q ↔ S = diagLyapunovSolution a Q := by
  have hD : ∀ i j, 1 - a i * a j ≠ 0 := fun i j => sub_ne_zero.2 (ha i j).symm
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.add_apply, diagonal_mul_mul_transpose_apply, diagLyapunovSolution, of_apply,
    eq_div_iff (hD i j)]
  constructor <;> intro h <;> linear_combination h

/-- **The stationary covariance exists and is unique** for diagonal `A` with `a_i a_j ≠ 1`. -/
theorem diagLyapunov_existsUnique {a : ι → ℝ} (ha : ∀ i j, a i * a j ≠ 1) (Q : Matrix ι ι ℝ) :
    ∃! S : Matrix ι ι ℝ, S = diagonal a * S * (diagonal a)ᵀ + Q :=
  ⟨diagLyapunovSolution a Q, (diagLyapunov_iff ha Q _).2 rfl,
    fun _ hS => (diagLyapunov_iff ha Q _).1 hS⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **The variance of one mode** is `Q_kk / (1 - a_k²)`. -/
theorem diagLyapunovSolution_diag (a : ι → ℝ) (Q : Matrix ι ι ℝ) (k : ι) :
    diagLyapunovSolution a Q k k = Q k k / (1 - a k ^ 2) := by
  rw [diagLyapunovSolution, of_apply, sq]

/-! ### Discrete time: when the chain is reversible -/

/-- **Correlated supply breaks detailed balance** (M8, LT7). Let `Q` be symmetric and
`a_i a_j ≠ 1`. The lag-one covariance `A Σ` of the stationary chain is symmetric iff
`Q_ij (a_i - a_j) = 0` for all `i, j`. So two modes with shared supply and different rates make
the chain irreversible. -/
theorem lagCovariance_symm_iff {a : ι → ℝ} (ha : ∀ i j, a i * a j ≠ 1) {Q : Matrix ι ι ℝ}
    (hQ : Qᵀ = Q) :
    (diagonal a * diagLyapunovSolution a Q)ᵀ = diagonal a * diagLyapunovSolution a Q ↔
      ∀ i j, Q i j * (a i - a j) = 0 := by
  have hD : ∀ i j, 1 - a i * a j ≠ 0 := fun i j => sub_ne_zero.2 (ha i j).symm
  have hQij : ∀ i j, Q j i = Q i j := fun i j => by
    rw [← transpose_apply Q i j, hQ]
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [transpose_apply, diagonal_mul, diagonal_mul, diagLyapunovSolution, of_apply, of_apply,
    hQij, mul_comm (a j) (a i), mul_div_assoc', mul_div_assoc', div_left_inj₀ (hD i j)]
  constructor <;> intro h <;> linear_combination -h

/-! ### Continuous time -/

/-- **The stationary covariance in continuous time**, `Σ_ij = 2 D_ij / (b_i + b_j)`, for
`dz = -B z dt + √(2D) dW` with `B = diag(b)`. -/
noncomputable def ouLyapunovSolution (b : ι → ℝ) (D : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => 2 * D i j / (b i + b j)

/-- **The continuous Lyapunov equation, solved entry by entry.** For `B = diag(b)` with
`b_i + b_j ≠ 0`, `B Σ + Σ Bᵀ = 2D` iff `Σ = ouLyapunovSolution b D`. -/
theorem ouLyapunov_iff {b : ι → ℝ} (hb : ∀ i j, b i + b j ≠ 0) (D S : Matrix ι ι ℝ) :
    diagonal b * S + S * (diagonal b)ᵀ = 2 • D ↔ S = ouLyapunovSolution b D := by
  rw [← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.add_apply, diagonal_transpose, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    ouLyapunovSolution, of_apply, eq_div_iff (hb i j), nsmul_eq_mul, Nat.cast_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- **Correlated supply breaks detailed balance in continuous time.** With `D` symmetric and
`b_i + b_j ≠ 0`, `B Σ` is symmetric iff `D_ij (b_i - b_j) = 0` for all `i, j`. -/
theorem ouLagCovariance_symm_iff {b : ι → ℝ} (hb : ∀ i j, b i + b j ≠ 0) {D : Matrix ι ι ℝ}
    (hD : Dᵀ = D) :
    (diagonal b * ouLyapunovSolution b D)ᵀ = diagonal b * ouLyapunovSolution b D ↔
      ∀ i j, D i j * (b i - b j) = 0 := by
  have hDij : ∀ i j, D j i = D i j := fun i j => by
    rw [← transpose_apply D i j, hD]
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [transpose_apply, diagonal_mul, diagonal_mul, ouLyapunovSolution, of_apply, of_apply, hDij,
    add_comm (b j) (b i), mul_div_assoc', mul_div_assoc', div_left_inj₀ (hb i j)]
  exact ⟨fun h => by linear_combination -h / 2, fun h => by linear_combination -2 * h⟩

/-! ### Sanity check -/

/-- The rates `(1/2, 1/4)` of the sanity check. -/
noncomputable def sanityRates : Fin 2 → ℝ := ![1 / 2, 1 / 4]

/-- A correlated supply with unit variances and correlation `1/2`. -/
noncomputable def sanitySupply : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

/-- **Sanity check** (non-degenerate case). Take two modes with rates `1/2` and `1/4` and the
correlated supply with correlation `1/2`. The hypotheses hold: every product of rates is below
`1` and the supply is symmetric. The criterion fails at the pair `(0, 1)`, so this chain is
irreversible. The variance of mode `0` is `4/3`. -/
theorem lyapunov_hypotheses :
    (∀ i j, sanityRates i * sanityRates j ≠ 1) ∧ sanitySupplyᵀ = sanitySupply ∧
      sanitySupply 0 1 * (sanityRates 0 - sanityRates 1) ≠ 0 ∧
      diagLyapunovSolution sanityRates sanitySupply 0 0 = 4 / 3 := by
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [sanityRates]
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · norm_num [sanitySupply, sanityRates]
  · rw [diagLyapunovSolution_diag]
    norm_num [sanitySupply, sanityRates]

end LeanInterp.QueerSpectral.Surround
