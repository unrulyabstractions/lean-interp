import LeanInterp.SpectralHomogenization.KernelGD
import LeanInterp.SpectralHomogenization.FreshDataResolvent
import LeanInterp.SpectralHomogenization.ReversibleSpectral

/-!
# The bridge: a kernel learned with its own kernel is a spectral contraction

A model generates across prompts with a kernel `P`: row-stochastic, reversible for a law `μ` on
prompts, and positive semidefinite in `L²(μ)` (a lazy chain). A learner fits the rows of `P` by
kernel gradient descent, with `P` itself as the learning kernel, for `t` steps of size `η`. Its
filter is `S_t = g_t(P) + (1 − η)ᵗ Π₀`, with `g_t(P) = I − (I − ηP)ᵗ` and `Π₀ = 1 μᵀ`. The
**learned kernel** is `P̂_t = S_t P`. We prove target S6 (a) of the spectral design.

* `P̂_t` keeps row sums one and keeps `μ` stationary (`learnedKernel_mulVec_one`,
  `learnedKernel_stationary`). It is reversible for `μ` (`learnedKernel_reversible`).
* On an eigenvector `φ` of `P` with eigenvalue `λ` and `μ`-mean zero, `P̂_t φ = λ g_t(λ) φ`
  (`learnedKernel_mulVec_eigen`), and `0 ≤ λ g_t(λ) ≤ λ` (`learnedEigenvalue_mem_Icc`). So the
  learned chain has the same stationary law and a spectral gap at least as large.
* **Caveat.** `P̂_t` can have negative entries, so it is a Markov chain only when it is
  nonnegative. On three prompts, with `η = 1` and `t = 2`, one entry is `−1/80`
  (`learnedKernel_neg_entry`), although every hypothesis holds.

## Main declarations

* `stationaryProjector`, `learnedFilter`, `learnedKernel`.
* `learnedKernel_mulVec_one`, `learnedKernel_stationary`, `learnedKernel_reversible`,
  `learnedKernel_mulVec_eigen`, `learnedEigenvalue_mem_Icc`.
* `negKernel`, `learnedKernel_neg_entry`.
-/

namespace LeanInterp.SpectralHomogenization

open Matrix Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The stationary projector** `Π₀ = 1 μᵀ`: every row is the law `μ`. -/
def stationaryProjector (μ : X → ℝ) : Matrix X X ℝ := of fun _ y => μ y

/-- **The learner's filter** `S_t = I − (I − ηP)ᵗ + (1 − η)ᵗ Π₀`. -/
noncomputable def learnedFilter (P : Matrix X X ℝ) (μ : X → ℝ) (η : ℝ) (t : ℕ) :
    Matrix X X ℝ :=
  1 - (1 - η • P) ^ t + (1 - η) ^ t • stationaryProjector μ

/-- **The learned kernel** `P̂_t = S_t P`: the generation kernel after the learner has fitted it
with itself as the learning kernel. -/
noncomputable def learnedKernel (P : Matrix X X ℝ) (μ : X → ℝ) (η : ℝ) (t : ℕ) :
    Matrix X X ℝ :=
  learnedFilter P μ η t * P

/-- The constant function `1`. -/
def constOne : X → ℝ := fun _ => 1

/-- Powers of `I − ηP` act on the constants by `(1 − η)ᵗ` when the rows of `P` sum to one. -/
theorem pow_one_sub_mulVec_one {P : Matrix X X ℝ} (hP : P *ᵥ constOne = constOne) (η : ℝ)
    (t : ℕ) : (1 - η • P) ^ t *ᵥ constOne = (1 - η) ^ t • constOne := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, one_mulVec, smul_mulVec, hP,
      show constOne - η • constOne = (1 - η) • (constOne : X → ℝ) by rw [sub_smul, one_smul],
      smul_smul, pow_succ]

/-- Powers of `I − ηP` act on a row eigenvector `μ P = μ` by `(1 − η)ᵗ`. -/
theorem vecMul_pow_one_sub {P : Matrix X X ℝ} {μ : X → ℝ} (hμ : μ ᵥ* P = μ) (η : ℝ) (t : ℕ) :
    μ ᵥ* (1 - η • P) ^ t = (1 - η) ^ t • μ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, vecMul_sub, vecMul_one, vecMul_smul, hμ,
      show μ - η • μ = (1 - η) • μ by rw [sub_smul, one_smul], smul_smul, pow_succ]

omit [DecidableEq X] in
/-- The projector sends the constants to themselves when `∑ μ = 1`. -/
theorem stationaryProjector_mulVec_one {μ : X → ℝ} (hμ : ∑ x, μ x = 1) :
    stationaryProjector μ *ᵥ constOne = constOne := by
  funext x
  simp [stationaryProjector, mulVec, dotProduct, constOne, hμ]

omit [DecidableEq X] in
/-- The projector kills functions of `μ`-mean zero. -/
theorem stationaryProjector_mulVec_of_mean_zero {μ φ : X → ℝ} (hφ : μ ⬝ᵥ φ = 0) :
    stationaryProjector μ *ᵥ φ = 0 := by
  funext x
  simpa [stationaryProjector, mulVec, dotProduct] using hφ

/-- **S6 (a), rows sum to one.** If the rows of `P` sum to one and `∑ μ = 1`, so do the rows of
the learned kernel. -/
theorem learnedKernel_mulVec_one {P : Matrix X X ℝ} {μ : X → ℝ}
    (hP : P *ᵥ constOne = constOne) (hμ : ∑ x, μ x = 1) (η : ℝ) (t : ℕ) :
    learnedKernel P μ η t *ᵥ constOne = constOne := by
  rw [learnedKernel, ← mulVec_mulVec, hP, learnedFilter, add_mulVec, sub_mulVec, one_mulVec,
    pow_one_sub_mulVec_one hP, smul_mulVec, stationaryProjector_mulVec_one hμ, sub_add_cancel]

omit [DecidableEq X] in
/-- A reversible kernel whose rows sum to one has `μ` as a stationary row vector. -/
theorem vecMul_of_reversible {P : Matrix X X ℝ} {μ : X → ℝ} (hrev : IsReversible μ P)
    (hP : P *ᵥ constOne = constOne) : μ ᵥ* P = μ := by
  funext y
  have hrow := congrFun hP y
  simp only [mulVec, dotProduct, constOne, mul_one] at hrow
  simp only [vecMul, dotProduct, hrev _ y, ← mul_sum, hrow, mul_one]

/-- **S6 (a), the same stationary law.** `μ P̂_t = μ`. -/
theorem learnedKernel_stationary {P : Matrix X X ℝ} {μ : X → ℝ} (hrev : IsReversible μ P)
    (hP : P *ᵥ constOne = constOne) (hμ : ∑ x, μ x = 1) (η : ℝ) (t : ℕ) :
    μ ᵥ* learnedKernel P μ η t = μ := by
  have hμP := vecMul_of_reversible hrev hP
  have hproj : μ ᵥ* stationaryProjector μ = μ := by
    funext y
    simp [stationaryProjector, vecMul, dotProduct, ← sum_mul, hμ]
  rw [learnedKernel, ← vecMul_vecMul, learnedFilter, vecMul_add, vecMul_sub, vecMul_one,
    vecMul_pow_one_sub hμP, vecMul_smul, hproj, sub_add_cancel, hμP]

/-! ### Reversibility is kept -/

omit [Fintype X] in
/-- The identity is reversible. -/
theorem isReversible_one (μ : X → ℝ) : IsReversible μ (1 : Matrix X X ℝ) := by
  intro x y
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

omit [Fintype X] [DecidableEq X] in
/-- Reversible kernels form a vector space. -/
theorem IsReversible.add {μ : X → ℝ} {A B : Matrix X X ℝ} (hA : IsReversible μ A)
    (hB : IsReversible μ B) : IsReversible μ (A + B) := fun x y => by
  simp only [Matrix.add_apply, mul_add, hA x y, hB x y]

omit [Fintype X] [DecidableEq X] in
/-- Reversible kernels are closed under differences. -/
theorem IsReversible.sub {μ : X → ℝ} {A B : Matrix X X ℝ} (hA : IsReversible μ A)
    (hB : IsReversible μ B) : IsReversible μ (A - B) := fun x y => by
  simp only [Matrix.sub_apply, mul_sub, hA x y, hB x y]

omit [Fintype X] [DecidableEq X] in
/-- Reversible kernels are closed under scaling. -/
theorem IsReversible.smul {μ : X → ℝ} {A : Matrix X X ℝ} (hA : IsReversible μ A) (c : ℝ) :
    IsReversible μ (c • A) := fun x y => by
  simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm (μ _), hA x y]

omit [DecidableEq X] in
/-- **The product of commuting reversible kernels is reversible.** -/
theorem IsReversible.mul {μ : X → ℝ} {A B : Matrix X X ℝ} (hA : IsReversible μ A)
    (hB : IsReversible μ B) (hAB : A * B = B * A) : IsReversible μ (A * B) := fun x y => by
  have h : μ x * (A * B) x y = μ y * (B * A) y x := by
    simp only [Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    calc μ x * (A x u * B u y) = (μ x * A x u) * B u y := by ring
      _ = A u x * (μ u * B u y) := by rw [hA x u]; ring
      _ = μ y * (B y u * A u x) := by rw [hB u y]; ring
  rw [h, hAB]

/-- Powers of a reversible kernel are reversible. -/
theorem IsReversible.pow {μ : X → ℝ} {A : Matrix X X ℝ} (hA : IsReversible μ A) (t : ℕ) :
    IsReversible μ (A ^ t) := by
  induction t with
  | zero => simpa using isReversible_one μ
  | succ t ih => rw [pow_succ]; exact ih.mul hA (pow_mul_comm' A t)

omit [Fintype X] [DecidableEq X] in
/-- The stationary projector is reversible. -/
theorem isReversible_stationaryProjector (μ : X → ℝ) :
    IsReversible μ (stationaryProjector μ) := fun x y => by
  simp [stationaryProjector, mul_comm]

omit [DecidableEq X] in
/-- The projector absorbs a kernel that keeps `μ`: `Π₀ P = Π₀`. -/
theorem stationaryProjector_mul {P : Matrix X X ℝ} {μ : X → ℝ} (hμ : μ ᵥ* P = μ) :
    stationaryProjector μ * P = stationaryProjector μ := by
  ext x y
  have := congrFun hμ y
  simpa [stationaryProjector, Matrix.mul_apply, vecMul, dotProduct] using this

/-- **S6 (a), the learned kernel is reversible for `μ`**, so it is self-adjoint in `L²(μ)`. -/
theorem learnedKernel_reversible {P : Matrix X X ℝ} {μ : X → ℝ} (hrev : IsReversible μ P)
    (hP : P *ᵥ constOne = constOne) (η : ℝ) (t : ℕ) :
    IsReversible μ (learnedKernel P μ η t) := by
  have hQ : IsReversible μ (1 - η • P) := (isReversible_one μ).sub (hrev.smul η)
  have hcomm : (1 - η • P) ^ t * P = P * (1 - η • P) ^ t := by
    have : Commute (1 - η • P) P := by
      refine (Commute.one_left P).sub_left ((Commute.refl P).smul_left η)
    exact (this.pow_left t).eq
  have hexp : learnedKernel P μ η t =
      P - (1 - η • P) ^ t * P + (1 - η) ^ t • stationaryProjector μ := by
    rw [learnedKernel, learnedFilter, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, stationaryProjector_mul (vecMul_of_reversible hrev hP)]
  rw [hexp]
  exact (hrev.sub ((hQ.pow t).mul hrev hcomm)).add
    ((isReversible_stationaryProjector μ).smul _)

/-! ### The spectrum of the learned kernel -/

/-- **S6 (a), modewise.** On an eigenvector `φ` of `P` with eigenvalue `λ` and `μ`-mean zero,
the learned kernel acts by `λ g_t(λ)`, with `g_t(λ) = 1 − (1 − ηλ)ᵗ` the fitted fraction of
kernel gradient descent. -/
theorem learnedKernel_mulVec_eigen {P : Matrix X X ℝ} {μ φ : X → ℝ} {l : ℝ}
    (hφ : P *ᵥ φ = l • φ) (hmean : μ ⬝ᵥ φ = 0) (η : ℝ) (t : ℕ) :
    learnedKernel P μ η t *ᵥ φ = (l * fitFraction (η * l) t) • φ := by
  have hpow : (1 - η • P) ^ t *ᵥ φ = (1 - η * l) ^ t • φ := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, one_mulVec, smul_mulVec,
        hφ, smul_smul, show φ - (η * l) • φ = (1 - η * l) • φ by rw [sub_smul, one_smul],
        smul_smul, pow_succ]
  rw [learnedKernel, ← mulVec_mulVec, hφ, mulVec_smul, learnedFilter, add_mulVec, sub_mulVec,
    one_mulVec, hpow, smul_mulVec, stationaryProjector_mulVec_of_mean_zero hmean, smul_zero,
    add_zero, show φ - (1 - η * l) ^ t • φ = (1 - (1 - η * l) ^ t) • φ by
      rw [sub_smul, one_smul], smul_smul]
  rfl

/-- **S6 (a), the gap does not shrink.** For `0 ≤ λ` and `ηλ ≤ 1`, the learned eigenvalue
`λ g_t(λ)` lies in `[0, λ]`. -/
theorem learnedEigenvalue_mem_Icc {η l : ℝ} (hη : 0 ≤ η) (hl : 0 ≤ l) (hηl : η * l ≤ 1)
    (t : ℕ) : l * fitFraction (η * l) t ∈ Set.Icc 0 l := by
  have h := fitFraction_mem_Icc (mul_nonneg hη hl) hηl t
  exact ⟨mul_nonneg hl h.1, mul_le_of_le_one_right hl h.2⟩

/-! ### Iterating the learned kernel erases prompt dependence -/

section Limit

open Module InnerProductSpace Filter Topology

variable {P : Matrix X X ℝ} {μ : X → ℝ}

omit [Fintype X] [DecidableEq X] in
/-- The scaling `√μ` is injective on functions when `μ > 0`. -/
theorem sqrtScale_injective (hμ : ∀ x, 0 < μ x) : Function.Injective (sqrtScale μ) := by
  intro f g h
  funext x
  have hx := congrArg (fun v : EuclideanSpace ℝ X => v x) h
  simp only [sqrtScale] at hx
  exact mul_left_cancel₀ (Real.sqrt_pos.2 (hμ x)).ne' hx

/-- The stationary vector `u = √μ` of the symmetrization. -/
noncomputable def sqrtLaw (μ : X → ℝ) : EuclideanSpace ℝ X := sqrtScale μ constOne

omit [DecidableEq X] in
/-- `⟪√μ, √μ f⟫ = ∑ μ f`. -/
theorem inner_sqrtLaw_sqrtScale (hμ : ∀ x, 0 < μ x) (f : X → ℝ) :
    ⟪sqrtLaw μ, sqrtScale μ f⟫_ℝ = μ ⬝ᵥ f := by
  simp only [sqrtLaw, sqrtScale, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, constOne, mul_one]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm (√(μ x)) (f x), mul_assoc, Real.mul_self_sqrt (hμ x).le, mul_comm]

/-- **S6 (a), iterating the learned kernel.** Let `P` be stochastic in rows and reversible for a
positive law `μ`. Let the eigenvalues of its symmetrization lie in `[0, 1]` (a lazy chain), with
the eigenvalue `1` simple (its eigenvectors are multiples of `√μ`; the chain is irreducible).
Then for `0 < η ≤ 1` and every `t`, the powers of the learned kernel converge to `Π₀`:
`P̂_tʲ f → (∑ μ f) 1`. Every prompt's default tends to the global default. -/
theorem tendsto_learnedKernel_pow (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1)
    (hrev : IsReversible μ P) (hP : P *ᵥ constOne = constOne)
    (hspec : ∀ k, (isSymmetric_toEuclideanLin_iff.2 (symmetrize_isHermitian hμ hrev)).eigenvalues
      rfl k ∈ Set.Icc (0 : ℝ) 1)
    (hsimple : ∀ v : EuclideanSpace ℝ X, toEuclideanLin (symmetrize μ P) v = v →
      ∃ a : ℝ, v = a • sqrtLaw μ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (t : ℕ) (f : X → ℝ) :
    Tendsto (fun j : ℕ => (learnedKernel P μ η t ^ j) *ᵥ f) atTop
      (𝓝 fun _ => μ ⬝ᵥ f) := by
  set hB := isSymmetric_toEuclideanLin_iff.2 (symmetrize_isHermitian hμ hrev)
  set Q := learnedKernel P μ η t
  set b := hB.eigenvectorBasis rfl
  set lam := hB.eigenvalues rfl
  set u := sqrtLaw μ with hu
  -- `B u = u`
  have hBu : toEuclideanLin (symmetrize μ P) u = u := by
    simp only [u, sqrtLaw, symmetrize_apply_sqrtScale hμ, hP]
  -- each eigenvector with eigenvalue `≠ 1` is orthogonal to `u`
  have horth : ∀ k, lam k ≠ 1 → ⟪u, b k⟫_ℝ = 0 := fun k hk => by
    have h := hB u (b k)
    rw [hBu, hB.apply_eigenvectorBasis, real_inner_smul_right] at h
    have : (lam k - 1) * ⟪u, b k⟫_ℝ = 0 := by
      simp only [lam, b] at h ⊢
      rw [RCLike.ofReal_real_eq_id, id] at h
      linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hk)
  -- the function behind each eigenvector
  set φ : Fin _ → X → ℝ := fun k x => b k x / √(μ x)
  have hφ : ∀ k, sqrtScale μ (φ k) = b k := fun k => by
    apply WithLp.ofLp_injective 2
    funext x
    simp only [sqrtScale, φ]
    field_simp [(Real.sqrt_pos.2 (hμ x)).ne']
  have hPφ : ∀ k, P *ᵥ φ k = lam k • φ k := fun k => by
    apply sqrtScale_injective hμ
    rw [← symmetrize_apply_sqrtScale hμ, hφ, hB.apply_eigenvectorBasis]
    apply WithLp.ofLp_injective 2
    funext x
    simp only [sqrtScale, φ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, lam, b]
    rw [RCLike.ofReal_real_eq_id, id]
    field_simp [(Real.sqrt_pos.2 (hμ x)).ne']
  -- the learned kernel acts on each eigenvector by `θ k`
  set θ : Fin _ → ℝ := fun k => if lam k = 1 then 1 else lam k * fitFraction (η * lam k) t
  have hθ : ∀ k, toEuclideanLin (symmetrize μ Q) (b k) = θ k • b k := fun k => by
    rw [← hφ, symmetrize_apply_sqrtScale hμ]
    by_cases h1 : lam k = 1
    · obtain ⟨a, ha⟩ := hsimple (b k) (by
            rw [hB.apply_eigenvectorBasis, show hB.eigenvalues rfl k = 1 from h1]; simp [b])
      have hφa : φ k = a • constOne := by
        apply sqrtScale_injective hμ
        rw [hφ, ha]
        apply WithLp.ofLp_injective 2
        funext x
        simp [u, sqrtLaw, sqrtScale, constOne, mul_comm]
      simp only [θ, h1, ↓reduceIte, one_smul]
      rw [hφa, mulVec_smul, learnedKernel_mulVec_one hP hμ1]
    · have hmean : μ ⬝ᵥ φ k = 0 := by
        rw [← inner_sqrtLaw_sqrtScale hμ, hφ]
        exact horth k h1
      simp only [θ, h1, ↓reduceIte]
      rw [learnedKernel_mulVec_eigen (hPφ k) hmean]
      apply WithLp.ofLp_injective 2
      funext x
      simp [sqrtScale]
      ring
  -- the limits of the multipliers
  have hθlim : ∀ k, Tendsto (fun j : ℕ => θ k ^ j) atTop
      (𝓝 (if lam k = 1 then 1 else 0)) := fun k => by
    by_cases h1 : lam k = 1
    · simp [θ, h1]
    · have hlt : lam k < 1 := lt_of_le_of_ne (hspec k).2 h1
      have hηl : η * lam k ≤ 1 := by nlinarith [(hspec k).1]
      have hmem := learnedEigenvalue_mem_Icc hη.le (hspec k).1 hηl t
      simp only [θ, h1, ↓reduceIte]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hmem.1 (lt_of_le_of_lt hmem.2 hlt)
  -- powers in the eigenbasis
  have hpow : ∀ (j : ℕ) (v : EuclideanSpace ℝ X),
      (toEuclideanLin (symmetrize μ Q) ^ j) v = ∑ k, (θ k ^ j * ⟪b k, v⟫_ℝ) • b k := by
    intro j v
    conv_lhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul]
    refine sum_congr rfl fun k _ => ?_
    have hk : (toEuclideanLin (symmetrize μ Q) ^ j) (b k) = θ k ^ j • b k := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hθ, smul_smul, pow_succ]
    rw [hk, smul_smul, mul_comm]
  -- the limit in the eigenbasis is `⟪u, v⟫ u`
  have hlimit : ∀ v : EuclideanSpace ℝ X,
      ∑ k, ((if lam k = 1 then 1 else 0) * ⟪b k, v⟫_ℝ) • b k = ⟪u, v⟫_ℝ • u := by
    intro v
    set L := ∑ k, ((if lam k = 1 then (1 : ℝ) else 0) * ⟪b k, v⟫_ℝ) • b k
    have hmul : ∃ c : ℝ, L = c • u := by
      have hk : ∀ k, ∃ c : ℝ, ((if lam k = 1 then (1 : ℝ) else 0) * ⟪b k, v⟫_ℝ) • b k = c • u :=
        fun k => by
          by_cases h1 : lam k = 1
          · obtain ⟨a, ha⟩ := hsimple (b k) (by
            rw [hB.apply_eigenvectorBasis, show hB.eigenvalues rfl k = 1 from h1]; simp [b])
            exact ⟨⟪b k, v⟫_ℝ * a, by rw [ha, smul_smul]; simp [h1]⟩
          · exact ⟨0, by simp [h1]⟩
      choose c hc using hk
      exact ⟨∑ k, c k, by simp only [L, hc, ← sum_smul]⟩
    obtain ⟨c, hc⟩ := hmul
    have huu : ⟪u, u⟫_ℝ = 1 := by
      rw [hu]
      change ⟪sqrtLaw μ, sqrtScale μ constOne⟫_ℝ = 1
      rw [inner_sqrtLaw_sqrtScale hμ]
      simpa [dotProduct, constOne] using hμ1
    have hinner : ⟪u, v⟫_ℝ = ⟪u, L⟫_ℝ := by
      conv_lhs => rw [← b.sum_repr' v]
      simp only [L, inner_sum, real_inner_smul_right]
      refine sum_congr rfl fun k _ => ?_
      by_cases h1 : lam k = 1
      · simp [h1, b]
      · simp [h1, horth k h1]
    rw [hc, real_inner_smul_right, huu, mul_one] at hinner
    rw [hc, hinner]
  -- assemble
  have hsym : Tendsto (fun j : ℕ => (toEuclideanLin (symmetrize μ Q) ^ j) (sqrtScale μ f))
      atTop (𝓝 (⟪u, sqrtScale μ f⟫_ℝ • u)) := by
    rw [← hlimit]
    simp only [hpow]
    exact tendsto_finsetSum _ fun k _ => ((hθlim k).mul_const _).smul_const _
  rw [tendsto_pi_nhds]
  intro x
  have hcoord := ((PiLp.continuous_apply 2 _ x).tendsto _).comp hsym
  have hx := (Real.sqrt_pos.2 (hμ x)).ne'
  have hdiv := hcoord.div_const (√(μ x))
  have hval : ∀ j : ℕ, ((toEuclideanLin (symmetrize μ Q) ^ j) (sqrtScale μ f)).ofLp x / √(μ x) =
      (Q ^ j *ᵥ f) x := fun j => by
    rw [symmetrize_pow_apply_sqrtScale hμ]
    simp only [sqrtScale]
    field_simp
  have hlimval : (⟪u, sqrtScale μ f⟫_ℝ • u).ofLp x / √(μ x) = μ ⬝ᵥ f := by
    rw [hu, inner_sqrtLaw_sqrtScale hμ]
    simp only [sqrtLaw, sqrtScale, constOne, mul_one, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    field_simp
  rw [hlimval] at hdiv
  exact Tendsto.congr (fun j => hval j) hdiv

end Limit

/-! ### The caveat: the learned kernel can be negative -/

/-- **A lazy reversible chain on three prompts.** Edge weights `W = [[1, 0, 1], [0, 3, 2],
[1, 2, 2]]`, made lazy: `P = (I + D⁻¹W)/2`. Its stationary law is `μ = (1/6, 5/12, 5/12)`. -/
noncomputable def negKernel : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 4, 0, 1 / 4; 0, 4 / 5, 1 / 5; 1 / 10, 1 / 5, 7 / 10]

/-- The stationary law of `negKernel`. -/
noncomputable def negKernelLaw : Fin 3 → ℝ := ![1 / 6, 5 / 12, 5 / 12]

/-- **S6 (a), the caveat.** `negKernel` is stochastic, reversible for a positive law that sums to
one, and positive semidefinite in `L²(μ)`. Yet its learned kernel at `η = 1`, `t = 2` has the
entry `P̂(0, 1) = −1/80`. So the learned kernel is a signed kernel, not always a Markov chain. -/
theorem learnedKernel_neg_entry :
    IsStochastic negKernel ∧ IsReversible negKernelLaw negKernel ∧
      (∀ x, 0 < negKernelLaw x) ∧ ∑ x, negKernelLaw x = 1 ∧
      (∀ v : Fin 3 → ℝ, 0 ≤ ∑ x, negKernelLaw x * v x * (negKernel *ᵥ v) x) ∧
      learnedKernel negKernel negKernelLaw 1 2 0 1 = -1 / 80 := by
  refine ⟨⟨fun x u => ?_, fun x => ?_⟩, fun x y => ?_, fun x => ?_, ?_, fun v => ?_, ?_⟩
  · fin_cases x <;> fin_cases u <;> norm_num [negKernel]
  · fin_cases x <;> norm_num [negKernel, Fin.sum_univ_three]
  · fin_cases x <;> fin_cases y <;> norm_num [negKernel, negKernelLaw]
  · fin_cases x <;> norm_num [negKernelLaw]
  · norm_num [negKernelLaw, Fin.sum_univ_three]
  · simp only [negKernel, negKernelLaw, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
    nlinarith [sq_nonneg (v 0 + v 2), sq_nonneg (v 1 + v 2), sq_nonneg (v 0), sq_nonneg (v 1),
      sq_nonneg (v 2)]
  · simp only [learnedKernel, learnedFilter, sub_self, zero_pow two_ne_zero, zero_smul,
      add_zero]
    simp [negKernel, sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply]
    norm_num

end LeanInterp.SpectralHomogenization
