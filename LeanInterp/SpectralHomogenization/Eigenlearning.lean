import Mathlib

/-!
# Exact finite eigenlearning: a learner has a budget of `n` modes

A kernel learner sees `n` training prompts and fits by kernel ridge regression. Which modes of
the kernel does it learn? We prove target S5 (c) of the spectral design: the exact finite form
of the eigenlearning framework of Simon et al. (2023).

Fix a law `μ` on prompts and a kernel with a **Mercer expansion** `K(x, y) = ∑ₖ λₖ φₖ(x) φₖ(y)`,
whose eigenfunctions `φₖ` are orthonormal for `μ`. Train on prompts `s(1), …, s(n)` with ridge
`δ ≥ 0`. The fitted predictor is `A f = K_{·S} (K_SS + δ I)⁻¹ f|_S`. The **learnability** of mode
`k` is `Lₖ = ⟪φₖ, A φₖ⟫_μ`: the share of `φₖ` the learner reproduces.

* `Lₖ = λₖ ψₖᵀ (K_SS + δ I)⁻¹ ψₖ`, with `ψₖ` the restriction of `φₖ` to the training prompts
  (`eigenlearning_eq`).
* `Lₖ ∈ [0, 1]` (`eigenlearning_mem_Icc`).
* **The budget.** `∑ₖ Lₖ = tr(K_SS (K_SS + δ I)⁻¹) ≤ n` (`sum_eigenlearning_eq_trace`,
  `sum_eigenlearning_le`). The sum is exactly `n` without a ridge (`sum_eigenlearning_eq_card`)
  and strictly less with one (`sum_eigenlearning_lt`).
* With a ridge, `Lₖ ≤ λₖ ‖ψₖ‖² / δ` (`eigenlearning_le_ridge`): small-eigenvalue modes are cut.
* At most `n / τ` modes have `Lₖ ≥ τ` (`card_learned_modes_le`).

So exclusion of modes comes from finite samples and the ridge, not from time. With `n` samples
the learner spends a total learnability of at most `n`.

## Main declarations

* `MercerKernel`, `MercerKernel.kernel`, `MercerKernel.gram`, `MercerKernel.predict`,
  `MercerKernel.eigenlearning`.
* `eigenlearning_eq`, `eigenlearning_mem_Icc`, `sum_eigenlearning_eq_trace`,
  `sum_eigenlearning_le`, `sum_eigenlearning_eq_card`, `sum_eigenlearning_lt`,
  `eigenlearning_le_ridge`, `card_learned_modes_le`.
* `twoPointKernel`, `twoPointKernel_eigenlearning`: a sanity instance.
-/

namespace LeanInterp.SpectralHomogenization

open Matrix Finset

/-- **A kernel with a Mercer expansion** on a finite set of prompts `X`. It has a weight `μ` on
prompts, eigenvalues `λₖ` and eigenfunctions `φₖ` that are orthonormal for `μ`. The kernel is
`K(x, y) = ∑ₖ λₖ φₖ(x) φₖ(y)`. -/
structure MercerKernel (X K : Type*) [Fintype X] [DecidableEq K] where
  /-- The weight `μ(x)` of each prompt. -/
  weight : X → ℝ
  /-- The eigenvalue `λₖ` of mode `k`. -/
  eigval : K → ℝ
  /-- The eigenfunction `φₖ` of mode `k`. -/
  eigfun : K → X → ℝ
  /-- The eigenfunctions are orthonormal for `μ`: `∑ₓ μ(x) φⱼ(x) φₖ(x) = [j = k]`. -/
  orthonormal : ∀ j k, ∑ x, weight x * eigfun j x * eigfun k x = if j = k then 1 else 0

namespace MercerKernel

variable {X K S : Type*} [Fintype X] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
  (E : MercerKernel X K)

/-- The kernel `K(x, y) = ∑ₖ λₖ φₖ(x) φₖ(y)`. -/
def kernel (x y : X) : ℝ := ∑ k, E.eigval k * E.eigfun k x * E.eigfun k y

/-- The training Gram matrix with ridge, `K_SS + δ I`, on the training prompts `s`. -/
def gram (s : S → X) (δ : ℝ) : Matrix S S ℝ :=
  of (fun a b => E.kernel (s a) (s b)) + δ • 1

/-- **The fitted predictor** of kernel ridge regression: `(A f)(x) = K_{xS} (K_SS + δ I)⁻¹ f|_S`.
It sees the target `f` only on the training prompts. -/
noncomputable def predict (s : S → X) (δ : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ a, E.kernel x (s a) * ((E.gram s δ)⁻¹ *ᵥ (f ∘ s)) a

/-- **The learnability** `Lₖ = ⟪φₖ, A φₖ⟫_μ` of mode `k`: how much of the mode the learner
reproduces from its training prompts. -/
noncomputable def eigenlearning (s : S → X) (δ : ℝ) (k : K) : ℝ :=
  ∑ x, E.weight x * E.eigfun k x * E.predict s δ (E.eigfun k) x

/-- The restriction `ψₖ = φₖ ∘ s` of mode `k` to the training prompts. -/
def restrict (s : S → X) (k : K) : S → ℝ := E.eigfun k ∘ s

/-- Projecting the kernel on a mode: `∑ₓ μ(x) φₖ(x) K(x, y) = λₖ φₖ(y)`. -/
theorem sum_weight_eigfun_kernel (k : K) (y : X) :
    ∑ x, E.weight x * E.eigfun k x * E.kernel x y = E.eigval k * E.eigfun k y := by
  simp only [kernel, mul_sum]
  rw [sum_comm]
  have h : ∀ j, ∑ x, E.weight x * E.eigfun k x * (E.eigval j * E.eigfun j x * E.eigfun j y) =
      E.eigval j * E.eigfun j y * (if k = j then 1 else 0) := fun j => by
    rw [← E.orthonormal k j, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  simp only [h, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

omit [Fintype X] [DecidableEq K] [DecidableEq S] in
/-- The quadratic form of a sum of rank-one modes: for `G = ∑ₖ λₖ ψₖ ψₖᵀ`,
`wᵀ G w = ∑ₖ λₖ (ψₖ ⬝ w)²`. -/
theorem quadratic_sum_modes (l : K → ℝ) (ψ : K → S → ℝ) (w : S → ℝ) :
    w ⬝ᵥ (of (fun a b => ∑ k, l k * ψ k a * ψ k b) *ᵥ w) = ∑ k, l k * (ψ k ⬝ᵥ w) ^ 2 := by
  simp only [dotProduct, mulVec, of_apply, sq, mul_sum, sum_mul]
  have h : ∀ a, ∑ b, ∑ k, w a * (l k * ψ k a * ψ k b * w b) =
      ∑ k, ∑ b, w a * (l k * ψ k a * ψ k b * w b) := fun a => Finset.sum_comm
  rw [sum_congr rfl fun a _ => h a, Finset.sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [Fintype X] [DecidableEq K] [DecidableEq S] in
/-- The trace against a sum of rank-one modes: `tr(M ∑ₖ λₖ ψₖ ψₖᵀ) = ∑ₖ λₖ ψₖᵀ M ψₖ`. -/
theorem trace_mul_sum_modes (l : K → ℝ) (ψ : K → S → ℝ) (M : Matrix S S ℝ) :
    trace (M * of (fun a b => ∑ k, l k * ψ k a * ψ k b)) = ∑ k, l k * (ψ k ⬝ᵥ (M *ᵥ ψ k)) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, of_apply, dotProduct, mulVec, mul_sum]
  symm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => by ring

omit [Fintype S] [DecidableEq S] in
/-- The training kernel matrix `K_SS` is the sum of its modes `∑ₖ λₖ ψₖ ψₖᵀ`. -/
theorem kernelMatrix_eq (s : S → X) :
    of (fun a b => E.kernel (s a) (s b)) =
      of (fun a b => ∑ k, E.eigval k * E.restrict s k a * E.restrict s k b) := rfl

/-- **S5 (c), the learnability formula.** `Lₖ = λₖ ψₖᵀ (K_SS + δ I)⁻¹ ψₖ`. -/
theorem eigenlearning_eq (s : S → X) (δ : ℝ) (k : K) :
    E.eigenlearning s δ k =
      E.eigval k * (E.restrict s k ⬝ᵥ ((E.gram s δ)⁻¹ *ᵥ E.restrict s k)) := by
  simp only [eigenlearning, predict, mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, sum_weight_eigfun_kernel, dotProduct, mul_sum, restrict,
    Function.comp]

/-- The Gram matrix is the sum of its modes plus the ridge:
`wᵀ (K_SS + δ I) w = ∑ₖ λₖ (ψₖ ⬝ w)² + δ ‖w‖²`. -/
theorem quadratic_gram (s : S → X) (δ : ℝ) (w : S → ℝ) :
    w ⬝ᵥ (E.gram s δ *ᵥ w) =
      ∑ k, E.eigval k * (E.restrict s k ⬝ᵥ w) ^ 2 + δ * (w ⬝ᵥ w) := by
  simp only [gram, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, kernelMatrix_eq, quadratic_sum_modes]

variable {E}

omit [DecidableEq S] in
/-- If `M w = v`, then `v ⬝ w = wᵀ M w`. -/
theorem dotProduct_eq_quadratic {M : Matrix S S ℝ} {v w : S → ℝ} (h : M *ᵥ w = v) :
    v ⬝ᵥ w = w ⬝ᵥ (M *ᵥ w) := by
  rw [← h, dotProduct_comm]

/-- The quadratic form of the Gram matrix is nonnegative for nonnegative eigenvalues and ridge. -/
theorem quadratic_gram_nonneg (hev : ∀ k, 0 ≤ E.eigval k) (s : S → X) {δ : ℝ} (hδ : 0 ≤ δ)
    (w : S → ℝ) : 0 ≤ w ⬝ᵥ (E.gram s δ *ᵥ w) := by
  rw [E.quadratic_gram]
  exact add_nonneg (sum_nonneg fun k _ => mul_nonneg (hev k) (sq_nonneg _))
    (mul_nonneg hδ (by simpa [dotProduct, ← sq] using sum_nonneg fun a _ => sq_nonneg (w a)))

/-- **S5 (c), learnabilities lie in `[0, 1]`.** For nonnegative eigenvalues, a nonnegative ridge
and an invertible Gram matrix, `0 ≤ Lₖ ≤ 1`. Write `w = (K_SS + δ I)⁻¹ ψₖ` and `q = ψₖ ⬝ w`. Then
`q = wᵀ (K_SS + δ I) w ≥ λₖ (ψₖ ⬝ w)² = λₖ q²`, so `λₖ q ≤ 1`. -/
theorem eigenlearning_mem_Icc (hev : ∀ k, 0 ≤ E.eigval k) (s : S → X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdet : IsUnit (E.gram s δ).det) (k : K) : E.eigenlearning s δ k ∈ Set.Icc (0 : ℝ) 1 := by
  set M := E.gram s δ
  set ψ := E.restrict s k
  set w := M⁻¹ *ᵥ ψ
  have hw : M *ᵥ w = ψ := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hq : ψ ⬝ᵥ w = w ⬝ᵥ (M *ᵥ w) := dotProduct_eq_quadratic hw
  have hge : E.eigval k * (ψ ⬝ᵥ w) ^ 2 ≤ ψ ⬝ᵥ w := by
    have hform := hq.trans (E.quadratic_gram s δ w)
    have hterm : E.eigval k * (E.restrict s k ⬝ᵥ w) ^ 2 ≤
        ∑ j, E.eigval j * (E.restrict s j ⬝ᵥ w) ^ 2 :=
      single_le_sum (f := fun j => E.eigval j * (E.restrict s j ⬝ᵥ w) ^ 2)
        (fun j _ => mul_nonneg (hev j) (sq_nonneg _)) (mem_univ k)
    have hw2 : 0 ≤ δ * (w ⬝ᵥ w) :=
      mul_nonneg hδ (by simpa [dotProduct, ← sq] using sum_nonneg fun a _ => sq_nonneg (w a))
    linarith
  have hq0 : 0 ≤ ψ ⬝ᵥ w := by rw [hq]; exact quadratic_gram_nonneg hev s hδ w
  rw [eigenlearning_eq]
  refine ⟨mul_nonneg (hev k) hq0, ?_⟩
  rcases hq0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact zero_le_one
  · have : E.eigval k * (ψ ⬝ᵥ w) * (ψ ⬝ᵥ w) ≤ 1 * (ψ ⬝ᵥ w) := by nlinarith
    exact le_of_mul_le_mul_right this hpos

/-- **S5 (c), the sum is a trace.** `∑ₖ Lₖ = tr((K_SS + δ I)⁻¹ K_SS)`. -/
theorem sum_eigenlearning_eq_trace (s : S → X) (δ : ℝ) :
    ∑ k, E.eigenlearning s δ k =
      trace ((E.gram s δ)⁻¹ * of (fun a b => E.kernel (s a) (s b))) := by
  rw [kernelMatrix_eq, trace_mul_sum_modes]
  simp only [eigenlearning_eq]

/-- The trace of `(K_SS + δ I)⁻¹ K_SS` is `n − δ tr((K_SS + δ I)⁻¹)`. -/
theorem trace_inv_mul_kernel (s : S → X) (δ : ℝ) (hdet : IsUnit (E.gram s δ).det) :
    trace ((E.gram s δ)⁻¹ * of (fun a b => E.kernel (s a) (s b))) =
      Fintype.card S - δ * trace (E.gram s δ)⁻¹ := by
  have hK : of (fun a b => E.kernel (s a) (s b)) = E.gram s δ - δ • 1 := by
    simp only [gram, add_sub_cancel_right]
  rw [hK, Matrix.mul_sub, nonsing_inv_mul _ hdet, trace_sub, Matrix.mul_smul, mul_one,
    trace_smul, trace_one, smul_eq_mul]

/-- The diagonal entries of the inverse Gram matrix are nonnegative, and positive with a ridge. -/
theorem inv_gram_diag (hev : ∀ k, 0 ≤ E.eigval k) (s : S → X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdet : IsUnit (E.gram s δ).det) (a : S) :
    0 ≤ (E.gram s δ)⁻¹ a a ∧ (0 < δ → 0 < (E.gram s δ)⁻¹ a a) := by
  set M := E.gram s δ
  set e : S → ℝ := Pi.single a 1
  set w := M⁻¹ *ᵥ e
  have hw : M *ᵥ w = e := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hentry : M⁻¹ a a = e ⬝ᵥ w := by
    simp [e, w]
  have hq : e ⬝ᵥ w = w ⬝ᵥ (M *ᵥ w) := dotProduct_eq_quadratic hw
  refine ⟨by rw [hentry, hq]; exact quadratic_gram_nonneg hev s hδ w, fun hδpos => ?_⟩
  have hwne : w ≠ 0 := by
    intro h0
    have := congrFun hw a
    simp [h0, e] at this
  have hww : 0 < w ⬝ᵥ w := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hwne
    have : 0 < w b ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hb))
    calc 0 < w b ^ 2 := this
      _ ≤ ∑ c, w c ^ 2 := single_le_sum (f := fun c => w c ^ 2) (fun c _ => sq_nonneg _)
          (mem_univ b)
      _ = w ⬝ᵥ w := by simp [dotProduct, sq]
  rw [hentry, hq, E.quadratic_gram]
  have hsum : 0 ≤ ∑ k, E.eigval k * (E.restrict s k ⬝ᵥ w) ^ 2 :=
    sum_nonneg fun k _ => mul_nonneg (hev k) (sq_nonneg _)
  nlinarith

/-- **S5 (c), the budget.** `∑ₖ Lₖ ≤ n`: with `n` training prompts the learner spends a total
learnability of at most `n`. -/
theorem sum_eigenlearning_le (hev : ∀ k, 0 ≤ E.eigval k) (s : S → X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdet : IsUnit (E.gram s δ).det) :
    ∑ k, E.eigenlearning s δ k ≤ Fintype.card S := by
  rw [sum_eigenlearning_eq_trace, trace_inv_mul_kernel s δ hdet]
  have htr : 0 ≤ trace (E.gram s δ)⁻¹ :=
    sum_nonneg fun a _ => (inv_gram_diag hev s hδ hdet a).1
  nlinarith

/-- **S5 (c), without a ridge the budget is spent exactly.** At `δ = 0`, `∑ₖ Lₖ = n`. -/
theorem sum_eigenlearning_eq_card (s : S → X) (hdet : IsUnit (E.gram s 0).det) :
    ∑ k, E.eigenlearning s 0 k = Fintype.card S := by
  rw [sum_eigenlearning_eq_trace, trace_inv_mul_kernel s 0 hdet, zero_mul, sub_zero]

/-- **S5 (c), a ridge leaves budget unspent.** With `δ > 0` and at least one training prompt,
`∑ₖ Lₖ < n`. -/
theorem sum_eigenlearning_lt (hev : ∀ k, 0 ≤ E.eigval k) (s : S → X) {δ : ℝ} (hδ : 0 < δ)
    (hdet : IsUnit (E.gram s δ).det) [Nonempty S] :
    ∑ k, E.eigenlearning s δ k < Fintype.card S := by
  rw [sum_eigenlearning_eq_trace, trace_inv_mul_kernel s δ hdet]
  obtain ⟨a⟩ := ‹Nonempty S›
  have htr : 0 < trace (E.gram s δ)⁻¹ :=
    sum_pos' (fun b _ => (inv_gram_diag hev s hδ.le hdet b).1)
      ⟨a, mem_univ a, (inv_gram_diag hev s hδ.le hdet a).2 hδ⟩
  nlinarith

/-- **S5 (c), the ridge cuts small modes.** With `δ > 0`, `Lₖ ≤ λₖ ‖ψₖ‖² / δ`. A mode whose
eigenvalue is small next to the ridge is barely learned. -/
theorem eigenlearning_le_ridge (hev : ∀ k, 0 ≤ E.eigval k) (s : S → X) {δ : ℝ} (hδ : 0 < δ)
    (hdet : IsUnit (E.gram s δ).det) (k : K) :
    E.eigenlearning s δ k ≤ E.eigval k * (E.restrict s k ⬝ᵥ E.restrict s k) / δ := by
  set M := E.gram s δ
  set ψ := E.restrict s k
  set w := M⁻¹ *ᵥ ψ
  have hw : M *ᵥ w = ψ := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hq : ψ ⬝ᵥ w = w ⬝ᵥ (M *ᵥ w) := dotProduct_eq_quadratic hw
  have hself : ∀ v : S → ℝ, 0 ≤ v ⬝ᵥ v := fun v => by
    simpa [dotProduct, ← sq] using sum_nonneg fun a _ => sq_nonneg (v a)
  have hridge : δ * (w ⬝ᵥ w) ≤ ψ ⬝ᵥ w := by
    rw [hq, E.quadratic_gram]
    have : 0 ≤ ∑ j, E.eigval j * (E.restrict s j ⬝ᵥ w) ^ 2 :=
      sum_nonneg fun j _ => mul_nonneg (hev j) (sq_nonneg _)
    linarith
  have hcs : (ψ ⬝ᵥ w) ^ 2 ≤ (ψ ⬝ᵥ ψ) * (w ⬝ᵥ w) := by
    simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ ψ w
  have hq0 : 0 ≤ ψ ⬝ᵥ w := by rw [hq]; exact quadratic_gram_nonneg hev s hδ.le w
  have hbound : ψ ⬝ᵥ w ≤ (ψ ⬝ᵥ ψ) / δ := by
    rw [le_div_iff₀ hδ]
    rcases hq0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact hself ψ
    · have h1 : (ψ ⬝ᵥ w) * (δ * (ψ ⬝ᵥ w)) ≤ (ψ ⬝ᵥ ψ) * (δ * (w ⬝ᵥ w)) := by
        nlinarith [hself ψ]
      nlinarith [hself ψ]
  rw [eigenlearning_eq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hbound (hev k)

/-- **S5 (c), few modes are well learned.** For `τ > 0`, at most `n / τ` modes have
learnability at least `τ`. -/
theorem card_learned_modes_le (hev : ∀ k, 0 ≤ E.eigval k) (s : S → X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdet : IsUnit (E.gram s δ).det) {τ : ℝ} (hτ : 0 < τ) :
    ((univ.filter fun k => τ ≤ E.eigenlearning s δ k).card : ℝ) ≤ Fintype.card S / τ := by
  rw [le_div_iff₀ hτ]
  have hL0 : ∀ k, 0 ≤ E.eigenlearning s δ k := fun k =>
    (eigenlearning_mem_Icc hev s hδ hdet k).1
  calc ((univ.filter fun k => τ ≤ E.eigenlearning s δ k).card : ℝ) * τ
      = ∑ _k ∈ univ.filter fun k => τ ≤ E.eigenlearning s δ k, τ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ univ.filter fun k => τ ≤ E.eigenlearning s δ k, E.eigenlearning s δ k :=
        sum_le_sum fun k hk => (mem_filter.1 hk).2
    _ ≤ ∑ k, E.eigenlearning s δ k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hL0 k
    _ ≤ Fintype.card S := sum_eigenlearning_le hev s hδ hdet

end MercerKernel

/-! ### Sanity instance -/

/-- **Sanity: two prompts, two modes.** Prompts `0` and `1` have weight `1/2` each. The modes are
the constant `φ₀ = (1, 1)` with `λ₀ = 1` and the contrast `φ₁ = (1, −1)` with `λ₁ = 1/2`. -/
noncomputable def twoPointKernel : MercerKernel (Fin 2) (Fin 2) where
  weight := fun _ => 1 / 2
  eigval := ![1, 1 / 2]
  eigfun := ![![1, 1], ![1, -1]]
  orthonormal := by
    intro j k
    fin_cases j <;> fin_cases k <;> norm_num [Fin.sum_univ_two]

/-- **Sanity: one training prompt with ridge `1/2`.** Training on prompt `0` alone gives the Gram
matrix `K(0, 0) + 1/2 = 2`. The learnabilities are `L₀ = 1/2` and `L₁ = 1/4`. They lie in
`(0, 1)`, and their sum `3/4` is below the budget `n = 1`. All hypotheses of
`sum_eigenlearning_lt` hold. -/
theorem twoPointKernel_eigenlearning :
    twoPointKernel.eigenlearning (fun _ : Fin 1 => 0) (1 / 2) 0 = 1 / 2 ∧
      twoPointKernel.eigenlearning (fun _ : Fin 1 => 0) (1 / 2) 1 = 1 / 4 := by
  have hgram : twoPointKernel.gram (fun _ : Fin 1 => 0) (1 / 2) = !![2] := by
    ext a b
    fin_cases a; fin_cases b
    norm_num [MercerKernel.gram, MercerKernel.kernel, twoPointKernel, Fin.sum_univ_two]
  have hinv : (!![2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext a b
    fin_cases a; fin_cases b
    norm_num
  constructor <;>
  · rw [MercerKernel.eigenlearning_eq, hgram, hinv]
    norm_num [MercerKernel.restrict, twoPointKernel, dotProduct, mulVec]

end LeanInterp.SpectralHomogenization
