import LeanInterp.SpectralHomogenization.Malecot
import LeanInterp.SpectralHomogenization.EffectiveSize

/-!
# The exchangeable filter: an exact two-by-two reduction

An **exchangeable filter** keeps a share `a` of each prompt's law and spreads the rest evenly over
all `d` prompts: `S = a I + (1 − a) J / d`, with `J` the all-ones matrix. It treats every prompt
alike, so the uniform weights are stationary.

For this filter the Malécot recursion closes on two numbers. **Within** is the average
diversity at single prompts, `(1/d) ∑ₓ H(x, x)`. **Between** is pooled minus within, where
**pooled** is `(1/d²) ∑ₓ ∑ₓ' H(x, x')`. The design's target S4(f) says that one round maps
`(within, between)` by the exact matrix

  `[[1 − (a² + (1 − a²)/d)/M, 1 − a²], [a² (1 − 1/d)/M, a²]]`.

At `a = 0` (complete mixing) the top eigenvalue is `1 − 1/(dM)`: one pool of `dM` samples. At
`a = 1` (no mixing) it is `1`: between never decays, and local conventions persist.

## Main declarations

* `exchangeableFilter`, `matrixWithin`, `matrixPooled`, `matrixBetween`.
* `exchangeable_within_between_matrix`: the exact two-by-two step on any matrix (S4(f)).
* `exchangeable_chain_within_between`: the same step for the chain's expected within and between
  Gini-Simpson indices (S4(f)).
* `exchangeableMatrix_zero_eigen`, `exchangeableMatrix_one_eigen`: the two extreme spectra.
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {X : Type*} [Fintype X] [DecidableEq X] {n M : ℕ}

/-- **The exchangeable filter** `S(x, u) = a [x = u] + (1 − a)/d`, with `d` prompts. -/
noncomputable def exchangeableFilter (X : Type*) [Fintype X] [DecidableEq X] (a : ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun x u => a * (if x = u then 1 else 0) + (1 - a) / Fintype.card X

/-- **Within, read off a matrix**: the average diagonal entry `(1/d) ∑ₓ H(x, x)`. -/
noncomputable def matrixWithin (H : Matrix X X ℝ) : ℝ :=
  (∑ x, H x x) / Fintype.card X

/-- **Pooled, read off a matrix**: the average entry `(1/d²) ∑ₓ ∑ₓ' H(x, x')`. -/
noncomputable def matrixPooled (H : Matrix X X ℝ) : ℝ :=
  (∑ x, ∑ x', H x x') / (Fintype.card X : ℝ) ^ 2

/-- **Between, read off a matrix**: pooled minus within. -/
noncomputable def matrixBetween (H : Matrix X X ℝ) : ℝ :=
  matrixPooled H - matrixWithin H

section Filter

variable [Nonempty X] (a : ℝ)

/-- Each column of the exchangeable filter adds up to `1`. -/
theorem exchangeableFilter_colsum (u : X) : ∑ x, exchangeableFilter X a x u = 1 := by
  have hd : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [exchangeableFilter, Matrix.of_apply, sum_add_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Each row of the exchangeable filter adds up to `1`. -/
theorem exchangeableFilter_rowsum (x : X) : ∑ u, exchangeableFilter X a x u = 1 := by
  have hd : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [exchangeableFilter, Matrix.of_apply, sum_add_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **The Gram entries of the exchangeable filter**:
`∑ₓ S(x, u) S(x, v) = a² [u = v] + (1 − a²)/d`. -/
theorem exchangeableFilter_gram (u v : X) :
    ∑ x, exchangeableFilter X a x u * exchangeableFilter X a x v =
      a ^ 2 * (if u = v then 1 else 0) + (1 - a ^ 2) / Fintype.card X := by
  have hd : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set b : ℝ := (1 - a) / Fintype.card X
  have hpt : ∀ x, exchangeableFilter X a x u * exchangeableFilter X a x v =
      a ^ 2 * (if x = u then (if u = v then 1 else 0) else 0) +
        a * b * (if x = u then 1 else 0) + a * b * (if x = v then 1 else 0) + b ^ 2 := fun x => by
    simp only [exchangeableFilter, Matrix.of_apply, b]
    by_cases hxu : x = u <;> by_cases hxv : x = v <;> by_cases huv : u = v <;>
      simp_all <;> ring
  simp only [hpt, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte, sum_const,
    card_univ, nsmul_eq_mul, b]
  field_simp
  ring

/-- The exchangeable filter is row-stochastic when `0 ≤ a ≤ 1`. -/
theorem exchangeableFilter_rowStochastic (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    exchangeableFilter X a ∈ Matrix.rowStochastic ℝ X := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x u => ?_, exchangeableFilter_rowsum a⟩
  simp only [exchangeableFilter, Matrix.of_apply]
  have : 0 ≤ (1 - a) / Fintype.card X := div_nonneg (by linarith) (Nat.cast_nonneg _)
  split_ifs <;> nlinarith

/-- The uniform weights are stationary for the exchangeable filter. -/
theorem exchangeableFilter_stationary :
    Matrix.vecMul (uniformVector X) (exchangeableFilter X a) = uniformVector X := by
  funext u
  simp only [Matrix.vecMul, dotProduct, uniformVector, ← mul_sum, exchangeableFilter_colsum,
    mul_one]

end Filter

/-! ### The exact two-by-two step -/

/-- **The trace of one Malécot step under the exchangeable filter.** With
`A(u, v) = H(u, v) − [u = v] H(u, u)/M`, it is `a² ∑ᵤ A(u, u) + ((1 − a²)/d) ∑ᵤ ∑ᵥ A(u, v)`. -/
theorem exchangeable_malecot_trace [Nonempty X] (a : ℝ) (H : Matrix X X ℝ) :
    ∑ x, malecotOp (exchangeableFilter X a) M H x x =
      a ^ 2 * (1 - 1 / M) * ∑ u, H u u +
        (1 - a ^ 2) / Fintype.card X * (∑ u, ∑ v, H u v - (∑ u, H u u) / M) := by
  have hpt : ∀ u v, (a ^ 2 * (if u = v then 1 else 0) + (1 - a ^ 2) / Fintype.card X) *
      (H u v - if u = v then H u u / M else 0) =
        (if u = v then a ^ 2 * (H u u - H u u / M) else 0) +
          (1 - a ^ 2) / Fintype.card X * (H u v - if u = v then H u u / M else 0) :=
      fun u v => by
    split_ifs with huv
    · subst huv
      ring
    · ring
  simp only [malecotOp_apply]
  rw [← sum_sum_sum_comm]
  simp only [← sum_mul]
  simp only [exchangeableFilter_gram]
  simp only [hpt, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum, sum_sub_distrib,
    ← sum_div]
  ring

/-- **The total of one Malécot step under the exchangeable filter**: the columns add up to `1`,
so the total is `∑ᵤ ∑ᵥ H(u, v) − (1/M) ∑ᵤ H(u, u)`. -/
theorem exchangeable_malecot_total [Nonempty X] (a : ℝ) (H : Matrix X X ℝ) :
    ∑ x, ∑ x', malecotOp (exchangeableFilter X a) M H x x' =
      ∑ u, ∑ v, H u v - (∑ u, H u u) / M := by
  simp only [malecotOp_apply]
  rw [sum_congr rfl fun x _ => (sum_sum_sum_comm _).symm, ← sum_sum_sum_comm]
  simp only [← sum_mul, ← mul_sum, exchangeableFilter_colsum, mul_one, one_mul]
  simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← sum_div]

/-- **The exact two-by-two step** (S4(f)). For the exchangeable filter, one Malécot step maps
`(within, between)` of any matrix by
`[[1 − (a² + (1 − a²)/d)/M, 1 − a²], [a² (1 − 1/d)/M, a²]]`. -/
theorem exchangeable_within_between_matrix [Nonempty X] (hM : 0 < M) (a : ℝ)
    (H : Matrix X X ℝ) :
    matrixWithin (malecotOp (exchangeableFilter X a) M H) =
        (1 - (a ^ 2 + (1 - a ^ 2) / Fintype.card X) / M) * matrixWithin H +
          (1 - a ^ 2) * matrixBetween H ∧
      matrixBetween (malecotOp (exchangeableFilter X a) M H) =
        a ^ 2 * (1 - 1 / Fintype.card X) / M * matrixWithin H + a ^ 2 * matrixBetween H := by
  have hd : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have htrace := exchangeable_malecot_trace (M := M) a H
  have htotal := exchangeable_malecot_total (M := M) a H
  simp only [matrixBetween, matrixPooled, matrixWithin, htrace, htotal]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-! ### The chain's expected within and between -/

/-- **The within Gini-Simpson index** of a prompt state with uniform weights:
`(1/d) ∑ₓ GS(p(x))`. Under the name axes it is `n` times within. -/
noncomputable def withinGiniSimpson (q : X → Fin n → ℝ) : ℝ :=
  (∑ x, giniSimpson (q x)) / Fintype.card X

/-- **The two-by-two step for the chain** (S4(f)). Run the chain with the exchangeable filter,
`0 ≤ a ≤ 1`, and uniform weights. Let `W_t` be the expected within Gini-Simpson index and `P_t`
the expected pooled one, so `B_t = P_t − W_t` is the expected between term. Then
`W_{t+1} = (1 − (a² + (1 − a²)/d)/M) W_t + (1 − a²) B_t` and
`B_{t+1} = a² (1 − 1/d)/M W_t + a² B_t`. -/
theorem exchangeable_chain_within_between [Nonempty X] (hM : 0 < M) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) {p : X → Fin n → ℝ} (hp : IsPromptState p) (t : ℕ) :
    let W : ℕ → ℝ := fun k =>
      promptExpect (exchangeableFilter X a) M k withinGiniSimpson p
    let P : ℕ → ℝ := fun k =>
      promptExpect (exchangeableFilter X a) M k
        (fun q => giniSimpson (pooledProfile (uniformVector X) q)) p
    W (t + 1) = (1 - (a ^ 2 + (1 - a ^ 2) / Fintype.card X) / M) * W t +
        (1 - a ^ 2) * (P t - W t) ∧
      P (t + 1) - W (t + 1) = a ^ 2 * (1 - 1 / Fintype.card X) / M * W t +
        a ^ 2 * (P t - W t) := by
  intro W P
  have hS := exchangeableFilter_rowStochastic (X := X) a ha0 ha1
  have hπ1 : ∑ x, uniformVector X x = 1 := uniformVector_isProbabilityVector.2
  set L := malecotOp (exchangeableFilter X a) M
  have hW : ∀ k, W k = matrixWithin ((L ^ k) (disagreement p)) := fun k => by
    have hfun : (withinGiniSimpson : (X → Fin n → ℝ) → ℝ) =
        ((Fintype.card X : ℝ)⁻¹) • ∑ x, fun q : X → Fin n → ℝ => giniSimpson (q x) := by
      funext q
      simp only [withinGiniSimpson, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      ring
    simp only [W, hfun, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      promptExpect_giniSimpson_prompt hS hM k hp, matrixWithin, L]
    ring
  have hP : ∀ k, P k = matrixPooled ((L ^ k) (disagreement p)) := fun k => by
    simp only [P, promptExpect_pooledGiniSimpson hS hM hπ1 k hp, matrixPooled, uniformVector,
      L]
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun x' _ => by ring
  have hstep : (L ^ (t + 1)) (disagreement p) = L ((L ^ t) (disagreement p)) := by
    rw [pow_succ', mul_apply_eq_comp]
  obtain ⟨h1, h2⟩ := exchangeable_within_between_matrix hM a ((L ^ t) (disagreement p))
  simp only [matrixBetween] at h1 h2
  rw [hW, hW, hP, hP, hstep]
  exact ⟨h1, h2⟩

/-! ### The two extreme spectra -/

/-- **The two-by-two matrix of the exchangeable filter**, with `d` prompts, `M` samples and
retention `a`. -/
noncomputable def exchangeableMatrix (d M a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - (a ^ 2 + (1 - a ^ 2) / d) / M, 1 - a ^ 2; a ^ 2 * (1 - 1 / d) / M, a ^ 2]

/-- **Complete mixing, `a = 0`**: the eigenvalues are `1 − 1/(dM)`, on within, and `0`. The
top one is the rate of one pool of `dM` samples. -/
theorem exchangeableMatrix_zero_eigen (d M : ℝ) :
    (exchangeableMatrix d M 0).mulVec ![1, 0] = (1 - 1 / (d * M)) • ![1, 0] ∧
      (exchangeableMatrix d M 0).mulVec ![1, -(1 - 1 / (d * M))] = 0 := by
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [exchangeableMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **No mixing, `a = 1`**: the eigenvalues are `1`, on between, and `1 − 1/M`, the rate of
refitting at one prompt. Between never decays. -/
theorem exchangeableMatrix_one_eigen (d M : ℝ) :
    (exchangeableMatrix d M 1).mulVec ![0, 1] = (1 : ℝ) • ![0, 1] ∧
      (exchangeableMatrix d M 1).mulVec ![1, -(1 - 1 / d)] =
        (1 - 1 / M) • ![1, -(1 - 1 / d)] := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [exchangeableMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i
    · simp [exchangeableMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [exchangeableMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

end LeanInterp.SpectralHomogenization
