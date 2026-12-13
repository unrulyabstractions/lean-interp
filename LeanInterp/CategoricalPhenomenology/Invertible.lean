import LeanInterp.CategoricalPhenomenology.QNetwork

/-!
# Invertible kernels (Prentner, Section 2.2)

Section 2.2 says that among the `n ^ n` deterministic kernels on `n` states "exactly `n!` are
invertible, corresponding to the permutations". We prove both halves. The matrix of a kernel is
invertible over any nontrivial commutative ring exactly when the kernel is a bijection. A kernel
that sends two states to the same state has two equal columns, so its determinant is `0`.

The paper's example on three states swaps `x₀` and `x₁` and fixes `x₂`. It writes this kernel as
`not ⊗ 1`. A Kronecker product of the `2 × 2` matrix of `not` with any `1 × 1` or `2 × 2` matrix
is `2 × 2` or `4 × 4`, never `3 × 3`. The kernel is the block sum `not ⊕ 1`
(`swap01_eq_blockSum`).

## Main declarations

* `isUnit_kernelMatrix_iff`: the matrix of `f` is invertible iff `f` is bijective.
* `twoState_invertibility`: `not` is invertible and `0` is not.
* `card_bijective`: there are `n!` bijective kernels on `n` states.
* `swap01`, `swap01_cycleType`: the example of Section 2.2, one `2`-cycle and one fixed point.
* `swap01_eq_blockSum`, `kronecker_not_card`: `not ⊕ 1` is the example, `not ⊗ 1` is not.
-/

namespace LeanInterp.CategoricalPhenomenology

open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A kernel that sends two different states to one state has a singular matrix: the two
columns are equal, so the determinant is `0`. -/
theorem det_kernelMatrix_eq_zero {R : Type*} [CommRing R] {f : X → X}
    (hf : ¬ Function.Injective f) : (kernelMatrix R f).det = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    simpa [Function.Injective, not_forall, exists_prop] using hf
  exact det_zero_of_column_eq hne fun i => by simp [kernelMatrix, hab]

/-- **Invertible kernels are the permutations** (Section 2.2). Over a nontrivial commutative
ring, the matrix of a deterministic kernel is invertible exactly when the kernel is a
bijection. -/
theorem isUnit_kernelMatrix_iff {R : Type*} [CommRing R] [Nontrivial R] (f : X → X) :
    IsUnit (kernelMatrix R f) ↔ Function.Bijective f := by
  constructor
  · intro hu
    rw [← Finite.injective_iff_bijective]
    by_contra hf
    rw [isUnit_iff_isUnit_det, det_kernelMatrix_eq_zero hf] at hu
    exact not_isUnit_zero hu
  · intro hf
    let σ := Equiv.ofBijective f hf
    have hleft : kernelMatrix R σ.symm * kernelMatrix R f = 1 := by
      rw [← kernelMatrix_comp, ← kernelMatrix_id R]
      congr 1
      funext x
      exact σ.symm_apply_apply x
    have hright : kernelMatrix R f * kernelMatrix R σ.symm = 1 := by
      rw [← kernelMatrix_comp, ← kernelMatrix_id R]
      congr 1
      funext x
      exact σ.apply_symm_apply x
    exact ⟨⟨_, _, hright, hleft⟩, rfl⟩

/-- The hypotheses of both directions hold on two states: the matrix of `not` is invertible over
`ℝ`, and the kernel `0` sends both states to `x₀`, so its matrix has determinant `0`. -/
theorem twoState_invertibility :
    IsUnit (kernelMatrix ℝ notKernel) ∧ (kernelMatrix ℝ zeroKernel).det = 0 := by
  refine ⟨(isUnit_kernelMatrix_iff notKernel).mpr ?_, det_kernelMatrix_eq_zero ?_⟩
  · decide
  · intro h
    exact absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide)

omit [DecidableEq X] in
/-- Bijective kernels correspond to permutations. -/
noncomputable def bijectiveEquivPerm : {f : X → X // Function.Bijective f} ≃ Equiv.Perm X where
  toFun f := Equiv.ofBijective f.val f.property
  invFun σ := ⟨σ, σ.bijective⟩
  left_inv _ := rfl
  right_inv _ := Equiv.ext fun _ => rfl

omit [DecidableEq X] in
/-- **There are `n!` invertible kernels on `n` states** (Section 2.2). -/
theorem card_bijective :
    Nat.card {f : X → X // Function.Bijective f} = (Fintype.card X).factorial := by
  classical
  rw [Nat.card_congr bijectiveEquivPerm, Nat.card_eq_fintype_card, Fintype.card_perm]

/-- The example kernel of Section 2.2 on three states: `x₀` and `x₁` swap, `x₂` stays. -/
def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The example has one cycle of length `2` and one fixed point, cycle type `(2, 1)`. -/
theorem swap01_cycleType : swap01.cycleType = {2} := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [swap01, (Equiv.Perm.isCycle_swap h01).cycleType, Equiv.Perm.card_support_swap h01]

/-- The printed entries `Q₀₁ = Q₁₀ = Q₂₂ = 1`, and `0` elsewhere. -/
theorem swap01_matrix : kernelMatrix ℕ swap01 = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **The example is the block sum `not ⊕ 1`.** Its matrix has the matrix of `not` in the top
left block and the `1 × 1` identity in the bottom right block. -/
theorem swap01_eq_blockSum :
    kernelMatrix ℕ swap01 =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (kernelMatrix ℕ notKernel) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℕ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **Finding: `not ⊗ 1` is not a `3 × 3` matrix.** The Kronecker product of the `2 × 2` matrix
of `not` with a `1 × 1` matrix is indexed by `Fin 2 × Fin 1`, which has `2` elements. With a
`2 × 2` matrix, such as the matrix of the kernel the paper calls `1`, it is indexed by
`Fin 2 × Fin 2`, which has `4`. Neither is the three-state kernel. -/
theorem kronecker_not_card :
    Fintype.card (Fin 2 × Fin 1) = 2 ∧ Fintype.card (Fin 2 × Fin 2) = 4 := by
  simp

end LeanInterp.CategoricalPhenomenology
