import Mathlib

/-!
# Q-networks and deterministic kernels (Prentner, Section 2.2)

A **Q-network** is a set `X` of potential experiential states with a kernel `Q : X × X → R`
(Eq. 2.1). The value `R` is left open: probabilities, weights or bits. Section 2.2 then studies
the simplest case. The state set is finite and each state is followed by exactly one state. Such a
**deterministic kernel** is a function `f : X → X`, written as a `0/1` matrix.

The paper's printed matrices and figures read `Q i j` as the weight of the step from `x_j` to
`x_i`. For example, the kernel that sends every state to `x₀` is printed as `[[1, 1], [0, 0]]`.
We use that convention: column `j` of the matrix of `f` has its single `1` in row `f j`. The text
says instead that "each row contains exactly one 1". The printed matrices of `0` and `1` break
that rule (`zeroKernel_not_rowDeterministic`). Rows and columns are swapped in the sentence.

## Main declarations

* `QNetwork`: a state set with a kernel valued in any type `R`.
* `kernelMatrix`, `boolMatrix`: the matrix of a deterministic kernel.
* `ColumnDeterministic`, `RowDeterministic`: exactly one `1` per column, or per row.
* `deterministicEquiv`, `card_columnDeterministic`: deterministic kernels are the functions
  `X → X`, so there are `n ^ n` of them.
* `idKernel`, `zeroKernel`, `notKernel`, `oneKernel`: the four two-state kernels, with their
  printed matrices.
* `kernelMatrix_comp`, `kernelMatrixHom`: composing kernels multiplies their matrices.
* `twoState_noncomm`: the monoid of the four kernels is not commutative.
* `actionHom`: an action-indexed family of kernels acting through words of actions.
-/

namespace LeanInterp.CategoricalPhenomenology

open Matrix

/-- A **Q-network** (Section 2.2, Eq. 2.1): potential experiential states `X` with a kernel
`Q : X × X → R`. The type `R` decides whether the relation is probabilistic, weighted or
binary. We read `Q i j` as the weight of the step from state `j` to state `i`, as the paper's
printed matrices do. -/
structure QNetwork (X R : Type*) where
  /-- The kernel: `Q i j` relates state `j` to the state `i` that may follow it. -/
  Q : X → X → R

section Matrices

variable {X : Type*}

/-- The matrix of a deterministic kernel `f` (Section 2.2): column `j` has a `1` in row `f j`
and `0` elsewhere. Entry `(i, j)` is `1` exactly when state `j` is followed by state `i`. -/
def kernelMatrix [DecidableEq X] (R : Type*) [Zero R] [One R] (f : X → X) : Matrix X X R :=
  fun i j => if f j = i then 1 else 0

/-- The Q-network of a deterministic kernel, with values in `R`. -/
def QNetwork.ofKernel [DecidableEq X] (R : Type*) [Zero R] [One R] (f : X → X) : QNetwork X R :=
  ⟨kernelMatrix R f⟩

/-- The matrix of a deterministic kernel with entries in `Bool`, the binary case of the
paper. -/
def boolMatrix [DecidableEq X] (f : X → X) : Matrix X X Bool :=
  fun i j => decide (f j = i)

/-- A binary matrix has exactly one `1` in every column: each state has exactly one
successor, in the paper's printed convention. -/
def ColumnDeterministic (M : Matrix X X Bool) : Prop :=
  ∀ j, ∃! i, M i j = true

/-- A binary matrix has exactly one `1` in every row. This is condition (i) of Section 2.2 as
the text states it ("each row contains exactly one '1'"). -/
def RowDeterministic (M : Matrix X X Bool) : Prop :=
  ∀ i, ∃! j, M i j = true

/-- A matrix is row-deterministic exactly when its transpose is column-deterministic. -/
theorem rowDeterministic_iff_transpose (M : Matrix X X Bool) :
    RowDeterministic M ↔ ColumnDeterministic Mᵀ :=
  Iff.rfl

/-- The binary matrix of every function is column-deterministic. -/
theorem boolMatrix_columnDeterministic [DecidableEq X] (f : X → X) :
    ColumnDeterministic (boolMatrix f) :=
  fun j => ⟨f j, by simp [boolMatrix], fun i hi => by simpa [boolMatrix, eq_comm] using hi⟩

/-- The successor that a column-deterministic matrix assigns to state `j`. -/
noncomputable def successor (M : Matrix X X Bool) (hM : ColumnDeterministic M) (j : X) : X :=
  (hM j).exists.choose

/-- The successor of `j` is the row of the single `1` in column `j`. -/
theorem successor_spec (M : Matrix X X Bool) (hM : ColumnDeterministic M) (j : X) :
    M (successor M hM j) j = true :=
  (hM j).exists.choose_spec

/-- **Deterministic kernels are functions** (Section 2.2). Column-deterministic binary matrices
correspond one to one with functions `X → X`. -/
noncomputable def deterministicEquiv [DecidableEq X] :
    {M : Matrix X X Bool // ColumnDeterministic M} ≃ (X → X) where
  toFun M := successor M.val M.property
  invFun f := ⟨boolMatrix f, boolMatrix_columnDeterministic f⟩
  left_inv M := by
    obtain ⟨M, hM⟩ := M
    ext i j
    change decide (successor M hM j = i) = M i j
    cases hij : M i j with
    | true => exact decide_eq_true ((hM j).unique (successor_spec M hM j) hij)
    | false =>
      refine decide_eq_false fun h => ?_
      have hs := successor_spec M hM j
      rw [h, hij] at hs
      exact Bool.false_ne_true hs
  right_inv f := by
    funext j
    have hs := successor_spec (boolMatrix f) (boolMatrix_columnDeterministic f) j
    simpa [boolMatrix, eq_comm] using hs

/-- **There are `n ^ n` deterministic kernels on `n` states** (Section 2.2). -/
theorem card_columnDeterministic [Fintype X] :
    Nat.card {M : Matrix X X Bool // ColumnDeterministic M} = Fintype.card X ^ Fintype.card X := by
  classical
  rw [Nat.card_congr deterministicEquiv, Nat.card_eq_fintype_card, Fintype.card_fun]

/-- The matrix of the identity kernel is the identity matrix. -/
theorem kernelMatrix_id [DecidableEq X] (R : Type*) [Zero R] [One R] :
    kernelMatrix R (id : X → X) = (1 : Matrix X X R) := by
  ext i j
  simp [kernelMatrix, Matrix.one_apply, eq_comm]

/-- **Composing kernels multiplies matrices.** Doing `g` first and then `f` has the matrix
`M_f * M_g`. -/
theorem kernelMatrix_comp [DecidableEq X] [Fintype X] (R : Type*) [NonAssocSemiring R]
    (f g : X → X) :
    kernelMatrix R (f ∘ g) = kernelMatrix R f * kernelMatrix R g := by
  ext i j
  simp only [kernelMatrix, Matrix.mul_apply, Function.comp_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The matrix map is a monoid homomorphism from the kernels under composition to the matrices
under multiplication. Kernels act on states, and matrices act on vectors, in the same way. -/
def kernelMatrixHom [DecidableEq X] [Fintype X] (R : Type*) [NonAssocSemiring R] :
    Function.End X →* Matrix X X R where
  toFun f := kernelMatrix R f
  map_one' := kernelMatrix_id R
  map_mul' f g := kernelMatrix_comp R f g

end Matrices

section TwoStates

/-- The kernel `id` on two states: each state is followed by itself. -/
def idKernel : Fin 2 → Fin 2 := id

/-- The kernel `0` on two states: every state is followed by `x₀`. -/
def zeroKernel : Fin 2 → Fin 2 := fun _ => 0

/-- The kernel `not` on two states: `x₀` is followed by `x₁` and `x₁` by `x₀`. -/
def notKernel : Fin 2 → Fin 2 := ![1, 0]

/-- The kernel `1` on two states: every state is followed by `x₁`. -/
def oneKernel : Fin 2 → Fin 2 := fun _ => 1

/-- The four printed matrices of Section 2.2: `id = [[1,0],[0,1]]`, `0 = [[1,1],[0,0]]`,
`not = [[0,1],[1,0]]` and `1 = [[0,0],[1,1]]`. -/
theorem printed_twoState_matrices :
    kernelMatrix ℕ idKernel = !![1, 0; 0, 1] ∧ kernelMatrix ℕ zeroKernel = !![1, 1; 0, 0] ∧
      kernelMatrix ℕ notKernel = !![0, 1; 1, 0] ∧ kernelMatrix ℕ oneKernel = !![0, 0; 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- **The four two-state kernels are all of them** (Section 2.2): every function on two states
is `id`, `0`, `not` or `1`. -/
theorem twoState_kernels (f : Fin 2 → Fin 2) :
    f = idKernel ∨ f = zeroKernel ∨ f = notKernel ∨ f = oneKernel := by
  revert f
  decide

/-- There are `2 ^ 2 = 4` two-state kernels. -/
theorem card_twoState_kernels : Fintype.card (Fin 2 → Fin 2) = 4 := by
  simp

/-- **Finding: rows and columns are swapped in condition (i).** The printed matrix of `0`,
`[[1,1],[0,0]]`, has two `1`s in its first row and none in its second. So it is not
row-deterministic, although the paper lists it under "each row contains exactly one 1". -/
theorem zeroKernel_not_rowDeterministic : ¬ RowDeterministic (boolMatrix zeroKernel) := by
  intro h
  obtain ⟨j, hj, -⟩ := h 1
  fin_cases j <;> simp [boolMatrix, zeroKernel] at hj

/-- The printed matrix of `1`, `[[0,0],[1,1]]`, is not row-deterministic either. -/
theorem oneKernel_not_rowDeterministic : ¬ RowDeterministic (boolMatrix oneKernel) := by
  intro h
  obtain ⟨j, hj, -⟩ := h 0
  fin_cases j <;> simp [boolMatrix, oneKernel] at hj

/-- Both printed matrices are column-deterministic, which is the condition the figures use. -/
theorem printed_constant_columnDeterministic :
    ColumnDeterministic (boolMatrix zeroKernel) ∧ ColumnDeterministic (boolMatrix oneKernel) :=
  ⟨boolMatrix_columnDeterministic _, boolMatrix_columnDeterministic _⟩

/-- In the monoid of two-state kernels, `not` after `0` is `1`. -/
theorem not_comp_zero : notKernel ∘ zeroKernel = oneKernel := by decide

/-- In the monoid of two-state kernels, `0` after `not` is `0`. -/
theorem zero_comp_not : zeroKernel ∘ notKernel = zeroKernel := by decide

/-- **The monoid of the four kernels is not commutative** (Section 2.2). The order of two
actions matters: `not ∘ 0 = 1` but `0 ∘ not = 0`. -/
theorem twoState_noncomm : notKernel ∘ zeroKernel ≠ zeroKernel ∘ notKernel := by decide

/-- Composing `not` with itself gives `id`: `not` is invertible. -/
theorem not_comp_not : notKernel ∘ notKernel = idKernel := by decide

end TwoStates

section Actions

variable {A X : Type*}

/-- **Action-indexed kernels** (Section 2.2). A family `Q a` of kernels, one per action `a`,
acts through words of actions. The word `a₁ a₂ … aₖ` acts as `Q a₁ ∘ Q a₂ ∘ … ∘ Q aₖ`, so the
last action of the word is applied first. -/
def actionHom (Q : A → Function.End X) : FreeMonoid A →* Function.End X :=
  FreeMonoid.lift Q

/-- A two-letter word acts as the composite of its two kernels. -/
theorem actionHom_pair (Q : A → Function.End X) (a b : A) :
    actionHom Q (FreeMonoid.of a * FreeMonoid.of b) = Q a * Q b := by
  simp [actionHom]

/-- With the two actions `0` and `not` on two states, the words `0 not` and `not 0` act
differently. Action order is visible in the derived structure. -/
theorem actionHom_order_matters :
    actionHom (A := Bool) (fun b => if b then notKernel else zeroKernel)
        (FreeMonoid.of true * FreeMonoid.of false) ≠
      actionHom (fun b => if b then notKernel else zeroKernel)
        (FreeMonoid.of false * FreeMonoid.of true) := by
  rw [actionHom_pair, actionHom_pair]
  exact twoState_noncomm

end Actions

end LeanInterp.CategoricalPhenomenology
