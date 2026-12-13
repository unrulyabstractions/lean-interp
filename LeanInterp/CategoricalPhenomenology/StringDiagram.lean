import Mathlib

/-!
# Sequential and parallel forms of one process (Prentner, Section 4.3, Fig. 11)

Fig. 11 rewrites the sequential composite `g ∘ f : X → Z` as a parallel diagram,
`m ∘ (f ⊗ gᵀ ⊗ 1) ∘ p : X ⊗ 1 → 1 ⊗ Z`. Here `gᵀ` is the transpose of `g`, `p` bends a wire up
(a cap) and `m` bends a wire down (a cup). We prove the equation in the category of finite
matrices over a commutative semiring. A process `X → Y` is a matrix with rows indexed by `Y` and
columns by `X`. The tensor `⊗` is the Kronecker product, and the unit `1` is a one-point index.

The transpose, the cap and the cup exist because finite matrices form a compact closed category.
The caption of Fig. 11 calls the setting a strict monoidal category. A strict monoidal category
need not have transposes, caps or cups, so the right side of the figure needs this extra
structure. In matrices the associators are relabelings of indices, which `p` absorbs.

The paper then defines **process unity**: intentional consciousness is unified iff its string
diagram cannot be rewritten into an equivalent disconnected one. The paper gives no formal notion
of "disconnected", so we do not formalize this definition.

## Main declarations

* `capMatrix`, `cupMatrix`: the cap `η` and the cup `ε`.
* `parallelForm`: the right side of Fig. 11.
* `parallelForm_eq`: it equals the sequential composite `g ∘ f`, the left side.
-/

namespace LeanInterp.CategoricalPhenomenology

open Matrix
open scoped Kronecker

variable {X Y Z R : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z] [CommSemiring R]

/-- The **cap** `η : 1 → Z ⊗ Z`. It sends the unit to `∑ z, z ⊗ z`. -/
def capMatrix (Z R : Type*) [DecidableEq Z] [Zero R] [One R] : Matrix (Z × Z) Unit R :=
  fun zz _ => if zz.1 = zz.2 then 1 else 0

/-- The **cup** `ε : Y ⊗ Y → 1`. It pairs two copies of `Y` and keeps matching indices. -/
def cupMatrix (Y R : Type*) [DecidableEq Y] [Zero R] [One R] : Matrix Unit (Y × Y) R :=
  fun _ yy => if yy.1 = yy.2 then 1 else 0

/-- The map `p : X ⊗ 1 → (X ⊗ Z) ⊗ Z` of Fig. 11: the identity on `X` beside a cap, with the
parentheses moved. -/
def capOnRight (X Z R : Type*) [DecidableEq X] [DecidableEq Z] [CommSemiring R] :
    Matrix ((X × Z) × Z) (X × Unit) R :=
  reindex (Equiv.prodAssoc X Z Z).symm (Equiv.refl _) ((1 : Matrix X X R) ⊗ₖ capMatrix Z R)

/-- The **right side of Fig. 11**: `m ∘ (f ⊗ gᵀ ⊗ 1) ∘ p : X ⊗ 1 → 1 ⊗ Z`, with
`m = ε ⊗ 1`. The processes `f` and `gᵀ` sit side by side, joined only by the cap and the cup. -/
def parallelForm (f : Matrix Y X R) (g : Matrix Z Y R) : Matrix (Unit × Z) (X × Unit) R :=
  (cupMatrix Y R ⊗ₖ (1 : Matrix Z Z R)) * ((f ⊗ₖ gᵀ) ⊗ₖ (1 : Matrix Z Z R)) * capOnRight X Z R

/-- The cup `ε ⊗ 1` keeps the entries whose two copies of `Y` agree, and sums them. -/
theorem cup_mul_apply {C : Type*} (M : Matrix ((Y × Y) × Z) C R) (z : Z) (c : C) :
    ((cupMatrix Y R ⊗ₖ (1 : Matrix Z Z R)) * M) ((), z) c = ∑ y, M ((y, y), z) c := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, cupMatrix, Matrix.one_apply]

/-- The cap `p` feeds the same index of `Z` into both copies of `Z`, and sums over it. -/
theorem mul_capOnRight_apply {C : Type*} (N : Matrix C ((X × Z) × Z) R) (c : C) (x : X) :
    (N * capOnRight X Z R) c (x, ()) = ∑ z, N c ((x, z), z) := by
  simp [capOnRight, Matrix.mul_apply, Fintype.sum_prod_type, capMatrix, Matrix.one_apply]

/-- **Fig. 11: the parallel form is the sequential composite.** Entry by entry,
`m ∘ (f ⊗ gᵀ ⊗ 1) ∘ p` is the matrix product `g * f`, the composite `g ∘ f`. The cup forces
the two copies of `Y` to agree, and the cap forces the two copies of `Z` to agree. -/
theorem parallelForm_eq (f : Matrix Y X R) (g : Matrix Z Y R) (z : Z) (x : X) :
    parallelForm f g ((), z) (x, ()) = (g * f) z x := by
  rw [parallelForm, mul_capOnRight_apply]
  simp_rw [cup_mul_apply]
  simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]

end LeanInterp.CategoricalPhenomenology
