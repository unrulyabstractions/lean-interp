import LeanInterp.CompositionalAbstraction.Quantum.Superoperator

/-!
# The category `QC` of quantum and classical processes (Lorenz and Tull, Example 57)

Section 7 of the paper studies abstraction for quantum models. Its semantics category is `QC`
(Example 57, after Coecke and Kissinger). An object is a pair `(H, X)` of a quantum system `H`
and a classical system `X`. A morphism is a **controlled quantum instrument**: for each classical
input `x` and classical output `y`, a completely positive map `f(y | x)` between operators.
Together the maps `f(- | x)` preserve the trace.

**Plain intuition.** Feed the process a classical value `x` and a quantum state `a`. It returns
a classical outcome `y` together with a quantum state `f(y | x)(a)`, which is not normalised:
its trace is the probability of the outcome `y`. Trace preservation says that these
probabilities add up to one.

## The encoding

* An object `A : QC` has a finite type `A.quantum` of basis labels, so that `H = ℂ^A.quantum`,
  and a finite type `A.classical` of classical values.
* A morphism `A ⟶ B` stores all the maps `f(y | x)` in one matrix `mat`, indexed by triples
  `(y, k, l)` and `(x, i, j)`: the coefficient of input entry `(i, j)` under input `x` in output
  entry `(k, l)` under output `y`. The map `f(y | x)` is the block `block mat x y`.
* Composition is the matrix product. It sums over the middle classical value and composes the
  superoperators, which is the paper's formula `(g ∘ f)(z | x) = Σ_y g(z | y) ∘ f(y | x)`.
* Complete positivity of each block is stated in Kraus form (`Hom.isKraus`). By
  `Superop.isKraus_iff_isCompletelyPositive` this is the paper's notion (footnote 40).
* Trace preservation is stated as one matrix equation: the row of partial traces
  (`traceRow`) is unchanged by the process (`Hom.tracePreserving`). `tracePreserving_iff` turns
  it into the paper's formula `Σ_y Tr(f(y | x)(a)) = Tr(a)`.

## Main declarations

* `QC`, `QC.Hom`, and the `Category QC` instance.
* `QC.tracePreserving_iff`: the paper's form of trace preservation.
* `QC.unit`, `QC.discard`, `QC.isTerminalUnit`: discarding is the trace, and it is the only
  morphism into `unit`. `Quantum/Monoidal.lean` makes `unit` the monoidal unit, so `QC` is
  terminal in the sense of Definition 1.
* `QC.comp_discard`: every morphism is a channel.
-/

namespace CompositionalAbstraction.Quantum

open CategoryTheory Matrix

/-- An **object of `QC`** (Example 57): a quantum system `ℂ^quantum`, drawn as a thick wire, next
to a classical system `classical`, drawn as a thin wire. Both index types are finite. -/
structure QC : Type 1 where
  /-- The basis labels of the quantum system `H = ℂ^quantum`. -/
  quantum : Type
  /-- The values of the classical system. -/
  classical : Type
  /-- There are finitely many basis labels. -/
  [fintypeQuantum : Fintype quantum]
  /-- Basis labels can be compared. -/
  [decEqQuantum : DecidableEq quantum]
  /-- There are finitely many classical values. -/
  [fintypeClassical : Fintype classical]
  /-- Classical values can be compared. -/
  [decEqClassical : DecidableEq classical]

attribute [instance] QC.fintypeQuantum QC.decEqQuantum QC.fintypeClassical QC.decEqClassical

namespace QC

/-- The index of one coefficient of a process at an object `A`: a classical value `x` and an
entry `(i, j)` of an operator on the quantum system. -/
abbrev Index (A : QC) : Type := A.classical × A.quantum × A.quantum

/-- The **unit object** `I = (ℂ, {⋆})`: a one-dimensional quantum system and a one-point
classical system. It stands for "no system at all". -/
abbrev unit : QC := ⟨Unit, Unit⟩

/-- The **row of partial traces** at `A`: the linear functional that sends an operator family
`(a_x)_x` to `Σ_x Tr(a_x)`. Its entry at `(x, i, j)` is `1` when `i = j` and `0` otherwise. -/
def traceRow (A : QC) : Matrix unit.Index A.Index ℂ :=
  fun _ a ↦ if a.2.1 = a.2.2 then 1 else 0

/-- The superoperator `f(y | x)` inside the matrix of a process: the block for classical input
`x` and classical output `y`. -/
def block {A B : QC} (M : Matrix B.Index A.Index ℂ) (x : A.classical) (y : B.classical) :
    Superop B.quantum A.quantum :=
  fun kl ij ↦ M (y, kl) (x, ij)

/-- A **morphism of `QC`** (Example 57), a controlled quantum instrument `A ⟶ B`. -/
@[ext]
structure Hom (A B : QC) where
  /-- All the maps `f(y | x)` in one matrix. -/
  mat : Matrix B.Index A.Index ℂ
  /-- Each map `f(y | x)` is completely positive, given in Kraus form. -/
  isKraus : ∀ x y, Superop.IsKraus (block mat x y)
  /-- The maps `f(- | x)` jointly preserve the trace: applying the process and then taking all
  traces is the same as taking all traces. -/
  tracePreserving : traceRow B * mat = traceRow A

/-! ## Blocks of products and of the identity -/

/-- The blocks of the identity matrix: the identity superoperator when `x = y`, and zero
otherwise. -/
theorem block_one (A : QC) (x y : A.classical) :
    block (1 : Matrix A.Index A.Index ℂ) x y = if x = y then 1 else 0 := by
  ext ⟨k, l⟩ ⟨i, j⟩
  by_cases hxy : x = y
  · subst hxy
    simp [block, Matrix.one_apply]
  · simp [block, Ne.symm hxy, hxy]

/-- **The composition formula of Example 57.** The block of a product sums over the middle
classical value: `(g ∘ f)(z | x) = Σ_y g(z | y) ∘ f(y | x)`. -/
theorem block_mul {A B C : QC} (N : Matrix C.Index B.Index ℂ) (M : Matrix B.Index A.Index ℂ)
    (x : A.classical) (z : C.classical) :
    block (N * M) x z = ∑ y, block N y z * block M x y := by
  ext kl ij
  simp only [block, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- An entry of `traceRow B * M`: the sum over outputs `y` and diagonal entries `k` of the
coefficients of `M`. -/
theorem traceRow_mul_apply {A B : QC} (M : Matrix B.Index A.Index ℂ) (u : unit.Index)
    (x : A.classical) (i j : A.quantum) :
    (traceRow B * M) u (x, i, j) = ∑ y, ∑ k, M (y, k, k) (x, i, j) := by
  simp only [traceRow, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Finset.sum_ite_eq]

/-- The trace of `f(a)` for a superoperator in block form: a weighted sum of the entries of `a`. -/
theorem trace_apply_block {A B : QC} (M : Matrix B.Index A.Index ℂ) (x : A.classical)
    (y : B.classical) (a : Matrix A.quantum A.quantum ℂ) :
    trace ((block M x y).apply a) = ∑ ij : A.quantum × A.quantum,
      (∑ k, M (y, k, k) (x, ij)) * a ij.1 ij.2 := by
  simp only [trace, diag, Superop.apply, block, Finset.sum_mul]
  exact Finset.sum_comm

/-- Applying a block to the matrix unit `|i⟩⟨j|` and taking the trace picks out one column of
coefficients. -/
theorem trace_apply_single {A B : QC} (M : Matrix B.Index A.Index ℂ) (x : A.classical)
    (y : B.classical) (i j : A.quantum) :
    trace ((block M x y).apply (Matrix.single i j 1)) = ∑ k, M (y, k, k) (x, i, j) := by
  rw [trace_apply_block]
  simp only [Matrix.single_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_and]
  simp [Finset.sum_ite_eq]

/-- **Trace preservation, the paper's form.** `traceRow B * M = traceRow A` holds exactly when
`Σ_y Tr(f(y | x)(a)) = Tr(a)` for every classical input `x` and every operator `a`. -/
theorem tracePreserving_iff {A B : QC} (M : Matrix B.Index A.Index ℂ) :
    traceRow B * M = traceRow A ↔
      ∀ x a, ∑ y, trace ((block M x y).apply a) = trace a := by
  constructor
  · intro h x a
    have hrow : ∀ i j, ∑ y, ∑ k, M (y, k, k) (x, i, j) = if i = j then 1 else 0 := fun i j ↦ by
      rw [← traceRow_mul_apply M ((), (), ()), h]
      rfl
    simp only [trace_apply_block]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    refine (Finset.sum_congr rfl fun ij _ ↦ by rw [hrow ij.1 ij.2]).trans ?_
    simp [Fintype.sum_prod_type, trace]
  · intro h
    ext u ⟨x, i, j⟩
    have hij := h x (Matrix.single i j 1)
    simp only [trace_apply_single] at hij
    rw [traceRow_mul_apply, hij]
    by_cases hne : i = j
    · subst hne
      simp [traceRow]
    · simp [traceRow, hne]

/-! ## The category -/

/-- The identity process: every block is the identity map when the classical values agree. -/
def idHom (A : QC) : Hom A A where
  mat := 1
  isKraus x y := by
    rw [block_one]
    split_ifs
    · exact Superop.isKraus_one
    · exact Superop.isKraus_zero
  tracePreserving := Matrix.mul_one _

/-- The composite process `g ∘ f`: the product of the matrices. -/
def compHom {A B C : QC} (f : Hom A B) (g : Hom B C) : Hom A C where
  mat := g.mat * f.mat
  isKraus x z := by
    rw [block_mul]
    exact Superop.isKraus_sum _ fun y _ ↦ (g.isKraus y z).mul (f.isKraus x y)
  tracePreserving := by rw [← Matrix.mul_assoc, g.tracePreserving, f.tracePreserving]

/-- **Example 57, the category `QC`.** Objects are pairs of a quantum and a classical system;
morphisms are controlled quantum instruments; composition sums over the middle classical value
and composes the superoperators. -/
instance : LargeCategory QC where
  Hom := Hom
  id := idHom
  comp := compHom
  id_comp f := Hom.ext (Matrix.mul_one f.mat)
  comp_id f := Hom.ext (Matrix.one_mul f.mat)
  assoc f g h := Hom.ext (Matrix.mul_assoc h.mat g.mat f.mat).symm

/-- Two processes are equal when their matrices are equal. -/
@[ext] theorem hom_ext {A B : QC} {f g : A ⟶ B} (h : f.mat = g.mat) : f = g := Hom.ext h

/-- The matrix of the identity is the identity matrix. -/
@[simp] theorem id_mat (A : QC) : (𝟙 A : A ⟶ A).mat = 1 := rfl

/-- The matrix of a composite is the product, with the later process on the left. -/
@[simp] theorem comp_mat {A B C : QC} (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).mat = g.mat * f.mat :=
  rfl

/-! ## Discarding (Definition 1) -/

/-- At the unit object the row of traces is the `1 × 1` identity. -/
theorem traceRow_unit : traceRow unit = 1 := by
  ext ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
  rfl

/-- The Kraus operators of the trace: one row vector `⟨i|` for each basis label `i`. -/
theorem isKraus_block_traceRow (A : QC) (x : A.classical) (u : unit.classical) :
    Superop.IsKraus (block (traceRow A) x u) := by
  refine ⟨A.quantum, inferInstance, fun r ↦ Matrix.of fun _ i ↦ if i = r then 1 else 0, ?_⟩
  ext ⟨⟨⟩, ⟨⟩⟩ ⟨i, j⟩
  simp only [block, traceRow, Matrix.sum_apply, Superop.kraus_apply_entry, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- **Discarding** `A` (Example 57): the process `A ⟶ I` that takes the trace of the quantum
state and forgets the classical value. -/
def discard (A : QC) : A ⟶ unit where
  mat := traceRow A
  isKraus := isKraus_block_traceRow A
  tracePreserving := by rw [traceRow_unit, Matrix.one_mul]

/-- **Discarding is the trace.** Applied to an operator `a`, discarding returns `Tr(a)`. -/
theorem discard_apply (A : QC) (x : A.classical) (a : Matrix A.quantum A.quantum ℂ) :
    (block (discard A).mat x ()).apply a () () = trace a := by
  simp only [Superop.apply, block, discard, traceRow, ite_mul, one_mul, zero_mul,
    Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true, trace, diag]

/-- Every process into the unit object is discarding. Its trace preservation equation says its
matrix is the row of traces. -/
theorem eq_discard {A : QC} (f : A ⟶ unit) : f = discard A := by
  ext1
  have h := f.tracePreserving
  rwa [traceRow_unit, Matrix.one_mul] at h

/-- There is exactly one process from any object to the unit, namely discarding. -/
instance (A : QC) : Unique (A ⟶ unit) where
  default := discard A
  uniq := eq_discard

/-- **`QC` is terminal** (Definition 1): the unit object is a terminal object. It is the monoidal
unit of `QC` (`Quantum/Monoidal.lean`). -/
def isTerminalUnit : Limits.IsTerminal unit :=
  Limits.IsTerminal.ofUnique unit

/-- **Every morphism of `QC` is a channel** (Example 57): discarding its output is discarding its
input. This is trace preservation. -/
theorem comp_discard {A B : QC} (f : A ⟶ B) : f ≫ discard B = discard A :=
  eq_discard _

end QC

end CompositionalAbstraction.Quantum
