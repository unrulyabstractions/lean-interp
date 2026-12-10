import Mathlib

/-!
# Superoperators and complete positivity (Lorenz and Tull, Example 57 and footnote 40)

A quantum system with `n` basis states has its operators in `Matrix n n ℂ`. A **superoperator**
is a linear map from operators on one system to operators on another. Example 57 builds the
category `QC` out of superoperators that are **completely positive**.

**Plain intuition.** A density matrix describes the state of a quantum system. A physical process
must send density matrices to density matrices, even when it acts on one half of a larger
system. Positive maps keep positive operators positive. Completely positive maps keep doing so
when we run them next to an idle second system.

## The encoding

A linear map `Matrix n n ℂ → Matrix m m ℂ` is fixed by one complex number for each pair of an
output entry `(k, l)` and an input entry `(i, j)`. So we store a superoperator as a matrix
`Superop m n = Matrix (m × m) (n × n) ℂ`. Applying it is a matrix-vector product
(`Superop.apply`). Running one after the other is the matrix product (`Superop.apply_mul`).
Running two side by side is a Kronecker-style product (`Superop.tensor`).

The paper defines complete positivity in footnote 40: `f` is positive when it sends positive
operators to positive operators, and completely positive when every `f ⊗ id` is positive. We
state this as `Superop.IsCompletelyPositive`. For proofs we use the equivalent **Kraus form**
`f(a) = Σ_r K_r a K_rᴴ` (`Superop.IsKraus`). The two agree (`isKraus_iff_isCompletelyPositive`),
by the argument of Choi's theorem: apply `f ⊗ id` to the unnormalised maximally entangled state,
and factor the positive result as `Bᴴ B`.

## Main declarations

* `Superop`, `Superop.apply`, `Superop.tensor`.
* `Superop.kraus K`: the map `a ↦ K a Kᴴ`.
* `Superop.IsKraus`: Kraus form, closed under sums, composition and tensor.
* `Superop.IsPositive`, `Superop.IsCompletelyPositive`: footnote 40.
* `Superop.isKraus_iff_isCompletelyPositive`: the two notions agree.
* `Superop.choi`, `Superop.isKraus_iff_choi_posSemidef`: Choi's theorem.
* `Superop.IsTracePreserving`: `Tr(f(a)) = Tr(a)`.
-/

namespace CompositionalAbstraction.Quantum

open Matrix
open scoped Kronecker ComplexOrder

/-- A **superoperator** from operators on an `n`-level system to operators on an `m`-level
system, stored as its matrix: the entry at `((k, l), (i, j))` says how much the input entry
`(i, j)` contributes to the output entry `(k, l)`. -/
abbrev Superop (m n : Type) := Matrix (m × m) (n × n) ℂ

namespace Superop

variable {m n p m' n' : Type}

/-- Apply a superoperator to an operator `a`: output entry `(k, l)` is
`Σ_{i, j} S((k, l), (i, j)) a(i, j)`. -/
def apply [Fintype n] (S : Superop m n) (a : Matrix n n ℂ) : Matrix m m ℂ :=
  fun k l ↦ ∑ ij : n × n, S (k, l) ij * a ij.1 ij.2

/-- Applying a sum of superoperators is the sum of the results. -/
theorem apply_add [Fintype n] (S T : Superop m n) (a : Matrix n n ℂ) :
    (S + T).apply a = S.apply a + T.apply a := by
  ext k l
  simp only [apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Applying a finite sum of superoperators is the sum of the results. -/
theorem apply_sum [Fintype n] {ι : Type} (s : Finset ι) (S : ι → Superop m n) (a : Matrix n n ℂ) :
    (∑ r ∈ s, S r).apply a = ∑ r ∈ s, (S r).apply a := by
  ext k l
  simp only [apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- **Composition is the matrix product.** Applying `S * T` is applying `T` and then `S`. -/
theorem apply_mul [Fintype n] [Fintype p] (S : Superop m n) (T : Superop n p)
    (a : Matrix p p ℂ) : apply (S * T) a = S.apply (T.apply a) := by
  ext k l
  simp only [apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The identity superoperator, the identity matrix, leaves every operator unchanged. -/
theorem apply_one [Fintype n] [DecidableEq n] (a : Matrix n n ℂ) :
    apply (1 : Superop n n) a = a := by
  ext k l
  simp [apply, Matrix.one_apply, Prod.ext_iff, ite_and, Fintype.sum_prod_type]

/-! ## Kraus form -/

/-- The superoperator `a ↦ K a Kᴴ` of a single **Kraus operator** `K`. Its matrix is the
Kronecker product of `K` with its entrywise complex conjugate. -/
def kraus (K : Matrix m n ℂ) : Superop m n := K ⊗ₖ K.map (starRingEnd ℂ)

/-- The entries of `kraus K`. -/
theorem kraus_apply_entry (K : Matrix m n ℂ) (k l : m) (i j : n) :
    kraus K (k, l) (i, j) = K k i * star (K l j) := rfl

/-- `kraus K` sends `a` to `K a Kᴴ`. -/
theorem apply_kraus [Fintype n] (K : Matrix m n ℂ) (a : Matrix n n ℂ) :
    (kraus K).apply a = K * a * Kᴴ := by
  ext k l
  simp only [apply, kraus_apply_entry, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Kraus maps compose by multiplying their Kraus operators. -/
theorem kraus_mul [Fintype n] (K : Matrix m n ℂ) (L : Matrix n p ℂ) :
    kraus K * kraus L = kraus (K * L) := by
  rw [kraus, kraus, kraus, ← mul_kronecker_mul, Matrix.map_mul]

/-- The identity superoperator is the Kraus map of the identity matrix. -/
theorem kraus_one [DecidableEq n] : kraus (1 : Matrix n n ℂ) = 1 := by
  rw [kraus, Matrix.map_one _ (map_zero _) (map_one _), one_kronecker_one]

/-- A superoperator is in **Kraus form** when it is a finite sum of Kraus maps,
`f(a) = Σ_r K_r a K_rᴴ`. In finite dimensions this is the same as complete positivity
(`isKraus_iff_isCompletelyPositive`). -/
def IsKraus (S : Superop m n) : Prop :=
  ∃ (r : Type) (_ : Fintype r) (K : r → Matrix m n ℂ), S = ∑ i, kraus (K i)

/-- A single Kraus map is in Kraus form. -/
theorem isKraus_kraus (K : Matrix m n ℂ) : IsKraus (kraus K) :=
  ⟨Unit, inferInstance, fun _ ↦ K, by simp⟩

/-- The zero map is in Kraus form, with no Kraus operators. -/
theorem isKraus_zero : IsKraus (0 : Superop m n) :=
  ⟨Empty, inferInstance, Empty.elim, by simp⟩

/-- The identity map is in Kraus form. -/
theorem isKraus_one [DecidableEq n] : IsKraus (1 : Superop n n) :=
  kraus_one (n := n) ▸ isKraus_kraus 1

/-- The sum of two Kraus forms is a Kraus form: join the two lists of Kraus operators. -/
theorem IsKraus.add {S T : Superop m n} (hS : IsKraus S) (hT : IsKraus T) : IsKraus (S + T) := by
  obtain ⟨r, _, K, rfl⟩ := hS
  obtain ⟨s, _, L, rfl⟩ := hT
  exact ⟨r ⊕ s, inferInstance, Sum.elim K L, by simp [Fintype.sum_sum_type]⟩

/-- A finite sum of Kraus forms is a Kraus form. -/
theorem isKraus_sum {ι : Type} (s : Finset ι) {S : ι → Superop m n}
    (h : ∀ i ∈ s, IsKraus (S i)) : IsKraus (∑ i ∈ s, S i) :=
  Finset.sum_induction S IsKraus (fun _ _ ↦ IsKraus.add) isKraus_zero h

/-- The composite of two Kraus forms is a Kraus form: multiply the Kraus operators pairwise. -/
theorem IsKraus.mul [Fintype n] {S : Superop m n} {T : Superop n p} (hS : IsKraus S)
    (hT : IsKraus T) : IsKraus (S * T) := by
  obtain ⟨r, _, K, rfl⟩ := hS
  obtain ⟨s, _, L, rfl⟩ := hT
  refine ⟨r × s, inferInstance, fun q ↦ K q.1 * L q.2, ?_⟩
  simp only [Matrix.sum_mul, Matrix.mul_sum, kraus_mul, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- A nonnegative real multiple of a Kraus map is a Kraus map: scale `K` by `√c`. -/
theorem kraus_smul_sqrt (c : ℝ) (hc : 0 ≤ c) (K : Matrix m n ℂ) :
    kraus (((Real.sqrt c : ℝ) : ℂ) • K) = (c : ℂ) • kraus K := by
  ext ⟨k, l⟩ ⟨i, j⟩
  have hsq : ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  simp only [kraus, kronecker_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    Complex.conj_ofReal]
  linear_combination (K k i * (starRingEnd ℂ) (K l j)) * hsq

/-- A nonnegative real multiple of a Kraus form is a Kraus form. -/
theorem IsKraus.smul {S : Superop m n} (hS : IsKraus S) (c : ℝ) (hc : 0 ≤ c) :
    IsKraus ((c : ℂ) • S) := by
  obtain ⟨r, _, K, rfl⟩ := hS
  refine ⟨r, inferInstance, fun i ↦ ((Real.sqrt c : ℝ) : ℂ) • K i, ?_⟩
  simp only [kraus_smul_sqrt c hc, Finset.smul_sum]

/-! ## Running superoperators side by side -/

/-- The **tensor product** `S ⊗ T` of superoperators: it acts on operators of the joint system
and sends `a ⊗ b` to `S a ⊗ T b`. Entry by entry, it multiplies an entry of `S` with an entry
of `T`. -/
def tensor (S : Superop m n) (T : Superop m' n') : Superop (m × m') (n × n') :=
  fun kl ij ↦ S (kl.1.1, kl.2.1) (ij.1.1, ij.2.1) * T (kl.1.2, kl.2.2) (ij.1.2, ij.2.2)

/-- The tensor product of two Kraus maps is the Kraus map of the Kronecker product. -/
theorem tensor_kraus (K : Matrix m n ℂ) (L : Matrix m' n' ℂ) :
    tensor (kraus K) (kraus L) = kraus (K ⊗ₖ L) := by
  ext ⟨⟨k, k'⟩, ⟨l, l'⟩⟩ ⟨⟨i, i'⟩, ⟨j, j'⟩⟩
  simp only [tensor, kraus_apply_entry, kronecker_apply, star_mul']
  ring

/-- The tensor product distributes over finite sums in the left factor. -/
theorem sum_tensor {ι : Type} (s : Finset ι) (S : ι → Superop m n) (T : Superop m' n') :
    tensor (∑ i ∈ s, S i) T = ∑ i ∈ s, tensor (S i) T := by
  ext kl ij
  simp only [tensor, Matrix.sum_apply, Finset.sum_mul]

/-- The tensor product distributes over finite sums in the right factor. -/
theorem tensor_sum {ι : Type} (s : Finset ι) (S : Superop m n) (T : ι → Superop m' n') :
    tensor S (∑ i ∈ s, T i) = ∑ i ∈ s, tensor S (T i) := by
  ext kl ij
  simp only [tensor, Matrix.sum_apply, Finset.mul_sum]

/-- The tensor product of two Kraus forms is a Kraus form. -/
theorem IsKraus.tensor {S : Superop m n} {T : Superop m' n'} (hS : IsKraus S) (hT : IsKraus T) :
    IsKraus (Superop.tensor S T) := by
  obtain ⟨r, _, K, rfl⟩ := hS
  obtain ⟨s, _, L, rfl⟩ := hT
  refine ⟨r × s, inferInstance, fun q ↦ K q.1 ⊗ₖ L q.2, ?_⟩
  simp only [sum_tensor, tensor_sum, tensor_kraus, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-! ## Positivity and complete positivity (footnote 40) -/

/-- A superoperator is **positive** (footnote 40) when it sends positive semidefinite operators
to positive semidefinite operators. -/
def IsPositive [Fintype n] (S : Superop m n) : Prop :=
  ∀ a : Matrix n n ℂ, a.PosSemidef → (S.apply a).PosSemidef

/-- A superoperator `f` is **completely positive** (footnote 40) when `f ⊗ id` is positive for
every finite-dimensional ancilla system. Here `f ⊗ id` is `tensor S 1`. -/
def IsCompletelyPositive [Fintype n] (S : Superop m n) : Prop :=
  ∀ (p : Type) [Fintype p] [DecidableEq p], IsPositive (tensor S (1 : Superop p p))

/-- A map in Kraus form is positive: each `K a Kᴴ` is positive, and so is their sum. -/
theorem IsKraus.isPositive [Fintype n] {S : Superop m n} (hS : IsKraus S) : IsPositive S := by
  obtain ⟨r, _, K, rfl⟩ := hS
  intro a ha
  rw [apply_sum]
  exact posSemidef_sum _ fun i _ ↦ by
    rw [apply_kraus]
    exact ha.mul_mul_conjTranspose_same (K i)

/-- **Kraus form implies complete positivity.** `f ⊗ id` is again in Kraus form, so positive. -/
theorem IsKraus.isCompletelyPositive [Fintype n] {S : Superop m n} (hS : IsKraus S) :
    IsCompletelyPositive S := fun _ _ _ ↦ (hS.tensor isKraus_one).isPositive

/-- The unnormalised **maximally entangled** operator on two copies of an `n`-level system:
the projector onto `Σ_i |i⟩|i⟩`, scaled. Its entry at `((i, s), (j, t))` is `1` when `i = s` and
`j = t`, and `0` otherwise. -/
def maxEntangled (n : Type) [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  vecMulVec (fun is ↦ if is.1 = is.2 then 1 else 0) (star fun is ↦ if is.1 = is.2 then 1 else 0)

/-- The maximally entangled operator is positive semidefinite. -/
theorem maxEntangled_posSemidef (n : Type) [DecidableEq n] :
    (maxEntangled n).PosSemidef :=
  posSemidef_vecMulVec_self_star _

/-- The **Choi matrix** of `S`, a reshuffling of its entries: the entry at `((k, s), (l, t))` is
`S((k, l), (s, t))`. It is the operator `(f ⊗ id)(Ω)` for the maximally entangled `Ω`
(`apply_tensor_one_maxEntangled`). -/
def choi (S : Superop m n) : Matrix (m × n) (m × n) ℂ :=
  fun ks lt ↦ S (ks.1, lt.1) (ks.2, lt.2)

/-- The Choi matrix of a sum is the sum of the Choi matrices. -/
theorem choi_sum {ι : Type} (s : Finset ι) (S : ι → Superop m n) :
    choi (∑ i ∈ s, S i) = ∑ i ∈ s, choi (S i) := by
  ext ks lt
  simp only [choi, Matrix.sum_apply]

/-- The Choi matrix of `a ↦ K a Kᴴ` is the rank-one operator `|K⟩⟨K|` of the reshaped `K`. -/
theorem choi_kraus (K : Matrix m n ℂ) :
    choi (kraus K) = vecMulVec (fun ks ↦ K ks.1 ks.2) (star fun ks ↦ K ks.1 ks.2) := by
  ext ks lt
  rfl

/-- `f ⊗ id` applied to the maximally entangled operator is the Choi matrix of `f`. -/
theorem apply_tensor_one_maxEntangled [Fintype n] [DecidableEq n] (S : Superop m n) :
    (tensor S (1 : Superop n n)).apply (maxEntangled n) = choi S := by
  ext ⟨k, s⟩ ⟨l, t⟩
  simp only [apply, tensor, maxEntangled, vecMulVec_apply, Pi.star_apply, Matrix.one_apply,
    Prod.mk.injEq, Fintype.sum_prod_type]
  simp only [apply_ite, star_one, star_zero, mul_one, mul_zero, ite_and]
  simp [Finset.sum_ite_eq, choi]

/-- A map in Kraus form has a positive semidefinite Choi matrix: a sum of rank-one positive
operators. -/
theorem IsKraus.choi_posSemidef {S : Superop m n} (hS : IsKraus S) : (choi S).PosSemidef := by
  obtain ⟨r, _, K, rfl⟩ := hS
  rw [choi_sum]
  exact posSemidef_sum _ fun i _ ↦ by
    rw [choi_kraus]
    exact posSemidef_vecMulVec_self_star _

/-- **A positive Choi matrix gives Kraus operators** (Choi's theorem). Factor the Choi matrix as
`Bᴴ B`; the rows of `B`, conjugated and reshaped, are Kraus operators. -/
theorem isKraus_of_choi_posSemidef [Finite m] [Finite n] {S : Superop m n}
    (h : (choi S).PosSemidef) : IsKraus S := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨m × n, inferInstance, fun r ↦ Matrix.of fun k s ↦ star (B r (k, s)), ?_⟩
  ext ⟨k, l⟩ ⟨s, t⟩
  have hkl : S (k, l) (s, t) = (star B * B) (k, s) (l, t) := congrFun (congrFun hB (k, s)) (l, t)
  rw [hkl, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [kraus_apply_entry, Matrix.of_apply, star_star, Matrix.star_apply]

/-- **Choi's theorem.** A superoperator has Kraus operators exactly when its Choi matrix is
positive semidefinite. -/
theorem isKraus_iff_choi_posSemidef [Finite m] [Finite n] (S : Superop m n) :
    IsKraus S ↔ (choi S).PosSemidef :=
  ⟨IsKraus.choi_posSemidef, isKraus_of_choi_posSemidef⟩

/-- **Complete positivity implies Kraus form.** Apply `f ⊗ id` to the maximally entangled
operator: the result is the Choi matrix, and it is positive. -/
theorem IsCompletelyPositive.isKraus [Finite m] [Fintype n] {S : Superop m n}
    (hS : IsCompletelyPositive S) : IsKraus S := by
  classical
  have hChoi := hS n (maxEntangled n) (maxEntangled_posSemidef n)
  rw [apply_tensor_one_maxEntangled] at hChoi
  exact isKraus_of_choi_posSemidef hChoi

/-- **Footnote 40 and Kraus form agree.** A superoperator is completely positive exactly when it
has Kraus operators. -/
theorem isKraus_iff_isCompletelyPositive [Finite m] [Fintype n] (S : Superop m n) :
    IsKraus S ↔ IsCompletelyPositive S :=
  ⟨IsKraus.isCompletelyPositive, IsCompletelyPositive.isKraus⟩

/-! ## Trace preservation -/

/-- A superoperator is **trace preserving** when `Tr(f(a)) = Tr(a)` for every operator `a`. A
**CPTP map**, or quantum channel, is completely positive and trace preserving. -/
def IsTracePreserving [Fintype m] [Fintype n] (S : Superop m n) : Prop :=
  ∀ a : Matrix n n ℂ, trace (S.apply a) = trace a

end Superop

end CompositionalAbstraction.Quantum
