import LeanInterp.SpectralIdentifiability.Matching

/-!
# Diagonalisable matrices, conditioning, separation, and the spectral distance

Paper: Dhor and Chen, arXiv 2608.10172, Section 6.1 (conditions (R4) and Assumption 3) and
Section 7.1 (the class `A(Δ, κ₀)`).

**The idea.** A matrix `A` is **diagonalisable** when `A = V D V⁻¹` with `D` diagonal. The columns
of `V` are eigenvectors, the diagonal of `D` lists the eigenvalues. The **condition number**
`κ₂(V) = ‖V‖ ‖V⁻¹‖` measures how far the eigenvectors are from orthogonal; it is `1` exactly for a
unitary `V` up to scale. Every perturbation bound of the paper pays a factor `κ₂(V)`. The
eigenvalues are **separated by `Δ`** when distinct ones differ by at least `Δ` (Assumption 3).
Norms of matrices are the `ℓ²` operator norm throughout.

The **spectral distance** of two matrices is the optimal matching distance of their eigenvalue
lists. It does not depend on how the lists are ordered (`spectralDistance_eq`).

## Main declarations

* `conditionNumber`, `IsSeparated`, `InSpectralClass`: `κ₂(V)`, Assumption 3, and the class
  `A(Δ, κ₀)` of Section 7.1.
* `isEigenvalueTuple_conj_diagonal`: the diagonal of `D` lists the eigenvalues of `V D V⁻¹`.
* `exists_perm_of_isEigenvalueTuple`: two eigenvalue lists of one matrix differ by a permutation.
* `spectralDistance`, `spectralDistance_eq`: the distance, computed from any eigenvalue lists.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- **The condition number** `κ₂(V) = ‖V‖₂ ‖V⁻¹‖₂` (condition (R4), equation (34)). -/
noncomputable def conditionNumber {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℂ) :
    ℝ :=
  ‖V‖ * ‖V⁻¹‖

/-- **Spectral separation** (Assumption 3, equation (21)). Any two entries of the eigenvalue list
with different indices differ by at least `Δ`. -/
def IsSeparated (a : Fin N → ℂ) (Δ : ℝ) : Prop :=
  ∀ i j, i ≠ j → Δ ≤ ‖a i - a j‖

/-- **The class `A(Δ, κ₀)`** (Section 7.1). Matrices `V D V⁻¹` with an invertible `V` of condition
number at most `κ₀`, and a diagonal `D` whose entries are separated by `Δ`. -/
def InSpectralClass (Δ κ₀ : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ (V : Matrix (Fin N) (Fin N) ℂ) (a : Fin N → ℂ), IsUnit V.det ∧
    A = V * diagonal a * V⁻¹ ∧ conditionNumber V ≤ κ₀ ∧ IsSeparated a Δ

/-- **The diagonal lists the eigenvalues.** For invertible `V`, the eigenvalues of `V D V⁻¹`
with multiplicity are the diagonal entries of `D`. -/
theorem isEigenvalueTuple_conj_diagonal {V : Matrix (Fin N) (Fin N) ℂ} (hV : IsUnit V.det)
    (a : Fin N → ℂ) : IsEigenvalueTuple (V * diagonal a * V⁻¹) a := by
  have hconj : (V * diagonal a * V⁻¹).charpoly = (diagonal a).charpoly :=
    charpoly_units_conj (nonsingInvUnit V hV) (diagonal a)
  rw [IsEigenvalueTuple, hconj, charpoly_diagonal,
    ← Finset.prod_map_val (s := Finset.univ) (fun i => X - C (a i)),
    ← Function.comp_def (fun z => X - C z) a, ← Multiset.map_map (fun z => X - C z) a,
    roots_multiset_prod_X_sub_C]

/-- **Two eigenvalue lists of one matrix differ by a permutation.** Both list the same multiset,
so we match equal values fibre by fibre. -/
theorem exists_perm_of_isEigenvalueTuple {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {a b : Fin N → ℂ} (ha : IsEigenvalueTuple A a)
    (hb : IsEigenvalueTuple A b) : ∃ σ : Equiv.Perm (Fin N), b = a ∘ σ := by
  have hab : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := ha.trans hb.symm
  have hcard : ∀ z, Fintype.card {k // b k = z} = Fintype.card {k // a k = z} := by
    intro z
    have h := congrArg (Multiset.count z) hab
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Multiset.count_map, eq_comm, Finset.filter_val] using h.symm
  let e : ∀ z, {k // b k = z} ≃ {k // a k = z} := fun z => Fintype.equivOfCardEq (hcard z)
  exact ⟨Equiv.ofFiberEquiv e, funext fun k => (Equiv.ofFiberEquiv_map e k).symm⟩

/-- **The spectral distance** of two `N × N` matrices: the optimal matching distance between
their eigenvalue lists (Lemma 6.7 and Theorem 7.1). The lists are chosen once and for all; the
value does not depend on the choice (`spectralDistance_eq`). -/
noncomputable def spectralDistance (A B : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  matchingDistance (exists_isEigenvalueTuple A (Fintype.card_fin N)).choose
    (exists_isEigenvalueTuple B (Fintype.card_fin N)).choose

/-- **The spectral distance from any eigenvalue lists.** -/
theorem spectralDistance_eq {A B : Matrix (Fin N) (Fin N) ℂ} {a b : Fin N → ℂ}
    (ha : IsEigenvalueTuple A a) (hb : IsEigenvalueTuple B b) :
    spectralDistance A B = matchingDistance a b := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_isEigenvalueTuple ha
    (exists_isEigenvalueTuple A (Fintype.card_fin N)).choose_spec
  obtain ⟨τ, hτ⟩ := exists_perm_of_isEigenvalueTuple hb
    (exists_isEigenvalueTuple B (Fintype.card_fin N)).choose_spec
  rw [spectralDistance, hσ, hτ, matchingDistance_comp_perm_left, matchingDistance_comp_perm_right]

/-- The spectral distance satisfies the triangle inequality. -/
theorem spectralDistance_triangle (A B C : Matrix (Fin N) (Fin N) ℂ) :
    spectralDistance A C ≤ spectralDistance A B + spectralDistance B C :=
  matchingDistance_triangle _ _ _

end LeanInterp.SpectralIdentifiability
