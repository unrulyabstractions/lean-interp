import LeanInterp.TextMagnitude.Homology.Generators
import LeanInterp.TextMagnitude.Homology.Faces
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The magnitude complex and magnitude homology (Section 3.13)

Here `M` is the set of texts with the distance `d(x, y) = -ln π(y | x)` (Section 2.17). The
chain group `MC_{k,ℓ}` is the free abelian group on the generators `G_{k,ℓ}`: tuples
`(y₀, …, y_k)` with distinct neighbours and total length `ℓ` (see `Generators`).

Fix a length `ℓ ∈ [0, ∞)`. The **magnitude complex** of `M` at length `ℓ` is the sequence of
chain groups `MC_{k,ℓ}`, `k = 0, 1, 2, …`, joined by **differentials**
`∂_k : MC_{k,ℓ} → MC_{k-1,ℓ}`. The differential deletes the inner entries of a tuple one at a
time, with alternating signs:

`∂_k = ∑_{0 < i < k} (-1)^i ∂_k^i`.

Here `∂_k^i (y₀, …, y_k)` drops `y_i` when `y_i` lies on a shortest route from `y_{i-1}` to
`y_{i+1}`, that is when `d(y_{i-1}, y_i) + d(y_i, y_{i+1}) = d(y_{i-1}, y_{i+1})`. Otherwise
it is `0`. The ends are never deleted: `∂_k^0 = ∂_k^k = 0`. This condition keeps the total
length at `ℓ`.

Applying the differential twice gives zero (`boundary_comp_boundary`). So every **boundary**
(a chain in the image of `∂_{k+1}`) is a **cycle** (a chain in the kernel of `∂_k`). The
**magnitude homology** `H_{k,ℓ} = ker ∂_k / im ∂_{k+1}` is the group of cycles, where two
cycles count as equal when they differ by a boundary. It is zero exactly when every cycle is a
boundary.

Indexing: in Lean, `boundary N k ℓ` is the paper's `∂_{k+1}`. It lowers the degree from
`k + 1` to `k`.

In `M` every generator is a strict chain of prefixes. So the condition always holds, and the
differential simply deletes inner entries (`face_of_isGenerator`).

Main declarations:

* `LanguageModel.face`: the map `∂_k^i`, defined as in the paper.
* `LanguageModel.boundary`: the differential, as a `ℤ`-linear map `MC_{k+1,ℓ} → MC_{k,ℓ}`.
* `LanguageModel.boundary_comp_boundary`: `∂ ∘ ∂ = 0`.
* `LanguageModel.cycles`, `LanguageModel.boundaries`, `LanguageModel.Homology`: `H_{k,ℓ}`.
-/

namespace TextMagnitude

open scoped ENNReal NNReal

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-! ### The face maps -/

/-- **The face map `∂_{k+1}^i`** (Section 3.13) on a tuple `(y₀, …, y_{k+1})`. At an inner
index `i` it deletes `y_i` when `d(y_{i-1}, y_i) + d(y_i, y_{i+1}) = d(y_{i-1}, y_{i+1})`,
and gives `0` otherwise. At the two ends it is `0`. The result is a chain of degree `k`. If the
shorter tuple were not a generator, its chain would also be `0` (`tupleChain`); for a
generator this never happens (`isGenerator_removeNth`). -/
noncomputable def face {k : ℕ} (ℓ : ℝ≥0) (i : Fin (k + 2)) (y : Fin (k + 2) → Text A N) :
    p.Chains N k ℓ :=
  open scoped Classical in
  if IsInnerIndex i ∧
      p.dist (y (i - 1)) (y i) + p.dist (y i) (y (i + 1)) = p.dist (y (i - 1)) (y (i + 1))
  then p.tupleChain ℓ (i.removeNth y) else 0

/-- **Every inner entry of a chain of prefixes lies on a shortest route.** If `y` is monotone
(`y₀ ≤ y₁ ≤ ⋯`) and `i` is inner, then
`d(y_{i-1}, y_i) + d(y_i, y_{i+1}) = d(y_{i-1}, y_{i+1})`. Equation 6 multiplies the
probabilities along the chain, and `-ln` turns that product into this sum. -/
theorem dist_add_dist_of_isInnerIndex {k : ℕ} {y : Fin (k + 2) → Text A N}
    (hy : Monotone y) {i : Fin (k + 2)} (hi : IsInnerIndex i) :
    p.dist (y (i - 1)) (y i) + p.dist (y i) (y (i + 1)) = p.dist (y (i - 1)) (y (i + 1)) := by
  have hne : i ≠ 0 := fun h => by simp [h, isInnerIndex_iff] at hi
  have hprev : i - 1 ≤ i := by
    rw [Fin.le_def, Fin.val_sub_one_of_ne_zero hne]
    omega
  have hnext : i ≤ i + 1 := by
    rw [Fin.le_def, Fin.val_add_one_of_lt' (by rw [isInnerIndex_iff] at hi; omega)]
    omega
  exact p.dist_add_dist_of_le (hy hprev) (hy hnext)

/-- **Deleting an inner entry of a generator gives a generator** of one degree less and the
same length. The chain stays strict, and its ends do not move. -/
theorem isGenerator_removeNth {k : ℕ} {ℓ : ℝ≥0} {y : Fin (k + 2) → Text A N}
    (hy : p.IsGenerator (k + 1) ℓ y) {i : Fin (k + 2)} (hi : IsInnerIndex i) :
    p.IsGenerator k ℓ (i.removeNth y) := by
  obtain ⟨hmono, hdist⟩ := p.isGenerator_iff.1 hy
  rw [isInnerIndex_iff] at hi
  refine p.isGenerator_iff.2 ⟨hmono.comp (Fin.strictMono_succAbove i), ?_⟩
  have h0 : i.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero (fun h => by simp [h] at hi)
  have hlast : i.succAbove (Fin.last k) = Fin.last (k + 1) :=
    Fin.succAbove_ne_last_last (fun h => by simp [h] at hi)
  simpa only [Fin.removeNth, h0, hlast] using hdist

/-- **In `M`, the face maps of a generator just delete.** For a generator `y`, the face map
`∂^i` deletes `y_i` at every inner index `i`. The shortest-route condition always holds. -/
theorem face_of_isGenerator {k : ℕ} {ℓ : ℝ≥0} {y : Fin (k + 2) → Text A N}
    (hy : p.IsGenerator (k + 1) ℓ y) (i : Fin (k + 2)) :
    p.face ℓ i y = if IsInnerIndex i then p.tupleChain ℓ (i.removeNth y) else 0 := by
  unfold face
  by_cases hi : IsInnerIndex i
  · have htri := p.dist_add_dist_of_isInnerIndex (p.isGenerator_iff.1 hy).1.monotone hi
    simp [hi, htri]
  · simp [hi]

/-! ### The differential -/

/-- **The differential of a tuple**: `∂_{k+1} (y₀, …, y_{k+1}) = ∑_i (-1)^i ∂^i (y₀, …)`
(Section 3.13). The end terms `i = 0` and `i = k + 1` vanish, so this is the paper's sum over
`0 < i < k + 1`. -/
noncomputable def boundaryOfTuple {k : ℕ} (ℓ : ℝ≥0) (y : Fin (k + 2) → Text A N) :
    p.Chains N k ℓ :=
  ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) • p.face ℓ i y

variable (N) in
/-- **The differential `∂_{k+1} : MC_{k+1,ℓ} → MC_{k,ℓ}`** (Section 3.13). It is the
`ℤ`-linear map that sends each generator to the alternating sum of its faces. -/
noncomputable def boundary (k : ℕ) (ℓ : ℝ≥0) : p.Chains N (k + 1) ℓ →ₗ[ℤ] p.Chains N k ℓ :=
  Finsupp.linearCombination ℤ fun y => p.boundaryOfTuple ℓ y.val

/-- The differential of a generator is the alternating sum of its faces. -/
theorem boundary_single {k : ℕ} {ℓ : ℝ≥0} (y : p.Generator N (k + 1) ℓ) :
    p.boundary N k ℓ (Finsupp.single y 1) = p.boundaryOfTuple ℓ y.val := by
  simp [boundary]

/-- The differential of the chain of a generator `y` is the alternating sum of the tuples
obtained by deleting one inner entry of `y`. -/
theorem boundary_tupleChain {k : ℕ} {ℓ : ℝ≥0} {y : Fin (k + 2) → Text A N}
    (hy : p.IsGenerator (k + 1) ℓ y) :
    p.boundary N k ℓ (p.tupleChain ℓ y) = ∑ i : Fin (k + 2),
      ((-1 : ℤ) ^ (i : ℕ)) • if IsInnerIndex i then p.tupleChain ℓ (i.removeNth y) else 0 := by
  rw [p.tupleChain_of_isGenerator hy, boundary_single]
  simp only [boundaryOfTuple, p.face_of_isGenerator hy]

/-- **One signed summand of `∂(∂ y)`.** Apply the differential to the face of `y` that deletes
entry `i`, with its sign. The result is the sum over `j` of the tuples with entries `i` and
then `j` deleted, with sign `(-1)^(i + j)`. Terms where `i` or `j` is not inner are `0`. -/
theorem smul_boundary_face {k : ℕ} {ℓ : ℝ≥0} {y : Fin (k + 3) → Text A N}
    (hy : p.IsGenerator (k + 2) ℓ y) (i : Fin (k + 3)) :
    ((-1 : ℤ) ^ (i : ℕ)) • p.boundary N k ℓ
        (if IsInnerIndex i then p.tupleChain ℓ (i.removeNth y) else 0) =
      ∑ j : Fin (k + 2), ((-1 : ℤ) ^ ((i : ℕ) + j)) •
        (if IsInnerIndex i ∧ IsInnerIndex j then
          p.tupleChain ℓ (j.removeNth (i.removeNth y)) else 0) := by
  by_cases hi : IsInnerIndex i
  · simp only [hi, true_and, ↓reduceIte]
    rw [p.boundary_tupleChain (p.isGenerator_removeNth hy hi), Finset.smul_sum]
    simp only [smul_smul, pow_add]
  · simp [hi]

/-- **`∂ ∘ ∂ = 0`** (Section 3.13). The magnitude complex is a chain complex: the boundary of
a boundary is zero. Deleting two inner entries in either order gives the same tuple with
opposite signs, so all terms cancel (`sum_sum_inner_removeNth_eq_zero`). -/
theorem boundary_comp_boundary (k : ℕ) (ℓ : ℝ≥0) :
    (p.boundary N k ℓ).comp (p.boundary N (k + 1) ℓ) = 0 := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [← p.tupleChain_val y, p.boundary_tupleChain y.property, map_sum]
  simp only [map_zsmul]
  rw [Finset.sum_congr rfl fun i _ => p.smul_boundary_face y.property i]
  exact sum_sum_inner_removeNth_eq_zero (p.tupleChain ℓ) y.val

/-- `∂ (∂ c) = 0` for every chain `c`. -/
theorem boundary_boundary {k : ℕ} {ℓ : ℝ≥0} (c : p.Chains N (k + 2) ℓ) :
    p.boundary N k ℓ (p.boundary N (k + 1) ℓ c) = 0 :=
  LinearMap.congr_fun (p.boundary_comp_boundary k ℓ) c

/-! ### Cycles, boundaries and homology -/

variable (N) in
/-- **The cycles `ker ∂_k`** (Section 3.13): the chains of degree `k` with zero boundary.
There is no map out of degree `0` in Lean, so we take every chain of degree `0` as a cycle.
This matches the paper's `∂_0 = 0`. -/
noncomputable def cycles (k : ℕ) (ℓ : ℝ≥0) : Submodule ℤ (p.Chains N k ℓ) :=
  match k with
  | 0 => ⊤
  | k + 1 => LinearMap.ker (p.boundary N k ℓ)

/-- Every chain of degree `0` is a cycle. -/
@[simp] theorem cycles_zero (ℓ : ℝ≥0) : p.cycles N 0 ℓ = ⊤ := rfl

/-- A chain of degree `k + 1` is a cycle exactly when its differential is `0`. -/
theorem mem_cycles_succ {k : ℕ} {ℓ : ℝ≥0} {c : p.Chains N (k + 1) ℓ} :
    c ∈ p.cycles N (k + 1) ℓ ↔ p.boundary N k ℓ c = 0 := Iff.rfl

variable (N) in
/-- **The boundaries `im ∂_{k+1}`** (Section 3.13): the chains of degree `k` that are
differentials of chains of degree `k + 1`. -/
noncomputable def boundaries (k : ℕ) (ℓ : ℝ≥0) : Submodule ℤ (p.Chains N k ℓ) :=
  LinearMap.range (p.boundary N k ℓ)

/-- **Every boundary is a cycle**, because `∂ ∘ ∂ = 0`. -/
theorem boundaries_le_cycles (k : ℕ) (ℓ : ℝ≥0) : p.boundaries N k ℓ ≤ p.cycles N k ℓ := by
  rintro _ ⟨c, rfl⟩
  cases k with
  | zero => trivial
  | succ k => exact p.boundary_boundary c

variable (N) in
/-- **Magnitude homology `H_{k,ℓ}(M) = ker ∂_k / im ∂_{k+1}`** (Section 3.13). It is the
quotient of the cycles by the boundaries, as a `ℤ`-module. Two cycles give the same class
when they differ by a boundary. -/
abbrev Homology (k : ℕ) (ℓ : ℝ≥0) : Type _ :=
  p.cycles N k ℓ ⧸ (p.boundaries N k ℓ).comap (p.cycles N k ℓ).subtype

/-- **Homology vanishes when every cycle is a boundary.** `Subsingleton` means the group has
at most one element, so it is the zero group. -/
theorem subsingleton_homology_iff {k : ℕ} {ℓ : ℝ≥0} :
    Subsingleton (p.Homology N k ℓ) ↔ p.cycles N k ℓ ≤ p.boundaries N k ℓ := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]

end LanguageModel

end TextMagnitude
