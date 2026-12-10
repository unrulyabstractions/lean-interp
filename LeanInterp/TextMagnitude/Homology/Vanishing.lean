import LeanInterp.TextMagnitude.Homology.Complex
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Higher magnitude homology vanishes (the conjecture at the end of Remark 3.15)

The paper conjectures that the magnitude homology groups `H_{k,ℓ}(M)` vanish for `k ≥ 2`.
We prove it, with integer coefficients, for every language model, every cutoff `N` and every
length `ℓ`.

Recall the setting. A text is `⊥` followed by ordinary tokens of `A`, possibly ended by the
stop symbol `†`. Its length counts `⊥` and `†` as one symbol each. `M` is the set of texts
with the distance `d(x, y) = -ln π(y | x)`. A generator is a strict chain of prefixes with
total length `ℓ` (`Generators`).

**The idea.** Fix a generator `y = (y₀, y₁, …, y_k)` with `k ≥ 2`. Its texts form a strict
chain of prefixes, so `y_k` is at least two symbols longer than `y₀`. Let `v` be the prefix of
`y_k` that is one symbol longer than `y₀`. We call `v` the **step** from `y₀` toward `y_k`
(`stepToward`, built from `Text.coverToward`). Every `y_i` with `i ≥ 1` extends `v`, since the
prefixes of `y_k` are totally ordered. So `v` can always be inserted after `y₀`. The
**cone map** `h` does this:

* `h(y₀, y₁, …, y_k) = (y₀, v, y₁, …, y_k)` when `y₁ ≠ v`,
* `h(y) = 0` when `y₁ = v` (then `v` is already there).

The inserted text lies on a shortest route (Equation 6), so `h` keeps the length `ℓ`. A
direct computation gives `∂ h + h ∂ = -id` in every degree `k ≥ 2`. The sign is minus because
`v` sits at index `1`, and deleting it from `h y` carries the sign `(-1)^1`. This makes `h` a
**contracting homotopy**: a cycle `c` (with `∂ c = 0`) satisfies `c = ∂(-h c)`, so it is a
boundary. Hence `H_{k,ℓ} = 0`.

Main declarations:

* `Text.coverToward`: the prefix `v` of `b` one symbol longer than `a`.
* `LanguageModel.homotopy`: the cone map `h : MC_{k+1,ℓ} → MC_{k+2,ℓ}`.
* `LanguageModel.boundary_homotopy_add_homotopy_boundary`: `∂ h + h ∂ = -id` in degrees `≥ 2`.
* `LanguageModel.subsingleton_homology_of_two_le`: `H_{k,ℓ}(M) = 0` for `k ≥ 2`.
-/

namespace TextMagnitude

open scoped ENNReal NNReal

namespace Text

variable {A : Type*} {N : ℕ}

/-- **The first step from `a` toward `b`**: the unfinished prefix of `b` with one more
ordinary token than `a`. When `a < b` and `b` is at least two symbols longer than `a`, this is
the text `v` with `a ⋖ v ≤ b`. The gap of two symbols matters: if `b` were `a` followed by
`†` only, no unfinished text would lie strictly above `a` and below or at `b`. -/
def coverToward (a b : Text A N) : Text A N where
  body := b.body.take (a.body.length + 1)
  finished := false
  length_le := by
    have h₁ := b.length_le
    have h₂ := List.length_take_le' (a.body.length + 1) b.body
    simp only [stringLength, Bool.toNat_false] at h₁ ⊢
    omega

/-- If `b` is at least two symbols longer than its prefix `a`, then `b` has at least one
more ordinary token than `a`. -/
theorem body_length_lt_of_lt {a b : Text A N} (hab : a < b) (hlen : a.length + 2 ≤ b.length) :
    a.body.length + 1 ≤ b.body.length := by
  have ha := finished_eq_false_of_lt hab
  have hb := Bool.toNat_le b.finished
  rw [length_eq, length_eq, ha, Bool.toNat_false] at hlen
  omega

/-- The step `coverToward a b` has exactly one more token than `a`. -/
theorem coverToward_body_length {a b : Text A N} (hab : a < b)
    (hlen : a.length + 2 ≤ b.length) :
    (coverToward a b).body.length = a.body.length + 1 := by
  have := body_length_lt_of_lt hab hlen
  simp only [coverToward, List.length_take]
  omega

/-- **The step extends `a`**: `a < coverToward a b`. -/
theorem lt_coverToward {a b : Text A N} (hab : a < b) (hlen : a.length + 2 ≤ b.length) :
    a < coverToward a b := by
  have ha := finished_eq_false_of_lt hab
  have hlen' := coverToward_body_length hab hlen
  refine lt_of_le_of_ne ((le_iff_of_unfinished ha).2 ?_) fun h => ?_
  · exact List.prefix_take_iff.2 ⟨body_prefix_of_le hab.le, by omega⟩
  · rw [← h] at hlen'
    omega

/-- **Every text strictly between `a` and `b` extends the step**: if `a < c ≤ b`, then
`coverToward a b ≤ c`. The prefixes of `b` are totally ordered by length, and `c` is at least
as long as the step. -/
theorem coverToward_le {a b c : Text A N} (hab : a < b) (hlen : a.length + 2 ≤ b.length)
    (hac : a < c) (hcb : c ≤ b) : coverToward a b ≤ c := by
  rw [le_iff_of_unfinished rfl]
  rcases le_iff.1 hcb with rfl | ⟨hc, hcb'⟩
  · exact List.take_prefix _ _
  have hl := length_lt_length hac
  rw [length_eq, length_eq, finished_eq_false_of_lt hac, hc] at hl
  rw [List.prefix_iff_eq_take.1 hcb']
  refine List.prefix_take_iff.2 ⟨List.take_prefix _ _, ?_⟩
  simp only [coverToward, List.length_take, Bool.toNat_false] at hl ⊢
  omega

end Text

namespace LanguageModel

/-! ### Tuples with fixed ends -/

section Tuples

variable {A : Type*} {N : ℕ}

/-- **The step `v` of a tuple**: `coverToward (y₀) (y_k)`, the first step from the first
entry toward the last entry. -/
def stepToward {k : ℕ} (y : Fin (k + 1) → Text A N) : Text A N :=
  Text.coverToward (y 0) (y (Fin.last k))

/-- Deleting an inner entry keeps the first entry. -/
theorem removeNth_apply_zero {k : ℕ} {y : Fin (k + 2) → Text A N} {i : Fin (k + 2)}
    (hi : IsInnerIndex i) : i.removeNth y 0 = y 0 := by
  rw [Fin.removeNth, Fin.succAbove_ne_zero_zero]
  rintro rfl
  simp [isInnerIndex_iff] at hi

/-- Deleting an inner entry keeps the last entry. -/
theorem removeNth_apply_last {k : ℕ} {y : Fin (k + 2) → Text A N} {i : Fin (k + 2)}
    (hi : IsInnerIndex i) : i.removeNth y (Fin.last k) = y (Fin.last (k + 1)) := by
  rw [Fin.removeNth, Fin.succAbove_ne_last_last]
  rintro rfl
  simp [isInnerIndex_iff] at hi

/-- Deleting an inner entry does not change the step between the ends. -/
theorem stepToward_removeNth {k : ℕ} {y : Fin (k + 2) → Text A N} {i : Fin (k + 2)}
    (hi : IsInnerIndex i) : stepToward (i.removeNth y) = stepToward y := by
  simp only [stepToward, removeNth_apply_zero hi, removeNth_apply_last hi]

/-- After deleting any entry `i` of a tuple, the new index `1` points at the old index `1`
or later. -/
theorem one_le_succAbove_one {m : ℕ} (i : Fin (m + 3)) : (1 : Fin (m + 3)) ≤ i.succAbove 1 := by
  rcases lt_or_ge (Fin.castSucc 1) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.castSucc_one]
  · rw [Fin.succAbove_of_le_castSucc _ _ h, ← Fin.castSucc_one]
    exact Fin.castSucc_lt_succ.le

end Tuples

variable {A : Type*} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-! ### The cone map -/

/-- **The cone of a tuple** `(y₀, y₁, …, y_{k+1})`. When the ends are at least two symbols
apart and `y₁` is not the step `v` from `y₀` toward `y_{k+1}`, it is the tuple
`(y₀, v, y₁, …, y_{k+1})`. Otherwise it is `0`. If the new tuple were not a generator, its
chain would also be `0` (`tupleChain`); for a generator this never happens
(`isGenerator_insertSecond`). -/
noncomputable def coneTuple {k : ℕ} (ℓ : ℝ≥0) (y : Fin (k + 2) → Text A N) :
    p.Chains N (k + 2) ℓ :=
  open scoped Classical in
  if (y 0).length + 2 ≤ (y (Fin.last (k + 1))).length ∧ y 1 ≠ stepToward y then
    p.tupleChain ℓ (insertSecond (stepToward y) y) else 0

variable (N) in
/-- **The cone map `h : MC_{k+1,ℓ} → MC_{k+2,ℓ}`**: the `ℤ`-linear map that sends each
generator to its cone. We call it `homotopy` because it is the contracting homotopy of this
file. -/
noncomputable def homotopy (k : ℕ) (ℓ : ℝ≥0) : p.Chains N (k + 1) ℓ →ₗ[ℤ] p.Chains N (k + 2) ℓ :=
  Finsupp.linearCombination ℤ fun y => p.coneTuple ℓ y.val

/-- The cone map sends the basis element of a generator to its cone. -/
theorem homotopy_tupleChain {k : ℕ} {ℓ : ℝ≥0} {y : Fin (k + 2) → Text A N}
    (hy : p.IsGenerator (k + 1) ℓ y) : p.homotopy N k ℓ (p.tupleChain ℓ y) = p.coneTuple ℓ y := by
  simp [p.tupleChain_of_isGenerator hy, homotopy]

/-- **The cone of a generator is a generator** of the same length. The inserted step `v`
satisfies `y₀ < v < y₁`, so the chain stays strict and its ends do not move. -/
theorem isGenerator_insertSecond {k : ℕ} {ℓ : ℝ≥0} {y : Fin (k + 2) → Text A N}
    (hy : p.IsGenerator (k + 1) ℓ y) (hlen : (y 0).length + 2 ≤ (y (Fin.last (k + 1))).length)
    (hne : y 1 ≠ stepToward y) : p.IsGenerator (k + 2) ℓ (insertSecond (stepToward y) y) := by
  obtain ⟨hmono, hdist⟩ := p.isGenerator_iff.1 hy
  have hends : y 0 < y (Fin.last (k + 1)) := hmono (Fin.last_pos)
  have hv₀ : y 0 < stepToward y := Text.lt_coverToward hends hlen
  have hv₁ : stepToward y < y 1 := lt_of_le_of_ne
    (Text.coverToward_le hends hlen (hmono Fin.zero_lt_one) (hmono.monotone (Fin.le_last _)))
    (Ne.symm hne)
  refine p.isGenerator_iff.2 ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, by simpa using hdist⟩
  -- The steps of `(y₀, v, y₁, …)`: first `y₀ < v`, then `v < y₁`, then the old steps of `y`.
  cases i using Fin.cases with
  | zero => simpa using hv₀
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      change insertSecond _ y 1 < insertSecond _ y (Fin.succ (Fin.succ 0))
      rw [insertSecond_one, insertSecond_succ_succ]
      exact hv₁
    | succ j =>
      rw [← Fin.succ_castSucc, ← Fin.succ_castSucc, insertSecond_succ_succ,
        insertSecond_succ_succ]
      exact hmono (Fin.castSucc_lt_succ (i := j.succ))

/-! ### The contracting homotopy -/

/-- The cone map applied to the boundary of a generator: the signed sum of the cones of its
faces. -/
theorem homotopy_boundary_tupleChain {n : ℕ} {ℓ : ℝ≥0} {y : Fin (n + 3) → Text A N}
    (hy : p.IsGenerator (n + 2) ℓ y) :
    p.homotopy N n ℓ (p.boundary N (n + 1) ℓ (p.tupleChain ℓ y)) = ∑ i : Fin (n + 3),
      ((-1 : ℤ) ^ (i : ℕ)) • if IsInnerIndex i then p.coneTuple ℓ (i.removeNth y) else 0 := by
  rw [p.boundary_tupleChain hy, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  by_cases hi : IsInnerIndex i
  · simp only [hi, ↓reduceIte, p.homotopy_tupleChain (p.isGenerator_removeNth hy hi)]
  · simp [hi]

/-- The ends of a generator of degree at least `2` are at least two symbols apart. -/
theorem length_add_two_le {n : ℕ} {ℓ : ℝ≥0} {y : Fin (n + 3) → Text A N}
    (hy : p.IsGenerator (n + 2) ℓ y) : (y 0).length + 2 ≤ (y (Fin.last (n + 2))).length := by
  have := length_add_le_length_last (p.isGenerator_iff.1 hy).1
  omega

/-- The cone of a face of a generator `y`, when `y₁` differs from the step `v`: it inserts
`v` into the face. The face has the same ends, and its second entry is at least `y₁ > v`. -/
theorem coneTuple_removeNth_of_ne {n : ℕ} {ℓ : ℝ≥0} {y : Fin (n + 3) → Text A N}
    (hy : p.IsGenerator (n + 2) ℓ y) (hne : y 1 ≠ stepToward y) {i : Fin (n + 3)}
    (hi : IsInnerIndex i) :
    p.coneTuple ℓ (i.removeNth y) =
      p.tupleChain ℓ (insertSecond (stepToward y) (i.removeNth y)) := by
  have hmono := (p.isGenerator_iff.1 hy).1
  have hlen := p.length_add_two_le hy
  have hends : y 0 < y (Fin.last (n + 2)) := hmono Fin.last_pos
  have hv : stepToward y < y 1 := lt_of_le_of_ne
    (Text.coverToward_le hends hlen (hmono Fin.zero_lt_one) (hmono.monotone (Fin.le_last _)))
    (Ne.symm hne)
  have hsecond : i.removeNth y 1 ≠ stepToward y :=
    (lt_of_lt_of_le hv (hmono.monotone (one_le_succAbove_one i))).ne'
  rw [coneTuple, stepToward_removeNth hi, removeNth_apply_zero hi, removeNth_apply_last hi,
    ite_eq_left ⟨hlen, hsecond⟩]

/-- If `y₁` is already the step `v`, the cone of the face that deletes `y_i`, `i ≥ 2`, is
`0`: that face still has second entry `y₁ = v`. -/
theorem coneTuple_removeNth_of_eq {n : ℕ} {ℓ : ℝ≥0} {y : Fin (n + 3) → Text A N}
    (heq : y 1 = stepToward y) (j : Fin (n + 1)) (hi : IsInnerIndex j.succ.succ) :
    p.coneTuple ℓ (j.succ.succ.removeNth y) = 0 := by
  have h1 : j.succ.succ.succAbove 1 = 1 :=
    Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)
  have hsecond : j.succ.succ.removeNth y 1 = stepToward (j.succ.succ.removeNth y) := by
    rw [stepToward_removeNth hi, Fin.removeNth, h1, heq]
  rw [coneTuple, ite_eq_right fun h => h.2 hsecond]

/-- If `y₁` is already the step `v`, the cone of the face that deletes `y₁` is `y` itself:
the cone puts `v = y₁` back. -/
theorem coneTuple_removeNth_one_of_eq {n : ℕ} {ℓ : ℝ≥0} {y : Fin (n + 3) → Text A N}
    (hy : p.IsGenerator (n + 2) ℓ y) (heq : y 1 = stepToward y) :
    p.coneTuple ℓ ((1 : Fin (n + 3)).removeNth y) = p.tupleChain ℓ y := by
  have hmono := (p.isGenerator_iff.1 hy).1
  have hi : IsInnerIndex (1 : Fin (n + 3)) := by simp [isInnerIndex_iff]
  have h1 : (1 : Fin (n + 3)).succAbove 1 = 2 :=
    Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp)
  have hsecond : (1 : Fin (n + 3)).removeNth y 1 ≠ stepToward y := by
    rw [Fin.removeNth, h1, ← heq]
    exact (hmono (by rw [Fin.lt_def]; simp [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)])).ne'
  rw [coneTuple, stepToward_removeNth hi, removeNth_apply_zero hi, removeNth_apply_last hi,
    ite_eq_left ⟨p.length_add_two_le hy, hsecond⟩, ← heq, insertSecond_removeNth_one]

/-- **Matching faces cancel** (case `y₁ ≠ v`). Deleting the entry `y_{j+1}` from the cone
`h y = (y₀, v, y₁, …)` gives the cone of the face of `y` that deletes `y_{j+1}`. In `h y` the
entry sits one place later, so the two terms carry opposite signs and cancel. -/
theorem face_cone_cancel {n : ℕ} {ℓ : ℝ≥0} {y : Fin (n + 3) → Text A N}
    (hy : p.IsGenerator (n + 2) ℓ y) (hne : y 1 ≠ stepToward y) (j : Fin (n + 2)) :
    ((-1 : ℤ) ^ ((j.succ.succ : Fin (n + 4)) : ℕ)) • (if IsInnerIndex j.succ.succ then
        p.tupleChain ℓ (j.succ.succ.removeNth (insertSecond (stepToward y) y)) else 0) +
      ((-1 : ℤ) ^ ((j.succ : Fin (n + 3)) : ℕ)) • (if IsInnerIndex j.succ then
        p.coneTuple ℓ (j.succ.removeNth y) else 0) = 0 := by
  have hiff : IsInnerIndex j.succ.succ ↔ IsInnerIndex j.succ := by
    simp only [isInnerIndex_iff, Fin.val_succ]
    omega
  by_cases hj : IsInnerIndex j.succ
  · rw [ite_eq_left (hiff.2 hj), ite_eq_left hj, removeNth_insertSecond,
      p.coneTuple_removeNth_of_ne hy hne hj, ← add_smul]
    convert zero_smul ℤ _
    simp only [Fin.val_succ]
    ring
  · rw [ite_eq_right (mt hiff.1 hj), ite_eq_right hj, smul_zero, smul_zero, add_zero]

/-- **The homotopy identity on one generator**: `∂ (h y) + h (∂ y) = -y` for a generator `y`
of degree at least `2`. -/
theorem boundary_coneTuple_add {n : ℕ} {ℓ : ℝ≥0} {y : Fin (n + 3) → Text A N}
    (hy : p.IsGenerator (n + 2) ℓ y) :
    p.boundary N (n + 2) ℓ (p.coneTuple ℓ y) +
      p.homotopy N n ℓ (p.boundary N (n + 1) ℓ (p.tupleChain ℓ y)) = -p.tupleChain ℓ y := by
  have hlen := p.length_add_two_le hy
  -- The first entry is never deleted, and the second one is.
  have hzero : ¬ IsInnerIndex (0 : Fin (n + 3)) := by simp [isInnerIndex_iff]
  have hzero' : ¬ IsInnerIndex (0 : Fin (n + 4)) := by simp [isInnerIndex_iff]
  have hone : IsInnerIndex (Fin.succ 0 : Fin (n + 3)) := by simp [isInnerIndex_iff]
  have hone' : IsInnerIndex (Fin.succ 0 : Fin (n + 4)) := by simp [isInnerIndex_iff]
  rw [p.homotopy_boundary_tupleChain hy, Fin.sum_univ_succ, ite_eq_right hzero, smul_zero,
    zero_add]
  by_cases heq : y 1 = stepToward y
  · -- `y₁` is the step `v`, so `h y = 0`. Only the face deleting `y₁` has a nonzero cone,
    -- and that cone is `y` itself, with sign `(-1)^1`.
    have hrest : ∀ j : Fin (n + 1), ((-1 : ℤ) ^ ((j.succ.succ : Fin (n + 3)) : ℕ)) •
        (if IsInnerIndex j.succ.succ then p.coneTuple ℓ (j.succ.succ.removeNth y) else 0) =
          0 := by
      intro j
      by_cases hj : IsInnerIndex j.succ.succ
      · rw [ite_eq_left hj, p.coneTuple_removeNth_of_eq heq j hj, smul_zero]
      · rw [ite_eq_right hj, smul_zero]
    rw [coneTuple, ite_eq_right fun h => h.2 heq, map_zero, zero_add, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun j _ => hrest j, add_zero, ite_eq_left hone, Fin.succ_zero_eq_one,
      p.coneTuple_removeNth_one_of_eq hy heq]
    simp
  · -- `h y` inserts the step `v`. Deleting `v` again gives `y`, with sign `(-1)^1`. Every
    -- other face of `h y` cancels a term of `h (∂ y)` (`face_cone_cancel`).
    have hz := p.isGenerator_insertSecond hy hlen heq
    rw [coneTuple, ite_eq_left ⟨hlen, heq⟩, p.boundary_tupleChain hz, Fin.sum_univ_succ,
      Fin.sum_univ_succ, ite_eq_right hzero', ite_eq_left hone', smul_zero, zero_add,
      add_assoc, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero fun j _ => p.face_cone_cancel hy heq j, add_zero,
      Fin.succ_zero_eq_one, removeNth_one_insertSecond]
    simp

variable (N) in
/-- **The contracting homotopy: `∂ h + h ∂ = -id`** on `MC_{n+2,ℓ}`, in every degree
`n + 2 ≥ 2`. -/
theorem boundary_homotopy_add_homotopy_boundary (n : ℕ) (ℓ : ℝ≥0) :
    (p.boundary N (n + 2) ℓ).comp (p.homotopy N (n + 1) ℓ) +
      (p.homotopy N n ℓ).comp (p.boundary N (n + 1) ℓ) = -LinearMap.id := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    LinearMap.neg_apply, LinearMap.id_apply]
  rw [← tupleChain_val, p.homotopy_tupleChain y.property, p.boundary_coneTuple_add y.property]

/-- **Every cycle of degree `k ≥ 2` is a boundary.** If `∂ c = 0`, the homotopy identity
gives `c = ∂(-h c)`. -/
theorem cycles_le_boundaries_of_two_le {k : ℕ} (hk : 2 ≤ k) (ℓ : ℝ≥0) :
    p.cycles N k ℓ ≤ p.boundaries N k ℓ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  intro c hc
  have hid := LinearMap.congr_fun (p.boundary_homotopy_add_homotopy_boundary N n ℓ) c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    LinearMap.id_apply] at hid
  rw [p.mem_cycles_succ.1 hc, map_zero, add_zero] at hid
  exact ⟨-p.homotopy N (n + 1) ℓ c, by rw [map_neg, hid, neg_neg]⟩

/-- **Higher magnitude homology vanishes: `H_{k,ℓ}(M) = 0` for `k ≥ 2`.** The paper states
this as a conjecture at the end of Remark 3.15. It holds for every language model, every cutoff `N`
and every length `ℓ`. -/
theorem subsingleton_homology_of_two_le {k : ℕ} (hk : 2 ≤ k) (ℓ : ℝ≥0) :
    Subsingleton (p.Homology N k ℓ) :=
  p.subsingleton_homology_iff.2 (p.cycles_le_boundaries_of_two_le hk ℓ)

/-- `rank H_{k,ℓ}(M) = 0` for `k ≥ 2`. -/
theorem finrank_homology_of_two_le {k : ℕ} (hk : 2 ≤ k) (ℓ : ℝ≥0) :
    Module.finrank ℤ (p.Homology N k ℓ) = 0 :=
  haveI := p.subsingleton_homology_of_two_le (N := N) hk ℓ
  Module.finrank_zero_of_subsingleton

end LanguageModel

end TextMagnitude
