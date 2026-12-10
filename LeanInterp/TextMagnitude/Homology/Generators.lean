import LeanInterp.TextMagnitude.Enrichment
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Order.Fin.Basic

/-!
# Generators and chains of the magnitude complex (Section 3.13)

Magnitude homology turns the generalized metric space `M` of Section 2.17 into a family of
abelian groups. Its raw material is the set of **generators** `G_{k,ℓ}`: tuples of texts
`(y₀, …, y_k)` whose consecutive entries differ and whose consecutive distances add up to
`ℓ`. The group of **chains** `MC_{k,ℓ}` is the free abelian group on `G_{k,ℓ}`.

In `M` a finite distance `d(x, y)` forces `π(y | x) > 0`, and so `x ≤ y`. So every generator
is a strictly increasing chain of prefixes `y₀ < y₁ < ⋯ < y_k`. Along such a chain the
distances add up (Equation 6), so the total length is just `d(y₀, y_k)`. The theorem
`LanguageModel.isGenerator_iff` records this. It is the key to every later computation.

Main declarations:

* `LanguageModel.IsGenerator`, `LanguageModel.Generator`: the set `G_{k,ℓ}`.
* `LanguageModel.isGenerator_iff`: a generator is a strict chain with `d(y₀, y_k) = ℓ`.
* `LanguageModel.Chains`: the group `MC_{k,ℓ}`, as finitely supported functions `G_{k,ℓ} → ℤ`.
* `LanguageModel.tupleChain`: the chain of a tuple (its generator, or `0` if it is none).
* `LanguageModel.finrank_chains`: `rank MC_{k,ℓ} = #G_{k,ℓ}` (proof of Proposition 3.14).
* `LanguageModel.isEmpty_generator`: there are no generators in degree `k ≥ N`.
-/

namespace TextMagnitude

open scoped ENNReal NNReal

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-! ### Finite distances and chains of prefixes -/

/-- A distance is finite exactly when the probability is positive: `d(x, y) < ∞` iff
`π(y | x) ≠ 0`. -/
theorem dist_ne_top_iff {x y : Text A N} : p.dist x y ≠ ⊤ ↔ p.prob y x ≠ 0 := by
  unfold dist negLog
  constructor
  · intro h h0
    exact h (ite_eq_left_iff.2 fun h1 => absurd h0 h1)
  · intro h
    rw [ite_eq_right h]
    exact ENNReal.ofReal_ne_top

/-- **A finite distance forces a prefix.** If `d(x, y) < ∞`, then `x ≤ y`. -/
theorem le_of_dist_ne_top {x y : Text A N} (h : p.dist x y ≠ ⊤) : x ≤ y :=
  p.le_of_prob_ne_zero (p.dist_ne_top_iff.1 h)

/-- **Distances add along a chain of prefixes** (Equation 6 after `-ln`): if `x ≤ y ≤ z`,
then `d(x, y) + d(y, z) = d(x, z)`. -/
theorem dist_add_dist_of_le {x y z : Text A N} (hxy : x ≤ y) (hyz : y ≤ z) :
    p.dist x y + p.dist y z = p.dist x z := by
  unfold dist
  rw [← p.prob_mul hxy hyz, negLog_mul (p.prob_nonneg _ _) (p.prob_le_one _ _)
    (p.prob_nonneg _ _) (p.prob_le_one _ _)]

/-- **The length of a monotone path is the distance between its ends.** For texts
`y₀ ≤ y₁ ≤ ⋯ ≤ y_k`, the sum `∑ d(y_i, y_{i+1})` equals `d(y₀, y_k)`. -/
theorem sum_dist_of_monotone :
    ∀ {k : ℕ} {y : Fin (k + 1) → Text A N}, Monotone y →
      ∑ i : Fin k, p.dist (y i.castSucc) (y i.succ) = p.dist (y 0) (y (Fin.last k))
  | 0, y, _ => by simp
  | k + 1, y, hy => by
    have hinit : Monotone (fun i : Fin (k + 1) => y i.castSucc) :=
      hy.comp Fin.strictMono_castSucc.monotone
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [sum_dist_of_monotone hinit]
    exact p.dist_add_dist_of_le (hy (Fin.zero_le _)) (hy (Fin.castSucc_le_succ _))

/-! ### Generators -/

/-- **The generating set `G_{k,ℓ}`** (Section 3.13). A tuple `(y₀, …, y_k)` of texts is a
generator of degree `k` and length `ℓ` when consecutive entries differ and the consecutive
distances add up to `ℓ`: `y_i ≠ y_{i+1}` and `∑_{i<k} d(y_i, y_{i+1}) = ℓ`. Here
`ℓ ∈ [0, ∞)`. -/
def IsGenerator (k : ℕ) (ℓ : ℝ≥0) (y : Fin (k + 1) → Text A N) : Prop :=
  (∀ i : Fin k, y i.castSucc ≠ y i.succ) ∧
    ∑ i : Fin k, p.dist (y i.castSucc) (y i.succ) = ℓ

/-- **Generators are strict chains** (Section 3.13). In `M`, a tuple is in `G_{k,ℓ}` exactly
when it is a strictly increasing chain of prefixes `y₀ < y₁ < ⋯ < y_k` and
`d(y₀, y_k) = ℓ`. A finite step `d(y_i, y_{i+1})` forces `y_i ≤ y_{i+1}`, and then the
steps add up to the distance between the ends (Equation 6). -/
theorem isGenerator_iff {k : ℕ} {ℓ : ℝ≥0} {y : Fin (k + 1) → Text A N} :
    p.IsGenerator k ℓ y ↔ StrictMono y ∧ p.dist (y 0) (y (Fin.last k)) = ℓ := by
  constructor
  · rintro ⟨hne, hsum⟩
    have hfin : ∀ i : Fin k, p.dist (y i.castSucc) (y i.succ) ≠ ⊤ := fun i htop => by
      have : ∑ j : Fin k, p.dist (y j.castSucc) (y j.succ) = ⊤ :=
        ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ i, htop⟩
      rw [hsum] at this
      exact ENNReal.coe_ne_top this
    have hmono : StrictMono y := Fin.strictMono_iff_lt_succ.2 fun i =>
      lt_of_le_of_ne (p.le_of_dist_ne_top (hfin i)) (hne i)
    exact ⟨hmono, (p.sum_dist_of_monotone hmono.monotone).symm.trans hsum⟩
  · rintro ⟨hmono, hdist⟩
    exact ⟨fun i => (hmono (Fin.castSucc_lt_succ (i := i))).ne,
      (p.sum_dist_of_monotone hmono.monotone).trans hdist⟩

variable (N) in
/-- **The set `G_{k,ℓ}` as a type**: the generators of degree `k` and length `ℓ`. -/
abbrev Generator (k : ℕ) (ℓ : ℝ≥0) : Type _ :=
  {y : Fin (k + 1) → Text A N // p.IsGenerator k ℓ y}

namespace Generator

variable {p} {k : ℕ} {ℓ : ℝ≥0}

/-- The texts of a generator increase strictly. -/
theorem strictMono (y : p.Generator N k ℓ) : StrictMono y.val := (p.isGenerator_iff.1 y.property).1

/-- The length of a generator is the distance between its ends. -/
theorem dist_eq (y : p.Generator N k ℓ) : p.dist (y.val 0) (y.val (Fin.last k)) = ℓ :=
  (p.isGenerator_iff.1 y.property).2

end Generator

omit [Fintype A] in
/-- Along a strict chain of texts each step adds at least one symbol: `|y₀| + i ≤ |y_i|`. -/
theorem length_add_le_of_strictMono {k : ℕ} {y : Fin (k + 1) → Text A N} (hy : StrictMono y)
    (i : Fin (k + 1)) : (y 0).length + i ≤ (y i).length := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have := Text.length_lt_length (hy (Fin.castSucc_lt_succ (i := i)))
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    omega

omit [Fintype A] in
/-- A strict chain of `k + 1` texts spans at least `k` symbols: `|y₀| + k ≤ |y_k|`. -/
theorem length_add_le_length_last {k : ℕ} {y : Fin (k + 1) → Text A N} (hy : StrictMono y) :
    (y 0).length + k ≤ (y (Fin.last k)).length := by
  simpa using length_add_le_of_strictMono hy (Fin.last k)

omit [Fintype A] in
/-- Every text has length at least one, since it starts with `⊥`. -/
theorem one_le_length (x : Text A N) : 1 ≤ x.length := by
  rw [Text.length_eq]
  omega

/-- **The complex is bounded** (Section 3.13). A strict chain of texts has at most `N`
entries, since lengths run from `1` to `N`. So `G_{k,ℓ}` is empty when `k ≥ N`. -/
theorem isEmpty_generator {k : ℕ} (ℓ : ℝ≥0) (hk : N ≤ k) : IsEmpty (p.Generator N k ℓ) := by
  refine ⟨fun y => ?_⟩
  have h1 := length_add_le_length_last y.strictMono
  have h2 := one_le_length (y.val 0)
  have h3 := (y.val (Fin.last k)).length_le_cutoff
  omega

/-- `G_{k,ℓ}` is finite, since `L≤N` is. -/
noncomputable instance (k : ℕ) (ℓ : ℝ≥0) : Fintype (p.Generator N k ℓ) := Fintype.ofFinite _

/-! ### Chains -/

variable (N) in
/-- **The chain group `MC_{k,ℓ} = ℤ[G_{k,ℓ}]`** (Section 3.13): the free abelian group on the
generators of degree `k` and length `ℓ`. A chain is a finite formal sum
`∑ n_y · (y₀, …, y_k)` with integer coefficients. -/
abbrev Chains (k : ℕ) (ℓ : ℝ≥0) : Type _ := p.Generator N k ℓ →₀ ℤ

/-- **The chain of a tuple.** A tuple that is a generator gives the corresponding basis
element of `MC_{k,ℓ}`. Any other tuple gives `0`. This lets the boundary and homotopy maps
work with plain tuples and check membership in `G_{k,ℓ}` once, here. -/
noncomputable def tupleChain {k : ℕ} (ℓ : ℝ≥0) (y : Fin (k + 1) → Text A N) :
    p.Chains N k ℓ :=
  open scoped Classical in
  if h : p.IsGenerator k ℓ y then Finsupp.single ⟨y, h⟩ 1 else 0

/-- A tuple that is a generator has its basis element as chain. -/
theorem tupleChain_of_isGenerator {k : ℕ} {ℓ : ℝ≥0} {y : Fin (k + 1) → Text A N}
    (h : p.IsGenerator k ℓ y) : p.tupleChain ℓ y = Finsupp.single ⟨y, h⟩ 1 := by
  simp [tupleChain, h]

/-- The chain of a tuple that is not a generator is `0`. -/
theorem tupleChain_of_not_isGenerator {k : ℕ} {ℓ : ℝ≥0} {y : Fin (k + 1) → Text A N}
    (h : ¬ p.IsGenerator k ℓ y) : p.tupleChain ℓ y = 0 := by
  simp [tupleChain, h]

/-- The chain of a generator is its basis element. -/
@[simp] theorem tupleChain_val {k : ℕ} {ℓ : ℝ≥0} (y : p.Generator N k ℓ) :
    p.tupleChain ℓ y.val = Finsupp.single y 1 :=
  p.tupleChain_of_isGenerator y.property

/-- **`rank MC_{k,ℓ} = #G_{k,ℓ}`** (proof of Proposition 3.14). The chain group is free on
the generators. -/
theorem finrank_chains (k : ℕ) (ℓ : ℝ≥0) :
    Module.finrank ℤ (p.Chains N k ℓ) = Fintype.card (p.Generator N k ℓ) :=
  Module.finrank_finsupp_self ℤ

end LanguageModel

end TextMagnitude
