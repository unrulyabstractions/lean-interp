import LeanInterp.TextMagnitude.Mobius
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum

/-!
# Möbius coefficients as sums over paths (Proposition 3.6, Equations 8 and 9)

The proof of Proposition 3.6 expands the inverse of `ζ_t = δ + (ζ_t - δ)` as a geometric
series (Equation 9, after Rota):

`ζ_t⁻¹ = ∑_{k ≥ 0} (-1)^k (ζ_t - δ)^k`.

Notation is explained in the module docstring of `Mobius.lean`.

The matrix `ζ_t - δ` is the weighted adjacency matrix of a graph. It has an edge from `x` to
`y` whenever `x` is a proper prefix of `y`. Its `k`-th power sums the weights of the paths
with `k` edges. Such a path `x = y₀ < y₁ < ⋯ < y_k = y` is a **non-degenerate path**, or
**chain**, of length `k`. Each step adds at least one symbol. Every text starts with `⊥`, so it
has between `1` and `N` symbols. So a chain has fewer than `N` steps. Hence
`(ζ_t - δ)^N = 0`, and the series stops: it is a finite sum.

Evaluating the series at `(x, y)` gives Equation 8: `ζ_t⁻¹(x, y)` is the alternating sum,
over chain lengths `k`, of the total weight `∏ π(y_i | y_{i-1})^t` of the chains from `x` to
`y`. With the weight `1` it gives Philip Hall's theorem for the poset `L`: `μ_L(x, y)` is the
alternating count of chains. Together they give a second proof of Corollary 3.8.

Main declarations:

* `pathWeight`, `pow_apply_eq_sum_pathWeight`: the `k`-th power of any square matrix as a sum
  over paths with `k` steps.
* `Text.chains`, `Text.strictZeta_pow_apply`: the path expansion of `(ζ_w - δ)^k`.
* `Text.strictZeta_pow_eq_zero`: `(ζ_w - δ)^k = 0` for `k ≥ N`.
* `Text.inverse_weightedZeta_eq_geom_sum`: Equation 9 as a finite matrix identity.
* `LanguageModel.inverse_zeta_apply_eq_sum_chains`: Equation 8.
* `Text.inverse_posetZeta_eq_sum_card_chains`: Philip Hall's theorem for `L`.
* `LanguageModel.inverse_zeta_eq_mul_inverse_posetZeta_via_chains`: Corollary 3.8 by the
  paper's route.
-/

namespace TextMagnitude

open Finset

/-! ### Powers of a matrix as sums over paths -/

section Paths

variable {n R : Type*} [CommSemiring R]

/-- **The weight of a path** `y₀ → y₁ → ⋯ → y_k` in a matrix `M`: the product
`∏_{i=1}^{k} M(y_{i-1}, y_i)` of the entries along its `k` steps. -/
def pathWeight (M : Matrix n n R) {k : ℕ} (ys : Fin (k + 1) → n) : R :=
  ∏ i : Fin k, M (ys i.castSucc) (ys i.succ)

/-- Putting a new first point `a` in front of a path multiplies its weight by the new first
step `M(a, y₀)`. -/
theorem pathWeight_cons (M : Matrix n n R) {k : ℕ} (a : n) (ys : Fin (k + 1) → n) :
    pathWeight M (Fin.cons a ys : Fin (k + 2) → n) = M a (ys 0) * pathWeight M ys := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  rfl

variable [Fintype n] [DecidableEq n]

/-- **Matrix powers sum over paths.** `M^k(x, y)` is the sum of the weights of all paths
`x = y₀ → y₁ → ⋯ → y_k = y` with `k` steps. -/
theorem pow_apply_eq_sum_pathWeight (M : Matrix n n R) (k : ℕ) (x y : n) :
    (M ^ k) x y = ∑ ys : Fin (k + 1) → n,
      if ys 0 = x ∧ ys (Fin.last k) = y then pathWeight M ys else 0 := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply,
      ← (Equiv.funUnique (Fin 1) n).symm.sum_comp]
    by_cases hxy : x = y
    · subst hxy
      simp [pathWeight]
    · simp only [pathWeight, hxy, Finset.univ_eq_empty, Finset.prod_empty, ite_false]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      rw [ite_eq_right]
      rintro ⟨h₁, h₂⟩
      exact hxy (h₁.symm.trans h₂)
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have hcons : ∀ (a : n) (ys : Fin (k + 1) → n),
        (Fin.consEquiv fun _ => n) (a, ys) = Fin.cons a ys := fun _ _ => rfl
    have hlast : ∀ (a : n) (ys : Fin (k + 1) → n),
        (Fin.cons a ys : Fin (k + 2) → n) (Fin.last (k + 1)) = ys (Fin.last k) := by
      intro a ys
      rw [← Fin.succ_last, Fin.cons_succ]
    -- Split a path with `k + 1` steps into its first point `a` and the rest `ys`.
    rw [← (Fin.consEquiv fun _ => n).sum_comp, Fintype.sum_prod_type]
    simp only [hcons, hlast, Fin.cons_zero, pathWeight_cons]
    -- Only paths that start at `x` survive.
    rw [Fintype.sum_eq_single x fun a ha => Finset.sum_eq_zero fun ys _ => by simp [ha]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ys _ => ?_
    -- On the left, the middle point must be the first point of the rest.
    rw [Fintype.sum_eq_single (ys 0) fun z hz => by simp [Ne.symm hz]]
    simp

/-- `(-M)^k = (-1)^k M^k`, with `(-1)^k` acting as a scalar. -/
theorem neg_pow_eq_smul (M : Matrix n n ℝ) (k : ℕ) : (-M) ^ k = (-1 : ℝ) ^ k • M ^ k := by
  rw [← neg_one_smul ℝ M, smul_pow]

end Paths

/-! ### Chains in the poset of texts -/

namespace Text

variable {A : Type*} {N : ℕ}

/-- **The chains of length `k` from `x` to `y`**: the non-degenerate paths
`x = y₀ < y₁ < ⋯ < y_k = y` of the proof of Proposition 3.6. Each step is a proper prefix. -/
noncomputable def chains [Finite A] (k : ℕ) (x y : Text A N) : Finset (Fin (k + 1) → Text A N) :=
  open scoped Classical in
  Finset.univ.filter fun ys =>
    ys 0 = x ∧ ys (Fin.last k) = y ∧ ∀ i : Fin k, ys i.castSucc < ys i.succ

/-- Membership in `chains k x y`, unfolded. -/
theorem mem_chains [Finite A] {k : ℕ} {x y : Text A N} {ys : Fin (k + 1) → Text A N} :
    ys ∈ chains k x y ↔
      ys 0 = x ∧ ys (Fin.last k) = y ∧ ∀ i : Fin k, ys i.castSucc < ys i.succ := by
  simp [chains]

/-- Along a chain, each step adds at least one symbol: `|y_i| ≥ |y₀| + i`. -/
theorem length_add_le_of_chain {k : ℕ} {ys : Fin (k + 1) → Text A N}
    (hys : ∀ i : Fin k, ys i.castSucc < ys i.succ) (i : Fin (k + 1)) :
    (ys 0).length + i ≤ (ys i).length := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hstep := length_lt_length (hys i)
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ]
    omega

/-- **Chains are shorter than the cutoff.** A text has between `1` and `N` symbols and each
step of a chain adds one, so a chain has fewer than `N` steps. -/
theorem chain_steps_lt_cutoff {k : ℕ} {ys : Fin (k + 1) → Text A N}
    (hys : ∀ i : Fin k, ys i.castSucc < ys i.succ) : k < N := by
  have hlen := length_add_le_of_chain hys (Fin.last k)
  have hfirst : 1 ≤ (ys 0).length := by rw [length_eq]; omega
  have hcut := (ys (Fin.last k)).length_le_cutoff
  rw [Fin.val_last] at hlen
  omega

/-- **Weights telescope along a chain** (Equation 6). For a chain-multiplicative weight and a
path whose steps go up, `y₀ ≤ y_k` and `∏_{i=1}^{k} w(y_{i-1}, y_i) = w(y₀, y_k)`. -/
theorem le_and_prod_eq_of_chain {w : Text A N → Text A N → ℝ}
    (hw : IsChainMultiplicative w) :
    ∀ {k : ℕ} (ys : Fin (k + 1) → Text A N), (∀ i : Fin k, ys i.castSucc ≤ ys i.succ) →
      ys 0 ≤ ys (Fin.last k) ∧
        ∏ i : Fin k, w (ys i.castSucc) (ys i.succ) = w (ys 0) (ys (Fin.last k))
  | 0, ys, _ => by simp [hw.self_eq_one]
  | k + 1, ys, hys => by
    obtain ⟨hle, hprod⟩ := le_and_prod_eq_of_chain hw (fun j : Fin (k + 1) => ys j.castSucc)
      fun i => hys i.castSucc
    have hlast := hys (Fin.last k)
    simp only [Fin.castSucc_zero, Fin.succ_last] at hle hprod hlast
    refine ⟨hle.trans hlast, ?_⟩
    rw [Fin.prod_univ_castSucc, Fin.succ_last]
    simp only [Fin.succ_castSucc] at hprod ⊢
    rw [hprod, hw.mul_eq hle hlast]

/-- There are no chains with `N` or more steps. -/
theorem chains_eq_empty [Finite A] {k : ℕ} (hk : N ≤ k) (x y : Text A N) : chains k x y = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun ys hys => ?_
  exact absurd (chain_steps_lt_cutoff (mem_chains.1 hys).2.2) (not_lt.2 hk)

/-- **Sanity check: chains exist.** For `x < y` there is exactly one chain of length `1` from
`x` to `y`, namely `x < y`. So the sums over chains below are not empty. -/
theorem chains_one [Finite A] {x y : Text A N} (h : x < y) : chains 1 x y = {![x, y]} := by
  ext ys
  simp only [chains, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, h1, -⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    exact ⟨rfl, rfl, fun i => by fin_cases i; exact h⟩

/-- **Sanity check: longer chains exist.** For `x < y < z`, the path `x < y < z` is a chain
of length `2` from `x` to `z`. -/
theorem mem_chains_two [Finite A] {x y z : Text A N} (hxy : x < y) (hyz : y < z) :
    ![x, y, z] ∈ chains 2 x z := by
  refine mem_chains.2 ⟨rfl, rfl, fun i => ?_⟩
  fin_cases i
  · exact hxy
  · exact hyz

variable [Finite A] [DecidableEq A] {w : Text A N → Text A N → ℝ}

/-- **The path expansion of `(ζ_w - δ)^k`** (proof of Proposition 3.6). The entry at
`(x, y)` is the total weight `∑ ∏_{i=1}^{k} w(y_{i-1}, y_i)` of the chains of length `k` from
`x` to `y`. -/
theorem strictZeta_pow_apply (k : ℕ) (x y : Text A N) :
    (strictZeta w ^ k) x y =
      ∑ ys ∈ chains k x y, ∏ i : Fin k, w (ys i.castSucc) (ys i.succ) := by
  classical
  rw [pow_apply_eq_sum_pathWeight, chains, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ys _ => ?_
  unfold pathWeight strictZeta
  rw [Fintype.prod_ite_zero]
  by_cases hends : ys 0 = x ∧ ys (Fin.last k) = y
  · by_cases hys : ∀ i : Fin k, ys i.castSucc < ys i.succ
    · simp [hends, hys]
    · simp [hys]
  · simp only [hends, ite_false]
    rw [ite_eq_right]
    exact fun h => absurd ⟨h.1, h.2.1⟩ hends

/-- **`ζ_w - δ` is nilpotent**: `(ζ_w - δ)^k = 0` for `k ≥ N`, because there are no chains
that long. This is why the series of Equation 9 is a finite sum. -/
theorem strictZeta_pow_eq_zero {k : ℕ} (hk : N ≤ k) : strictZeta w ^ k = 0 := by
  ext x y
  rw [strictZeta_pow_apply, chains_eq_empty hk, Finset.sum_empty, Matrix.zero_apply]

/-- **Equation 9 (Rota's expansion) as a matrix identity.** For a chain-multiplicative
weight and any `K ≥ N`,
`ζ_w⁻¹ = ∑_{k < K} (-1)^k (ζ_w - δ)^k`.
The paper sums over all `k ≥ 0`. The terms with `k ≥ N` vanish, so any `K ≥ N` gives the same
sum. The proof uses only the geometric series and the nilpotency of `ζ_w - δ`. It does not use
the closed form `δ - C_w` of the inverse. -/
theorem inverse_weightedZeta_eq_geom_sum (hw : IsChainMultiplicative w) {K : ℕ} (hK : N ≤ K) :
    Ring.inverse (weightedZeta w) = ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k • strictZeta w ^ k := by
  have hnil : (-strictZeta w) ^ K = 0 := by
    rw [neg_pow_eq_smul, strictZeta_pow_eq_zero hK, smul_zero]
  -- `ζ_w = δ - (-(ζ_w - δ))`, so the geometric series in `-(ζ_w - δ)` inverts it.
  have hright : weightedZeta w * ∑ k ∈ Finset.range K, (-strictZeta w) ^ k = 1 := by
    rw [weightedZeta_eq_one_add hw, ← sub_neg_eq_add, mul_neg_geom_sum, hnil, sub_zero]
  have hleft : (∑ k ∈ Finset.range K, (-strictZeta w) ^ k) * weightedZeta w = 1 := by
    rw [weightedZeta_eq_one_add hw, ← sub_neg_eq_add, geom_sum_mul_neg, hnil, sub_zero]
  simp_rw [← neg_pow_eq_smul]
  exact Ring.inverse_unit ⟨_, _, hright, hleft⟩

/-- Equation 9 evaluated at `(x, y)`: the alternating sum of the chain weights. -/
theorem inverse_weightedZeta_apply_eq_sum_chains (hw : IsChainMultiplicative w) {K : ℕ}
    (hK : N ≤ K) (x y : Text A N) :
    Ring.inverse (weightedZeta w) x y =
      ∑ k ∈ Finset.range K, (-1) ^ k *
        ∑ ys ∈ chains k x y, ∏ i : Fin k, w (ys i.castSucc) (ys i.succ) := by
  rw [inverse_weightedZeta_eq_geom_sum hw hK, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, strictZeta_pow_apply]

/-- **Philip Hall's theorem for `L`** (proof of Corollary 3.8, citing Hall 1936 and Stanley,
Prop. 3.8.5). `ζ_L⁻¹(x, y) = ∑_k (-1)^k c_k`, where `c_k` is the number of chains of length `k`
from `x` to `y`. Any `K ≥ N` bounds the chain lengths. -/
theorem inverse_posetZeta_eq_sum_card_chains {K : ℕ} (hK : N ≤ K) (x y : Text A N) :
    Ring.inverse posetZeta x y = ∑ k ∈ Finset.range K, (-1) ^ k * ((chains k x y).card : ℝ) := by
  rw [posetZeta, inverse_weightedZeta_apply_eq_sum_chains isChainMultiplicative_one hK x y]
  simp

/-- Philip Hall's theorem for `L`, with the closed form `μ_L` of Example 3.3. -/
theorem posetMobius_eq_sum_card_chains {K : ℕ} (hK : N ≤ K) (x y : Text A N) :
    posetMobius x y = ∑ k ∈ Finset.range K, (-1) ^ k * ((chains k x y).card : ℝ) := by
  rw [← inverse_posetZeta_eq_sum_card_chains hK, inverse_posetZeta, Matrix.of_apply]

end Text

/-! ### Equation 8 and Corollary 3.8 for a language model -/

namespace LanguageModel

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ} (p : LanguageModel A)

/-- **Proposition 3.6, Equation 8.** For `t > 0` and any `K ≥ N`,
`ζ_t⁻¹(x, y) = ∑_{k < K} (-1)^k ∑_{x = y₀ < ⋯ < y_k = y} ∏_{i=1}^{k} π(y_i | y_{i-1})^t`.
The inner sum runs over the non-degenerate paths of length `k` from `x` to `y`. -/
theorem inverse_zeta_apply_eq_sum_chains {t : ℝ} (ht : 0 < t) {K : ℕ} (hK : N ≤ K)
    (x y : Text A N) :
    Ring.inverse (p.zeta t) x y =
      ∑ k ∈ Finset.range K, (-1) ^ k *
        ∑ ys ∈ Text.chains k x y, ∏ i : Fin k, p.prob (ys i.succ) (ys i.castSucc) ^ t := by
  rw [p.zeta_eq_weightedZeta ht,
    Text.inverse_weightedZeta_apply_eq_sum_chains (p.isChainMultiplicative_probPow t) hK]
  rfl

omit [DecidableEq A] in
/-- **Probabilities telescope along a chain** (proof of Corollary 3.8). Along a chain from `x`
to `y`, the factors `π(y_i | y_{i-1})^t` multiply to `π(y | x)^t`. This is Equation 6. -/
theorem prod_prob_chain_eq (t : ℝ) {k : ℕ} {x y : Text A N} {ys : Fin (k + 1) → Text A N}
    (hys : ys ∈ Text.chains k x y) :
    ∏ i : Fin k, p.prob (ys i.succ) (ys i.castSucc) ^ t = p.prob y x ^ t := by
  obtain ⟨h0, hlast, hsteps⟩ := Text.mem_chains.1 hys
  have h := (Text.le_and_prod_eq_of_chain (p.isChainMultiplicative_probPow t) ys
    fun i => (hsteps i).le).2
  rw [h0, hlast] at h
  exact h

/-- **Corollary 3.8, by the paper's route.** Along each chain from `x` to `y` the product of
the `π(y_i | y_{i-1})^t` is `π(y | x)^t` (Equation 6), so Equation 8 becomes `π(y | x)^t` times
the alternating count of chains. Philip Hall's theorem identifies that count with
`ζ_L⁻¹(x, y)`. This is a second proof of `inverse_zeta_eq_mul_inverse_posetZeta`. It does not
use the closed forms of Example 3.3 and Corollary 3.9. -/
theorem inverse_zeta_eq_mul_inverse_posetZeta_via_chains {t : ℝ} (ht : 0 < t)
    (x y : Text A N) :
    Ring.inverse (p.zeta t) x y = p.prob y x ^ t * Ring.inverse Text.posetZeta x y := by
  rw [p.inverse_zeta_apply_eq_sum_chains ht le_rfl,
    Text.inverse_posetZeta_eq_sum_card_chains le_rfl,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun ys hys => p.prod_prob_chain_eq t hys, Finset.sum_const, nsmul_eq_mul]
  ring

end LanguageModel

end TextMagnitude
