import LeanInterp.SpectralHomogenization.Malecot
import LeanInterp.SpectralHomogenization.EffectiveSize
import LeanInterp.BehaviorDynamics.RetrainingFixation

/-!
# Local conventions: no mixing, periodic mixing, reducible mixing

The effective-size bracket (`EffectiveSize.lean`) shows that a Doeblin filter forms one global
norm. This file shows that the filter is needed, and that irreducibility alone is not enough.
These are the design's targets S4(c), S4(e) and S4(d).

* **No mixing, `S = I`** (S4(c)). Each prompt refits on its own samples. Its diversity decays at
  rate `1 − 1/M`, so every prompt becomes peaky. But prompts fix independently, so the pooled
  diversity tends to `∑_{x ≠ x'} π(x) π(x') h₀(x, x')`. This limit is positive as soon as two
  prompts of positive weight start with positive disagreement. Each prompt keeps its own
  convention.
* **Periodic mixing** (S4(e)). The swap filter on two prompts is irreducible and stationary for
  the uniform weights, yet it keeps the off-diagonal disagreement fixed for ever. The pooled
  diversity stays at least half of it. So global collapse needs aperiodic mixing.
* **Reducible mixing** (S4(d)). With several closed classes, the limit uses class defaults. We
  state it as an open statement, `ReducibleClassLimit`.

## Main declarations

* `malecotOp_one_pow_apply`: the Malécot recursion without mixing.
* `separate_fixation_prompt`, `separate_fixation_pooled`, `separate_fixation_pooled_limit`:
  S4(c).
* `disagreement_nonneg`, `separate_limit_pos`: the S4(c) limit is positive when two weighted
  prompts disagree.
* `oppositeState_separate_limit`: the limit is `1/2` for two opposite prompts.
* `swapFilter`, `swapFilter_irreducible`, `swap_pooled_ge`, `swap_pooled_persists`: S4(e).
* `ReducibleClassLimit`: S4(d), open.
-/

namespace LeanInterp.SpectralHomogenization

open Finset Filter Topology LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {X : Type*} [Fintype X] [DecidableEq X] {n M : ℕ}

/-! ### S4(c): no mixing -/

/-- Without mixing the Malécot operator only lowers the diagonal:
`L_M(H)(x, y) = H(x, y) − [x = y] H(x, x)/M`. -/
theorem malecotOp_one_apply (H : Matrix X X ℝ) (x y : X) :
    malecotOp (1 : Matrix X X ℝ) M H x y = H x y - if x = y then H x x / M else 0 := by
  simp only [malecotOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diag_apply,
    smul_eq_mul]
  split_ifs with h
  · subst h
    ring
  · ring

/-- **`k` rounds without mixing**: off-diagonal entries stay fixed, diagonal entries are
multiplied by `(1 − 1/M)^k`. -/
theorem malecotOp_one_pow_apply (k : ℕ) (H : Matrix X X ℝ) (x y : X) :
    (malecotOp (1 : Matrix X X ℝ) M ^ k) H x y =
      if x = y then (1 - 1 / M) ^ k * H x x else H x y := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, one_mul]
    split_ifs with h
    · rw [h]
    · rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, malecotOp_one_apply, ih x y, ih x x, ite_eq_left rfl]
    split_ifs with h
    · subst h
      ring
    · ring

/-- **Each prompt fixes on its own** (S4(c)): without mixing,
`E GS(p_k(x)) = (1 − 1/M)^k GS(p₀(x))` at every prompt. This is `retrain_giniSimpson_iterate`
run at each prompt. -/
theorem separate_fixation_prompt (hM : 0 < M) (k : ℕ) {p : X → Fin n → ℝ}
    (hp : IsPromptState p) (x : X) :
    promptExpect (1 : Matrix X X ℝ) M k (fun q => giniSimpson (q x)) p =
      (1 - 1 / M) ^ k * giniSimpson (p x) := by
  rw [promptExpect_giniSimpson_prompt (one_mem _) hM k hp x, malecotOp_one_pow_apply,
    ite_eq_left rfl, disagreement_self]

/-- **The pooled diversity without mixing** (S4(c)):
`E GS(p̄_k) = ∑_{x ≠ x'} π(x) π(x') h₀(x, x') + (1 − 1/M)^k ∑ₓ π(x)² GS(p₀(x))`. -/
theorem separate_fixation_pooled (hM : 0 < M) {π : X → ℝ} (hπ1 : ∑ x, π x = 1) (k : ℕ)
    {p : X → Fin n → ℝ} (hp : IsPromptState p) :
    promptExpect (1 : Matrix X X ℝ) M k (fun q => giniSimpson (pooledProfile π q)) p =
      ∑ x, ∑ x', (if x = x' then 0 else π x * π x' * disagreement p x x') +
        (1 - 1 / M) ^ k * ∑ x, π x ^ 2 * giniSimpson (p x) := by
  rw [promptExpect_pooledGiniSimpson (one_mem _) hM hπ1 k hp]
  simp only [malecotOp_one_pow_apply, mul_ite]
  have hsplit : ∀ x x' : X, (if x = x' then π x * π x' * ((1 - 1 / M) ^ k * disagreement p x x)
      else π x * π x' * disagreement p x x') =
        (if x = x' then 0 else π x * π x' * disagreement p x x') +
          if x = x' then (1 - 1 / M) ^ k * (π x ^ 2 * giniSimpson (p x)) else 0 :=
    fun x x' => by
      split_ifs with h
      · subst h
        rw [disagreement_self]
        ring
      · ring
  simp only [hsplit, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum]

/-- **Local conventions persist without mixing** (S4(c)). Every prompt's diversity tends to `0`,
yet the pooled diversity tends to `∑_{x ≠ x'} π(x) π(x') (1 − ⟨p₀(x), p₀(x')⟩)`. -/
theorem separate_fixation_pooled_limit (hM : 0 < M) {π : X → ℝ} (hπ1 : ∑ x, π x = 1)
    {p : X → Fin n → ℝ} (hp : IsPromptState p) :
    (∀ x, Tendsto (fun k => promptExpect (1 : Matrix X X ℝ) M k (fun q => giniSimpson (q x)) p)
        atTop (𝓝 0)) ∧
      Tendsto (fun k => promptExpect (1 : Matrix X X ℝ) M k
          (fun q => giniSimpson (pooledProfile π q)) p) atTop
        (𝓝 (∑ x, ∑ x', if x = x' then 0 else π x * π x' * disagreement p x x')) := by
  have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hr0 : 0 ≤ 1 - 1 / (M : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hm1
  have hr1 : 1 - 1 / (M : ℝ) < 1 := by
    have : 0 < 1 / (M : ℝ) := by positivity
    linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  refine ⟨fun x => ?_, ?_⟩
  · simp only [separate_fixation_prompt hM _ hp x]
    simpa only [zero_mul] using hpow.mul_const (giniSimpson (p x))
  · simp only [separate_fixation_pooled hM hπ1 _ hp]
    simpa only [zero_mul, add_zero] using
      (hpow.mul_const (∑ x, π x ^ 2 * giniSimpson (p x))).const_add
        (∑ x, ∑ x', if x = x' then 0 else π x * π x' * disagreement p x x')

omit [Fintype X] [DecidableEq X] in
/-- **Disagreement is nonnegative** between two probability vectors: `⟨p(x), p(x')⟩ ≤ 1`. -/
theorem disagreement_nonneg {p : X → Fin n → ℝ} (hp : IsPromptState p) (x x' : X) :
    0 ≤ disagreement p x x' := by
  have hle : ∑ i, p x i * p x' i ≤ ∑ i, p x i :=
    sum_le_sum fun i _ => mul_le_of_le_one_right ((hp x).1 i) ((hp x').le_one i)
  simp only [disagreement, Matrix.of_apply, sub_nonneg]
  exact hle.trans (hp x).2.le

/-- **The separate-fixation limit is positive** (S4(c)). Take nonnegative weights and two
distinct prompts `x ≠ x'` of positive weight whose starting laws disagree, `h₀(x, x') > 0`.
Then `∑_{y ≠ y'} π(y) π(y') h₀(y, y') > 0`, so the pooled diversity does not tend to `0`. -/
theorem separate_limit_pos {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) {p : X → Fin n → ℝ}
    (hp : IsPromptState p) {x x' : X} (hxx' : x ≠ x') (hx : 0 < π x) (hx' : 0 < π x')
    (hd : 0 < disagreement p x x') :
    0 < ∑ y, ∑ y', if y = y' then 0 else π y * π y' * disagreement p y y' := by
  have hterm : ∀ y y', 0 ≤ if y = y' then (0 : ℝ) else π y * π y' * disagreement p y y' :=
    fun y y' => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (hπ y) (hπ y')) (disagreement_nonneg hp y y')
  have hinner : 0 < ∑ y', if x = y' then 0 else π x * π y' * disagreement p x y' := by
    refine sum_pos' (fun y' _ => hterm x y') ⟨x', mem_univ _, ?_⟩
    simp only [hxx', ↓reduceIte]
    exact mul_pos (mul_pos hx hx') hd
  exact sum_pos' (fun y _ => sum_nonneg fun y' _ => hterm y y') ⟨x, mem_univ _, hinner⟩

/-- **Sanity check for S4(c)**: two equally weighted prompts at opposite point masses keep a
pooled diversity of `1/2` in the limit, although each prompt is already peaky. -/
theorem oppositeState_separate_limit :
    (∑ x : Fin 2, ∑ x', if x = x' then 0 else
        fairPair x * fairPair x' * disagreement oppositeState x x') = 1 / 2 := by
  simp [Fin.sum_univ_two, fairPair, disagreement, oppositeState]
  norm_num

/-- **Sanity check for `separate_limit_pos`**: the opposite prompts meet its hypotheses. Both
weights are `1/2` and the two point masses disagree with `h₀(0, 1) = 1`. -/
theorem oppositeState_separate_limit_pos :
    0 < ∑ x : Fin 2, ∑ x', if x = x' then 0 else
      fairPair x * fairPair x' * disagreement oppositeState x x' := by
  refine separate_limit_pos fairPair_isProbabilityVector.1 oppositeState_isPromptState
    (x := 0) (x' := 1) (by decide) (by norm_num [fairPair]) (by norm_num [fairPair]) ?_
  simp [disagreement, oppositeState, Fin.sum_univ_two]

/-! ### S4(e): a periodic filter keeps local conventions -/

/-- **The swap filter** on two prompts: each prompt takes the other prompt's law. It is
irreducible (`swapFilter_irreducible`) and has period `2` (`swapFilter_mul_self`). -/
def swapFilter : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The swap filter is row-stochastic. -/
theorem swapFilter_rowStochastic : swapFilter ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [swapFilter]
  · fin_cases i <;> norm_num [swapFilter, Fin.sum_univ_two]

/-- The uniform weights are stationary for the swap filter. -/
theorem swapFilter_stationary : Matrix.vecMul fairPair swapFilter = fairPair := by
  funext u
  fin_cases u <;> norm_num [Matrix.vecMul, dotProduct, fairPair, swapFilter, Fin.sum_univ_two]

/-- **The swap filter is periodic**: applying it twice gives the identity. -/
theorem swapFilter_mul_self : swapFilter * swapFilter = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapFilter, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The swap filter is irreducible**: every prompt reaches every prompt. For each pair `(x, u)`
some power `k ≥ 1` has `S^k(x, u) > 0`. One step reaches the other prompt, and two steps return. -/
theorem swapFilter_irreducible : ∀ x u, ∃ k, 0 < k ∧ 0 < (swapFilter ^ k) x u := by
  intro x u
  by_cases h : x = u
  · refine ⟨2, two_pos, ?_⟩
    rw [sq, swapFilter_mul_self, h, Matrix.one_apply_eq]
    exact one_pos
  · refine ⟨1, one_pos, ?_⟩
    rw [pow_one]
    fin_cases x <;> fin_cases u <;> simp_all [swapFilter]

/-- **The swap filter is not Doeblin**: no `ε > 0` has `S(x, u) ≥ ε π(u)` everywhere, since
`S(0, 0) = 0`. So the bracket of `EffectiveSize.lean` does not apply. -/
theorem swapFilter_not_doeblin : ¬∃ ε > 0, ∀ x u, ε * fairPair u ≤ swapFilter x u := by
  rintro ⟨ε, hε, h⟩
  have := h 0 0
  norm_num [fairPair, swapFilter] at this
  linarith

/-- Under the swap filter, one Malécot step exchanges the two off-diagonal entries. -/
theorem malecotOp_swap_offDiag (H : Matrix (Fin 2) (Fin 2) ℝ) :
    malecotOp swapFilter M H 0 1 = H 1 0 ∧ malecotOp swapFilter M H 1 0 = H 0 1 := by
  simp [malecotOp_apply, Fin.sum_univ_two, swapFilter]

/-- **The swap filter keeps a symmetric off-diagonal entry for ever.** -/
theorem malecotOp_swap_pow_offDiag (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H 0 1 = H 1 0)
    (k : ℕ) : (malecotOp swapFilter M ^ k) H 0 1 = H 0 1 ∧
      (malecotOp swapFilter M ^ k) H 1 0 = H 0 1 := by
  induction k with
  | zero => exact ⟨rfl, hH.symm⟩
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    obtain ⟨h01, h10⟩ := malecotOp_swap_offDiag (M := M) ((malecotOp swapFilter M ^ k) H)
    exact ⟨h01.trans ih.2, h10.trans ih.1⟩

/-- **The pooled diversity never falls below half the starting disagreement** (S4(e)). Under the
swap filter with uniform weights, `E GS(p̄_k) ≥ h₀(0, 1)/2` for every round `k`. -/
theorem swap_pooled_ge (hM : 0 < M) {p : Fin 2 → Fin n → ℝ} (hp : IsPromptState p) (k : ℕ) :
    disagreement p 0 1 / 2 ≤ promptExpect swapFilter M k
      (fun q => giniSimpson (pooledProfile fairPair q)) p := by
  have hπ1 : ∑ x, fairPair x = 1 := fairPair_isProbabilityVector.2
  rw [promptExpect_pooledGiniSimpson swapFilter_rowStochastic hM hπ1 k hp]
  obtain ⟨h01, h10⟩ := malecotOp_swap_pow_offDiag (M := M) (disagreement p)
    (disagreement_symm p 0 1) k
  have hdiag : ∀ x, 0 ≤ (malecotOp swapFilter M ^ k) (disagreement p) x x := fun x => by
    rw [← promptExpect_giniSimpson_prompt swapFilter_rowStochastic hM k hp x]
    have h0 := promptExpect_mono swapFilter_rowStochastic hM k (f := 0)
      (g := fun q => giniSimpson (q x)) (fun q hq => giniSimpson_nonneg (hq x)) hp
    simpa only [map_zero, Pi.zero_apply] using h0
  have hd0 := hdiag 0
  have hd1 := hdiag 1
  simp only [Fin.sum_univ_two, fairPair, h01, h10]
  norm_num
  nlinarith

/-- **A periodic filter keeps local conventions** (S4(e)). Under the swap filter, two prompts at
opposite point masses keep `E GS(p̄_k) ≥ 1/2` for every round and every sample size. So the
pooled diversity does not tend to `0`, although the filter is irreducible, row-stochastic and
stationary for the uniform weights. -/
theorem swap_pooled_persists (hM : 0 < M) :
    (∀ k, 1 / 2 ≤ promptExpect swapFilter M k
      (fun q => giniSimpson (pooledProfile fairPair q)) oppositeState) ∧
    ¬Tendsto (fun k => promptExpect swapFilter M k
      (fun q => giniSimpson (pooledProfile fairPair q)) oppositeState) atTop (𝓝 0) := by
  have hdis : disagreement oppositeState 0 1 = 1 := by
    simp [disagreement, oppositeState, Fin.sum_univ_two]
  have hge : ∀ k, 1 / 2 ≤ promptExpect swapFilter M k
      (fun q => giniSimpson (pooledProfile fairPair q)) oppositeState := fun k => by
    have := swap_pooled_ge hM oppositeState_isPromptState k
    rwa [hdis] at this
  refine ⟨hge, fun hlim => ?_⟩
  have hle : (1 : ℝ) / 2 ≤ 0 := ge_of_tendsto' hlim hge
  norm_num at hle

/-! ### S4(d): reducible filters, open -/

/-- **The limit for a reducible filter with primitive closed classes** (S4(d), open). Let the
class map `c : X → κ` split the prompts into blocks. The filter is block diagonal, so every block
is closed, and each block is primitive: some power of `S` is positive inside every block. Then
the expected pooled Gini-Simpson index tends to
`∑_{k ≠ k'} (π(C_k) π(C_k') − ⟨m_k, m_k'⟩)`, where `m_k = ∑_{x ∈ C_k} π(x) p₀(x)` is the
unnormalized class default. In normalized form this is
`∑_{k ≠ k'} π(C_k) π(C_k') (1 − ⟨p̄_k, p̄_k'⟩)`. The per-prompt formula of S4(c) is wrong here.

The design's exact computation on a two-block filter gives the limit `0.323115`, which matches
this class formula and not the per-prompt formula `0.534215`. We do not prove it: it needs
convergence inside each primitive block. -/
def ReducibleClassLimit : Prop :=
  ∀ (X κ : Type) [Fintype X] [DecidableEq X] [Fintype κ] [DecidableEq κ] (c : X → κ)
    (S : Matrix X X ℝ) (π : X → ℝ) (n M : ℕ) (p : X → Fin n → ℝ),
    S ∈ Matrix.rowStochastic ℝ X → Matrix.vecMul π S = π → IsProbabilityVector π →
    (∀ x u, c x ≠ c u → S x u = 0) →
    (∃ k : ℕ, ∀ x u, c x = c u → 0 < (S ^ k) x u) →
    0 < M → IsPromptState p →
    Tendsto (fun t => promptExpect S M t (fun q => giniSimpson (pooledProfile π q)) p) atTop
      (𝓝 (∑ k, ∑ k', if k = k' then 0 else
        (∑ x ∈ univ.filter (fun x => c x = k), π x) *
            (∑ x ∈ univ.filter (fun x => c x = k'), π x) -
          ∑ i, (∑ x ∈ univ.filter (fun x => c x = k), π x * p x i) *
            (∑ x ∈ univ.filter (fun x => c x = k'), π x * p x i)))

end LeanInterp.SpectralHomogenization
