import LeanInterp.SpectralHomogenization.PromptChain

/-!
# The Malécot recursion

We run the self-consuming chain over prompts of `PromptChain.lean`. Two prompts `x` and `x'`
**disagree** when one response drawn at `x` differs from one response drawn at `x'`. The chance
of that is `h(x, x') = 1 − ⟨p(x), p(x')⟩`. We collect these chances in the **disagreement
matrix** `h`. Its diagonal holds the Gini-Simpson index of each prompt. Its `π`-weighted total is
the Gini-Simpson index of the pooled law.

The design's target S3(c) says that the expected disagreement matrix follows an exact linear
recursion. Population genetics calls it the Malécot recursion (Malécot 1948, Nagylaki 1980):

  `H_{t+1} = S (H_t − M⁻¹ Diag H_t) Sᵀ`.

Refitting at one prompt keeps the off-diagonal agreements and multiplies the diagonal
disagreement by `1 − 1/M`. The filter then mixes the rows and columns. We call the right side the
**Malécot operator** `L_M`. It is linear, so `k` rounds give `H_k = L_M^k H₀` exactly.

## Main declarations

* `disagreement`: the disagreement matrix of a prompt state.
* `malecotOp`, `malecotOp_apply`: the Malécot operator, as a linear map on matrices.
* `promptSample_inner`: the mean overlap of two refits.
* `promptStep_disagreement`: one round of the recursion (S3(c)).
* `promptExpect_disagreement`: `k` rounds, `E h_k = L_M^k h₀` (S3(c)).
* `giniSimpson_pooledProfile`, `promptExpect_pooledGiniSimpson`: the pooled Gini-Simpson index is
  `πᵀ H π` (S3(c)).
-/

namespace LeanInterp.SpectralHomogenization

open Finset LeanInterp.Homogenization LeanInterp.BehaviorDynamics

variable {X : Type*} [Fintype X] [DecidableEq X] {n M : ℕ}

/-! ### The disagreement matrix and the Malécot operator -/

/-- **The disagreement matrix** `h(x, x') = 1 − ⟨p(x), p(x')⟩`: the chance that one response
drawn at `x` and one drawn independently at `x'` differ. -/
def disagreement (q : X → Fin n → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x x' => 1 - ∑ i, q x i * q x' i

omit [Fintype X] [DecidableEq X] in
/-- The disagreement matrix is symmetric. -/
theorem disagreement_symm (q : X → Fin n → ℝ) (x x' : X) :
    disagreement q x x' = disagreement q x' x := by
  simp only [disagreement, Matrix.of_apply, mul_comm]

omit [Fintype X] [DecidableEq X] in
/-- **The diagonal holds the diversity at each prompt**: `h(x, x) = GS(p(x))`. -/
theorem disagreement_self (q : X → Fin n → ℝ) (x : X) :
    disagreement q x x = giniSimpson (q x) := by
  simp only [disagreement, Matrix.of_apply, giniSimpson, sq]

/-- **The Malécot operator** `L_M(H) = S (H − M⁻¹ Diag H) Sᵀ`. It first lowers the diagonal of
`H` by the factor `1 − 1/M`, the effect of refitting on `M` samples. Then it applies the filter
`S` to rows and columns. -/
noncomputable def malecotOp (S : Matrix X X ℝ) (M : ℕ) : Matrix X X ℝ →ₗ[ℝ] Matrix X X ℝ where
  toFun H := S * (H - (M : ℝ)⁻¹ • Matrix.diagonal (Matrix.diag H)) * S.transpose
  map_add' H K := by
    have hdiag :
        Matrix.diagonal (H + K).diag = Matrix.diagonal H.diag + Matrix.diagonal K.diag := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hdiag, smul_add,
      show H + K - ((M : ℝ)⁻¹ • Matrix.diagonal H.diag + (M : ℝ)⁻¹ • Matrix.diagonal K.diag) =
        (H - (M : ℝ)⁻¹ • Matrix.diagonal H.diag) + (K - (M : ℝ)⁻¹ • Matrix.diagonal K.diag) by
        abel, Matrix.mul_add, Matrix.add_mul]
  map_smul' c H := by
    have hdiag : Matrix.diagonal (c • H).diag = c • Matrix.diagonal H.diag := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hdiag, smul_comm (M : ℝ)⁻¹ c, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply]

/-- **The Malécot operator, entry by entry**:
`L_M(H)(x, x') = ∑ᵤ ∑ᵥ S(x, u) S(x', v) (H(u, v) − [u = v] H(u, u) / M)`. -/
theorem malecotOp_apply (S : Matrix X X ℝ) (H : Matrix X X ℝ) (x x' : X) :
    malecotOp S M H x x' =
      ∑ u, ∑ v, S x u * S x' v * (H u v - if u = v then H u u / M else 0) := by
  simp only [malecotOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.diag_apply, smul_eq_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split_ifs with huv
  · subst huv
    ring
  · ring

/-! ### S3(c): one round -/

variable {S : Matrix X X ℝ} {p : X → Fin n → ℝ}

/-- **The mean overlap of two refits.** At distinct prompts the refits are independent, so the
mean overlap is `⟨p(u), p(v)⟩`. At one prompt the overlap gains the chance `GS(p(u)) / M` that a
response is compared with itself. -/
theorem promptSample_inner (hp : ∀ x, ∑ i, p x i = 1) (hM : 0 < M) (u v : X) :
    ∑ z : X → Fin M → Fin n, promptSampleWeight p z *
        ∑ i, sampledMessage (z u) i * sampledMessage (z v) i =
      ∑ i, p u i * p v i + if u = v then (1 - ∑ i, p u i * p u i) / M else 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  by_cases huv : u = v
  · subst huv
    have hsecond : ∀ i, ∑ z : X → Fin M → Fin n,
        promptSampleWeight p z * (sampledMessage (z u) i * sampledMessage (z u) i) =
          p u i ^ 2 * (1 - 1 / M) + p u i / M := fun i => by
      rw [promptSample_eval hp u fun a => sampledMessage a i * sampledMessage a i,
        ← retrain_second_moment (hp u) hM i, retrainStep]
      simp only [sq]
    simp only [hsecond, ↓reduceIte, sum_add_distrib, ← sum_mul, ← sum_div, hp u, sq]
    ring
  · have hpair : ∀ i, ∑ z : X → Fin M → Fin n,
        promptSampleWeight p z * (sampledMessage (z u) i * sampledMessage (z v) i) =
          p u i * p v i := fun i => by
      rw [promptSample_eval_two hp huv (fun a => sampledMessage a i) fun a => sampledMessage a i,
        sampled_mean (hp u) hM i, sampled_mean (hp v) hM i]
    simp only [hpair, huv, ↓reduceIte, add_zero]

/-- **One round of the Malécot recursion** (S3(c)): `E[h_{t+1}(x, x') | p_t] = L_M(h_t)(x, x')`.
Only the row sums of `S` are used. -/
theorem promptStep_disagreement (hS : ∀ x, ∑ u, S x u = 1) (hp : ∀ x, ∑ i, p x i = 1)
    (hM : 0 < M) (x x' : X) :
    promptStep S M (fun q => disagreement q x x') p = malecotOp S M (disagreement p) x x' := by
  set c : X → X → ℝ := fun u v => S x u * S x' v
  have hone : ∑ u, ∑ v, c u v = 1 := by
    simp only [c, ← sum_mul_sum, hS, mul_one]
  have hstate : ∀ z : X → Fin M → Fin n, disagreement (promptRefit S z) x x' =
      1 - ∑ u, ∑ v, c u v * ∑ i, sampledMessage (z u) i * sampledMessage (z v) i := fun z => by
    simp only [disagreement, Matrix.of_apply, promptRefit, c]
    simp only [sum_mul_sum]
    simp only [mul_sum]
    rw [← sum_sum_sum_comm]
    exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring)
  have hmean : ∑ z : X → Fin M → Fin n, promptSampleWeight p z *
      ∑ u, ∑ v, c u v * ∑ i, sampledMessage (z u) i * sampledMessage (z v) i =
        ∑ u, ∑ v, c u v * (∑ i, p u i * p v i +
          if u = v then (1 - ∑ i, p u i * p u i) / M else 0) := by
    rw [sum_congr rfl fun z _ => mul_sum _ _ _, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_congr rfl fun z _ => mul_sum _ _ _, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← promptSample_inner hp hM u v, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  have hentry : ∀ u v, S x u * S x' v *
      (disagreement p u v - if u = v then disagreement p u u / M else 0) =
        c u v - c u v * (∑ i, p u i * p v i +
          if u = v then (1 - ∑ i, p u i * p u i) / M else 0) := fun u v => by
    simp only [disagreement, Matrix.of_apply, c]
    split_ifs with huv
    · subst huv
      ring
    · ring
  rw [promptStep_apply, sum_congr rfl fun z _ => by rw [hstate z]]
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_promptSampleWeight hp, hmean]
  rw [malecotOp_apply]
  simp only [hentry, sum_sub_distrib, hone]

/-- **`k` rounds of the Malécot recursion** (S3(c)): `E h_k = L_M^k h₀` exactly. -/
theorem promptExpect_disagreement (hS : S ∈ Matrix.rowStochastic ℝ X) (hM : 0 < M) (k : ℕ)
    (hp : IsPromptState p) (x x' : X) :
    promptExpect S M k (fun q => disagreement q x x') p =
      (malecotOp S M ^ k) (disagreement p) x x' := by
  induction k generalizing p x x' with
  | zero => rw [promptExpect_zero, pow_zero, one_apply_eq_self]
  | succ k ih =>
    have hrows : ∀ y, ∑ u, S y u = 1 := Matrix.sum_row_of_mem_rowStochastic hS
    have hstep : ∑ z : X → Fin M → Fin n, promptSampleWeight p z *
        (malecotOp S M ^ k) (disagreement (promptRefit S z)) x x' =
          (malecotOp S M ^ k) (malecotOp S M (disagreement p)) x x' := by
      have hmat : ∑ z : X → Fin M → Fin n,
          promptSampleWeight p z • disagreement (promptRefit S z) =
            malecotOp S M (disagreement p) := by
        ext y y'
        rw [Matrix.sum_apply]
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [← promptStep_disagreement hrows (fun u => (hp u).2) hM y y', promptStep_apply]
      rw [← hmat, map_sum, Matrix.sum_apply]
      simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
    rw [promptExpect_succ]
    simp only [fun z => ih (promptRefit_isPromptState hS hM z)]
    rw [hstep, pow_succ, mul_apply_eq_comp]

/-! ### The pooled Gini-Simpson index is `πᵀ H π` -/

omit [DecidableEq X] in
/-- **The pooled diversity is the weighted total of the disagreement matrix**:
`GS(p̄) = ∑ₓ ∑ₓ' π(x) π(x') h(x, x')` when the prompt weights add up to `1`. -/
theorem giniSimpson_pooledProfile {π : X → ℝ} (hπ1 : ∑ x, π x = 1) (q : X → Fin n → ℝ) :
    giniSimpson (pooledProfile π q) =
      ∑ x, ∑ x', π x * π x' * disagreement q x x' := by
  have hpairs : ∑ x, ∑ x', π x * π x' = 1 := by
    rw [← sum_mul_sum, hπ1, one_mul]
  have hinner : ∑ x, ∑ x', π x * π x' * ∑ i, q x i * q x' i =
      ∑ i, pooledProfile π q i ^ 2 := by
    simp only [pooledProfile, sq]
    simp only [sum_mul_sum]
    simp only [mul_sum]
    rw [sum_sum_sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [disagreement, Matrix.of_apply, mul_sub, mul_one, sum_sub_distrib, hpairs, hinner,
    giniSimpson]

/-- **The expected pooled Gini-Simpson index after `k` rounds** (S3(c)):
`E GS(p̄_k) = πᵀ (L_M^k h₀) π`. -/
theorem promptExpect_pooledGiniSimpson (hS : S ∈ Matrix.rowStochastic ℝ X) (hM : 0 < M)
    {π : X → ℝ} (hπ1 : ∑ x, π x = 1) (k : ℕ) (hp : IsPromptState p) :
    promptExpect S M k (fun q => giniSimpson (pooledProfile π q)) p =
      ∑ x, ∑ x', π x * π x' * (malecotOp S M ^ k) (disagreement p) x x' := by
  have hfun : (fun q : X → Fin n → ℝ => giniSimpson (pooledProfile π q)) =
      ∑ x, ∑ x', (π x * π x') • fun q : X → Fin n → ℝ => disagreement q x x' := by
    funext q
    simp only [giniSimpson_pooledProfile hπ1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    promptExpect_disagreement hS hM k hp]

/-- **The expected diversity at one prompt after `k` rounds** is the diagonal of `L_M^k h₀`. -/
theorem promptExpect_giniSimpson_prompt (hS : S ∈ Matrix.rowStochastic ℝ X) (hM : 0 < M)
    (k : ℕ) (hp : IsPromptState p) (x : X) :
    promptExpect S M k (fun q => giniSimpson (q x)) p =
      (malecotOp S M ^ k) (disagreement p) x x := by
  have hfun : (fun q : X → Fin n → ℝ => giniSimpson (q x)) = fun q => disagreement q x x :=
    funext fun q => (disagreement_self q x).symm
  rw [hfun, promptExpect_disagreement hS hM k hp x x]

end LeanInterp.SpectralHomogenization
