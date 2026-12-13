import Mathlib

/-!
# With fresh data, the norm is a resolvent filter of the data

A model is retrained on a mixture: a share `1 − α` of its own samples and a share `α` of fresh
data `q`. Then a stochastic filter `S` smooths it across prompts. The sampled chain is
`p_{t+1} = S((1 − α) p̂_t + α q)`, with `p̂_t` the empirical law of the model's own samples. The
empirical law is unbiased (`retrain_mean`), so the mean `m_t = E p_t` follows the linear map

  `m_{t+1} = S((1 − α) m_t + α q)`   (`freshDataStep`).

We prove target S6 (b) of the spectral design for this mean recursion. Fields are matrices: row
`x` is the law at prompt `x`.

* **The mean converges to one norm.** For `0 < α ≤ 1` and a stochastic `S`, every start converges
  to `p* = α (I − (1 − α) S)⁻¹ S q` (`tendsto_freshData`, `freshDataStep_fixedPoint`).
* **Mode by mode, the norm is a filter of the data.** On a left eigenvector of `S` with
  eigenvalue `s`, the norm keeps the share `G_α(s) = α s / (1 − (1 − α) s)` of the data
  (`freshData_modewise`). `G_α` lies in `[0, 1]`, grows with `s`, and is `1` exactly at `s = 1`
  (`resolventGain_mem_Icc`, `resolventGain_mono`, `resolventGain_eq_one_iff`).
* **The global default is the data's.** If `πS = π`, then `π p* = π q` (`freshData_globalDefault`).
* **Filters from generating functions.** If `F` is a polynomial with nonnegative coefficients
  summing to one and `P` is stochastic, `F(P)` is stochastic (`isStochastic_aeval`), and it acts
  on each eigenvector of `P` by `F(λ)` (`vecMul_aeval_of_eigen`). A lazy step, `P^τ` and
  truncated heat kernels are of this form.

## Main declarations

* `IsStochastic`, `freshDataStep`, `freshDataLimit`, `resolventGain`.
* `freshDataStep_fixedPoint`, `tendsto_freshData`, `freshData_modewise`,
  `freshData_globalDefault`.
* `isStochastic_aeval`, `vecMul_aeval_of_eigen`.
-/

namespace LeanInterp.SpectralHomogenization

open Matrix Finset Filter Topology

variable {X Y : Type*} [Fintype X] [DecidableEq X]

/-- **A stochastic matrix**: nonnegative entries and rows that sum to one. Row `x` is a law on
prompts. -/
def IsStochastic (S : Matrix X X ℝ) : Prop :=
  (∀ x u, 0 ≤ S x u) ∧ ∀ x, ∑ u, S x u = 1

/-- The identity is stochastic. -/
theorem isStochastic_one : IsStochastic (1 : Matrix X X ℝ) := by
  refine ⟨fun x u => ?_, fun x => ?_⟩
  · by_cases h : x = u <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]

omit [DecidableEq X] in
/-- A product of stochastic matrices is stochastic. -/
theorem IsStochastic.mul {S T : Matrix X X ℝ} (hS : IsStochastic S) (hT : IsStochastic T) :
    IsStochastic (S * T) := by
  refine ⟨fun x u => sum_nonneg fun v _ => mul_nonneg (hS.1 x v) (hT.1 v u), fun x => ?_⟩
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← mul_sum, hT.2, mul_one, hS.2]

/-- Powers of a stochastic matrix are stochastic. -/
theorem IsStochastic.pow {S : Matrix X X ℝ} (hS : IsStochastic S) (t : ℕ) :
    IsStochastic (S ^ t) := by
  induction t with
  | zero => simpa using isStochastic_one
  | succ t ih => rw [pow_succ]; exact ih.mul hS

omit [DecidableEq X] in
/-- **A stochastic matrix does not enlarge entries.** If every entry of column `y` of `D` is at
most `M` in absolute value, so is every entry of column `y` of `S D`: each is an average of
entries of `D`. -/
theorem IsStochastic.abs_mul_apply_le {S : Matrix X X ℝ} (hS : IsStochastic S)
    {D : Matrix X Y ℝ} {M : ℝ} {y : Y} (hD : ∀ u, |D u y| ≤ M) (x : X) :
    |(S * D) x y| ≤ M := by
  rw [Matrix.mul_apply]
  calc |∑ u, S x u * D u y| ≤ ∑ u, |S x u * D u y| := abs_sum_le_sum_abs _ _
    _ = ∑ u, S x u * |D u y| := by simp only [abs_mul, abs_of_nonneg (hS.1 x _)]
    _ ≤ ∑ u, S x u * M := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hD u) (hS.1 x u)
    _ = M := by rw [← sum_mul, hS.2 x, one_mul]

/-! ### The mean recursion and its limit -/

/-- **One round of retraining with fresh data, in mean**: mix a share `1 − α` of the model with
a share `α` of the data `q`, then filter by `S`. -/
def freshDataStep (S : Matrix X X ℝ) (α : ℝ) (q m : Matrix X Y ℝ) : Matrix X Y ℝ :=
  S * ((1 - α) • m + α • q)

/-- **The norm under fresh data**, `p* = α (I − (1 − α) S)⁻¹ S q`: a resolvent of the filter
applied to the data. -/
noncomputable def freshDataLimit (S : Matrix X X ℝ) (α : ℝ) (q : Matrix X Y ℝ) : Matrix X Y ℝ :=
  α • ((1 - (1 - α) • S)⁻¹ * (S * q))

/-- For `0 < α ≤ 1` and a stochastic `S`, the matrix `I − (1 − α) S` is invertible. A vector with
`v = (1 − α) S v` has its largest entry at most `1 − α` times itself, so it is zero. -/
theorem isUnit_one_sub_smul {S : Matrix X X ℝ} (hS : IsStochastic S) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) : IsUnit (1 - (1 - α) • S) := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w hvw
  set d := v - w
  have hd : d = (1 - α) • (S *ᵥ d) := by
    have h0 : (1 - (1 - α) • S) *ᵥ d = 0 := by
      simp only [d, mulVec_sub, hvw, sub_self]
    rw [sub_mulVec, one_mulVec, sub_eq_zero, smul_mulVec] at h0
    exact h0
  suffices hzero : d = 0 from sub_eq_zero.1 hzero
  rcases isEmpty_or_nonempty X with hX | hX
  · funext x
    exact isEmptyElim x
  obtain ⟨x0, hx0⟩ := Finite.exists_max fun x => |d x|
  have hSd : |(S *ᵥ d) x0| ≤ |d x0| := by
    have := hS.abs_mul_apply_le (D := Matrix.of fun u (_ : Unit) => d u) (M := |d x0|)
      (y := ()) (fun u => hx0 u) x0
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have hx : |d x0| = (1 - α) * |(S *ᵥ d) x0| := by
    conv_lhs => rw [congrFun hd x0]
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by linarith)]
  have hle : |d x0| ≤ (1 - α) * |d x0| := by
    rw [hx]
    exact mul_le_mul_of_nonneg_left (hx ▸ hSd) (by linarith)
  have hzero0 : |d x0| = 0 := by nlinarith [abs_nonneg (d x0)]
  funext x
  have := hx0 x
  rw [hzero0] at this
  exact abs_nonpos_iff.1 this

/-- **S6 (b), the norm is a fixed point.** For `0 < α ≤ 1` and a stochastic `S`, one round of
the mean recursion leaves `p*` in place. -/
theorem freshDataStep_fixedPoint {S : Matrix X X ℝ} (hS : IsStochastic S) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (q : Matrix X Y ℝ) :
    freshDataStep S α q (freshDataLimit S α q) = freshDataLimit S α q := by
  have hA : IsUnit (1 - (1 - α) • S).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_smul hS hα hα1)
  have hkey : (1 - (1 - α) • S) * freshDataLimit S α q = α • (S * q) := by
    rw [freshDataLimit, Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ hA,
      Matrix.one_mul]
  have hexp : (1 - (1 - α) • S) * freshDataLimit S α q =
      freshDataLimit S α q - (1 - α) • (S * freshDataLimit S α q) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  simp only [freshDataStep, Matrix.mul_add, Matrix.mul_smul]
  rw [hexp] at hkey
  rw [← hkey]
  abel

/-- The distance to the norm shrinks by `1 − α` per round:
`m_{t+1} − p* = (1 − α) S (m_t − p*)`. -/
theorem freshDataStep_sub_limit {S : Matrix X X ℝ} (hS : IsStochastic S) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (q m : Matrix X Y ℝ) :
    freshDataStep S α q m - freshDataLimit S α q =
      (1 - α) • (S * (m - freshDataLimit S α q)) := by
  conv_lhs => rw [← freshDataStep_fixedPoint hS hα hα1 q]
  simp only [freshDataStep, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, smul_sub]
  abel

/-- **S6 (b), the mean converges to the norm.** For `0 < α ≤ 1` and a stochastic `S`, the mean
recursion converges to `p* = α (I − (1 − α) S)⁻¹ S q` from every start. -/
theorem tendsto_freshData {S : Matrix X X ℝ} (hS : IsStochastic S) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (q m₀ : Matrix X Y ℝ) :
    Tendsto (fun t => (freshDataStep S α q)^[t] m₀) atTop (𝓝 (freshDataLimit S α q)) := by
  set p := freshDataLimit S α q
  have hform : ∀ t, (freshDataStep S α q)^[t] m₀ - p = (1 - α) ^ t • (S ^ t * (m₀ - p)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', freshDataStep_sub_limit hS hα hα1, ih, Matrix.mul_smul,
        smul_smul, ← Matrix.mul_assoc, ← pow_succ' S t, ← pow_succ' (1 - α) t]
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => ?_
  set M := ∑ u, |(m₀ - p) u y|
  have hM : ∀ u, |(m₀ - p) u y| ≤ M := fun u =>
    single_le_sum (f := fun u => |(m₀ - p) u y|) (fun _ _ => abs_nonneg _) (mem_univ u)
  have hgeom : Tendsto (fun t : ℕ => (1 - α) ^ t * M) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - α)
      (by linarith : 1 - α < 1)).mul_const M
    simpa using this
  refine squeeze_zero_norm (fun t => ?_) hgeom
  rw [hform t, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (by linarith) t)]
  exact mul_le_mul_of_nonneg_left ((hS.pow t).abs_mul_apply_le hM x)
    (pow_nonneg (by linarith) t)

/-! ### The norm mode by mode -/

/-- **The resolvent gain** `G_α(s) = α s / (1 − (1 − α) s)`: the share of a data mode of filter
eigenvalue `s` that survives in the norm. -/
noncomputable def resolventGain (α s : ℝ) : ℝ := α * s / (1 - (1 - α) * s)

/-- The denominator of the gain is positive for `0 < α ≤ 1` and `s ≤ 1`. -/
theorem resolventGain_den_pos {α s : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hs1 : s ≤ 1) :
    0 < 1 - (1 - α) * s := by
  nlinarith

/-- **S6 (b), modewise.** On a left eigenvector `ψ` of the filter, `ψ S = s ψ`, the norm keeps
the share `G_α(s)` of the data: `ψ p* = G_α(s) ψ q`. -/
theorem freshData_modewise {S : Matrix X X ℝ} (hS : IsStochastic S) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (q : Matrix X Y ℝ) {ψ : X → ℝ} {s : ℝ} (hψ : ψ ᵥ* S = s • ψ)
    (hden : 1 - (1 - α) * s ≠ 0) :
    ψ ᵥ* freshDataLimit S α q = resolventGain α s • (ψ ᵥ* q) := by
  have hfix := congrArg (fun m => ψ ᵥ* m) (freshDataStep_fixedPoint hS hα hα1 q)
  simp only [freshDataStep, ← vecMul_vecMul, hψ, vecMul_add, vecMul_smul, smul_vecMul] at hfix
  funext y
  have hy := congrFun hfix y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
  rw [resolventGain, div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination -hy

/-- **S6 (b), the global default is the data's.** If `πS = π`, the norm has the data's
`π`-average: `π p* = π q`. -/
theorem freshData_globalDefault {S : Matrix X X ℝ} (hS : IsStochastic S) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (q : Matrix X Y ℝ) {π : X → ℝ} (hπ : π ᵥ* S = π) :
    π ᵥ* freshDataLimit S α q = π ᵥ* q := by
  have h := freshData_modewise hS hα hα1 q (s := 1) (by rw [one_smul]; exact hπ)
    (by rw [mul_one]; linarith)
  have hg : resolventGain α 1 = 1 := by
    rw [resolventGain, mul_one, mul_one, sub_sub_cancel, div_self hα.ne']
  rw [h, hg, one_smul]

/-- `G_α(s)` lies in `[0, 1]` for `s ∈ [0, 1]`. -/
theorem resolventGain_mem_Icc {α s : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : resolventGain α s ∈ Set.Icc (0 : ℝ) 1 := by
  have hden := resolventGain_den_pos hα hα1 hs1
  refine ⟨div_nonneg (mul_nonneg hα.le hs0) hden.le, ?_⟩
  rw [resolventGain, div_le_one hden]
  nlinarith

/-- `G_α` grows with the filter eigenvalue: smooth modes of the data survive best. -/
theorem resolventGain_mono {α s t : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hst : s ≤ t) (ht1 : t ≤ 1) :
    resolventGain α s ≤ resolventGain α t := by
  have hds := resolventGain_den_pos hα hα1 (hst.trans ht1)
  have hdt := resolventGain_den_pos hα hα1 ht1
  rw [resolventGain, resolventGain, div_le_div_iff₀ hds hdt]
  nlinarith

/-- `G_α(s) = 1` exactly at `s = 1`: only the modes the filter keeps whole survive whole. -/
theorem resolventGain_eq_one_iff {α s : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hs1 : s ≤ 1) :
    resolventGain α s = 1 ↔ s = 1 := by
  have hden := resolventGain_den_pos hα hα1 hs1
  rw [resolventGain, div_eq_one_iff_eq hden.ne']
  constructor
  · intro h
    nlinarith
  · rintro rfl
    ring

/-! ### Filters from generating functions -/

/-- Powers of a matrix act on a left eigenvector by powers of the eigenvalue. -/
theorem vecMul_pow_of_eigen {P : Matrix X X ℝ} {ψ : X → ℝ} {l : ℝ} (hψ : ψ ᵥ* P = l • ψ)
    (n : ℕ) : ψ ᵥ* P ^ n = l ^ n • ψ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hψ, smul_smul, pow_succ]

/-- **A polynomial filter acts on each eigenvector by its value.** If `ψ P = λ ψ`, then
`ψ F(P) = F(λ) ψ`. -/
theorem vecMul_aeval_of_eigen {P : Matrix X X ℝ} {ψ : X → ℝ} {l : ℝ} (hψ : ψ ᵥ* P = l • ψ)
    (F : Polynomial ℝ) : ψ ᵥ* Polynomial.aeval P F = F.eval l • ψ := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp only [vecMul_sum, vecMul_smul, vecMul_pow_of_eigen hψ, smul_smul, sum_smul]

/-- **A generating function of a stochastic matrix is stochastic.** If `F` has nonnegative
coefficients summing to one (`F(1) = 1`) and `P` is stochastic, then `F(P)` is stochastic. -/
theorem isStochastic_aeval {P : Matrix X X ℝ} (hP : IsStochastic P) {F : Polynomial ℝ}
    (hF0 : ∀ i, 0 ≤ F.coeff i) (hF1 : F.eval 1 = 1) : IsStochastic (Polynomial.aeval P F) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine ⟨fun x u => ?_, fun x => ?_⟩
  · rw [Matrix.sum_apply]
    exact sum_nonneg fun i _ => by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (hF0 i) ((hP.pow i).1 x u)
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum, (hP.pow _).2, mul_one]
    rw [← hF1, Polynomial.eval_eq_sum_range]
    simp

/-! ### Sanity instance -/

/-- **The lazy swap** on two prompts: stay with probability `3/4`, move with probability `1/4`. -/
noncomputable def lazySwap : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]

/-- **Sanity: the lazy swap with half fresh data.** The lazy swap is stochastic. The contrast
`ψ = (1, −1)` is a left eigenvector with eigenvalue `1/2`, and the uniform weight is stationary.
So all hypotheses of `freshData_modewise` and `freshData_globalDefault` hold with `α = 1/2`. The
norm keeps a third of the data's contrast, `G_{1/2}(1/2) = 1/3`, and all of its average. -/
theorem lazySwap_sanity :
    IsStochastic lazySwap ∧ ![1, -1] ᵥ* lazySwap = (1 / 2 : ℝ) • ![1, -1] ∧
      ![1 / 2, 1 / 2] ᵥ* lazySwap = ![1 / 2, 1 / 2] ∧ resolventGain (1 / 2) (1 / 2) = 1 / 3 := by
  refine ⟨⟨fun x u => ?_, fun x => ?_⟩, ?_, ?_, ?_⟩
  · fin_cases x <;> fin_cases u <;> norm_num [lazySwap]
  · fin_cases x <;> norm_num [lazySwap, Fin.sum_univ_two]
  · funext u
    fin_cases u <;> norm_num [lazySwap, vecMul, dotProduct, Fin.sum_univ_two]
  · funext u
    fin_cases u <;> norm_num [lazySwap, vecMul, dotProduct, Fin.sum_univ_two]
  · norm_num [resolventGain]

end LeanInterp.SpectralHomogenization
