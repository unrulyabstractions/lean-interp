import LeanInterp.SpectralHomogenization.FilterTransfer
import LeanInterp.SpectralHomogenization.ReversibleSpectral

/-!
# How fast a filter erases disagreement between prompts

A stationary filter moves diversity from between to within (`FilterTransfer.lean`). Here we
measure the rate. We prove target S2 (b) of the spectral design.

Write `π` for the prompt weight and `M` for the matrix of the prompt kernel. The per-prompt
defaults, centered at the global default, form one function of `π`-mean zero per axis
(`centeredDefault`). Between is their `π`-weighted squared norm, averaged over axes
(`between_eq_sum_weightedNormSq`). A stationary filter applies `M` to each of them
(`centeredDefault_filter`).

* **Operator form.** If `M` shrinks the `π`-weighted norm of every mean-zero function by `c`, then
  `t` rounds of filtering shrink between by `c^{2t}` (`between_iterate_le_pow`). Reversibility is
  not needed.
* **Reversible form.** For a reversible kernel, `c` can be any bound on the quadratic form of the
  centered symmetrization: the second largest absolute eigenvalue `λ_*` is the best one
  (`between_iterate_le_pow_of_reversible`).
* **Exact modes.** For a reversible kernel, between after `t` rounds is
  `(1/n) ∑ᵢ ∑ₖ λₖ^{2t} ⟪bₖ, √π cᵢ⟫²` (`between_iterate_eq_modal`).

## Main declarations

* `PromptField.kernelMatrix`, `PromptField.weightVec`, `PromptField.centeredDefault`,
  `PromptField.iterateFilter`.
* `PromptField.between_eq_sum_weightedNormSq`, `PromptField.centeredDefault_filter`,
  `PromptField.isStationaryKernel_of_reversible`.
* `PromptField.between_filter_le_of_contraction`, `PromptField.between_iterate_le_pow`,
  `PromptField.between_iterate_le_pow_of_reversible`, `PromptField.between_iterate_eq_modal`.
-/

namespace LeanInterp.SpectralHomogenization

open LeanInterp LeanInterp.Homogenization Finset Matrix Module InnerProductSpace

variable {X Y : Type*} [Fintype X] [Finite Y] {n : ℕ}

namespace PromptField

/-- **The matrix of a prompt kernel**: `M(x, u) = S(x)(u)`. -/
noncomputable def kernelMatrix (S : X → PMF X) : Matrix X X ℝ := fun x u => (S x u).toReal

/-- **The prompt weight as a vector**: `π(x)`. -/
noncomputable def weightVec (F : PromptField X Y) : X → ℝ := fun x => (F.weight x).toReal

/-- **The centered default** of axis `i`: `cᵢ(x) = μₓᵢ − μᵢ`, the per-prompt default minus the
global default. -/
noncomputable def centeredDefault (F : PromptField X Y) (B : BehaviorCharacterization Y n)
    (i : Fin n) : X → ℝ :=
  fun x => defaultBehavior (F.law x) B i - F.globalDefault B i

/-- **Filtering `t` times** by the same kernel. -/
noncomputable def iterateFilter (F : PromptField X Y) (S : X → PMF X) (t : ℕ) :
    PromptField X Y :=
  (fun G => G.filter S)^[t] F

omit [Fintype X] [Finite Y] in
/-- Filtering never changes the prompt weight. -/
@[simp] theorem iterateFilter_weight (F : PromptField X Y) (S : X → PMF X) (t : ℕ) :
    (F.iterateFilter S t).weight = F.weight := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterateFilter, Function.iterate_succ_apply', filter_weight]; exact ih

omit [Fintype X] [Finite Y] in
/-- Filtering never changes the weight vector. -/
@[simp] theorem weightVec_iterateFilter (F : PromptField X Y) (S : X → PMF X) (t : ℕ) :
    (F.iterateFilter S t).weightVec = F.weightVec := by
  unfold weightVec
  rw [iterateFilter_weight]

omit [Fintype X] [Finite Y] in
/-- Filtering `t + 1` times is filtering `t` times and once more. -/
theorem iterateFilter_succ (F : PromptField X Y) (S : X → PMF X) (t : ℕ) :
    F.iterateFilter S (t + 1) = (F.iterateFilter S t).filter S :=
  Function.iterate_succ_apply' _ t F

/-- The squared norm `RMS(v)²` is the mean of the squares, for every number of axes. -/
theorem rms_sq_eq (v : Fin n → ℝ) : rms v ^ 2 = (∑ i, v i ^ 2) / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rms]
  · exact rms_sq hn v

omit [Finite Y] in
/-- **Between as a weighted norm.** `Between = (1/n) ∑ᵢ ‖cᵢ‖²_π`. -/
theorem between_eq_sum_weightedNormSq (F : PromptField X Y)
    (B : BehaviorCharacterization Y n) :
    F.between B = (∑ i, weightedNormSq F.weightVec (F.centeredDefault B i)) / n := by
  simp only [between, betweenPromptSpread, expectation_eq_sum, rms_sq_eq, weightedNormSq,
    weightVec, centeredDefault, globalDefault, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]

omit [Finite Y] in
/-- The centered defaults have `π`-mean zero. -/
theorem sum_weightVec_mul_centeredDefault (F : PromptField X Y)
    (B : BehaviorCharacterization Y n) (i : Fin n) :
    ∑ x, F.weightVec x * F.centeredDefault B i x = 0 := by
  simp only [weightVec, centeredDefault, mul_sub, sum_sub_distrib, ← sum_mul,
    sum_toReal_eq_one, one_mul, globalDefault, globalDefaultBehavior, expectation_eq_sum,
    sub_self]

/-- **A stationary filter acts on the centered defaults by its matrix.** -/
theorem centeredDefault_filter (F : PromptField X Y) {S : X → PMF X}
    (hS : IsStationaryKernel S F.weight) (B : BehaviorCharacterization Y n) (i : Fin n) :
    (F.filter S).centeredDefault B i = kernelMatrix S *ᵥ F.centeredDefault B i := by
  funext x
  simp only [centeredDefault, filter_globalDefault_eq F hS, filter_defaultBehavior,
    expectation_eq_sum, mulVec, dotProduct, kernelMatrix, mul_sub, sum_sub_distrib, ← sum_mul,
    sum_toReal_eq_one, one_mul]

omit [Fintype X] [Finite Y] in
/-- **A reversible kernel is stationary.** If `π(x) M(x, u) = π(u) M(u, x)`, then `πM = π`. -/
theorem isStationaryKernel_of_reversible [Finite X] (F : PromptField X Y) (S : X → PMF X)
    (hrev : IsReversible F.weightVec (kernelMatrix S)) : IsStationaryKernel S F.weight := by
  have := Fintype.ofFinite X
  refine PMF.ext fun u => ?_
  have hbind : ((F.weight.bind S) u).toReal = ∑ x, F.weightVec x * kernelMatrix S x u := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ u)]
    simp only [ENNReal.toReal_mul, weightVec, kernelMatrix]
  have hval : ∑ x, F.weightVec x * kernelMatrix S x u = F.weightVec u := by
    rw [sum_congr rfl fun x _ => hrev x u, ← mul_sum]
    simp only [kernelMatrix, sum_toReal_eq_one, mul_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ u) (PMF.apply_ne_top _ u), hbind,
    hval]
  rfl

/-- **S2 (b), one step in operator form.** If the kernel matrix shrinks the `π`-weighted norm of
every mean-zero function by `c`, one stationary filter shrinks between by `c²`. -/
theorem between_filter_le_of_contraction (F : PromptField X Y) {S : X → PMF X}
    (hS : IsStationaryKernel S F.weight) {c : ℝ}
    (hc : ∀ f : X → ℝ, ∑ x, F.weightVec x * f x = 0 →
      weightedNormSq F.weightVec (kernelMatrix S *ᵥ f) ≤ c ^ 2 * weightedNormSq F.weightVec f)
    (B : BehaviorCharacterization Y n) :
    (F.filter S).between B ≤ c ^ 2 * F.between B := by
  rw [between_eq_sum_weightedNormSq, between_eq_sum_weightedNormSq, mul_div_assoc', mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg n)
  rw [centeredDefault_filter F hS]
  exact hc _ (sum_weightVec_mul_centeredDefault F B i)

/-- **S2 (b), the rate in operator form.** If the kernel matrix shrinks the `π`-weighted norm of
every mean-zero function by `c`, then `t` rounds of filtering shrink between by `c^{2t}`. This
holds for non-reversible kernels. -/
theorem between_iterate_le_pow (F : PromptField X Y) {S : X → PMF X}
    (hS : IsStationaryKernel S F.weight) {c : ℝ}
    (hc : ∀ f : X → ℝ, ∑ x, F.weightVec x * f x = 0 →
      weightedNormSq F.weightVec (kernelMatrix S *ᵥ f) ≤ c ^ 2 * weightedNormSq F.weightVec f)
    (B : BehaviorCharacterization Y n) (t : ℕ) :
    (F.iterateFilter S t).between B ≤ (c ^ 2) ^ t * F.between B := by
  induction t with
  | zero => simp [iterateFilter]
  | succ t ih =>
    have hS' : IsStationaryKernel S (F.iterateFilter S t).weight := by
      rw [iterateFilter_weight]; exact hS
    have hstep := between_filter_le_of_contraction _ hS'
      (by rw [weightVec_iterateFilter]; exact hc) B
    rw [iterateFilter_succ]
    calc ((F.iterateFilter S t).filter S).between B
        ≤ c ^ 2 * (F.iterateFilter S t).between B := hstep
      _ ≤ c ^ 2 * ((c ^ 2) ^ t * F.between B) := mul_le_mul_of_nonneg_left ih (sq_nonneg c)
      _ = (c ^ 2) ^ (t + 1) * F.between B := by ring

/-- **S2 (b), the rate for a reversible kernel.** Let the prompt weight be positive and the
kernel reversible. If the centered symmetrization has quadratic form bounded by `c` (so `c` can
be `λ_*`, the second largest absolute eigenvalue), then `t` rounds of filtering shrink between
by `c^{2t}`. -/
theorem between_iterate_le_pow_of_reversible (F : PromptField X Y) {S : X → PMF X}
    (hπ : ∀ x, 0 < F.weightVec x) (hrev : IsReversible F.weightVec (kernelMatrix S)) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hc : ∀ v : X → ℝ,
      |v ⬝ᵥ (centeredSymmetrize F.weightVec (kernelMatrix S) *ᵥ v)| ≤ c * (v ⬝ᵥ v))
    (B : BehaviorCharacterization Y n) (t : ℕ) :
    (F.iterateFilter S t).between B ≤ (c ^ 2) ^ t * F.between B :=
  between_iterate_le_pow F (isStationaryKernel_of_reversible F S hrev)
    (fun _ hf => weightedNormSq_le_of_centered hπ hrev hc0 hc hf) B t

/-- The centered defaults after `t` rounds are the `t`-th power of the kernel matrix applied to
the starting ones. -/
theorem centeredDefault_iterate [DecidableEq X] (F : PromptField X Y) {S : X → PMF X}
    (hS : IsStationaryKernel S F.weight) (B : BehaviorCharacterization Y n) (i : Fin n)
    (t : ℕ) :
    (F.iterateFilter S t).centeredDefault B i = (kernelMatrix S ^ t) *ᵥ F.centeredDefault B i := by
  induction t with
  | zero => simp [iterateFilter]
  | succ t ih =>
    have hS' : IsStationaryKernel S (F.iterateFilter S t).weight := by
      rw [iterateFilter_weight]; exact hS
    rw [iterateFilter_succ, centeredDefault_filter _ hS' B i, ih, mulVec_mulVec, ← pow_succ']

/-- **S2 (b), the exact modal formula.** For a reversible kernel and a positive weight, between
after `t` rounds is `(1/n) ∑ᵢ ∑ₖ (λₖ²)ᵗ ⟪bₖ, √π cᵢ⟫²`, with `(λₖ, bₖ)` the eigenpairs of the
symmetrization. The stationary mode carries no weight, since every `cᵢ` has mean zero. -/
theorem between_iterate_eq_modal [DecidableEq X] (F : PromptField X Y) {S : X → PMF X}
    (hπ : ∀ x, 0 < F.weightVec x) (hrev : IsReversible F.weightVec (kernelMatrix S))
    (B : BehaviorCharacterization Y n) (t : ℕ) :
    (F.iterateFilter S t).between B =
      (∑ i, ∑ k, ((isSymmetric_toEuclideanLin_iff.2
          (symmetrize_isHermitian hπ hrev)).eigenvalues rfl k ^ 2) ^ t *
        ⟪(isSymmetric_toEuclideanLin_iff.2 (symmetrize_isHermitian hπ hrev)).eigenvectorBasis
          rfl k, sqrtScale F.weightVec (F.centeredDefault B i)⟫_ℝ ^ 2) / n := by
  have hS := isStationaryKernel_of_reversible F S hrev
  rw [between_eq_sum_weightedNormSq, weightVec_iterateFilter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [centeredDefault_iterate F hS]
  exact weightedNormSq_pow_eq_modal hπ hrev rfl t _

end PromptField

end LeanInterp.SpectralHomogenization
