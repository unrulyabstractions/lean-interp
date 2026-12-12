import LeanInterp.BooleanCircuits.ToyTanh

/-!
# With the leaky ReLU, the same 39 patterns as with the ReLU

The toy study trains its `2 → 3 → 3 → 1` networks with `tanh` and with the leaky ReLU
`x ↦ max(x, α x)`. PyTorch's default slope is `α = 1/100`. Here we prove that, for XOR and XNOR,
the leaky ReLU realizes exactly the 39 patterns that the ReLU and `tanh` realize, for every slope
`0 ≤ α ≤ 3/20` and every slope `α ≥ 20/3` (`patternRealizable_leaky_iff`). With slope `α = 1`
the activation is the identity, and no pattern is realizable (`not_patternRealizable_leaky_one`).

The direction that rules out shape `(1, 1)` holds for every monotone activation
(`PatternRealizable.shape_ne`). The leaky ReLU is monotone for `α ≥ 0`.

The direction that builds networks reuses the integer ReLU witnesses of `ToyWitnesses.lean`. Two
problems stand in the way. First, some ReLU witnesses have a logit of exactly `0` on an input
where XOR is `0`. A small slope can push such a logit above `0`. So we double the output layer and
subtract `1`: the logit `L` becomes `2 L - 1`. On integer logits this keeps every output bit and
makes every logit odd, hence at least `1` away from `0` (`IntTwoLayerNet.oddRat`). Second, the
slope changes every value inside the network. We bound these changes for all slopes in `[0, 3/20]`
at once. For a rational pre-activation `q < 0`, every such slope gives an output between
`(3/20) q` and `0` (`leakyEnclosure`). The interval certificate of `ToyTanhCert.lean` then checks
each witness for all these slopes in one computation in the kernel.

Large slopes reduce to small ones. For `α > 0` we have `max(x, α x) = α max(x, x / α)`, and a
positive factor on the activation can be absorbed into the weights of the next layer
(`patternRealizable_mul_iff`). So slope `α` realizes the same patterns as slope `1 / α`.

The slopes strictly between `3/20` and `20/3`, other than `1`, are the statement
`LeakyMiddleSlopes`. `ToyLeakyAll.lean` proves it with exact certificates in the slope
(`leakyMiddleSlopes`).

## Main declarations

* `leakyRelu`, `leakyRelu_monotone`, `leakyRelu_zero`, `leakyRelu_one`.
* `leakyEnclosure`, `isEnclosure_leakyRelu`.
* `IntTwoLayerNet.oddRat`, `leakyBase`, and the certificates `leakyNet12_certB` …
  `leakyNet32_certB`.
* `TwoLayerNet.divOuter`, `patternRealizable_mul_iff`, `patternRealizable_leaky_inv_iff`.
* `patternRealizable_leaky_iff`, `patternRealizable_leaky_pytorch`,
  `patternRealizable_leaky_iff_relu`, `not_patternRealizable_leaky_one`,
  `singleDeletion_unsound_leaky`.
* `LeakyMiddleSlopes`: the statement for the other slopes, proved in `ToyLeakyAll.lean`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## The leaky ReLU -/

/-- The **leaky ReLU** with slope `α`: `x ↦ max(x, α x)`. For `0 ≤ α ≤ 1` it is `x` on
nonnegative inputs and `α x` on negative ones. Slope `0` is the ReLU. -/
noncomputable def leakyRelu (α : ℝ) (z : ℝ) : ℝ := max z (α * z)

/-- For a slope at most `1`, the leaky ReLU keeps nonnegative inputs. -/
theorem leakyRelu_of_nonneg {α z : ℝ} (hα : α ≤ 1) (hz : 0 ≤ z) : leakyRelu α z = z :=
  max_eq_left (by nlinarith)

/-- For a slope at most `1`, the leaky ReLU multiplies nonpositive inputs by `α`. -/
theorem leakyRelu_of_nonpos {α z : ℝ} (hα : α ≤ 1) (hz : z ≤ 0) : leakyRelu α z = α * z :=
  max_eq_right (by nlinarith)

/-- For a nonnegative slope the leaky ReLU is monotone: it is the maximum of two monotone
functions. -/
theorem leakyRelu_monotone {α : ℝ} (hα : 0 ≤ α) : Monotone (leakyRelu α) :=
  monotone_id.max (monotone_id.const_mul hα)

/-- Slope `0` gives the ReLU. -/
theorem leakyRelu_zero : leakyRelu 0 = relu := by
  funext z
  simp [leakyRelu, relu]

/-- Slope `1` gives the identity. -/
theorem leakyRelu_one : leakyRelu 1 = id := by
  funext z
  simp [leakyRelu]

/-- **Slope `α` is `α` times slope `1 / α`**, for `α > 0`: `max(x, α x) = α max(x, x / α)`. -/
theorem leakyRelu_eq_mul_inv {α : ℝ} (hα : 0 < α) (z : ℝ) :
    leakyRelu α z = α * leakyRelu α⁻¹ z := by
  rw [leakyRelu, leakyRelu, mul_max_of_nonneg _ _ hα.le, ← mul_assoc, mul_inv_cancel₀ hα.ne',
    one_mul, max_comm]

/-! ## One enclosure for a whole range of slopes -/

/-- An interval that contains the leaky ReLU of `q` for every slope in `[lo, hi]`, when
`0 ≤ lo ≤ hi ≤ 1`. A nonnegative `q` is kept. A negative `q` goes to `α q`, which lies between
`hi · q` and `lo · q`. -/
def leakyEnclosure (lo hi : ℚ) (q : ℚ) : ℚ × ℚ := if 0 ≤ q then (q, q) else (hi * q, lo * q)

/-- **`leakyEnclosure lo hi` encloses the leaky ReLU of every slope `α` in `[lo, hi]`**, when
`0 ≤ lo` and `hi ≤ 1`. -/
theorem isEnclosure_leakyRelu {α : ℝ} {lo hi : ℚ} (hlo : 0 ≤ lo) (hloα : (lo : ℝ) ≤ α)
    (hαhi : α ≤ hi) (hhi : hi ≤ 1) : IsEnclosure (leakyRelu α) (leakyEnclosure lo hi) := by
  have hα0 : 0 ≤ α := le_trans (by exact_mod_cast hlo) hloα
  have hα1 : α ≤ 1 := hαhi.trans (by exact_mod_cast hhi)
  refine ⟨leakyRelu_monotone hα0, fun q ↦ ?_⟩
  unfold leakyEnclosure
  split_ifs with hq
  · rw [leakyRelu_of_nonneg hα1 (by exact_mod_cast hq)]
    exact inInterval_self q
  · have hq' : (q : ℝ) < 0 := by exact_mod_cast not_le.1 hq
    rw [leakyRelu_of_nonpos hα1 hq'.le]
    constructor <;> push_cast <;> nlinarith

/-! ## The witnesses -/

/-- The rational network with logit `2 L - 1`, where `L` is the logit of the integer network `N`.
It doubles the output weights and maps the output bias `c` to `2 c - 1`. For the ReLU, `L` is an
integer, so `2 L - 1` is positive exactly when `L` is, and it is never `0`. -/
def IntTwoLayerNet.oddRat {h₁ h₂ : ℕ} (N : IntTwoLayerNet h₁ h₂) : RatTwoLayerNet h₁ h₂ where
  inWeight i j := N.inWeight i j
  inBias i := N.inBias i
  midWeight k i := N.midWeight k i
  midBias k := N.midBias k
  outWeight k := 2 * N.outWeight k
  outBias := 2 * N.outBias - 1

/-- The leaky ReLU base witness for each shape: the ReLU base witness with logit `2 L - 1`. Its
unique perfect pattern is `firstPattern` of the shape. Shape `(1, 1)` has no witness. -/
def leakyBase (s : ℕ × ℕ) : RatTwoLayerNet 3 3 := (reluBase s).oddRat

/-- The enclosure for all slopes in `[0, 3/20]`. -/
def smallSlopeEnclosure : ℚ → ℚ × ℚ := leakyEnclosure 0 (3 / 20)

/-! ## The certificates, checked in the kernel

Each certificate below evaluates, by computation in the kernel, the interval logits of the full
mask and the 48 patterns on all four inputs, for all slopes in `[0, 3/20]` at once. -/

/-- The `(1, 2)` witness passes the certificate for XOR, for every slope in `[0, 3/20]`. -/
theorem leakyNet12_certB :
    (leakyBase (1, 2)).certB smallSlopeEnclosure xorGate (firstPattern (1, 2)) = true := by
  decide +kernel

/-- The `(1, 3)` witness passes the certificate for XOR. -/
theorem leakyNet13_certB :
    (leakyBase (1, 3)).certB smallSlopeEnclosure xorGate (firstPattern (1, 3)) = true := by
  decide +kernel

/-- The `(2, 1)` witness passes the certificate for XOR. -/
theorem leakyNet21_certB :
    (leakyBase (2, 1)).certB smallSlopeEnclosure xorGate (firstPattern (2, 1)) = true := by
  decide +kernel

/-- The `(2, 2)` witness passes the certificate for XOR. -/
theorem leakyNet22_certB :
    (leakyBase (2, 2)).certB smallSlopeEnclosure xorGate (firstPattern (2, 2)) = true := by
  decide +kernel

/-- The `(2, 3)` witness passes the certificate for XOR. -/
theorem leakyNet23_certB :
    (leakyBase (2, 3)).certB smallSlopeEnclosure xorGate (firstPattern (2, 3)) = true := by
  decide +kernel

/-- The `(3, 1)` witness passes the certificate for XOR. -/
theorem leakyNet31_certB :
    (leakyBase (3, 1)).certB smallSlopeEnclosure xorGate (firstPattern (3, 1)) = true := by
  decide +kernel

/-- The `(3, 2)` witness passes the certificate for XOR. -/
theorem leakyNet32_certB :
    (leakyBase (3, 2)).certB smallSlopeEnclosure xorGate (firstPattern (3, 2)) = true := by
  decide +kernel

/-- **The base witness of every allowed shape passes its certificate.** -/
theorem leakyBase_certB {k : Fin 48} (hk : toyShape k ≠ (1, 1)) :
    (leakyBase (toyShape k)).certB smallSlopeEnclosure xorGate (firstPattern (toyShape k)) =
      true := by
  rcases toyShape_cases k hk with h | h | h | h | h | h | h <;> rw [h]
  exacts [leakyNet12_certB, leakyNet13_certB, leakyNet21_certB, leakyNet22_certB,
    leakyNet23_certB, leakyNet31_certB, leakyNet32_certB]

/-! ## Small slopes -/

/-- **The classification for small slopes.** For `0 ≤ α ≤ 3/20` and XOR or XNOR, pattern `k` is
the unique perfect pattern of some perfect leaky ReLU network `2 → 3 → 3 → 1` exactly when its
shape is not `(1, 1)`. -/
theorem patternRealizable_leaky_small_iff {α : ℝ} (h0 : 0 ≤ α) (hα : α ≤ 3 / 20) {g : Gate}
    (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable (leakyRelu α) g k ↔ toyShape k ≠ (1, 1) := by
  have hE : IsEnclosure (leakyRelu α) smallSlopeEnclosure :=
    isEnclosure_leakyRelu le_rfl (by simpa using h0) (by norm_num [hα]) (by norm_num)
  exact ⟨fun h ↦ h.shape_ne (leakyRelu_monotone h0) hg, fun hk ↦
    patternRealizable_of_strictUniquePattern hk
      ((leakyBase (toyShape k)).strictUniquePattern_of_certB hE (leakyBase_certB hk)) hg⟩

/-! ## Large slopes, by rescaling the activation -/

namespace TwoLayerNet

variable {h₁ h₂ : ℕ}

/-- The network for the activation `c σ`: the weights into the second layer and into the output
are divided by `c`. With activation `c σ` it has the logits of `N` with activation `σ`
(`logit_divOuter`). -/
noncomputable def divOuter (N : TwoLayerNet h₁ h₂) (c : ℝ) : TwoLayerNet h₁ h₂ :=
  { N with midWeight := fun k i ↦ N.midWeight k i / c, outWeight := fun k ↦ N.outWeight k / c }

/-- **A nonzero factor on the activation is absorbed by the next layer.** -/
theorem logit_divOuter (σ : ℝ → ℝ) (N : TwoLayerNet h₁ h₂) {c : ℝ} (hc : c ≠ 0)
    (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) :
    (N.divOuter c).logit (fun z ↦ c * σ z) M₁ M₂ x = N.logit σ M₁ M₂ x := by
  -- Each second-layer value is `c` times the old one.
  have hhid : ∀ k, (N.divOuter c).hidden₂ (fun z ↦ c * σ z) M₁ k x = c * N.hidden₂ σ M₁ k x := by
    intro k
    simp only [hidden₂, preact, divOuter]
    congr 2
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    field_simp
  simp only [logit, hhid]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [divOuter]
  field_simp

end TwoLayerNet

/-- One direction of `patternRealizable_mul_iff`. -/
theorem PatternRealizable.mul {σ : ℝ → ℝ} {g : Gate} {k : Fin 48} (h : PatternRealizable σ g k)
    {c : ℝ} (hc : c ≠ 0) : PatternRealizable (fun z ↦ c * σ z) g k := by
  obtain ⟨N, hfull, hall⟩ := h
  have hperf : ∀ M₁ M₂, (N.divOuter c).Perfect (fun z ↦ c * σ z) M₁ M₂ g ↔ N.Perfect σ M₁ M₂ g :=
    fun M₁ M₂ ↦ by simp only [TwoLayerNet.Perfect, N.logit_divOuter σ hc]
  exact ⟨N.divOuter c, (hperf _ _).2 hfull, fun k' ↦ (hperf _ _).trans (hall k')⟩

/-- **Multiplying the activation by a nonzero constant changes no realizable pattern.** -/
theorem patternRealizable_mul_iff {σ : ℝ → ℝ} {g : Gate} {k : Fin 48} {c : ℝ} (hc : c ≠ 0) :
    PatternRealizable (fun z ↦ c * σ z) g k ↔ PatternRealizable σ g k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul hc⟩
  have hσ : (fun z ↦ c⁻¹ * (c * σ z)) = σ := by
    funext z
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  simpa only [hσ] using h.mul (inv_ne_zero hc)

/-- **Slopes `α` and `1 / α` realize the same patterns**, for `α > 0`. -/
theorem patternRealizable_leaky_inv_iff {α : ℝ} (hα : 0 < α) {g : Gate} {k : Fin 48} :
    PatternRealizable (leakyRelu α) g k ↔ PatternRealizable (leakyRelu α⁻¹) g k := by
  have hfun : leakyRelu α = fun z ↦ α * leakyRelu α⁻¹ z := funext (leakyRelu_eq_mul_inv hα)
  rw [hfun, patternRealizable_mul_iff hα.ne']

/-! ## The classification -/

/-- **The leaky ReLU classification.** For a slope `0 ≤ α ≤ 3/20` or `α ≥ 20/3`, and for XOR or
XNOR, pattern `k` is the unique perfect pattern of some perfect leaky ReLU network
`2 → 3 → 3 → 1` exactly when its shape is not `(1, 1)`. These are the same 39 patterns as for the
ReLU and for `tanh`. -/
theorem patternRealizable_leaky_iff {α : ℝ} (hα : (0 ≤ α ∧ α ≤ 3 / 20) ∨ 20 / 3 ≤ α) {g : Gate}
    (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable (leakyRelu α) g k ↔ toyShape k ≠ (1, 1) := by
  rcases hα with ⟨h0, hα⟩ | hα
  · exact patternRealizable_leaky_small_iff h0 hα hg k
  · have hpos : 0 < α := by linarith
    have hinv : α⁻¹ ≤ 3 / 20 := by
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    rw [patternRealizable_leaky_inv_iff hpos]
    exact patternRealizable_leaky_small_iff (inv_nonneg.2 hpos.le) hinv hg k

/-- **PyTorch's default slope `1/100`** realizes the same 39 patterns. -/
theorem patternRealizable_leaky_pytorch {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable (leakyRelu (1 / 100)) g k ↔ toyShape k ≠ (1, 1) :=
  patternRealizable_leaky_iff (Or.inl ⟨by norm_num, by norm_num⟩) hg k

/-- **The leaky ReLU and the ReLU realize the same patterns**, for the slopes of
`patternRealizable_leaky_iff`. -/
theorem patternRealizable_leaky_iff_relu {α : ℝ} (hα : (0 ≤ α ∧ α ≤ 3 / 20) ∨ 20 / 3 ≤ α)
    {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable (leakyRelu α) g k ↔ PatternRealizable relu g k := by
  rw [patternRealizable_leaky_iff hα hg, patternRealizable_relu_iff hg]

/-- **False positives of the single-deletion test with the leaky ReLU, for 33 patterns.** For a
slope as in `patternRealizable_leaky_iff` and every pattern `k` whose shape is not `(1, 1)`,
`(2, 3)` or `(3, 2)`, some perfect network passes the single-deletion test for XOR without being
node identifiable. -/
theorem singleDeletion_unsound_leaky {α : ℝ} (hα : (0 ≤ α ∧ α ≤ 3 / 20) ∨ 20 / 3 ≤ α)
    (k : Fin 48) (h11 : toyShape k ≠ (1, 1)) (h23 : toyShape k ≠ (2, 3))
    (h32 : toyShape k ≠ (3, 2)) :
    ∃ N : TwoLayerNet 3 3, N.Perfect (leakyRelu α) Finset.univ Finset.univ xorGate ∧
      N.PassesSingleDeletionTest (leakyRelu α) xorGate ∧
      ¬ N.NodeIdentifiable (leakyRelu α) xorGate := by
  obtain ⟨N, hN⟩ := (patternRealizable_leaky_iff hα (Or.inl rfl) k).2 h11
  exact ⟨N, hN.1, hN.singleDeletion_unsound h23 h32⟩

/-! ## Slope `1`: the identity computes no XOR -/

/-- A function of the input is **affine** when it is `b + a₀ x₀ + a₁ x₁` for some reals. -/
def IsAffineFun (f : Input → ℝ) : Prop := ∃ a₀ a₁ b : ℝ, ∀ x, f x = affine a₀ a₁ b x

/-- Constants are affine. -/
theorem isAffineFun_const (c : ℝ) : IsAffineFun fun _ ↦ c :=
  ⟨0, 0, c, fun x ↦ by simp [affine]⟩

/-- Sums of affine functions are affine. -/
theorem IsAffineFun.add {f f' : Input → ℝ} (hf : IsAffineFun f) (hf' : IsAffineFun f') :
    IsAffineFun fun x ↦ f x + f' x := by
  obtain ⟨a₀, a₁, b, hf⟩ := hf
  obtain ⟨a₀', a₁', b', hf'⟩ := hf'
  exact ⟨a₀ + a₀', a₁ + a₁', b + b', fun x ↦ by simp only [hf, hf', affine]; ring⟩

/-- A constant times an affine function is affine. -/
theorem IsAffineFun.const_mul {f : Input → ℝ} (hf : IsAffineFun f) (c : ℝ) :
    IsAffineFun fun x ↦ c * f x := by
  obtain ⟨a₀, a₁, b, hf⟩ := hf
  exact ⟨c * a₀, c * a₁, c * b, fun x ↦ by simp only [hf, affine]; ring⟩

/-- A finite sum of affine functions is affine. -/
theorem isAffineFun_sum {ι : Type*} (s : Finset ι) {f : ι → Input → ℝ}
    (hf : ∀ i ∈ s, IsAffineFun (f i)) : IsAffineFun fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAffineFun_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **With the identity as activation, every masked logit is affine.** -/
theorem TwoLayerNet.isAffineFun_logit_id {h₁ h₂ : ℕ} (N : TwoLayerNet h₁ h₂)
    (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) : IsAffineFun (N.logit id M₁ M₂) := by
  have hpre : ∀ i, IsAffineFun (N.preact i) := fun i ↦ ⟨_, _, _, N.preact_eq_affine i⟩
  have hhid : ∀ k, IsAffineFun (N.hidden₂ id M₁ k) := fun k ↦
    (isAffineFun_const _).add (isAffineFun_sum M₁ fun i _ ↦ (hpre i).const_mul _)
  exact (isAffineFun_const _).add (isAffineFun_sum M₂ fun k _ ↦ (hhid k).const_mul _)

/-- **With slope `1` no pattern is realizable**, for XOR or XNOR. The leaky ReLU is then the
identity, the logit of the full network is affine, and its output bit is a threshold gate. -/
theorem not_patternRealizable_leaky_one {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    ¬ PatternRealizable (leakyRelu 1) g k := by
  rintro ⟨N, hfull, -⟩
  rw [leakyRelu_one] at hfull
  obtain ⟨a₀, a₁, b, hL⟩ := N.isAffineFun_logit_id Finset.univ Finset.univ
  exact IsThresholdGate.not_xorLike ⟨a₀, a₁, b, fun x ↦ by rw [← hfull x, hL]⟩ hg

/-! ## Sanity checks and the middle slopes -/

/-- **Sanity check: the hypotheses are met by real slopes, and the answer is not trivial.** With
PyTorch's slope `1/100`, pattern `2` (shape `(1, 2)`) is realizable for XOR and XNOR, though not
with the Heaviside step. Pattern `0` (shape `(1, 1)`) is not realizable. Slope `10` realizes
pattern `47`. Slope `1` realizes nothing. -/
theorem patternRealizable_leaky_examples :
    PatternRealizable (leakyRelu (1 / 100)) xorGate 2 ∧
      PatternRealizable (leakyRelu (1 / 100)) xnorGate 2 ∧ ¬ PatternRealizable heaviside xorGate 2 ∧
      ¬ PatternRealizable (leakyRelu (1 / 100)) xorGate 0 ∧
      PatternRealizable (leakyRelu 10) xorGate 47 ∧
      ¬ PatternRealizable (leakyRelu 1) xorGate 47 := by
  have h10 : (0 ≤ (10 : ℝ) ∧ (10 : ℝ) ≤ 3 / 20) ∨ 20 / 3 ≤ (10 : ℝ) := Or.inr (by norm_num)
  simp only [patternRealizable_leaky_pytorch (Or.inl rfl),
    patternRealizable_leaky_pytorch (Or.inr rfl), patternRealizable_heaviside_iff (Or.inl rfl),
    patternRealizable_leaky_iff h10 (Or.inl rfl)]
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    not_patternRealizable_leaky_one (Or.inl rfl) 47⟩

/-- **The slopes between `3/20` and `20/3`.** For every slope `α` with `3/20 < α < 20/3` and
`α ≠ 1`, and for XOR or XNOR, pattern `k` is realizable exactly when its shape is not `(1, 1)`.
The interval certificates of this file do not reach these slopes. Near slope `1` the network is
almost linear, and slope `1` itself computes no XOR (`not_patternRealizable_leaky_one`). If the
parameters of a witness converge as the slope tends to `1`, its logits on a perfect mask tend to
`0`, so interval margins run out. `ToyLeakyAll.lean` proves this statement (`leakyMiddleSlopes`)
with exact certificates that keep the slope as a variable. -/
def LeakyMiddleSlopes : Prop :=
  ∀ α : ℝ, 3 / 20 < α → α < 20 / 3 → α ≠ 1 → ∀ g : Gate, IsXorLike g → ∀ k : Fin 48,
    PatternRealizable (leakyRelu α) g k ↔ toyShape k ≠ (1, 1)

end BooleanCircuits
