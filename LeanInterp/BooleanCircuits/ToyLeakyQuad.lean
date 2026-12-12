import LeanInterp.BooleanCircuits.ToyLeaky

/-!
# Exact certificates for the leaky ReLU, for a whole range of slopes

`ToyLeaky.lean` checks the leaky ReLU witnesses with intervals. Intervals lose precision as the
slope `α` grows. Near `α = 1` the network is almost linear. For any witness whose parameters
converge, the logits of a perfect mask then tend to `0`, and intervals cannot certify their signs.
Here we compute exactly, with `α` as a variable. `ToyLeakyAll.lean` uses these certificates for
every slope in `[0, 1)`.

Take a network with rational weights that do not depend on `α`. We allow the biases of the second
layer and of the output to move with the slope: each is `b + b' α` for rationals `b, b'`
(`SlopeNet`). A first-layer neuron has a rational pre-activation `z`. Its value is `z` if `z ≥ 0`
and `α z` otherwise. Both are polynomials in `α`. A second-layer pre-activation is then affine in
`α`. On a range `[lo, hi]` of slopes where it keeps one sign, its leaky ReLU is again a polynomial
in `α`, of degree at most `2`. So every masked logit is a quadratic `b₀ + b₁ α + b₂ α²` on that
range (`SlopeNet.logit_eq_eval`).

To show that a quadratic is positive for all `α` in `[lo, hi)` we use its **Bernstein
coefficients** `B₀, B₁, B₂` on `[lo, hi]`. They satisfy
`(hi - lo)² P(α) = B₀ (hi - α)² + 2 B₁ (α - lo)(hi - α) + B₂ (α - lo)²`.
If `B₀ > 0` and `B₁, B₂ ≥ 0`, every term is nonnegative and the first is positive. So `P > 0` on
`[lo, hi)` (`SlopeQuad.ne_zero_and_outputBit_of_quadSign`). Lean checks these signs by
computation in the kernel, piece by piece over a list of breakpoints `0 = β₀ < β₁ < ⋯ < βₘ = 1`
(`SlopeNet.piecesCertB`).

## Main declarations

* `SlopeQuad`, `SlopeQuad.eval`, `SlopeQuad.quadSign`,
  `SlopeQuad.ne_zero_and_outputBit_of_quadSign`.
* `SlopeNet`, `SlopeNet.atSlope`: fixed rational weights, biases that move with the slope.
* `SlopeNet.logitQuad`, `SlopeNet.logit_eq_eval`.
* `SlopeNet.pieceCertB`, `SlopeNet.piecesCertB`, `SlopeNet.strictUniquePattern_of_piecesCertB`.
-/

namespace BooleanCircuits

/-! ## Quadratics in the slope -/

/-- A **quadratic in the slope**: the triple `(b₀, b₁, b₂)` stands for `b₀ + b₁ α + b₂ α²`. -/
abbrev SlopeQuad := ℚ × ℚ × ℚ

namespace SlopeQuad

/-- The value of the quadratic at the real slope `α`. -/
noncomputable def eval (P : SlopeQuad) (α : ℝ) : ℝ := P.1 + P.2.1 * α + P.2.2 * α ^ 2

/-- The value of the quadratic at the rational slope `a`. -/
def evalQ (P : SlopeQuad) (a : ℚ) : ℚ := P.1 + P.2.1 * a + P.2.2 * a ^ 2

/-- The constant quadratic `c`. -/
def const (c : ℚ) : SlopeQuad := (c, 0, 0)

/-- The quadratic `u P`. -/
def smul (u : ℚ) (P : SlopeQuad) : SlopeQuad := (u * P.1, u * P.2.1, u * P.2.2)

/-- The quadratic `α P`, for an affine `P`. The `α²` coefficient of `P` is dropped, so this is
right only when it is `0`. -/
def mulSlope (P : SlopeQuad) : SlopeQuad := (0, P.1, P.2.1)

/-- At a rational slope the real and the rational values agree. -/
theorem eval_ratCast (P : SlopeQuad) (a : ℚ) : P.eval a = (P.evalQ a : ℝ) := by
  simp only [eval, evalQ]
  push_cast
  ring

/-- The constant quadratic `c` has value `c`. -/
theorem eval_const (c : ℚ) (α : ℝ) : (const c).eval α = c := by
  simp [eval, const]

/-- Scaling the quadratic scales its value. -/
theorem eval_smul (u : ℚ) (P : SlopeQuad) (α : ℝ) : (smul u P).eval α = u * P.eval α := by
  simp only [eval, smul]
  push_cast
  ring

/-- The value of a sum is the sum of the values. -/
theorem eval_add (P Q : SlopeQuad) (α : ℝ) : (P + Q).eval α = P.eval α + Q.eval α := by
  simp only [eval, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- The zero quadratic has value `0`. -/
theorem eval_zero (α : ℝ) : (0 : SlopeQuad).eval α = 0 := by
  simp [eval]

/-- The value of a finite sum is the sum of the values. -/
theorem eval_sum {ι : Type*} (s : Finset ι) (P : ι → SlopeQuad) (α : ℝ) :
    (∑ i ∈ s, P i).eval α = ∑ i ∈ s, (P i).eval α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, eval_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, eval_add, ih]

/-- For an affine `P`, `mulSlope` multiplies by `α`. -/
theorem eval_mulSlope {P : SlopeQuad} (hP : P.2.2 = 0) (α : ℝ) :
    P.mulSlope.eval α = α * P.eval α := by
  simp only [eval, mulSlope, hP]
  push_cast
  ring

/-! ## The leaky ReLU of an affine quadratic -/

/-- `P` is affine and keeps one sign on the slope range `[lo, hi]`: its `α²` coefficient is `0`,
and its values at `lo` and `hi` are both `≥ 0` or both `≤ 0`. -/
def signedB (lo hi : ℚ) (P : SlopeQuad) : Bool :=
  decide (P.2.2 = 0) &&
    (decide (0 ≤ P.evalQ lo ∧ 0 ≤ P.evalQ hi) || decide (P.evalQ lo ≤ 0 ∧ P.evalQ hi ≤ 0))

/-- The leaky ReLU of `P` on the slope range `[lo, hi]`: `P` if it is `≥ 0` at both ends, and
`α P` otherwise. -/
def leakyQuad (lo hi : ℚ) (P : SlopeQuad) : SlopeQuad :=
  if 0 ≤ P.evalQ lo ∧ 0 ≤ P.evalQ hi then P else P.mulSlope

/-- An affine function of `α` that is `≥ 0` at both ends of `[lo, hi]` is `≥ 0` in between. -/
theorem eval_nonneg_of_ends {P : SlopeQuad} (hP : P.2.2 = 0) {lo hi : ℚ} {α : ℝ}
    (hlo : (lo : ℝ) ≤ α) (hhi : α ≤ hi) (h₁ : 0 ≤ P.evalQ lo) (h₂ : 0 ≤ P.evalQ hi) :
    0 ≤ P.eval α := by
  have e₁ : (0 : ℝ) ≤ P.eval lo := by rw [eval_ratCast]; exact_mod_cast h₁
  have e₂ : (0 : ℝ) ≤ P.eval hi := by rw [eval_ratCast]; exact_mod_cast h₂
  simp only [eval, hP, Rat.cast_zero, zero_mul, add_zero] at e₁ e₂ ⊢
  rcases le_total 0 (P.2.1 : ℝ) with hs | hs <;> nlinarith

/-- An affine function of `α` that is `≤ 0` at both ends of `[lo, hi]` is `≤ 0` in between. -/
theorem eval_nonpos_of_ends {P : SlopeQuad} (hP : P.2.2 = 0) {lo hi : ℚ} {α : ℝ}
    (hlo : (lo : ℝ) ≤ α) (hhi : α ≤ hi) (h₁ : P.evalQ lo ≤ 0) (h₂ : P.evalQ hi ≤ 0) :
    P.eval α ≤ 0 := by
  have e₁ : P.eval lo ≤ (0 : ℝ) := by rw [eval_ratCast]; exact_mod_cast h₁
  have e₂ : P.eval hi ≤ (0 : ℝ) := by rw [eval_ratCast]; exact_mod_cast h₂
  simp only [eval, hP, Rat.cast_zero, zero_mul, add_zero] at e₁ e₂ ⊢
  rcases le_total 0 (P.2.1 : ℝ) with hs | hs <;> nlinarith

/-- **The leaky ReLU of a signed affine quadratic is `leakyQuad`**, for every slope `α ≤ 1` in
`[lo, hi]`. -/
theorem leakyRelu_eval {P : SlopeQuad} {lo hi : ℚ} (hP : signedB lo hi P = true) {α : ℝ}
    (hlo : (lo : ℝ) ≤ α) (hhi : α ≤ hi) (hα : α ≤ 1) :
    leakyRelu α (P.eval α) = (leakyQuad lo hi P).eval α := by
  simp only [signedB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hP
  obtain ⟨h2, hsign⟩ := hP
  unfold leakyQuad
  split_ifs with hpos
  · exact leakyRelu_of_nonneg hα (eval_nonneg_of_ends h2 hlo hhi hpos.1 hpos.2)
  · have hneg : P.evalQ lo ≤ 0 ∧ P.evalQ hi ≤ 0 := hsign.resolve_left hpos
    rw [leakyRelu_of_nonpos hα (eval_nonpos_of_ends h2 hlo hhi hneg.1 hneg.2),
      eval_mulSlope h2]

/-! ## Signs from Bernstein coefficients -/

/-- The **Bernstein coefficients** of `P` on `[lo, hi]`: `P(lo)`, `P(lo) + (hi - lo) P'(lo) / 2`
and `P(hi)`. -/
def bernstein (lo hi : ℚ) (P : SlopeQuad) : ℚ × ℚ × ℚ :=
  (P.evalQ lo, P.evalQ lo + (hi - lo) * (P.2.1 + 2 * P.2.2 * lo) / 2, P.evalQ hi)

/-- The sign that the Bernstein coefficients certify on `[lo, hi)`: `some true` if `B₀ > 0` and
`B₁, B₂ ≥ 0`, `some false` if `B₀ < 0` and `B₁, B₂ ≤ 0`, and `none` otherwise. -/
def quadSign (lo hi : ℚ) (P : SlopeQuad) : Option Bool :=
  if 0 < (bernstein lo hi P).1 ∧ 0 ≤ (bernstein lo hi P).2.1 ∧ 0 ≤ (bernstein lo hi P).2.2 then
    some true
  else if (bernstein lo hi P).1 < 0 ∧ (bernstein lo hi P).2.1 ≤ 0 ∧
      (bernstein lo hi P).2.2 ≤ 0 then some false
  else none

/-- The Bernstein identity
`(hi - lo)² P(α) = B₀ (hi - α)² + 2 B₁ (α - lo)(hi - α) + B₂ (α - lo)²`. -/
theorem bernstein_identity (lo hi : ℚ) (P : SlopeQuad) (α : ℝ) :
    ((hi : ℝ) - lo) ^ 2 * P.eval α =
      ((bernstein lo hi P).1 : ℝ) * (hi - α) ^ 2 +
        2 * ((bernstein lo hi P).2.1 : ℝ) * (α - lo) * (hi - α) +
        ((bernstein lo hi P).2.2 : ℝ) * (α - lo) ^ 2 := by
  simp only [bernstein, eval, evalQ]
  push_cast
  ring

/-- **A certified sign holds on `[lo, hi)`.** If `quadSign` gives `b`, then for every `α` with
`lo ≤ α < hi` the value `P(α)` is nonzero and its output bit is `b`. -/
theorem ne_zero_and_outputBit_of_quadSign {lo hi : ℚ} {P : SlopeQuad} {b : Bool}
    (hs : quadSign lo hi P = some b) {α : ℝ} (hlo : (lo : ℝ) ≤ α) (hhi : α < hi) :
    P.eval α ≠ 0 ∧ outputBit (P.eval α) = b := by
  have hid := bernstein_identity lo hi P α
  unfold quadSign at hs
  set B := bernstein lo hi P
  have hw : 0 < ((hi : ℝ) - lo) ^ 2 := by nlinarith
  have ha : 0 < ((hi : ℝ) - α) ^ 2 := by nlinarith
  have hb : 0 ≤ ((α : ℝ) - lo) * (hi - α) := by nlinarith
  have hc : 0 ≤ ((α : ℝ) - lo) ^ 2 := sq_nonneg _
  split_ifs at hs with hpos hneg
  · cases hs
    have h₀ : (0 : ℝ) < B.1 := by exact_mod_cast hpos.1
    have h₁ : (0 : ℝ) ≤ B.2.1 := by exact_mod_cast hpos.2.1
    have h₂ : (0 : ℝ) ≤ B.2.2 := by exact_mod_cast hpos.2.2
    have hP : 0 < P.eval α := by
      refine pos_of_mul_pos_right (a := ((hi : ℝ) - lo) ^ 2) ?_ hw.le
      rw [hid]
      have := mul_pos h₀ ha
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h₁) hb
      have := mul_nonneg h₂ hc
      nlinarith
    exact ⟨hP.ne', by simp [hP]⟩
  · cases hs
    have h₀ : (B.1 : ℝ) < 0 := by exact_mod_cast hneg.1
    have h₁ : (B.2.1 : ℝ) ≤ 0 := by exact_mod_cast hneg.2.1
    have h₂ : (B.2.2 : ℝ) ≤ 0 := by exact_mod_cast hneg.2.2
    have hP : P.eval α < 0 := by
      refine neg_of_mul_neg_right (a := ((hi : ℝ) - lo) ^ 2) ?_ hw.le
      rw [hid]
      have := mul_neg_of_neg_of_pos h₀ ha
      have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num : (0 : ℝ) ≤ 2) h₁) hb
      have := mul_nonpos_of_nonpos_of_nonneg h₂ hc
      nlinarith
    exact ⟨hP.ne, by simp [hP.le]⟩

end SlopeQuad

/-! ## Networks whose biases move with the slope -/

/-- A **network whose biases move with the slope**: a rational network `base`, and for each
second-layer neuron and for the output a rational `slope`. At slope `α` the second-layer bias is
`dₖ + d'ₖ α` and the output bias is `c + c' α`. All weights stay fixed. -/
structure SlopeNet (h₁ h₂ : ℕ) where
  /-- The rational network at slope `0`. -/
  base : RatTwoLayerNet h₁ h₂
  /-- The rate `d'ₖ` at which the bias of second-layer neuron `k` moves with the slope. -/
  midSlope : Fin h₂ → ℚ
  /-- The rate `c'` at which the output bias moves with the slope. -/
  outSlope : ℚ

namespace SlopeNet

open SlopeQuad

variable {h₁ h₂ : ℕ} (S : SlopeNet h₁ h₂) (lo hi : ℚ)

/-- The real network at slope `α`. -/
noncomputable def atSlope (α : ℝ) : TwoLayerNet h₁ h₂ :=
  { S.base.toReal with
    midBias := fun k ↦ S.base.midBias k + S.midSlope k * α
    outBias := S.base.outBias + S.outSlope * α }

/-- The value of a first-layer neuron with rational pre-activation `z`: `z` if `z ≥ 0`, and
`α z` otherwise. -/
def firstQuad (z : ℚ) : SlopeQuad := if 0 ≤ z then const z else (0, z, 0)

/-- The pre-activation of second-layer neuron `k` with first-layer mask `M₁`, as a quadratic in
the slope (affine in fact). -/
def midQuad (M₁ : Finset (Fin h₁)) (k : Fin h₂) (x : Input) : SlopeQuad :=
  (S.base.midBias k, S.midSlope k, 0) +
    ∑ i ∈ M₁, smul (S.base.midWeight k i) (firstQuad (S.base.preact i x))

/-- The masked logit as a quadratic in the slope, on the slope range `[lo, hi]`. -/
def logitQuad (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) : SlopeQuad :=
  (S.base.outBias, S.outSlope, 0) +
    ∑ k ∈ M₂, smul (S.base.outWeight k) (leakyQuad lo hi (S.midQuad M₁ k x))

/-- Every second-layer pre-activation keeps one sign on `[lo, hi]`, for the mask `M₁` and the
input `x`. -/
def validB (M₁ : Finset (Fin h₁)) (x : Input) : Bool :=
  (List.finRange h₂).all fun k ↦ signedB lo hi (S.midQuad M₁ k x)

variable {S lo hi}

/-- The leaky ReLU of a rational number is the value of `firstQuad`, for a slope `α ≤ 1`. -/
theorem leakyRelu_ratCast {α : ℝ} (hα : α ≤ 1) (z : ℚ) :
    leakyRelu α z = (firstQuad z).eval α := by
  unfold firstQuad
  split_ifs with hz
  · rw [leakyRelu_of_nonneg hα (by exact_mod_cast hz), eval_const]
  · rw [leakyRelu_of_nonpos hα (by exact_mod_cast (not_le.1 hz).le)]
    simp only [eval]
    push_cast
    ring

/-- The value of a quadratic `(b₀, b₁, 0)` is `b₀ + b₁ α`. -/
theorem eval_affine (b₀ b₁ : ℚ) (α : ℝ) : eval (b₀, b₁, 0) α = b₀ + b₁ * α := by
  simp [eval]

/-- **The masked logit is the value of `logitQuad`**, for every slope `α ≤ 1` in `[lo, hi]`, when
`validB` passes. -/
theorem logit_eq_eval {M₁ : Finset (Fin h₁)} {x : Input} (hv : S.validB lo hi M₁ x = true)
    (M₂ : Finset (Fin h₂)) {α : ℝ} (hlo : (lo : ℝ) ≤ α) (hhi : α ≤ hi) (hα : α ≤ 1) :
    (S.atSlope α).logit (leakyRelu α) M₁ M₂ x = (S.logitQuad lo hi M₁ M₂ x).eval α := by
  simp only [validB, List.all_eq_true, List.mem_finRange, forall_const] at hv
  have hpre : ∀ i, (S.atSlope α).preact i x = S.base.preact i x := fun i ↦
    S.base.toReal_preact i x
  -- Each second-layer pre-activation is the value of `midQuad`.
  have hmid : ∀ k, (S.atSlope α).midBias k +
      ∑ i ∈ M₁, (S.atSlope α).midWeight k i * leakyRelu α ((S.atSlope α).preact i x) =
      (S.midQuad M₁ k x).eval α := by
    intro k
    simp only [midQuad, eval_add, eval_affine, eval_sum, eval_smul, hpre, leakyRelu_ratCast hα]
    rfl
  have hhid : ∀ k, (S.atSlope α).hidden₂ (leakyRelu α) M₁ k x =
      (leakyQuad lo hi (S.midQuad M₁ k x)).eval α := by
    intro k
    rw [TwoLayerNet.hidden₂, hmid, leakyRelu_eval (hv k) hlo hhi hα]
  simp only [TwoLayerNet.logit, hhid, logitQuad, eval_add, eval_affine, eval_sum, eval_smul]
  rfl

/-! ## The certificate on one piece and on a list of pieces -/

variable (S : SlopeNet 3 3) (lo hi : ℚ)

/-- On the piece `[lo, hi)`, the mask `(M₁, M₂)` strictly decides `g` on all four inputs. -/
def perfectQuadB (M₁ M₂ : Finset (Fin 3)) (g : Gate) : Bool :=
  allInputs.all fun x ↦
    S.validB lo hi M₁ x && quadSign lo hi (S.logitQuad lo hi M₁ M₂ x) == some (g x)

/-- On the piece `[lo, hi)`, the mask `(M₁, M₂)` strictly decides the wrong bit on some input. -/
def imperfectQuadB (M₁ M₂ : Finset (Fin 3)) (g : Gate) : Bool :=
  allInputs.any fun x ↦
    S.validB lo hi M₁ x && quadSign lo hi (S.logitQuad lo hi M₁ M₂ x) == some (!g x)

/-- The **certificate on one piece** `[lo, hi)`: pattern `k` is the strict unique perfect pattern
for every slope in the piece. -/
def pieceCertB (g : Gate) (k : Fin 48) : Bool :=
  S.perfectQuadB lo hi Finset.univ Finset.univ g &&
    (List.finRange 48).all fun k' ↦
      if k' = k then S.perfectQuadB lo hi (toyNodeMask k').1 (toyNodeMask k').2 g
      else S.imperfectQuadB lo hi (toyNodeMask k').1 (toyNodeMask k').2 g

/-- The **certificate on a list of breakpoints** `β₀ < β₁ < ⋯ < βₘ`: every piece `[βⱼ, βⱼ₊₁)`
passes `pieceCertB`. -/
def piecesCertB (g : Gate) (k : Fin 48) : List ℚ → Bool
  | a :: b :: rest => decide (a < b) && S.pieceCertB a b g k && piecesCertB g k (b :: rest)
  | _ => true

variable {S lo hi}

/-- A passing `perfectQuadB` gives strict verdicts on all four inputs. -/
theorem strictlyDecidesAt_of_perfectQuadB {M₁ M₂ : Finset (Fin 3)} {g : Gate}
    (h : S.perfectQuadB lo hi M₁ M₂ g = true) {α : ℝ} (hlo : (lo : ℝ) ≤ α) (hhi : α < hi)
    (hα : α ≤ 1) (x : Input) : (S.atSlope α).StrictlyDecidesAt (leakyRelu α) M₁ M₂ x (g x) := by
  simp only [perfectQuadB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hv, hs⟩ := forall_input_iff_allInputs.2 h x
  rw [TwoLayerNet.StrictlyDecidesAt, logit_eq_eval hv M₂ hlo hhi.le hα]
  exact ne_zero_and_outputBit_of_quadSign hs hlo hhi

/-- A passing `imperfectQuadB` gives a strict wrong verdict on some input. -/
theorem exists_strictlyDecidesAt_of_imperfectQuadB {M₁ M₂ : Finset (Fin 3)} {g : Gate}
    (h : S.imperfectQuadB lo hi M₁ M₂ g = true) {α : ℝ} (hlo : (lo : ℝ) ≤ α) (hhi : α < hi)
    (hα : α ≤ 1) : ∃ x, (S.atSlope α).StrictlyDecidesAt (leakyRelu α) M₁ M₂ x (!g x) := by
  simp only [imperfectQuadB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨x, -, hv, hs⟩ := h
  refine ⟨x, ?_⟩
  rw [TwoLayerNet.StrictlyDecidesAt, logit_eq_eval hv M₂ hlo hhi.le hα]
  exact ne_zero_and_outputBit_of_quadSign hs hlo hhi

/-- **Soundness on one piece.** If the piece certificate passes, pattern `k` is the strict unique
perfect pattern for every slope `α ≤ 1` with `lo ≤ α < hi`. -/
theorem strictUniquePattern_of_pieceCertB {g : Gate} {k : Fin 48}
    (h : S.pieceCertB lo hi g k = true) {α : ℝ} (hlo : (lo : ℝ) ≤ α) (hhi : α < hi)
    (hα : α ≤ 1) : (S.atSlope α).StrictUniquePattern (leakyRelu α) g k := by
  simp only [pieceCertB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  obtain ⟨hfull, hpat⟩ := h
  have hk : S.perfectQuadB lo hi (toyNodeMask k).1 (toyNodeMask k).2 g = true := by
    simpa only [↓reduceIte] using hpat k
  have hother : ∀ k', k' ≠ k →
      S.imperfectQuadB lo hi (toyNodeMask k').1 (toyNodeMask k').2 g = true :=
    fun k' hk' ↦ by simpa only [hk', ↓reduceIte] using hpat k'
  exact ⟨strictlyDecidesAt_of_perfectQuadB hfull hlo hhi hα,
    strictlyDecidesAt_of_perfectQuadB hk hlo hhi hα,
    fun k' hk' ↦ exists_strictlyDecidesAt_of_imperfectQuadB (hother k' hk') hlo hhi hα⟩

/-- **Soundness on a list of pieces.** If the certificate passes on the breakpoints `a :: rest`,
then pattern `k` is the strict unique perfect pattern for every slope `α ≤ 1` from `a` up to, but
not including, the last breakpoint. -/
theorem strictUniquePattern_of_piecesCertB {g : Gate} {k : Fin 48} :
    ∀ (a : ℚ) (rest : List ℚ), S.piecesCertB g k (a :: rest) = true → ∀ {α : ℝ},
      (a : ℝ) ≤ α → α < (rest.getLastD a : ℚ) → α ≤ 1 →
        (S.atSlope α).StrictUniquePattern (leakyRelu α) g k
  | a, [], _, _, hlo, hhi, _ => absurd hhi (not_lt.2 hlo)
  | a, b :: rest, h, α, hlo, hhi, hα => by
    simp only [piecesCertB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, hpiece⟩, hrest⟩ := h
    rcases lt_or_ge α b with hb | hb
    · exact strictUniquePattern_of_pieceCertB hpiece hlo hb hα
    · refine strictUniquePattern_of_piecesCertB b rest hrest hb ?_ hα
      simpa only [List.getLastD_cons] using hhi

end SlopeNet

end BooleanCircuits
