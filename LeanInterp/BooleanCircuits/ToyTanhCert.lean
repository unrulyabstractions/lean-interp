import LeanInterp.BooleanCircuits.ToyRealizable
import LeanInterp.BooleanCircuits.ToyTanhEnclosure

/-!
# Interval certificates for networks with a smooth activation

For the ReLU and the Heaviside step, an integer network has integer values everywhere, so Lean
checks its masks by exact computation (`IntNet.lean`). For `tanh` the values are irrational. We
use interval arithmetic instead. Every real value inside the network gets a rational interval
that contains it, computed from certified bounds on the activation (`IsEnclosure`). If the
interval of a logit lies strictly above `0`, the output bit is `1`. If it lies strictly below `0`,
the output bit is `0`. Lean computes the intervals and checks these signs by computation. An
enclosure also requires the activation to be monotone, as `tanh` is.

The intervals are pairs `(lo, hi)` of rationals, added componentwise. A weight `u` scales an
interval, swapping its ends when `u < 0` (`scaleInterval`). A monotone activation sends an
interval to the interval between the lower bound at `lo` and the upper bound at `hi`
(`actInterval`). So, when `E` is an enclosure of the activation, the logit of a rational network
lies in `RatTwoLayerNet.logitInterval` (`RatTwoLayerNet.logit_mem`).

Perfectness asks only that each output bit be right. A logit of exactly `0` gives the bit `0`
before and after negation. The certificate proves more: every logit it checks is nonzero
(`TwoLayerNet.StrictlyDecidesAt`). Negating the output layer negates every logit
(`TwoLayerNet.negOut`). It then flips every checked bit, so a certificate for XOR gives one for
XNOR (`TwoLayerNet.StrictUniquePattern.negOut`). The Boolean test `RatTwoLayerNet.certB` checks
the full mask and the 48 patterns. Its soundness is `RatTwoLayerNet.strictUniquePattern_of_certB`.

## Main declarations

* `InInterval`, `scaleInterval`, `actInterval`, `IsEnclosure`, `tanhEnclosure`,
  `isEnclosure_tanh`.
* `RatTwoLayerNet`, `RatTwoLayerNet.logitInterval`, `RatTwoLayerNet.logit_mem`.
* `TwoLayerNet.StrictlyDecidesAt`, `TwoLayerNet.StrictUniquePattern`, `TwoLayerNet.negOut`.
* `RatTwoLayerNet.certB`, `RatTwoLayerNet.strictUniquePattern_of_certB`.
-/

namespace BooleanCircuits

/-! ## Rational intervals -/

/-- The real number `r` lies in the rational interval `I = (lo, hi)`: `lo ≤ r ≤ hi`. -/
def InInterval (I : ℚ × ℚ) (r : ℝ) : Prop := (I.1 : ℝ) ≤ r ∧ r ≤ I.2

/-- The interval `u · I`. Multiplying by a negative `u` swaps the two ends. -/
def scaleInterval (u : ℚ) (I : ℚ × ℚ) : ℚ × ℚ :=
  if 0 ≤ u then (u * I.1, u * I.2) else (u * I.2, u * I.1)

/-- If `r` lies in `I`, then `u r` lies in `u · I`. -/
theorem InInterval.scale {I : ℚ × ℚ} {r : ℝ} (h : InInterval I r) (u : ℚ) :
    InInterval (scaleInterval u I) (u * r) := by
  unfold scaleInterval
  split_ifs with hu
  · have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
    refine ⟨?_, ?_⟩ <;> push_cast
    · exact mul_le_mul_of_nonneg_left h.1 hu'
    · exact mul_le_mul_of_nonneg_left h.2 hu'
  · have hu' : (u : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hu).le
    refine ⟨?_, ?_⟩ <;> push_cast
    · exact mul_le_mul_of_nonpos_left h.2 hu'
    · exact mul_le_mul_of_nonpos_left h.1 hu'

/-- If `r` lies in `I` and `r'` lies in `I'`, then `r + r'` lies in `I + I'`. -/
theorem InInterval.add {I I' : ℚ × ℚ} {r r' : ℝ} (h : InInterval I r) (h' : InInterval I' r') :
    InInterval (I + I') (r + r') := by
  refine ⟨?_, ?_⟩ <;> push_cast [Prod.fst_add, Prod.snd_add]
  · exact add_le_add h.1 h'.1
  · exact add_le_add h.2 h'.2

/-- A rational `c` lies in the point interval `(c, c)`. -/
theorem inInterval_self (c : ℚ) : InInterval (c, c) c := ⟨le_rfl, le_rfl⟩

/-- Sums of intervals contain sums of their members. -/
theorem inInterval_sum {ι : Type*} (s : Finset ι) {I : ι → ℚ × ℚ} {r : ι → ℝ}
    (h : ∀ i ∈ s, InInterval (I i) (r i)) : InInterval (∑ i ∈ s, I i) (∑ i ∈ s, r i) := by
  refine ⟨?_, ?_⟩ <;> push_cast [Prod.fst_sum, Prod.snd_sum]
  · exact Finset.sum_le_sum fun i hi ↦ (h i hi).1
  · exact Finset.sum_le_sum fun i hi ↦ (h i hi).2

/-! ## Enclosures of an activation -/

/-- `E` is an **enclosure** of the activation `σ` when `σ` is monotone and `E q` is an interval
that contains `σ q`, for every rational `q`. -/
def IsEnclosure (σ : ℝ → ℝ) (E : ℚ → ℚ × ℚ) : Prop :=
  Monotone σ ∧ ∀ q : ℚ, InInterval (E q) (σ q)

/-- An interval that contains `σ r` for every `r` in `I`, when `E` is an enclosure of `σ`. It
takes the lower bound at the left end `I.1` and the upper bound at the right end `I.2`. -/
def actInterval (E : ℚ → ℚ × ℚ) (I : ℚ × ℚ) : ℚ × ℚ := ((E I.1).1, (E I.2).2)

/-- If `r` lies in `I`, then `σ r` lies in `actInterval E I`. This uses that `σ` is monotone. -/
theorem IsEnclosure.act {σ : ℝ → ℝ} {E : ℚ → ℚ × ℚ} (hE : IsEnclosure σ E) {I : ℚ × ℚ} {r : ℝ}
    (h : InInterval I r) : InInterval (actInterval E I) (σ r) :=
  ⟨(hE.2 I.1).1.trans (hE.1 h.1), (hE.1 h.2).trans (hE.2 I.2).2⟩

/-- The enclosure of `tanh` that we use: `5` halvings, `6` Taylor terms, precision `2⁻¹⁶`. -/
def tanhEnclosure : ℚ → ℚ × ℚ := tanhBounds 5 6 16

/-- **`tanhEnclosure` is an enclosure of `tanh`.** -/
theorem isEnclosure_tanh : IsEnclosure Real.tanh tanhEnclosure :=
  ⟨Real.tanh_monotone, fun q ↦ tanhBounds_spec 5 (by norm_num) 16 q⟩

/-! ## Networks with rational weights -/

/-- A **network with two hidden layers and rational weights**. The fields match those of
`TwoLayerNet`. -/
structure RatTwoLayerNet (h₁ h₂ : ℕ) where
  /-- The weight from input `j` to first-layer neuron `i`. -/
  inWeight : Fin h₁ → Fin 2 → ℚ
  /-- The bias of first-layer neuron `i`. -/
  inBias : Fin h₁ → ℚ
  /-- The weight from first-layer neuron `i` to second-layer neuron `k`. -/
  midWeight : Fin h₂ → Fin h₁ → ℚ
  /-- The bias of second-layer neuron `k`. -/
  midBias : Fin h₂ → ℚ
  /-- The weight from second-layer neuron `k` to the output. -/
  outWeight : Fin h₂ → ℚ
  /-- The output bias. -/
  outBias : ℚ

/-- The rational value of a bit: `1` for `true` and `0` for `false`. -/
def bitRat (b : Bool) : ℚ := if b then 1 else 0

/-- The real value of a bit is the cast of its rational value. -/
theorem bitValue_eq_ratCast (b : Bool) : bitValue b = (bitRat b : ℝ) := by
  cases b <;> simp [bitRat]

namespace RatTwoLayerNet

variable {h₁ h₂ : ℕ} (N : RatTwoLayerNet h₁ h₂) (E : ℚ → ℚ × ℚ)

/-- The real network with the same weights. -/
def toReal : TwoLayerNet h₁ h₂ where
  inWeight i j := N.inWeight i j
  inBias i := N.inBias i
  midWeight k i := N.midWeight k i
  midBias k := N.midBias k
  outWeight k := N.outWeight k
  outBias := N.outBias

/-- The pre-activation of first-layer neuron `i`, a rational number. -/
def preact (i : Fin h₁) (x : Input) : ℚ := N.inBias i + ∑ j, N.inWeight i j * bitRat (x j)

/-- An interval that contains the value of second-layer neuron `k` with first-layer mask `M₁`,
when `E` is an enclosure of the activation. It applies `actInterval` to the interval of the
neuron's pre-activation. -/
def hiddenInterval (M₁ : Finset (Fin h₁)) (k : Fin h₂) (x : Input) : ℚ × ℚ :=
  actInterval E ((N.midBias k, N.midBias k) +
    ∑ i ∈ M₁, scaleInterval (N.midWeight k i) (E (N.preact i x)))

/-- An interval that contains the masked logit of the node mask `(M₁, M₂)`, when `E` is an
enclosure of the activation. -/
def logitInterval (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) : ℚ × ℚ :=
  (N.outBias, N.outBias) + ∑ k ∈ M₂, scaleInterval (N.outWeight k) (N.hiddenInterval E M₁ k x)

/-- The real pre-activation is the cast of the rational one. -/
theorem toReal_preact (i : Fin h₁) (x : Input) : N.toReal.preact i x = N.preact i x := by
  simp only [TwoLayerNet.preact, preact, toReal, bitValue_eq_ratCast]
  push_cast
  rfl

variable {E} {σ : ℝ → ℝ}

/-- **The logit lies in its interval.** If `E` is an enclosure of `σ`, the masked logit of the
real network with activation `σ` lies in `logitInterval`. -/
theorem logit_mem (hE : IsEnclosure σ E) (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂))
    (x : Input) : InInterval (N.logitInterval E M₁ M₂ x) (N.toReal.logit σ M₁ M₂ x) := by
  have hhid : ∀ k, InInterval (N.hiddenInterval E M₁ k x) (N.toReal.hidden₂ σ M₁ k x) := by
    intro k
    refine hE.act ((inInterval_self _).add (inInterval_sum _ fun i _ ↦ ?_))
    rw [toReal_preact]
    exact (hE.2 _).scale _
  exact (inInterval_self _).add (inInterval_sum _ fun k _ ↦ (hhid k).scale _)

end RatTwoLayerNet

/-! ## Strict verdicts -/

/-- The sign that an interval certifies: `some true` if it lies above `0`, `some false` if it
lies below `0`, and `none` if it contains `0`. -/
def intervalSign (I : ℚ × ℚ) : Option Bool :=
  if 0 < I.1 then some true else if I.2 < 0 then some false else none

namespace TwoLayerNet

variable {h₁ h₂ : ℕ} (σ : ℝ → ℝ) (N : TwoLayerNet h₁ h₂)

/-- The mask `(M₁, M₂)` **strictly decides** the bit `b` on input `x`: its logit is nonzero and its
output bit is `b`. -/
def StrictlyDecidesAt (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) (b : Bool) : Prop :=
  N.logit σ M₁ M₂ x ≠ 0 ∧ outputBit (N.logit σ M₁ M₂ x) = b

/-- A **strict unique perfect pattern**: the full mask and pattern `k` strictly decide `g` on all
four inputs, and every other pattern strictly decides the wrong bit on some input. -/
def StrictUniquePattern (N : TwoLayerNet 3 3) (g : Gate) (k : Fin 48) : Prop :=
  (∀ x, N.StrictlyDecidesAt σ Finset.univ Finset.univ x (g x)) ∧
    (∀ x, N.StrictlyDecidesAt σ (toyNodeMask k).1 (toyNodeMask k).2 x (g x)) ∧
    ∀ k', k' ≠ k → ∃ x, N.StrictlyDecidesAt σ (toyNodeMask k').1 (toyNodeMask k').2 x (!g x)

variable {σ}

/-- A strict unique perfect pattern is a unique perfect pattern. -/
theorem StrictUniquePattern.uniquePerfectPattern {N : TwoLayerNet 3 3} {g : Gate} {k : Fin 48}
    (h : N.StrictUniquePattern σ g k) : N.UniquePerfectPattern σ g k := by
  obtain ⟨hfull, hpat, hother⟩ := h
  refine ⟨fun x ↦ (hfull x).2, fun k' ↦ ⟨fun hp ↦ ?_, ?_⟩⟩
  · -- A perfect `k' ≠ k` would give the right bit on the input where it gives the wrong one.
    by_contra hne
    obtain ⟨x, -, hx⟩ := hother k' hne
    rw [hp x] at hx
    cases g x <;> simp at hx
  · rintro rfl
    exact fun x ↦ (hpat x).2

/-- The network with its output layer negated: output weights `-uₖ` and output bias `-c`. -/
def negOut : TwoLayerNet h₁ h₂ :=
  { N with outWeight := fun k ↦ -N.outWeight k, outBias := -N.outBias }

/-- Negating the output layer negates every masked logit. -/
theorem logit_negOut (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) :
    N.negOut.logit σ M₁ M₂ x = -N.logit σ M₁ M₂ x := by
  -- The hidden layers are unchanged.
  have hhid : ∀ k, N.negOut.hidden₂ σ M₁ k x = N.hidden₂ σ M₁ k x := fun _ ↦ rfl
  simp only [logit, hhid]
  simp only [negOut, neg_mul, Finset.sum_neg_distrib, neg_add]

/-- A strict verdict flips under negation of the output layer. A zero logit would give `0` both
before and after, so the logit must be nonzero. -/
theorem StrictlyDecidesAt.negOut {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)} {x : Input}
    {b : Bool} (h : N.StrictlyDecidesAt σ M₁ M₂ x b) :
    N.negOut.StrictlyDecidesAt σ M₁ M₂ x (!b) := by
  obtain ⟨hne, hb⟩ := h
  rw [StrictlyDecidesAt, logit_negOut]
  refine ⟨neg_ne_zero.2 hne, ?_⟩
  subst hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [outputBit, hlt, hlt.le]
  · simp [outputBit, hgt, hgt.le]

/-- **A strict certificate for `g` gives one for `¬g`** on the network with negated output. -/
theorem StrictUniquePattern.negOut {N : TwoLayerNet 3 3} {g : Gate} {k : Fin 48}
    (h : N.StrictUniquePattern σ g k) : N.negOut.StrictUniquePattern σ (fun x ↦ !g x) k :=
  ⟨fun x ↦ (h.1 x).negOut, fun x ↦ (h.2.1 x).negOut, fun k' hk' ↦
    let ⟨x, hx⟩ := h.2.2 k' hk'
    ⟨x, hx.negOut⟩⟩

end TwoLayerNet

/-- If `r` lies in an interval whose certified sign is `b`, then `r ≠ 0` and the output bit of
`r` is `b`. -/
theorem ne_zero_and_outputBit_of_intervalSign {I : ℚ × ℚ} {r : ℝ} (h : InInterval I r) {b : Bool}
    (hs : intervalSign I = some b) : r ≠ 0 ∧ outputBit r = b := by
  unfold intervalSign at hs
  split_ifs at hs with hpos hneg
  · have hr : 0 < r := lt_of_lt_of_le (by exact_mod_cast hpos) h.1
    cases hs
    exact ⟨hr.ne', by simp [hr]⟩
  · have hr : r < 0 := lt_of_le_of_lt h.2 (by exact_mod_cast hneg)
    cases hs
    exact ⟨hr.ne, by simp [hr.le]⟩

/-! ## The certificate -/

namespace RatTwoLayerNet

variable (N : RatTwoLayerNet 3 3) (E : ℚ → ℚ × ℚ)

/-- A Boolean test that the mask `(M₁, M₂)` strictly decides `g` on all four inputs. -/
def perfectCertB (M₁ M₂ : Finset (Fin 3)) (g : Gate) : Bool :=
  allInputs.all fun x ↦ intervalSign (N.logitInterval E M₁ M₂ x) == some (g x)

/-- A Boolean test that the mask `(M₁, M₂)` strictly decides the wrong bit on some input. -/
def imperfectCertB (M₁ M₂ : Finset (Fin 3)) (g : Gate) : Bool :=
  allInputs.any fun x ↦ intervalSign (N.logitInterval E M₁ M₂ x) == some (!g x)

/-- The **certificate** that pattern `k` is the strict unique perfect pattern: the full mask and
pattern `k` pass `perfectCertB`, and the other 47 patterns pass `imperfectCertB`. -/
def certB (g : Gate) (k : Fin 48) : Bool :=
  N.perfectCertB E Finset.univ Finset.univ g &&
    (List.finRange 48).all fun k' ↦
      if k' = k then N.perfectCertB E (toyNodeMask k').1 (toyNodeMask k').2 g
      else N.imperfectCertB E (toyNodeMask k').1 (toyNodeMask k').2 g

variable {N E} {σ : ℝ → ℝ}

/-- A passing `perfectCertB` gives strict verdicts on all four inputs. -/
theorem strictlyDecidesAt_of_perfectCertB (hE : IsEnclosure σ E) {M₁ M₂ : Finset (Fin 3)}
    {g : Gate} (h : N.perfectCertB E M₁ M₂ g = true) (x : Input) :
    N.toReal.StrictlyDecidesAt σ M₁ M₂ x (g x) := by
  simp only [perfectCertB, List.all_eq_true, beq_iff_eq] at h
  exact ne_zero_and_outputBit_of_intervalSign (N.logit_mem hE M₁ M₂ x)
    (forall_input_iff_allInputs.2 h x)

/-- A passing `imperfectCertB` gives a strict wrong verdict on some input. -/
theorem exists_strictlyDecidesAt_of_imperfectCertB (hE : IsEnclosure σ E) {M₁ M₂ : Finset (Fin 3)}
    {g : Gate} (h : N.imperfectCertB E M₁ M₂ g = true) :
    ∃ x, N.toReal.StrictlyDecidesAt σ M₁ M₂ x (!g x) := by
  simp only [imperfectCertB, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨x, -, hx⟩ := h
  exact ⟨x, ne_zero_and_outputBit_of_intervalSign (N.logit_mem hE M₁ M₂ x) hx⟩

/-- **Soundness of the certificate.** If `E` is an enclosure of `σ` and the certificate passes,
then pattern `k` is the strict unique perfect pattern of the real network with activation `σ`. -/
theorem strictUniquePattern_of_certB (hE : IsEnclosure σ E) {g : Gate} {k : Fin 48}
    (h : N.certB E g k = true) : N.toReal.StrictUniquePattern σ g k := by
  simp only [certB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at h
  obtain ⟨hfull, hpat⟩ := h
  -- Pattern `k` passes the perfect test, and every other pattern passes the imperfect test.
  have hk : N.perfectCertB E (toyNodeMask k).1 (toyNodeMask k).2 g = true := by
    simpa only [↓reduceIte] using hpat k
  have hother : ∀ k', k' ≠ k → N.imperfectCertB E (toyNodeMask k').1 (toyNodeMask k').2 g = true :=
    fun k' hk' ↦ by simpa only [hk', ↓reduceIte] using hpat k'
  exact ⟨strictlyDecidesAt_of_perfectCertB hE hfull, strictlyDecidesAt_of_perfectCertB hE hk,
    fun k' hk' ↦ exists_strictlyDecidesAt_of_imperfectCertB hE (hother k' hk')⟩

end RatTwoLayerNet

end BooleanCircuits
