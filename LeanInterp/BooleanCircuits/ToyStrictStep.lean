import LeanInterp.BooleanCircuits.ToyStrict

/-!
# Strict Heaviside witnesses: every bias lowered by one half

Every Heaviside witness of `ToyWitnesses.lean` is knife-edge twice over. Some hidden
pre-activations are exactly `0`, where the step jumps, and some logits are exactly `0`, where the
output bit jumps. A tiny change of one weight can then change which masks are perfect.

The repair lowers every bias, in both hidden layers and at the output, by `1/2`. On integer
pre-activations the step does not notice: `H(z - 1/2) = H(z)` for every integer `z`. So every
hidden value and every output bit stays the same, while every pre-activation and every logit
becomes a half-integer, at least `1/2` away from `0`. To keep integer weights we then double every
weight and bias, which changes no step and doubles every logit. The result is
`IntTwoLayerNet.halfShift`: weights `2a`, biases `2b - 1`, and logit `2 L - 1`
(`IntTwoLayerNet.halfShift_logit`). Every pre-activation of every mask is odd, hence nonzero
(`IntTwoLayerNet.halfShift_preact_ne_zero`, `IntTwoLayerNet.halfShift_midPreact_ne_zero`), and so
is every logit.

A unique perfect pattern whose masked logits are all nonzero is a strict unique perfect pattern
(`TwoLayerNet.UniquePerfectPattern.strictUniquePattern`). So the shifted witnesses give the strict
Heaviside classification (`strictPatternRealizable_heaviside_iff`): the same 27 patterns as
`patternRealizable_heaviside_iff`.

## Main declarations

* `TwoLayerNet.UniquePerfectPattern.strictUniquePattern`.
* `IntTwoLayerNet.halfShift`, `IntTwoLayerNet.halfShift_logit`,
  `IntTwoLayerNet.perfectB_halfShift`, `IntTwoLayerNet.halfShift_preact_ne_zero`,
  `IntTwoLayerNet.halfShift_midPreact_ne_zero`.
* `strictStepBase_uniqueB`, `strictPatternRealizable_heaviside_iff`.
-/

namespace BooleanCircuits

/-- **A unique perfect pattern with nonzero logits is strict.** If every masked logit is nonzero
on every input, then each perfect mask strictly decides `g`, and each imperfect pattern strictly
decides the wrong bit on an input where it fails. -/
theorem TwoLayerNet.UniquePerfectPattern.strictUniquePattern {σ : ℝ → ℝ} {N : TwoLayerNet 3 3}
    {g : Gate} {k : Fin 48} (h : N.UniquePerfectPattern σ g k)
    (hne : ∀ M₁ M₂ x, N.logit σ M₁ M₂ x ≠ 0) : N.StrictUniquePattern σ g k := by
  obtain ⟨hfull, hall⟩ := h
  refine ⟨fun x ↦ ⟨hne _ _ x, hfull x⟩, fun x ↦ ⟨hne _ _ x, (hall k).2 rfl x⟩, fun k' hk' ↦ ?_⟩
  -- Pattern `k'` is not perfect, so it gives the wrong bit on some input.
  have hnp : ¬ N.Perfect σ (toyNodeMask k').1 (toyNodeMask k').2 g := fun hp ↦ hk' ((hall k').1 hp)
  obtain ⟨x, hx⟩ := not_forall.1 hnp
  refine ⟨x, hne _ _ x, ?_⟩
  cases hb : outputBit (N.logit σ (toyNodeMask k').1 (toyNodeMask k').2 x) <;>
    cases hg : g x <;> simp_all

namespace IntTwoLayerNet

variable {h₁ h₂ : ℕ} (N : IntTwoLayerNet h₁ h₂)

/-- The **half-shifted network**: every bias `b` lowered to `b - 1/2`, then every weight and bias
doubled to stay integer. So weights become `2a` and biases `2b - 1`, in both hidden layers and at
the output. -/
def halfShift : IntTwoLayerNet h₁ h₂ where
  inWeight i j := 2 * N.inWeight i j
  inBias i := 2 * N.inBias i - 1
  midWeight k i := 2 * N.midWeight k i
  midBias k := 2 * N.midBias k - 1
  outWeight k := 2 * N.outWeight k
  outBias := 2 * N.outBias - 1

/-- The step does not notice the shift on integers: `H(2z - 1) = H(z)`. -/
theorem stepInt_two_mul_sub_one (z : ℤ) : stepInt (2 * z - 1) = stepInt z := by
  unfold stepInt
  split_ifs <;> omega

/-- A first-layer pre-activation `z` of `N` becomes `2z - 1`, which is odd. -/
theorem halfShift_preact (i : Fin h₁) (x : Input) :
    N.halfShift.preact i x = 2 * N.preact i x - 1 := by
  simp only [preact, halfShift, mul_add, Finset.mul_sum, mul_assoc]
  ring

/-- The second-layer pre-activation `z` of `N`, for the first-layer mask `M₁`, becomes `2z - 1`. -/
theorem halfShift_midPreact (M₁ : Finset (Fin h₁)) (k : Fin h₂) (x : Input) :
    N.halfShift.midBias k + ∑ i ∈ M₁, N.halfShift.midWeight k i *
        stepInt (N.halfShift.preact i x) =
      2 * (N.midBias k + ∑ i ∈ M₁, N.midWeight k i * stepInt (N.preact i x)) - 1 := by
  simp only [halfShift_preact, stepInt_two_mul_sub_one]
  simp only [halfShift, mul_add, Finset.mul_sum, mul_assoc]
  ring

/-- Every second-layer value is unchanged by the shift. -/
theorem halfShift_hidden₂ (M₁ : Finset (Fin h₁)) (k : Fin h₂) (x : Input) :
    N.halfShift.hidden₂ stepInt M₁ k x = N.hidden₂ stepInt M₁ k x := by
  rw [hidden₂, halfShift_midPreact, stepInt_two_mul_sub_one, hidden₂]

/-- **The logit `L` of `N` becomes `2 L - 1`**, for every mask. -/
theorem halfShift_logit (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) :
    N.halfShift.logit stepInt M₁ M₂ x = 2 * N.logit stepInt M₁ M₂ x - 1 := by
  simp only [logit, halfShift_hidden₂]
  simp only [halfShift, mul_add, Finset.mul_sum, mul_assoc]
  ring

/-- **Every first-layer pre-activation of the shifted network is nonzero**, being odd. -/
theorem halfShift_preact_ne_zero (i : Fin h₁) (x : Input) : N.halfShift.preact i x ≠ 0 := by
  rw [halfShift_preact]
  omega

/-- **Every second-layer pre-activation of the shifted network is nonzero**, for every
first-layer mask, being odd. -/
theorem halfShift_midPreact_ne_zero (M₁ : Finset (Fin h₁)) (k : Fin h₂) (x : Input) :
    N.halfShift.midBias k + ∑ i ∈ M₁, N.halfShift.midWeight k i *
      stepInt (N.halfShift.preact i x) ≠ 0 := by
  rw [halfShift_midPreact]
  omega

/-- **Every logit of the shifted network is nonzero**, being odd. -/
theorem halfShift_logit_ne_zero (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) :
    N.halfShift.logit stepInt M₁ M₂ x ≠ 0 := by
  rw [halfShift_logit]
  omega

/-- **The shift keeps every output bit**: `2 L - 1 > 0` exactly when `L > 0`, for integer `L`. -/
theorem perfectB_halfShift (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (g : Gate) :
    N.halfShift.perfectB stepInt M₁ M₂ g = N.perfectB stepInt M₁ M₂ g := by
  simp only [perfectB, halfShift_logit]
  refine List.all_congr rfl fun x ↦ ?_
  have hpos : (0 < 2 * N.logit stepInt M₁ M₂ x - 1) ↔ 0 < N.logit stepInt M₁ M₂ x := by omega
  rw [decide_eq_decide.2 hpos]

/-- The shift keeps the unique perfect pattern test. -/
theorem uniqueB_halfShift (N : IntTwoLayerNet 3 3) (g : Gate) (k : Fin 48) :
    N.halfShift.uniqueB stepInt g k = N.uniqueB stepInt g k := by
  simp only [uniqueB, perfectB_halfShift]

/-- **A shifted Heaviside witness is strict.** If `k` passes the unique perfect pattern test for
`N`, then `k` is the strict unique perfect pattern of the real shifted network. -/
theorem strictUniquePattern_halfShift {N : IntTwoLayerNet 3 3} {g : Gate} {k : Fin 48}
    (h : N.uniqueB stepInt g k = true) :
    N.halfShift.toReal.StrictUniquePattern heaviside g k := by
  have hu := N.halfShift.uniquePerfectPattern_of_uniqueB heaviside_intCast
    (by rwa [uniqueB_halfShift])
  refine hu.strictUniquePattern fun M₁ M₂ x ↦ ?_
  rw [N.halfShift.logit_toReal heaviside_intCast, Int.cast_ne_zero]
  exact N.halfShift_logit_ne_zero M₁ M₂ x

end IntTwoLayerNet

/-! ## The strict Heaviside classification -/

/-- Every pattern that keeps at least two first-layer neurons has one of the five shapes of
`stepBase`. -/
theorem toyShape_cases_two_first :
    ∀ k : Fin 48, 2 ≤ (toyShape k).1 →
      toyShape k = (2, 1) ∨ toyShape k = (2, 2) ∨ toyShape k = (2, 3) ∨ toyShape k = (3, 1) ∨
        toyShape k = (3, 2) := by
  decide

/-- **Each Heaviside base witness has the first pattern of its shape as its unique perfect
pattern**, checked by computation. -/
theorem strictStepBase_uniqueB {k : Fin 48} (hk : 2 ≤ (toyShape k).1) :
    (stepBase (toyShape k)).uniqueB stepInt xorGate (firstPattern (toyShape k)) = true := by
  rcases toyShape_cases_two_first k hk with h | h | h | h | h <;> rw [h] <;> decide

/-- A pattern with at least two first-layer neurons is not of shape `(1, 1)`. -/
theorem toyShape_ne_of_two_first {k : Fin 48} (hk : 2 ≤ (toyShape k).1) : toyShape k ≠ (1, 1) :=
  fun h ↦ by rw [h] at hk; omega

/-- **The strict Heaviside classification.** For XOR or XNOR, pattern `k` is the strict unique
perfect pattern of some `2 → 3 → 3 → 1` Heaviside network exactly when it keeps at least two
first-layer neurons. The witnesses are the shifted base witnesses `(stepBase s).halfShift`, in
which every pre-activation and every logit is odd. -/
theorem strictPatternRealizable_heaviside_iff {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    StrictPatternRealizable heaviside g k ↔ 2 ≤ (toyShape k).1 := by
  refine ⟨fun h ↦ (patternRealizable_heaviside_iff hg k).1 h.patternRealizable, fun hk ↦ ?_⟩
  exact strictPatternRealizable_of_strictUniquePattern (toyShape_ne_of_two_first hk)
    (IntTwoLayerNet.strictUniquePattern_halfShift (strictStepBase_uniqueB hk)) hg

/-- **Sanity check: the shift is not vacuous.** The unshifted `toyStep21` has the logit `0` on the
input `(0, 0)`, and its first neuron has pre-activation `0` there. After the shift both are `-1`,
and pattern `47` is strictly realizable with the step. -/
theorem halfShift_examples :
    toyStep21.logit stepInt Finset.univ Finset.univ ![false, false] = 0 ∧
      toyStep21.preact 0 ![false, false] = 0 ∧
      toyStep21.halfShift.logit stepInt Finset.univ Finset.univ ![false, false] = -1 ∧
      toyStep21.halfShift.preact 0 ![false, false] = -1 ∧
      StrictPatternRealizable heaviside xorGate 47 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact (strictPatternRealizable_heaviside_iff (Or.inl rfl) 47).2 (by decide)

end BooleanCircuits
