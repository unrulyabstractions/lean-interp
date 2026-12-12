import LeanInterp.BooleanCircuits.ToyLeakyQuad

/-!
# With the leaky ReLU of any slope other than `1`, the same 39 patterns

`ToyLeaky.lean` classifies the unique perfect patterns of the leaky ReLU `x ↦ max(x, α x)` for
small slopes `0 ≤ α ≤ 3/20` and for large slopes `α ≥ 20/3`. Here we cover every slope `α ≥ 0`
with `α ≠ 1` (`patternRealizable_leaky_iff_of_ne_one`). The answer is again the 39 patterns of
the ReLU. Slope `1` is the identity and realizes nothing (`not_patternRealizable_leaky_one`). So
the classification of the leaky ReLU is complete for every nonnegative slope.

The direction that rules out shape `(1, 1)` holds for every monotone activation. For the other
direction we give one witness per shape that works for every slope in `[0, 1)` at once. Near
slope `1` the network is almost linear. Take any witness whose parameters converge as the slope
tends to `1`. Its logits on a perfect mask then tend to `0`, because an affine logit with the
signs of XOR vanishes on all four inputs. We do not formalize this remark. Our witnesses are no
exception. Intervals cannot certify signs that shrink to `0`. So Lean checks each witness
exactly, with the slope as a variable, piece by piece over a few breakpoints
(`SlopeNet.piecesCertB`, `ToyLeakyQuad.lean`). The last piece stops short of slope `1`, so a
logit may vanish there. Slope inversion (`patternRealizable_leaky_inv_iff`) then covers `α > 1`.

In some witnesses the biases move with the slope (`SlopeNet`). For instance the output bias of
`leakyNet12` is `1/2 + α/2`. The weights stay fixed. A moving bias `b + b' α` still converges, so
it does not escape the remark above. It only gave the numerical search more room. Fixed biases
can suffice: `leakyNet32` keeps every bias fixed.

A numerical search found the weights. The search is not part of any proof.

## Main declarations

* `leakyNet12`, `leakyNet13`, `leakyNet21`, `leakyNet22`, `leakyNet23`, `leakyNet31`,
  `leakyNet32`, `leakyNetBase`, `leakyBreaks`, and the certificates `leakyNet12_piecesCertB` …
  `leakyNet32_piecesCertB`.
* `patternRealizable_leaky_of_lt_one`, `patternRealizable_leaky_iff_of_ne_one`,
  `leakyMiddleSlopes`, `patternRealizable_leaky_iff_relu_of_ne_one`,
  `singleDeletion_unsound_leaky_of_ne_one`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## The seven witnesses -/

/-- A leaky ReLU witness whose unique perfect pattern has shape `(1, 2)`: it keeps first-layer
neuron `0` and second-layer neurons `0, 1`. The kept first-layer neuron is `x₀ + x₁`, which is
never negative. The biases of second-layer neuron `1` and of the output move with the slope. -/
def leakyNet12 : SlopeNet 3 3 where
  base :=
    { inWeight := ![![1, 1], ![1, 0], ![-1, 1]]
      inBias := ![0, 1/2, 1]
      midWeight := ![![-1, 0, 0], ![1, 1, -1], ![1/2, 0, -3/2]]
      midBias := ![1, -1, 1]
      outWeight := ![-2, -2, 2]
      outBias := 1/2 }
  midSlope := ![0, 1/2, 0]
  outSlope := 1/2

/-- A leaky ReLU witness whose unique perfect pattern has shape `(1, 3)`: it keeps first-layer
neuron `0` and all three second-layer neurons. The biases of second-layer neuron `0` and of the
output move with the slope. -/
def leakyNet13 : SlopeNet 3 3 where
  base :=
    { inWeight := ![![-3/2, 2], ![0, 1], ![0, 1]]
      inBias := ![1, 0, 0]
      midWeight := ![![-1/2, 1/2, 0], ![-1, 0, 0], ![1, -3/2, 1]]
      midBias := ![1, 3/2, -1/2]
      outWeight := ![2, 1, 2]
      outBias := -3 }
  midSlope := ![1/2, 0, 0]
  outSlope := -1/2

/-- A leaky ReLU witness whose unique perfect pattern has shape `(2, 1)`: it keeps first-layer
neurons `0, 1` and second-layer neuron `0`. The biases of second-layer neurons `0, 1` and of the
output move with the slope. -/
def leakyNet21 : SlopeNet 3 3 where
  base :=
    { inWeight := ![![1, 1], ![-1, -1], ![1, 1]]
      inBias := ![-1, 1, 1]
      midWeight := ![![1, 1, 3/2], ![-1/2, -3/2, 1/2], ![-1, -1/2, 1/2]]
      midBias := ![0, 1, 1]
      outWeight := ![-2, 2, 3/2]
      outBias := 3/2 }
  midSlope := ![1/2, -1/2, 0]
  outSlope := -1/2

/-- A leaky ReLU witness whose unique perfect pattern has shape `(2, 2)`: it keeps first-layer
neurons `0, 1` and second-layer neurons `0, 1`. Only the output bias moves with the slope. -/
def leakyNet22 : SlopeNet 3 3 where
  base :=
    { inWeight := ![![1, 1], ![-1, -1], ![0, 0]]
      inBias := ![-1/2, 3/2, 1]
      midWeight := ![![3/2, 1/2, -1/2], ![0, -1/2, 2], ![0, 0, 0]]
      midBias := ![-1/2, 1, 3/2]
      outWeight := ![-1, 2, -3]
      outBias := -1/2 }
  midSlope := ![0, 0, 0]
  outSlope := -1/2

/-- A leaky ReLU witness whose unique perfect pattern has shape `(2, 3)`: it keeps first-layer
neurons `0, 1` and all three second-layer neurons. The biases of second-layer neurons `0, 2` and
of the output move with the slope. -/
def leakyNet23 : SlopeNet 3 3 where
  base :=
    { inWeight := ![![1/2, 2], ![5/2, -1/2], ![3/2, 1/2]]
      inBias := ![-1/2, 0, 1/2]
      midWeight := ![![1/2, 0, 1/2], ![3/2, -3/2, 1/2], ![-1, 3/2, 0]]
      midBias := ![3/2, 0, -1/2]
      outWeight := ![-2, 2, 2]
      outBias := 3/2 }
  midSlope := ![-1, 0, 1/2]
  outSlope := -1/2

/-- A leaky ReLU witness whose unique perfect pattern has shape `(3, 1)`: it keeps all three
first-layer neurons and second-layer neuron `0`. Only the output bias moves with the slope. -/
def leakyNet31 : SlopeNet 3 3 where
  base :=
    { inWeight := ![![-1, 1], ![1/2, 1], ![-3/2, 0]]
      inBias := ![0, -1, 1]
      midWeight := ![![-1, 1, 1], ![0, 0, 1], ![0, 0, 1]]
      midBias := ![0, 0, 0]
      outWeight := ![-5/2, -5/2, 5/2]
      outBias := 1/2 }
  midSlope := ![0, 0, 0]
  outSlope := -1/2

/-- A leaky ReLU witness whose unique perfect pattern has shape `(3, 2)`: it keeps all three
first-layer neurons and second-layer neurons `0, 1`. No bias moves with the slope. -/
def leakyNet32 : SlopeNet 3 3 where
  base :=
    { inWeight := ![![-2, 0], ![1, -2], ![-2, 2]]
      inBias := ![2, 1, 1]
      midWeight := ![![2, -1, -2], ![-1, -1, 0], ![-1, 1, 2]]
      midBias := ![1, 2, 1]
      outWeight := ![-1, -1, 0]
      outBias := 1 }
  midSlope := ![0, 0, 0]
  outSlope := 0

/-- The witness for each shape. Shape `(1, 1)` has no witness, and `(3, 3)` is the full mask.
The last case returns `leakyNet32` and is never used. -/
def leakyNetBase : ℕ × ℕ → SlopeNet 3 3
  | (1, 2) => leakyNet12
  | (1, 3) => leakyNet13
  | (2, 1) => leakyNet21
  | (2, 2) => leakyNet22
  | (2, 3) => leakyNet23
  | (3, 1) => leakyNet31
  | (3, 2) => leakyNet32
  | _ => leakyNet32

/-- The breakpoints after `0` for each witness. The pieces between consecutive breakpoints cover
the slopes `[0, 1)`. On each piece every second-layer pre-activation keeps one sign. -/
def leakyBreaks : ℕ × ℕ → List ℚ
  | (2, 2) => [1/3, 1]
  | (2, 3) => [1/3, 1/2, 1]
  | (3, 2) => [1/4, 1/2, 1]
  | _ => [1]

/-! ## The certificates, checked in the kernel

Each certificate below evaluates, by exact computation in the kernel, the logits of the full mask
and of the 48 patterns on all four inputs, as quadratics in the slope, on every piece. -/

/-- The `(1, 2)` witness passes the certificate for XOR, for every slope in `[0, 1)`. -/
theorem leakyNet12_piecesCertB :
    (leakyNetBase (1, 2)).piecesCertB xorGate (firstPattern (1, 2)) (0 :: leakyBreaks (1, 2)) =
      true := by
  decide +kernel

/-- The `(1, 3)` witness passes the certificate for XOR. -/
theorem leakyNet13_piecesCertB :
    (leakyNetBase (1, 3)).piecesCertB xorGate (firstPattern (1, 3)) (0 :: leakyBreaks (1, 3)) =
      true := by
  decide +kernel

/-- The `(2, 1)` witness passes the certificate for XOR. -/
theorem leakyNet21_piecesCertB :
    (leakyNetBase (2, 1)).piecesCertB xorGate (firstPattern (2, 1)) (0 :: leakyBreaks (2, 1)) =
      true := by
  decide +kernel

/-- The `(2, 2)` witness passes the certificate for XOR. -/
theorem leakyNet22_piecesCertB :
    (leakyNetBase (2, 2)).piecesCertB xorGate (firstPattern (2, 2)) (0 :: leakyBreaks (2, 2)) =
      true := by
  decide +kernel

/-- The `(2, 3)` witness passes the certificate for XOR. -/
theorem leakyNet23_piecesCertB :
    (leakyNetBase (2, 3)).piecesCertB xorGate (firstPattern (2, 3)) (0 :: leakyBreaks (2, 3)) =
      true := by
  decide +kernel

/-- The `(3, 1)` witness passes the certificate for XOR. -/
theorem leakyNet31_piecesCertB :
    (leakyNetBase (3, 1)).piecesCertB xorGate (firstPattern (3, 1)) (0 :: leakyBreaks (3, 1)) =
      true := by
  decide +kernel

/-- The `(3, 2)` witness passes the certificate for XOR. -/
theorem leakyNet32_piecesCertB :
    (leakyNetBase (3, 2)).piecesCertB xorGate (firstPattern (3, 2)) (0 :: leakyBreaks (3, 2)) =
      true := by
  decide +kernel

/-- **The witness of every allowed shape passes its certificate.** -/
theorem leakyNetBase_piecesCertB {k : Fin 48} (hk : toyShape k ≠ (1, 1)) :
    (leakyNetBase (toyShape k)).piecesCertB xorGate (firstPattern (toyShape k))
      (0 :: leakyBreaks (toyShape k)) = true := by
  rcases toyShape_cases k hk with h | h | h | h | h | h | h <;> rw [h]
  exacts [leakyNet12_piecesCertB, leakyNet13_piecesCertB, leakyNet21_piecesCertB,
    leakyNet22_piecesCertB, leakyNet23_piecesCertB, leakyNet31_piecesCertB,
    leakyNet32_piecesCertB]

/-- The last breakpoint of every allowed shape is `1`. -/
theorem leakyBreaks_getLastD :
    ∀ k : Fin 48, toyShape k ≠ (1, 1) → (leakyBreaks (toyShape k)).getLastD 0 = 1 := by
  decide

/-! ## Slopes below `1` -/

/-- **Every allowed pattern is realizable for every slope in `[0, 1)`**, for XOR and XNOR. -/
theorem patternRealizable_leaky_of_lt_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {g : Gate}
    (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable (leakyRelu α) g k ↔ toyShape k ≠ (1, 1) := by
  refine ⟨fun h ↦ h.shape_ne (leakyRelu_monotone h0) hg, fun hk ↦ ?_⟩
  have hlast : α < ((leakyBreaks (toyShape k)).getLastD 0 : ℚ) := by
    rw [leakyBreaks_getLastD k hk]
    exact_mod_cast h1
  have hN := SlopeNet.strictUniquePattern_of_piecesCertB 0 _ (leakyNetBase_piecesCertB hk)
    (by exact_mod_cast h0) hlast h1.le
  exact patternRealizable_of_strictUniquePattern hk hN hg

/-! ## The classification for every slope -/

/-- **The leaky ReLU classification, for every nonnegative slope `α ≠ 1`.** For XOR or XNOR,
pattern `k` is the unique perfect pattern of some perfect leaky ReLU network `2 → 3 → 3 → 1`
exactly when its shape is not `(1, 1)`. With slope `1` no pattern is realizable
(`not_patternRealizable_leaky_one`). -/
theorem patternRealizable_leaky_iff_of_ne_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≠ 1) {g : Gate}
    (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable (leakyRelu α) g k ↔ toyShape k ≠ (1, 1) := by
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact patternRealizable_leaky_of_lt_one h0 hlt hg k
  · have hpos : 0 < α := by linarith
    rw [patternRealizable_leaky_inv_iff hpos]
    exact patternRealizable_leaky_of_lt_one (inv_nonneg.2 hpos.le) (inv_lt_one_of_one_lt₀ hgt)
      hg k

/-- **The middle slopes are settled.** This proves the statement `LeakyMiddleSlopes` of
`ToyLeaky.lean`. -/
theorem leakyMiddleSlopes : LeakyMiddleSlopes :=
  fun _ h₁ _ hne _ hg k ↦ patternRealizable_leaky_iff_of_ne_one (by linarith) hne hg k

/-- **The leaky ReLU of every nonnegative slope other than `1` realizes the same patterns as the
ReLU.** -/
theorem patternRealizable_leaky_iff_relu_of_ne_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≠ 1) {g : Gate}
    (hg : IsXorLike g) (k : Fin 48) :
    PatternRealizable (leakyRelu α) g k ↔ PatternRealizable relu g k := by
  rw [patternRealizable_leaky_iff_of_ne_one h0 h1 hg, patternRealizable_relu_iff hg]

/-- **False positives of the single-deletion test with the leaky ReLU of any nonnegative slope
other than `1`, for 33 patterns.** -/
theorem singleDeletion_unsound_leaky_of_ne_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≠ 1) (k : Fin 48)
    (h11 : toyShape k ≠ (1, 1)) (h23 : toyShape k ≠ (2, 3)) (h32 : toyShape k ≠ (3, 2)) :
    ∃ N : TwoLayerNet 3 3, N.Perfect (leakyRelu α) Finset.univ Finset.univ xorGate ∧
      N.PassesSingleDeletionTest (leakyRelu α) xorGate ∧
      ¬ N.NodeIdentifiable (leakyRelu α) xorGate := by
  obtain ⟨N, hN⟩ := (patternRealizable_leaky_iff_of_ne_one h0 h1 (Or.inl rfl) k).2 h11
  exact ⟨N, hN.1, hN.singleDeletion_unsound h23 h32⟩

/-- **Sanity check: middle slopes, where the small-slope certificates do not reach.** With slope
`1/2` pattern `2` (shape `(1, 2)`) is realizable for XOR and XNOR. With slope `99/100` pattern
`47` is realizable, and pattern `0` (shape `(1, 1)`) is not. -/
theorem patternRealizable_leaky_middle_examples :
    PatternRealizable (leakyRelu (1 / 2)) xorGate 2 ∧
      PatternRealizable (leakyRelu (1 / 2)) xnorGate 2 ∧
      PatternRealizable (leakyRelu (99 / 100)) xorGate 47 ∧
      ¬ PatternRealizable (leakyRelu (99 / 100)) xorGate 0 := by
  have h₁ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h₂ : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have h₃ : (0 : ℝ) ≤ 99 / 100 := by norm_num
  have h₄ : (99 / 100 : ℝ) ≠ 1 := by norm_num
  simp only [patternRealizable_leaky_iff_of_ne_one h₁ h₂ (Or.inl rfl),
    patternRealizable_leaky_iff_of_ne_one h₁ h₂ (Or.inr rfl),
    patternRealizable_leaky_iff_of_ne_one h₃ h₄ (Or.inl rfl)]
  decide

end BooleanCircuits
