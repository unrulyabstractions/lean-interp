import LeanInterp.BooleanCircuits.ToyNonDegenerate
import LeanInterp.BooleanCircuits.ToyLiveWitnesses

/-!
# Classification of non-degenerate unique perfect patterns

`ToyWitnesses.lean` proved the pattern classifications for the ReLU and the Heaviside step using
witnesses with dead, constant, or cancelling neurons (`toyRelu22` drops a constant `1`, and seven
of the twelve witnesses drop inert neurons). Here we re-run the classification under
`NonDegeneratePatternRealizable` (`ToyNonDegenerate.lean`): every witness must be strict (nonzero
margin on every deciding logit) and non-degenerate (no constant neuron, no duplicate neurons in a
layer, every neuron has a nonzero outgoing weight, and the pattern's logit vector differs from the
full network's).

The counts do not change:

* **ReLU:** 39 patterns, every shape other than `(1, 1)`
  (`nonDegeneratePatternRealizable_relu_iff`), using `liveRelu12` … `liveRelu32` with logit
  `2 L - 1`.
* **Heaviside:** 27 patterns, every shape with `n₁ ≥ 2`
  (`nonDegeneratePatternRealizable_heaviside_iff`), using `liveStep21` … `liveStep32` with every
  bias lowered by `1/2` (`halfShift`).
* **`tanh`:** 39 patterns, every shape other than `(1, 1)`
  (`nonDegeneratePatternRealizable_tanh_iff`), certifying the existing witnesses `tanhNet12` …
  `tanhNet32` by disjoint rational intervals.

The false positives of the single-deletion test survive both `NonDegenerate` and
`StronglyNonDegenerate` (pattern-masked layer-two liveness/distinctness plus individual causal
activity of every neuron in the full network): 33 patterns for ReLU and `tanh`, and 21 patterns
for Heaviside. (Leaky ReLU has strict-margin classification in `ToyStrict.lean`, not
`NonDegenerate` or `StronglyNonDegenerate` classification here.) Note that `StronglyNonDegenerate`
checks raw pointwise activation inequality (`≠`), not affine independence or quantitative spread
margins (`ToyNonDegenerate.lean`).

## Main declarations

* `liveReluBase`, `liveStepBase`: base `NonDegenerate` witnesses by shape.
* `nonDegeneratePatternRealizable_relu_iff`, `nonDegeneratePatternRealizable_heaviside_iff`,
  `nonDegeneratePatternRealizable_tanh_iff`.
* `singleDeletion_unsound_nonDegenerate_relu`, `singleDeletion_unsound_nonDegenerate_heaviside`,
  `singleDeletion_unsound_nonDegenerate_tanh`.
* `nonDegeneratePatternRealizable_examples`, `toyRelu22_not_nonDegenerate`.
* `strongReluBase`, `strongStepBase`, `strongTanhBase`: base `StronglyNonDegenerate` witnesses.
* `stronglyNonDegeneratePatternRealizable_relu_iff`,
  `stronglyNonDegeneratePatternRealizable_heaviside_iff`,
  `stronglyNonDegeneratePatternRealizable_tanh_iff`.
* `singleDeletion_unsound_stronglyNonDegenerate_relu`,
  `singleDeletion_unsound_stronglyNonDegenerate_heaviside`,
  `singleDeletion_unsound_stronglyNonDegenerate_tanh`.
* `liveRelu22_not_stronglyNonDegenerate`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## Non-degenerate ReLU classification -/

/-- The non-degenerate ReLU base witness for each of the seven allowed shapes. -/
def liveReluBase : ℕ × ℕ → IntTwoLayerNet 3 3
  | (1, 2) => liveRelu12
  | (1, 3) => liveRelu13
  | (2, 1) => liveRelu21
  | (2, 2) => liveRelu22
  | (2, 3) => liveRelu23
  | (3, 1) => liveRelu31
  | _ => liveRelu32

/-- Each non-degenerate ReLU base witness passes `uniqueB` for the first pattern of its shape. -/
theorem liveReluBase_uniqueB {k : Fin 48} (hk : toyShape k ≠ (1, 1)) :
    (liveReluBase (toyShape k)).uniqueB reluInt xorGate (firstPattern (toyShape k)) = true := by
  rcases toyShape_cases k hk with h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Each odd-shifted ReLU base witness passes the non-degeneracy test `nondegB`. -/
theorem liveReluBase_nondegB {k : Fin 48} (hk : toyShape k ≠ (1, 1)) :
    (liveReluBase (toyShape k)).oddOut.nondegB reluInt
      (toyNodeMask (firstPattern (toyShape k))).1
      (toyNodeMask (firstPattern (toyShape k))).2 = true := by
  rcases toyShape_cases k hk with h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- **The non-degenerate ReLU classification.** For XOR or XNOR, pattern `k` is non-degenerately
and strictly realizable as the unique perfect pattern of a `2 → 3 → 3 → 1` ReLU network exactly
when its shape is not `(1, 1)` (39 patterns). -/
theorem nonDegeneratePatternRealizable_relu_iff {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    NonDegeneratePatternRealizable relu g k ↔ toyShape k ≠ (1, 1) := by
  refine ⟨fun h ↦ h.strictPatternRealizable.shape_ne relu_monotone hg, fun hk ↦ ?_⟩
  exact nonDegeneratePatternRealizable_of_base hk
    (IntTwoLayerNet.strictUniquePattern_oddOut relu_intCast (liveReluBase_uniqueB hk))
    (IntTwoLayerNet.nonDegenerate_of_nondegB relu_intCast (liveReluBase_nondegB hk)) hg

/-- **Non-degenerate false positives of the single-deletion test (ReLU, 33 patterns).** For every
pattern whose shape is not `(1, 1)`, `(2, 3)` or `(3, 2)`, some strict non-degenerate ReLU network
has `k` as its unique perfect pattern, passes the single-deletion test, and is not node
identifiable. -/
theorem singleDeletion_unsound_nonDegenerate_relu (k : Fin 48) (h11 : toyShape k ≠ (1, 1))
    (h23 : toyShape k ≠ (2, 3)) (h32 : toyShape k ≠ (3, 2)) :
    ∃ N : TwoLayerNet 3 3, N.StrictUniquePattern relu xorGate k ∧
      N.NonDegenerate relu (toyNodeMask k).1 (toyNodeMask k).2 ∧
      N.PassesSingleDeletionTest relu xorGate ∧ ¬ N.NodeIdentifiable relu xorGate := by
  obtain ⟨N, hN, hnd⟩ := (nonDegeneratePatternRealizable_relu_iff (Or.inl rfl) k).2 h11
  have hu := hN.uniquePerfectPattern
  exact ⟨N, hN, hnd, (hu.singleDeletion_unsound h23 h32).1, (hu.singleDeletion_unsound h23 h32).2⟩

/-! ## Non-degenerate Heaviside classification -/

/-- The non-degenerate Heaviside base witness for each of the five shapes with `n₁ ≥ 2`. -/
def liveStepBase : ℕ × ℕ → IntTwoLayerNet 3 3
  | (2, 1) => liveStep21
  | (2, 2) => liveStep22
  | (2, 3) => liveStep23
  | (3, 1) => liveStep31
  | _ => liveStep32

/-- Each non-degenerate Heaviside base witness passes `uniqueB` for the first pattern of its
shape. -/
theorem liveStepBase_uniqueB {k : Fin 48} (hk : 2 ≤ (toyShape k).1) :
    (liveStepBase (toyShape k)).uniqueB stepInt xorGate (firstPattern (toyShape k)) = true := by
  rcases toyShape_cases_two_first k hk with h | h | h | h | h <;> rw [h] <;> decide

/-- Each half-shifted Heaviside base witness passes the non-degeneracy test `nondegB`. -/
theorem liveStepBase_nondegB {k : Fin 48} (hk : 2 ≤ (toyShape k).1) :
    (liveStepBase (toyShape k)).halfShift.nondegB stepInt
      (toyNodeMask (firstPattern (toyShape k))).1
      (toyNodeMask (firstPattern (toyShape k))).2 = true := by
  rcases toyShape_cases_two_first k hk with h | h | h | h | h <;> rw [h] <;> decide

/-- **The non-degenerate Heaviside classification.** For XOR or XNOR, pattern `k` is
non-degenerately and strictly realizable as the unique perfect pattern of a `2 → 3 → 3 → 1`
Heaviside network exactly when it keeps at least two first-layer neurons (27 patterns). Every
pre-activation and every logit of the half-shifted witnesses is odd, hence nonzero. -/
theorem nonDegeneratePatternRealizable_heaviside_iff {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    NonDegeneratePatternRealizable heaviside g k ↔ 2 ≤ (toyShape k).1 := by
  refine ⟨fun h ↦ (patternRealizable_heaviside_iff hg k).1
    h.strictPatternRealizable.patternRealizable, fun hk ↦ ?_⟩
  exact nonDegeneratePatternRealizable_of_base (toyShape_ne_of_two_first hk)
    (IntTwoLayerNet.strictUniquePattern_halfShift (liveStepBase_uniqueB hk))
    (IntTwoLayerNet.nonDegenerate_of_nondegB heaviside_intCast (liveStepBase_nondegB hk)) hg

/-- **Non-degenerate false positives of the single-deletion test (Heaviside, 21 patterns).** -/
theorem singleDeletion_unsound_nonDegenerate_heaviside (k : Fin 48) (hk : 2 ≤ (toyShape k).1)
    (h23 : toyShape k ≠ (2, 3)) (h32 : toyShape k ≠ (3, 2)) :
    ∃ N : TwoLayerNet 3 3, N.StrictUniquePattern heaviside xorGate k ∧
      N.NonDegenerate heaviside (toyNodeMask k).1 (toyNodeMask k).2 ∧
      N.PassesSingleDeletionTest heaviside xorGate ∧ ¬ N.NodeIdentifiable heaviside xorGate := by
  obtain ⟨N, hN, hnd⟩ := (nonDegeneratePatternRealizable_heaviside_iff (Or.inl rfl) k).2 hk
  have hu := hN.uniquePerfectPattern
  exact ⟨N, hN, hnd, (hu.singleDeletion_unsound h23 h32).1, (hu.singleDeletion_unsound h23 h32).2⟩

/-! ## Non-degenerate `tanh` classification via disjoint intervals -/

/-- Two rational intervals are **disjoint** when one lies strictly below the other. -/
def intervalsDisjoint (I J : ℚ × ℚ) : Bool := decide (I.2 < J.1) || decide (J.2 < I.1)

/-- Real numbers lying in disjoint rational intervals are distinct. -/
theorem ne_of_intervalsDisjoint {I J : ℚ × ℚ} {a b : ℝ} (ha : InInterval I a) (hb : InInterval J b)
    (hd : intervalsDisjoint I J = true) : a ≠ b := by
  simp only [intervalsDisjoint, Bool.or_eq_true, decide_eq_true_eq] at hd
  rcases hd with h | h
  · have h' : (I.2 : ℝ) < J.1 := by exact_mod_cast h
    linarith [ha.2, hb.1]
  · have h' : (J.2 : ℝ) < I.1 := by exact_mod_cast h
    linarith [ha.1, hb.2]

namespace RatTwoLayerNet

variable {h₁ h₂ : ℕ} (N : RatTwoLayerNet h₁ h₂)

/-- Second-layer activation lies in `hiddenInterval`, for any enclosure `E`. -/
theorem hidden_mem {E : ℚ → ℚ × ℚ} {σ : ℝ → ℝ} (hE : IsEnclosure σ E) (M₁ : Finset (Fin h₁))
    (k : Fin h₂) (x : Input) :
    InInterval (N.hiddenInterval E M₁ k x) (N.toReal.hidden₂ σ M₁ k x) := by
  refine hE.act ((inInterval_self _).add (inInterval_sum _ fun i _ ↦ ?_))
  rw [toReal_preact]
  exact (hE.2 _).scale _

/-- An interval-arithmetic Boolean test of `TwoLayerNet.NonDegenerate` for a rational network. -/
def nondegB (E : ℚ → ℚ × ℚ) (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) : Bool :=
  (List.finRange h₁).all (fun i ↦ allInputs.any fun x ↦ allInputs.any fun y ↦
      intervalsDisjoint (E (N.preact i x)) (E (N.preact i y))) &&
    (List.finRange h₂).all (fun k ↦ allInputs.any fun x ↦ allInputs.any fun y ↦
      intervalsDisjoint (N.hiddenInterval E Finset.univ k x)
        (N.hiddenInterval E Finset.univ k y)) &&
    (List.finRange h₁).all (fun i ↦ (List.finRange h₁).all fun i' ↦ i == i' ||
      allInputs.any fun x ↦ intervalsDisjoint (E (N.preact i x)) (E (N.preact i' x))) &&
    (List.finRange h₂).all (fun k ↦ (List.finRange h₂).all fun k' ↦ k == k' ||
      allInputs.any fun x ↦ intervalsDisjoint (N.hiddenInterval E Finset.univ k x)
        (N.hiddenInterval E Finset.univ k' x)) &&
    (List.finRange h₁).all (fun i ↦ (List.finRange h₂).any fun k ↦ N.midWeight k i != 0) &&
    (List.finRange h₂).all (fun k ↦ N.outWeight k != 0) &&
    allInputs.any fun x ↦ intervalsDisjoint (N.logitInterval E M₁ M₂ x)
      (N.logitInterval E Finset.univ Finset.univ x)

/-- **Soundness of the rational non-degeneracy test.** If `E` encloses `σ` and `nondegB` returns
`true`, the real network is a non-degenerate realization of `(M₁, M₂)`. -/
theorem nonDegenerate_of_nondegB {E : ℚ → ℚ × ℚ} {σ : ℝ → ℝ} (hE : IsEnclosure σ E)
    {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)} (h : N.nondegB E M₁ M₂ = true) :
    N.toReal.NonDegenerate σ M₁ M₂ := by
  simp only [nondegB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, beq_iff_eq, bne_iff_ne, ne_eq, true_and, forall_const] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h1'⟩, h2'⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun i ↦ ?_, fun k ↦ ?_, fun i i' hne ↦ ?_, fun k k' hne ↦ ?_, fun i ↦ ?_, fun k ↦ ?_, ?_⟩
  · obtain ⟨x, -, y, -, hd⟩ := h1 i
    exact ⟨x, y, ne_of_intervalsDisjoint
      (N.toReal_preact i x ▸ hE.2 _) (N.toReal_preact i y ▸ hE.2 _) hd⟩
  · obtain ⟨x, -, y, -, hd⟩ := h2 k
    exact ⟨x, y, ne_of_intervalsDisjoint (N.hidden_mem hE _ k x) (N.hidden_mem hE _ k y) hd⟩
  · obtain ⟨x, -, hd⟩ := (h1' i i').resolve_left (by simpa using hne)
    exact ⟨x, ne_of_intervalsDisjoint
      (N.toReal_preact i x ▸ hE.2 _) (N.toReal_preact i' x ▸ hE.2 _) hd⟩
  · obtain ⟨x, -, hd⟩ := (h2' k k').resolve_left (by simpa using hne)
    exact ⟨x, ne_of_intervalsDisjoint (N.hidden_mem hE _ k x) (N.hidden_mem hE _ k' x) hd⟩
  · obtain ⟨k, hk⟩ := h3 i
    exact ⟨k, Rat.cast_ne_zero.2 hk⟩
  · exact Rat.cast_ne_zero.2 (h4 k)
  · obtain ⟨x, -, hd⟩ := h5
    exact ⟨x, ne_of_intervalsDisjoint (N.logit_mem hE _ _ x) (N.logit_mem hE _ _ x) hd⟩

end RatTwoLayerNet

/-- Each `tanh` witness of `ToyTanh.lean` passes the interval non-degeneracy test. -/
theorem tanhNet12_nondegB :
    (tanhBase (1, 2)).nondegB tanhEnclosure
      (toyNodeMask (firstPattern (1, 2))).1 (toyNodeMask (firstPattern (1, 2))).2 = true := by
  decide +kernel

/-- The `(1, 3)` `tanh` witness passes the interval non-degeneracy test. -/
theorem tanhNet13_nondegB :
    (tanhBase (1, 3)).nondegB tanhEnclosure
      (toyNodeMask (firstPattern (1, 3))).1 (toyNodeMask (firstPattern (1, 3))).2 = true := by
  decide +kernel

/-- The `(2, 1)` `tanh` witness passes the interval non-degeneracy test. -/
theorem tanhNet21_nondegB :
    (tanhBase (2, 1)).nondegB tanhEnclosure
      (toyNodeMask (firstPattern (2, 1))).1 (toyNodeMask (firstPattern (2, 1))).2 = true := by
  decide +kernel

/-- The `(2, 2)` `tanh` witness passes the interval non-degeneracy test. -/
theorem tanhNet22_nondegB :
    (tanhBase (2, 2)).nondegB tanhEnclosure
      (toyNodeMask (firstPattern (2, 2))).1 (toyNodeMask (firstPattern (2, 2))).2 = true := by
  decide +kernel

/-- The `(2, 3)` `tanh` witness passes the interval non-degeneracy test. -/
theorem tanhNet23_nondegB :
    (tanhBase (2, 3)).nondegB tanhEnclosure
      (toyNodeMask (firstPattern (2, 3))).1 (toyNodeMask (firstPattern (2, 3))).2 = true := by
  decide +kernel

/-- The `(3, 1)` `tanh` witness passes the interval non-degeneracy test. -/
theorem tanhNet31_nondegB :
    (tanhBase (3, 1)).nondegB tanhEnclosure
      (toyNodeMask (firstPattern (3, 1))).1 (toyNodeMask (firstPattern (3, 1))).2 = true := by
  decide +kernel

/-- The `(3, 2)` `tanh` witness passes the interval non-degeneracy test. -/
theorem tanhNet32_nondegB :
    (tanhBase (3, 2)).nondegB tanhEnclosure
      (toyNodeMask (firstPattern (3, 2))).1 (toyNodeMask (firstPattern (3, 2))).2 = true := by
  decide +kernel

/-- Every `tanh` base witness passes the interval non-degeneracy test. -/
theorem tanhBase_nondegB {k : Fin 48} (hk : toyShape k ≠ (1, 1)) :
    (tanhBase (toyShape k)).nondegB tanhEnclosure
      (toyNodeMask (firstPattern (toyShape k))).1
      (toyNodeMask (firstPattern (toyShape k))).2 = true := by
  rcases toyShape_cases k hk with h | h | h | h | h | h | h <;> rw [h]
  exacts [tanhNet12_nondegB, tanhNet13_nondegB, tanhNet21_nondegB, tanhNet22_nondegB,
    tanhNet23_nondegB, tanhNet31_nondegB, tanhNet32_nondegB]

/-- **The non-degenerate `tanh` classification.** For XOR or XNOR, pattern `k` is non-degenerately
and strictly realizable as the unique perfect pattern of a `2 → 3 → 3 → 1` `tanh` network exactly
when its shape is not `(1, 1)` (39 patterns). -/
theorem nonDegeneratePatternRealizable_tanh_iff {g : Gate} (hg : IsXorLike g) (k : Fin 48) :
    NonDegeneratePatternRealizable Real.tanh g k ↔ toyShape k ≠ (1, 1) := by
  refine ⟨fun h ↦ h.strictPatternRealizable.shape_ne Real.tanh_monotone hg, fun hk ↦ ?_⟩
  exact nonDegeneratePatternRealizable_of_base hk
    ((tanhBase (toyShape k)).strictUniquePattern_of_certB isEnclosure_tanh (tanhBase_certB hk))
    ((tanhBase (toyShape k)).nonDegenerate_of_nondegB isEnclosure_tanh (tanhBase_nondegB hk)) hg

/-- **Non-degenerate false positives of the single-deletion test (`tanh`, 33 patterns).** -/
theorem singleDeletion_unsound_nonDegenerate_tanh (k : Fin 48) (h11 : toyShape k ≠ (1, 1))
    (h23 : toyShape k ≠ (2, 3)) (h32 : toyShape k ≠ (3, 2)) :
    ∃ N : TwoLayerNet 3 3, N.StrictUniquePattern Real.tanh xorGate k ∧
      N.NonDegenerate Real.tanh (toyNodeMask k).1 (toyNodeMask k).2 ∧
      N.PassesSingleDeletionTest Real.tanh xorGate ∧ ¬ N.NodeIdentifiable Real.tanh xorGate := by
  obtain ⟨N, hN, hnd⟩ := (nonDegeneratePatternRealizable_tanh_iff (Or.inl rfl) k).2 h11
  have hu := hN.uniquePerfectPattern
  exact ⟨N, hN, hnd, (hu.singleDeletion_unsound h23 h32).1, (hu.singleDeletion_unsound h23 h32).2⟩

/-! ## Sanity checks -/

/-- **Sanity check: the old witness `toyRelu22` is degenerate.** Its third first-layer neuron is
constant `relu(1) = 1` on all four inputs, so `NonDegenerate` rejects it. -/
theorem toyRelu22_not_nonDegenerate :
    ¬ toyRelu22.toReal.NonDegenerate relu
      (toyNodeMask (firstPattern (2, 2))).1 (toyNodeMask (firstPattern (2, 2))).2 := by
  intro h
  obtain ⟨x, y, hxy⟩ := h.firstLive 2
  have hx : toyRelu22.toReal.preact 2 x = 1 := by
    simp [IntTwoLayerNet.toReal, TwoLayerNet.preact, toyRelu22, Fin.sum_univ_two]
  have hy : toyRelu22.toReal.preact 2 y = 1 := by
    simp [IntTwoLayerNet.toReal, TwoLayerNet.preact, toyRelu22, Fin.sum_univ_two]
  rw [hx, hy] at hxy
  exact hxy rfl

/-- **Sanity check: non-degenerate realizability is not vacuous and separates activations.**
Pattern `47` is non-degenerately realizable with the ReLU, `tanh` and the Heaviside step. Pattern
`2` (shape `(1, 2)`) is non-degenerately realizable with the ReLU and `tanh` but not with the step.
Pattern `0` (shape `(1, 1)`) is realizable with none. -/
theorem nonDegeneratePatternRealizable_examples :
    NonDegeneratePatternRealizable relu xorGate 47 ∧
      NonDegeneratePatternRealizable Real.tanh xnorGate 47 ∧
      NonDegeneratePatternRealizable heaviside xorGate 47 ∧
      NonDegeneratePatternRealizable relu xorGate 2 ∧
      ¬ NonDegeneratePatternRealizable heaviside xorGate 2 ∧
      ¬ NonDegeneratePatternRealizable relu xorGate 0 := by
  simp only [nonDegeneratePatternRealizable_relu_iff (Or.inl rfl),
    nonDegeneratePatternRealizable_tanh_iff (Or.inr rfl),
    nonDegeneratePatternRealizable_heaviside_iff (Or.inl rfl)]
  decide

/-! ## Strongly non-degenerate classification (pattern-masked L2 + full-net causal activity) -/

/-- Strongly non-degenerate ReLU base witnesses (replacing `liveRelu13`, `liveRelu22`,
`liveRelu23`). -/
def strongReluBase : ℕ × ℕ → IntTwoLayerNet 3 3
  | (1, 2) => liveRelu12
  | (1, 3) => strongRelu13
  | (2, 1) => liveRelu21
  | (2, 2) => strongRelu22
  | (2, 3) => strongRelu23
  | (3, 1) => liveRelu31
  | _ => liveRelu32

/-- Each strongly non-degenerate ReLU base witness passes `uniqueB`. -/
theorem strongReluBase_uniqueB {k : Fin 48} (hk : toyShape k ≠ (1, 1)) :
    (strongReluBase (toyShape k)).uniqueB reluInt xorGate (firstPattern (toyShape k)) = true := by
  rcases toyShape_cases k hk with h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Each odd-shifted strongly non-degenerate ReLU base witness passes `strongNondegB`. -/
theorem strongReluBase_strongNondegB {k : Fin 48} (hk : toyShape k ≠ (1, 1)) :
    (strongReluBase (toyShape k)).oddOut.strongNondegB reluInt
      (toyNodeMask (firstPattern (toyShape k))).1
      (toyNodeMask (firstPattern (toyShape k))).2 = true := by
  rcases toyShape_cases k hk with h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- **The strongly non-degenerate ReLU classification (39 patterns).** Every shape other than
`(1, 1)` is realized with nonzero margin, pattern-masked live and distinct layer-two neurons, and
individually causally active neurons in the full network. -/
theorem stronglyNonDegeneratePatternRealizable_relu_iff {g : Gate} (hg : IsXorLike g)
    (k : Fin 48) : StronglyNonDegeneratePatternRealizable relu g k ↔ toyShape k ≠ (1, 1) := by
  refine ⟨fun h ↦ h.nonDegenerate.strictPatternRealizable.shape_ne relu_monotone hg, fun hk ↦ ?_⟩
  exact stronglyNonDegeneratePatternRealizable_of_base hk
    (IntTwoLayerNet.strictUniquePattern_oddOut relu_intCast (strongReluBase_uniqueB hk))
    (IntTwoLayerNet.stronglyNonDegenerate_of_strongNondegB relu_intCast
      (strongReluBase_strongNondegB hk)) hg

/-- **Strongly non-degenerate false positives of the single-deletion test (ReLU, 33 patterns).** -/
theorem singleDeletion_unsound_stronglyNonDegenerate_relu (k : Fin 48) (h11 : toyShape k ≠ (1, 1))
    (h23 : toyShape k ≠ (2, 3)) (h32 : toyShape k ≠ (3, 2)) :
    ∃ N : TwoLayerNet 3 3, N.StrictUniquePattern relu xorGate k ∧
      N.StronglyNonDegenerate relu (toyNodeMask k).1 (toyNodeMask k).2 ∧
      N.PassesSingleDeletionTest relu xorGate ∧ ¬ N.NodeIdentifiable relu xorGate := by
  obtain ⟨N, hN, hsnd⟩ := (stronglyNonDegeneratePatternRealizable_relu_iff (Or.inl rfl) k).2 h11
  have hu := hN.uniquePerfectPattern
  exact ⟨N, hN, hsnd, (hu.singleDeletion_unsound h23 h32).1, (hu.singleDeletion_unsound h23 h32).2⟩

/-- Strongly non-degenerate Heaviside base witnesses (replacing `liveStep23`). -/
def strongStepBase : ℕ × ℕ → IntTwoLayerNet 3 3
  | (2, 1) => liveStep21
  | (2, 2) => liveStep22
  | (2, 3) => strongStep23
  | (3, 1) => liveStep31
  | _ => liveStep32

/-- Each strongly non-degenerate Heaviside base witness passes `uniqueB`. -/
theorem strongStepBase_uniqueB {k : Fin 48} (hk : 2 ≤ (toyShape k).1) :
    (strongStepBase (toyShape k)).uniqueB stepInt xorGate (firstPattern (toyShape k)) = true := by
  rcases toyShape_cases_two_first k hk with h | h | h | h | h <;> rw [h] <;> decide

/-- Each half-shifted strongly non-degenerate Heaviside base witness passes `strongNondegB`. -/
theorem strongStepBase_strongNondegB {k : Fin 48} (hk : 2 ≤ (toyShape k).1) :
    (strongStepBase (toyShape k)).halfShift.strongNondegB stepInt
      (toyNodeMask (firstPattern (toyShape k))).1
      (toyNodeMask (firstPattern (toyShape k))).2 = true := by
  rcases toyShape_cases_two_first k hk with h | h | h | h | h <;> rw [h] <;> decide

/-- **The strongly non-degenerate Heaviside classification (27 patterns).** -/
theorem stronglyNonDegeneratePatternRealizable_heaviside_iff {g : Gate} (hg : IsXorLike g)
    (k : Fin 48) :
    StronglyNonDegeneratePatternRealizable heaviside g k ↔ 2 ≤ (toyShape k).1 := by
  refine ⟨fun h ↦ (patternRealizable_heaviside_iff hg k).1
    h.nonDegenerate.strictPatternRealizable.patternRealizable, fun hk ↦ ?_⟩
  exact stronglyNonDegeneratePatternRealizable_of_base (toyShape_ne_of_two_first hk)
    (IntTwoLayerNet.strictUniquePattern_halfShift (strongStepBase_uniqueB hk))
    (IntTwoLayerNet.stronglyNonDegenerate_of_strongNondegB heaviside_intCast
      (strongStepBase_strongNondegB hk)) hg

/-- **Strongly non-degenerate false positives of the single-deletion test (Heaviside, 21
patterns).** -/
theorem singleDeletion_unsound_stronglyNonDegenerate_heaviside (k : Fin 48)
    (hk : 2 ≤ (toyShape k).1) (h23 : toyShape k ≠ (2, 3)) (h32 : toyShape k ≠ (3, 2)) :
    ∃ N : TwoLayerNet 3 3, N.StrictUniquePattern heaviside xorGate k ∧
      N.StronglyNonDegenerate heaviside (toyNodeMask k).1 (toyNodeMask k).2 ∧
      N.PassesSingleDeletionTest heaviside xorGate ∧ ¬ N.NodeIdentifiable heaviside xorGate := by
  obtain ⟨N, hN, hsnd⟩ :=
    (stronglyNonDegeneratePatternRealizable_heaviside_iff (Or.inl rfl) k).2 hk
  have hu := hN.uniquePerfectPattern
  exact ⟨N, hN, hsnd, (hu.singleDeletion_unsound h23 h32).1, (hu.singleDeletion_unsound h23 h32).2⟩

namespace RatTwoLayerNet

variable {h₁ h₂ : ℕ} (N : RatTwoLayerNet h₁ h₂)

/-- An interval-arithmetic Boolean test of `TwoLayerNet.StronglyNonDegenerate`. -/
def strongNondegB (E : ℚ → ℚ × ℚ) (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) : Bool :=
  N.nondegB E M₁ M₂ &&
    (List.finRange h₂).all (fun k ↦ !(k ∈ M₂) ||
      allInputs.any fun x ↦ allInputs.any fun y ↦
        intervalsDisjoint (N.hiddenInterval E M₁ k x) (N.hiddenInterval E M₁ k y)) &&
    (List.finRange h₂).all (fun k ↦ (List.finRange h₂).all fun k' ↦
      !(k ∈ M₂) || !(k' ∈ M₂) || k == k' ||
        allInputs.any fun x ↦
          intervalsDisjoint (N.hiddenInterval E M₁ k x) (N.hiddenInterval E M₁ k' x)) &&
    (List.finRange h₁).all (fun i ↦ allInputs.any fun x ↦
      intervalsDisjoint (N.logitInterval E (Finset.univ.erase i) Finset.univ x)
        (N.logitInterval E Finset.univ Finset.univ x)) &&
    (List.finRange h₂).all (fun k ↦ allInputs.any fun x ↦
      intervalsDisjoint (N.logitInterval E Finset.univ (Finset.univ.erase k) x)
        (N.logitInterval E Finset.univ Finset.univ x))

/-- **Soundness of `RatTwoLayerNet.strongNondegB`.** -/
theorem stronglyNonDegenerate_of_strongNondegB {E : ℚ → ℚ × ℚ} {σ : ℝ → ℝ}
    (hE : IsEnclosure σ E) {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)}
    (h : N.strongNondegB E M₁ M₂ = true) : N.toReal.StronglyNonDegenerate σ M₁ M₂ := by
  simp only [strongNondegB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hnd, hpl⟩, hpd⟩, hfa⟩, hsa⟩ := h
  refine ⟨N.nonDegenerate_of_nondegB hE hnd, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, forall_const] at hpl
    obtain ⟨x, -, y, -, hd⟩ := (hpl k).resolve_left (not_not.2 hk)
    exact ⟨x, y, ne_of_intervalsDisjoint (N.hidden_mem hE M₁ k x) (N.hidden_mem hE M₁ k y) hd⟩
  · intro k hk k' hk' hne
    simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq, List.any_eq_true, forall_const] at hpd
    rcases hpd k k' with ((h1 | h2) | h3) | ⟨x, -, hd⟩
    · exact absurd hk h1
    · exact absurd hk' h2
    · exact absurd h3 hne
    · exact ⟨x, ne_of_intervalsDisjoint (N.hidden_mem hE M₁ k x) (N.hidden_mem hE M₁ k' x) hd⟩
  · intro i
    simp only [List.all_eq_true, List.mem_finRange, List.any_eq_true, forall_const] at hfa
    obtain ⟨x, -, hd⟩ := hfa i
    exact ⟨x, ne_of_intervalsDisjoint (N.logit_mem hE _ _ x) (N.logit_mem hE _ _ x) hd⟩
  · intro k
    simp only [List.all_eq_true, List.mem_finRange, List.any_eq_true, forall_const] at hsa
    obtain ⟨x, -, hd⟩ := hsa k
    exact ⟨x, ne_of_intervalsDisjoint (N.logit_mem hE _ _ x) (N.logit_mem hE _ _ x) hd⟩

end RatTwoLayerNet

/-- Strongly non-degenerate `tanh` base witnesses (replacing `tanhNet13`). -/
def strongTanhBase : ℕ × ℕ → RatTwoLayerNet 3 3
  | (1, 2) => tanhNet12
  | (1, 3) => strongTanhNet13
  | (2, 1) => tanhNet21
  | (2, 2) => tanhNet22
  | (2, 3) => tanhNet23
  | (3, 1) => tanhNet31
  | _ => tanhNet32

/-- Every strongly non-degenerate `tanh` base witness passes its XOR interval certificate. -/
theorem strongTanhBase_certB {k : Fin 48} (hk : toyShape k ≠ (1, 1)) :
    (strongTanhBase (toyShape k)).certB tanhEnclosure xorGate
      (firstPattern (toyShape k)) = true := by
  rcases toyShape_cases k hk with h | h | h | h | h | h | h <;> rw [h]
  exacts [tanhNet12_certB, strongTanhNet13_certB, tanhNet21_certB, tanhNet22_certB,
    tanhNet23_certB, tanhNet31_certB, tanhNet32_certB]

/-- The `(1, 2)` `tanh` witness passes `strongNondegB`. -/
theorem strongTanhNet12_strongNondegB :
    (strongTanhBase (1, 2)).strongNondegB tanhEnclosure
      (toyNodeMask (firstPattern (1, 2))).1 (toyNodeMask (firstPattern (1, 2))).2 = true := by
  decide +kernel

/-- The strongly non-degenerate `(1, 3)` `tanh` witness passes `strongNondegB`. -/
theorem strongTanhNet13_strongNondegB :
    (strongTanhBase (1, 3)).strongNondegB tanhEnclosure
      (toyNodeMask (firstPattern (1, 3))).1 (toyNodeMask (firstPattern (1, 3))).2 = true := by
  decide +kernel

/-- The `(2, 1)` `tanh` witness passes `strongNondegB`. -/
theorem strongTanhNet21_strongNondegB :
    (strongTanhBase (2, 1)).strongNondegB tanhEnclosure
      (toyNodeMask (firstPattern (2, 1))).1 (toyNodeMask (firstPattern (2, 1))).2 = true := by
  decide +kernel

/-- The `(2, 2)` `tanh` witness passes `strongNondegB`. -/
theorem strongTanhNet22_strongNondegB :
    (strongTanhBase (2, 2)).strongNondegB tanhEnclosure
      (toyNodeMask (firstPattern (2, 2))).1 (toyNodeMask (firstPattern (2, 2))).2 = true := by
  decide +kernel

/-- The `(2, 3)` `tanh` witness passes `strongNondegB`. -/
theorem strongTanhNet23_strongNondegB :
    (strongTanhBase (2, 3)).strongNondegB tanhEnclosure
      (toyNodeMask (firstPattern (2, 3))).1 (toyNodeMask (firstPattern (2, 3))).2 = true := by
  decide +kernel

/-- The `(3, 1)` `tanh` witness passes `strongNondegB`. -/
theorem strongTanhNet31_strongNondegB :
    (strongTanhBase (3, 1)).strongNondegB tanhEnclosure
      (toyNodeMask (firstPattern (3, 1))).1 (toyNodeMask (firstPattern (3, 1))).2 = true := by
  decide +kernel

/-- The `(3, 2)` `tanh` witness passes `strongNondegB`. -/
theorem strongTanhNet32_strongNondegB :
    (strongTanhBase (3, 2)).strongNondegB tanhEnclosure
      (toyNodeMask (firstPattern (3, 2))).1 (toyNodeMask (firstPattern (3, 2))).2 = true := by
  decide +kernel

/-- Every strongly non-degenerate `tanh` base witness passes `strongNondegB`. -/
theorem strongTanhBase_strongNondegB {k : Fin 48} (hk : toyShape k ≠ (1, 1)) :
    (strongTanhBase (toyShape k)).strongNondegB tanhEnclosure
      (toyNodeMask (firstPattern (toyShape k))).1
      (toyNodeMask (firstPattern (toyShape k))).2 = true := by
  rcases toyShape_cases k hk with h | h | h | h | h | h | h <;> rw [h]
  exacts [strongTanhNet12_strongNondegB, strongTanhNet13_strongNondegB,
    strongTanhNet21_strongNondegB, strongTanhNet22_strongNondegB,
    strongTanhNet23_strongNondegB, strongTanhNet31_strongNondegB,
    strongTanhNet32_strongNondegB]

/-- **The strongly non-degenerate `tanh` classification (39 patterns).** -/
theorem stronglyNonDegeneratePatternRealizable_tanh_iff {g : Gate} (hg : IsXorLike g)
    (k : Fin 48) :
    StronglyNonDegeneratePatternRealizable Real.tanh g k ↔ toyShape k ≠ (1, 1) := by
  refine ⟨fun h ↦ h.nonDegenerate.strictPatternRealizable.shape_ne Real.tanh_monotone hg,
    fun hk ↦ ?_⟩
  exact stronglyNonDegeneratePatternRealizable_of_base hk
    ((strongTanhBase (toyShape k)).strictUniquePattern_of_certB isEnclosure_tanh
      (strongTanhBase_certB hk))
    ((strongTanhBase (toyShape k)).stronglyNonDegenerate_of_strongNondegB isEnclosure_tanh
      (strongTanhBase_strongNondegB hk)) hg

/-- **Strongly non-degenerate false positives of the single-deletion test (`tanh`, 33
patterns).** -/
theorem singleDeletion_unsound_stronglyNonDegenerate_tanh (k : Fin 48) (h11 : toyShape k ≠ (1, 1))
    (h23 : toyShape k ≠ (2, 3)) (h32 : toyShape k ≠ (3, 2)) :
    ∃ N : TwoLayerNet 3 3, N.StrictUniquePattern Real.tanh xorGate k ∧
      N.StronglyNonDegenerate Real.tanh (toyNodeMask k).1 (toyNodeMask k).2 ∧
      N.PassesSingleDeletionTest Real.tanh xorGate ∧ ¬ N.NodeIdentifiable Real.tanh xorGate := by
  obtain ⟨N, hN, hsnd⟩ := (stronglyNonDegeneratePatternRealizable_tanh_iff (Or.inl rfl) k).2 h11
  have hu := hN.uniquePerfectPattern
  exact ⟨N, hN, hsnd, (hu.singleDeletion_unsound h23 h32).1, (hu.singleDeletion_unsound h23 h32).2⟩

/-- **Sanity check: `StronglyNonDegenerate` is strictly stronger than `NonDegenerate`.** The old
witness `liveRelu23.oddOut` passes `NonDegenerate`, yet its kept second-layer neuron `0` has zero
weights from `M₁ = {0, 1}` and is constant under `M₁`, so `StronglyNonDegenerate` rejects it. -/
theorem liveRelu23_nonDegenerate_not_stronglyNonDegenerate :
    liveRelu23.oddOut.toReal.NonDegenerate relu
      (toyNodeMask (firstPattern (2, 3))).1 (toyNodeMask (firstPattern (2, 3))).2 ∧
      ¬ liveRelu23.oddOut.toReal.StronglyNonDegenerate relu
        (toyNodeMask (firstPattern (2, 3))).1 (toyNodeMask (firstPattern (2, 3))).2 := by
  refine ⟨IntTwoLayerNet.nonDegenerate_of_nondegB relu_intCast (by decide), fun hsnd ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := hsnd.patternSecondLive 0 (by decide)
  have hm1 : (toyNodeMask (firstPattern (2, 3))).1 = {0, 1} := by decide
  rw [hm1] at hxy
  have hconst : ∀ z, liveRelu23.oddOut.toReal.hidden₂ relu {0, 1} 0 z = 1 := fun z ↦ by
    norm_num [TwoLayerNet.hidden₂, IntTwoLayerNet.oddOut, IntTwoLayerNet.toReal, liveRelu23, relu]
  exact hxy (by rw [hconst x, hconst y])

/-- An integer network that satisfies `NonDegenerate` on `({0}, {0, 1})` even though dropped
first-layer neuron `1` is completely causally inert in the full network (`firstActive` fails). -/
def inertDroppedNet : IntTwoLayerNet 3 3 where
  inWeight := ![![1, 1], ![1, 1], ![1, -1]]
  inBias := ![0, -1, 1]
  midWeight := ![![-1, 0, 0], ![1, 0, 0], ![0, -1, -1]]
  midBias := ![1, -1, 1]
  outWeight := ![-1, -1, 1]
  outBias := 1

/-- `inertDroppedNet` separates `NonDegenerate` from `StronglyNonDegenerate` via causal
inactivity of dropped neuron `1` in the full network. -/
theorem inertDroppedNet_nonDegenerate_not_stronglyNonDegenerate :
    inertDroppedNet.toReal.NonDegenerate relu ({0} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ∧
      ¬ inertDroppedNet.toReal.StronglyNonDegenerate relu ({0} : Finset (Fin 3))
        ({0, 1} : Finset (Fin 3)) := by
  refine ⟨IntTwoLayerNet.nonDegenerate_of_nondegB relu_intCast (by decide), fun hsnd ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsnd.firstActive 1
  have hsame : ∀ z, inertDroppedNet.toReal.logit relu (Finset.univ.erase 1) Finset.univ z =
      inertDroppedNet.toReal.logit relu Finset.univ Finset.univ z := by
    rw [show (Finset.univ.erase 1 : Finset (Fin 3)) = {0, 2} by decide, Input.forall_iff]
    norm_num [TwoLayerNet.logit, TwoLayerNet.hidden₂, TwoLayerNet.preact, IntTwoLayerNet.toReal,
      inertDroppedNet, relu, Fin.sum_univ_two, Fin.sum_univ_three]
  exact hx (hsame x)

end BooleanCircuits
