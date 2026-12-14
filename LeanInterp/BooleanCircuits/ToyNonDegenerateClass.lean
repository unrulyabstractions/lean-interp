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

The false positives of the single-deletion test survive non-degeneracy as well: 33 patterns for
the ReLU and `tanh`, and 21 patterns for the Heaviside step.

## Main declarations

* `liveReluBase`, `liveStepBase`: base non-degenerate witnesses by shape.
* `nonDegeneratePatternRealizable_relu_iff`, `nonDegeneratePatternRealizable_heaviside_iff`,
  `nonDegeneratePatternRealizable_tanh_iff`.
* `singleDeletion_unsound_nonDegenerate_relu`, `singleDeletion_unsound_nonDegenerate_heaviside`,
  `singleDeletion_unsound_nonDegenerate_tanh`.
* `nonDegeneratePatternRealizable_examples`, `toyRelu22_not_nonDegenerate`.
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

end BooleanCircuits
