import LeanInterp.BooleanCircuits.DeepCriterion
import LeanInterp.BooleanCircuits.ToyWitnesses
import LeanInterp.BooleanCircuits.UpwardClosed

/-!
# Node identifiability for the toy architecture `2 → 3 → 3 → 1`

We ask two questions about the toy architecture `2 → 3 → 3 → 1`. Which masks must we check to
decide node identifiability? And does the single-deletion test decide it?

The toy study numbers the 48 masks that keep a neuron in each layer, other than the full mask, as
**patterns** `0` to `47` (`toyNodeMask`, in `ToyStudy.lean`). The **shape** of a mask is the pair
of counts of kept neurons in the two layers.

A `2 → 3 → 3 → 1` network has `8 · 8 = 64` node masks. A mask with an empty layer outputs a
constant, so it never computes a non-constant gate. The other 49 masks are the full mask and the
48 patterns (`exists_toyNodeMask`). So, when the full network is perfect, it is node identifiable
exactly when none of the 48 patterns is perfect (`TwoLayerNet.toy_nodeIdentifiable_iff_no_pattern`).
For XOR, XNOR and a monotone activation the nine patterns of shape `(1, 1)` are never perfect. So
only the other 39 patterns need checking, each through the orthant criterion
(`TwoLayerNet.toy_nodeIdentifiable_iff_no_allowed_inOrthant`).

The **single-deletion test** removes one neuron at a time, which gives six masks, three per layer.
A network passes it when none of the six is perfect. Node identifiability implies passing. When the
perfect masks are upward closed in both layers, passing also implies node identifiability
(`TwoLayerNet.nodeIdentifiable_iff_passesSingleDeletionTest`). Without upward closure the test
gives false positives, already for the toy architecture and the ReLU. The network `toyRelu22`
passes the test, yet the pattern that keeps neurons `0, 1` in both layers is perfect
(`singleDeletion_counterexample`). In one hidden layer of width three this cannot happen
(`OneLayerNet.nodeIdentifiable_iff_single_deletion_of_width_three`). There, a double deletion
leaves one neuron, which never computes XOR. In two layers a double deletion can leave the shape
`(2, 2)`, which can compute XOR.

The examples `toyRelu22` and `toyRelu32` are integer-weight witnesses from `ToyWitnesses.lean`.
`toReal` reads such a network as a real network, and the Boolean test `perfectB` decides
perfectness by computation (`IntNet.lean`).

## Main declarations

* `toyCandidate`, `exists_toyNodeMask`, `toyNodeMask_injective`, `toyNodeMask_ne_univ`.
* `TwoLayerNet.toy_nodeIdentifiable_iff_existsUnique`: one of the 49 candidate masks, and no
  other, is perfect.
* `TwoLayerNet.toy_nodeIdentifiable_iff_no_pattern`,
  `TwoLayerNet.toy_nodeIdentifiable_iff_no_allowed_inOrthant`.
* `TwoLayerNet.PassesSingleDeletionTest`, `TwoLayerNet.PerfectUpwardClosed`,
  `TwoLayerNet.passesSingleDeletionTest_of_nodeIdentifiable`,
  `TwoLayerNet.nodeIdentifiable_iff_passesSingleDeletionTest`.
* `singleDeletion_counterexample`, `upwardClosed_example`.
-/

namespace BooleanCircuits

open Identifiability (relu)

/-! ## The 49 candidate masks -/

/-- The candidate masks of the toy architecture: `none` is the full mask, and `some k` is the toy
study's pattern number `k`. -/
def toyCandidate : Option (Fin 48) → Finset (Fin 3) × Finset (Fin 3)
  | none => (Finset.univ, Finset.univ)
  | some k => toyNodeMask k

/-- Different patterns are different masks. -/
theorem toyNodeMask_injective : Function.Injective toyNodeMask := by
  decide +kernel

/-- No pattern is the full mask: the toy study leaves the full mask out. -/
theorem toyNodeMask_ne_univ (k : Fin 48) : toyNodeMask k ≠ (Finset.univ, Finset.univ) := by
  revert k
  decide +kernel

/-- **Every mask with two nonempty layers is a pattern or the full mask.** -/
theorem exists_toyNodeMask (M : Finset (Fin 3) × Finset (Fin 3)) (h₁ : M.1 ≠ ∅) (h₂ : M.2 ≠ ∅)
    (hfull : M ≠ (Finset.univ, Finset.univ)) : ∃ k, toyNodeMask k = M := by
  revert M
  decide +kernel

/-- Every mask with two nonempty layers is one of the 49 candidates. -/
theorem exists_toyCandidate (M : Finset (Fin 3) × Finset (Fin 3)) (h₁ : M.1 ≠ ∅) (h₂ : M.2 ≠ ∅) :
    ∃ P, toyCandidate P = M := by
  by_cases hfull : M = (Finset.univ, Finset.univ)
  · exact ⟨none, hfull.symm⟩
  · obtain ⟨k, hk⟩ := exists_toyNodeMask M h₁ h₂ hfull
    exact ⟨some k, hk⟩

/-- Different candidates are different masks. -/
theorem toyCandidate_injective : Function.Injective toyCandidate := by
  decide +kernel

namespace TwoLayerNet

variable {h₁ h₂ : ℕ} {σ : ℝ → ℝ} {g : Gate}

/-- When the full mask is perfect, the network is node identifiable exactly when no other mask is
perfect. -/
theorem nodeIdentifiable_iff_of_perfect_univ (N : TwoLayerNet h₁ h₂)
    (h : N.Perfect σ Finset.univ Finset.univ g) :
    N.NodeIdentifiable σ g ↔ ∀ M : Finset (Fin h₁) × Finset (Fin h₂), N.Perfect σ M.1 M.2 g →
      M = (Finset.univ, Finset.univ) := by
  constructor
  · rintro ⟨M₀, -, huniq⟩ M hM
    rw [huniq M hM, huniq (Finset.univ, Finset.univ) h]
  · exact fun hall ↦ ⟨(Finset.univ, Finset.univ), h, hall⟩

/-- A perfect mask for a non-constant gate keeps a neuron in each layer. -/
theorem layers_ne_empty_of_perfect (N : TwoLayerNet h₁ h₂) (hg : ¬ IsConstantGate g)
    {M : Finset (Fin h₁) × Finset (Fin h₂)} (hM : N.Perfect σ M.1 M.2 g) :
    M.1 ≠ ∅ ∧ M.2 ≠ ∅ :=
  ⟨fun h ↦ not_perfect_of_empty hg (Or.inl h) hM, fun h ↦ not_perfect_of_empty hg (Or.inr h) hM⟩

/-! ## Exact conditions for the toy architecture -/

/-- **Identifiability as a unique candidate.** For a non-constant gate, a `2 → 3 → 3 → 1` network
is node identifiable exactly when one of the 49 candidates, and no other, (the full mask and the 48
patterns) is perfect. This does not assume that the full mask is perfect. -/
theorem toy_nodeIdentifiable_iff_existsUnique (N : TwoLayerNet 3 3) (hg : ¬ IsConstantGate g) :
    N.NodeIdentifiable σ g ↔ ∃! P, N.Perfect σ (toyCandidate P).1 (toyCandidate P).2 g := by
  constructor
  · rintro ⟨M₀, hM₀, huniq⟩
    obtain ⟨h₁, h₂⟩ := N.layers_ne_empty_of_perfect hg hM₀
    obtain ⟨P₀, rfl⟩ := exists_toyCandidate M₀ h₁ h₂
    exact ⟨P₀, hM₀, fun P hP ↦ toyCandidate_injective (huniq _ hP)⟩
  · rintro ⟨P₀, hP₀, huniq⟩
    refine ⟨toyCandidate P₀, hP₀, fun M hM ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := N.layers_ne_empty_of_perfect hg hM
    obtain ⟨P, rfl⟩ := exists_toyCandidate M h₁ h₂
    rw [huniq P hM]

/-- **Identifiability as no perfect pattern.** If a `2 → 3 → 3 → 1` network computes a
non-constant gate, it is node identifiable exactly when none of the toy study's 48 patterns is
perfect. -/
theorem toy_nodeIdentifiable_iff_no_pattern (N : TwoLayerNet 3 3) (hg : ¬ IsConstantGate g)
    (h : N.Perfect σ Finset.univ Finset.univ g) :
    N.NodeIdentifiable σ g ↔ ∀ k, ¬ N.Perfect σ (toyNodeMask k).1 (toyNodeMask k).2 g := by
  rw [N.nodeIdentifiable_iff_of_perfect_univ h]
  constructor
  · exact fun hall k hk ↦ toyNodeMask_ne_univ k (hall _ hk)
  · intro hno M hM
    obtain ⟨h₁, h₂⟩ := N.layers_ne_empty_of_perfect hg hM
    by_contra hfull
    obtain ⟨k, rfl⟩ := exists_toyNodeMask M h₁ h₂ hfull
    exact hno k hM

/-- **The exact condition for XOR and XNOR.** For a monotone activation, a perfect XOR or XNOR
network `2 → 3 → 3 → 1` is node identifiable exactly when none of the 39 patterns of shape other
than `(1, 1)` has its logit vector in the orthant of the gate. -/
theorem toy_nodeIdentifiable_iff_no_allowed_inOrthant (hσ : Monotone σ) (N : TwoLayerNet 3 3)
    (hg : IsXorLike g) (h : N.Perfect σ Finset.univ Finset.univ g) :
    N.NodeIdentifiable σ g ↔ ∀ k, toyShape k ≠ (1, 1) →
      ¬ InOrthant g (fun x ↦ N.logit σ (toyNodeMask k).1 (toyNodeMask k).2 x) := by
  rw [N.toy_nodeIdentifiable_iff_no_pattern hg.not_constant h]
  simp only [← perfect_iff_inOrthant]
  refine ⟨fun hno k _ ↦ hno k, fun hno k ↦ ?_⟩
  by_cases hk : toyShape k = (1, 1)
  · exact toy_not_perfect_of_shape_one_one hσ N hg hk
  · exact hno k hk

/-! ## The single-deletion test -/

variable (σ) (g) (N : TwoLayerNet h₁ h₂)

/-- The network **passes the single-deletion test** when removing any one neuron, from either
layer, gives a mask that is not perfect. -/
def PassesSingleDeletionTest : Prop :=
  (∀ i, ¬ N.Perfect σ (Finset.univ.erase i) Finset.univ g) ∧
    ∀ j, ¬ N.Perfect σ Finset.univ (Finset.univ.erase j) g

/-- The perfect masks are **upward closed** when keeping more neurons, in either layer, never
breaks a perfect mask. -/
def PerfectUpwardClosed : Prop :=
  ∀ ⦃M₁ M₁' : Finset (Fin h₁)⦄ ⦃M₂ M₂' : Finset (Fin h₂)⦄, M₁ ⊆ M₁' → M₂ ⊆ M₂' →
    N.Perfect σ M₁ M₂ g → N.Perfect σ M₁' M₂' g

variable {σ g N}

/-- A single deletion in the first layer is a mask other than the full one. -/
theorem erase_pair_ne_univ_left (i : Fin h₁) :
    ((Finset.univ.erase i, Finset.univ) : Finset (Fin h₁) × Finset (Fin h₂)) ≠
      (Finset.univ, Finset.univ) :=
  fun h ↦ erase_ne_univ i (congrArg Prod.fst h)

/-- A single deletion in the second layer is a mask other than the full one. -/
theorem erase_pair_ne_univ_right (j : Fin h₂) :
    ((Finset.univ, Finset.univ.erase j) : Finset (Fin h₁) × Finset (Fin h₂)) ≠
      (Finset.univ, Finset.univ) :=
  fun h ↦ erase_ne_univ j (congrArg Prod.snd h)

/-- **Node identifiability passes the single-deletion test.** If the full mask is perfect and no
other mask is, then in particular no single deletion is perfect. -/
theorem passesSingleDeletionTest_of_nodeIdentifiable (h : N.Perfect σ Finset.univ Finset.univ g)
    (hid : N.NodeIdentifiable σ g) : N.PassesSingleDeletionTest σ g := by
  rw [N.nodeIdentifiable_iff_of_perfect_univ h] at hid
  exact ⟨fun i hi ↦ erase_pair_ne_univ_left i (hid _ hi),
    fun j hj ↦ erase_pair_ne_univ_right j (hid _ hj)⟩

/-- **Under upward closure, the single-deletion test is exact.** If the perfect masks are upward
closed in both layers and the full mask is perfect, the network is node identifiable exactly when
no single deletion is perfect. A mask other than the full mask misses some neuron, so it lies
inside the single deletion of that neuron. -/
theorem nodeIdentifiable_iff_passesSingleDeletionTest (hP : N.PerfectUpwardClosed σ g)
    (h : N.Perfect σ Finset.univ Finset.univ g) :
    N.NodeIdentifiable σ g ↔ N.PassesSingleDeletionTest σ g := by
  refine ⟨passesSingleDeletionTest_of_nodeIdentifiable h, fun ⟨hno₁, hno₂⟩ ↦ ?_⟩
  rw [N.nodeIdentifiable_iff_of_perfect_univ h]
  rintro ⟨M₁, M₂⟩ hM
  dsimp only at hM
  by_cases h₁ : M₁ = Finset.univ
  · by_cases h₂ : M₂ = Finset.univ
    · rw [h₁, h₂]
    · obtain ⟨j, hj⟩ := exists_notMem_of_ne_univ h₂
      exact absurd (hP (Finset.subset_univ M₁) (subset_erase_of_notMem hj) hM) (hno₂ j)
  · obtain ⟨i, hi⟩ := exists_notMem_of_ne_univ h₁
    exact absurd (hP (subset_erase_of_notMem hi) (Finset.subset_univ M₂) hM) (hno₁ i)

end TwoLayerNet

/-! ## A false positive without upward closure, and a correct answer with it -/

/-- **The single-deletion test gives a false positive in two hidden layers.** The ReLU network
`toyRelu22` is a perfect XOR network `2 → 3 → 3 → 1`. No single deletion is perfect. Yet the mask
`({0, 1}, {0, 1})` is perfect, so the network is not node identifiable. Its perfect masks are not
upward closed: `({0, 1}, {0, 1})` is perfect but the larger mask `({0, 1}, univ)` is not. -/
theorem singleDeletion_counterexample :
    toyRelu22.toReal.Perfect relu Finset.univ Finset.univ xorGate ∧
      toyRelu22.toReal.PassesSingleDeletionTest relu xorGate ∧
      toyRelu22.toReal.Perfect relu {0, 1} {0, 1} xorGate ∧
      ¬ toyRelu22.toReal.NodeIdentifiable relu xorGate ∧
      ¬ toyRelu22.toReal.PerfectUpwardClosed relu xorGate := by
  have hfull : toyRelu22.toReal.Perfect relu Finset.univ Finset.univ xorGate :=
    (toyRelu22.perfect_toReal_relu_iff _ _ _).2 (by decide +kernel)
  have h01 : toyRelu22.toReal.Perfect relu {0, 1} {0, 1} xorGate :=
    (toyRelu22.perfect_toReal_relu_iff _ _ _).2 (by decide +kernel)
  have hbig : ¬ toyRelu22.toReal.Perfect relu {0, 1} Finset.univ xorGate := by
    rw [IntTwoLayerNet.perfect_toReal_relu_iff]
    decide +kernel
  have hpass : toyRelu22.toReal.PassesSingleDeletionTest relu xorGate := by
    simp only [TwoLayerNet.PassesSingleDeletionTest, IntTwoLayerNet.perfect_toReal_relu_iff]
    decide +kernel
  have hne : (({0, 1}, {0, 1}) : Finset (Fin 3) × Finset (Fin 3)) ≠ (Finset.univ, Finset.univ) := by
    decide
  refine ⟨hfull, hpass, h01, fun hid ↦ ?_, fun hP ↦ hbig (hP subset_rfl (Finset.subset_univ _) h01)⟩
  rw [toyRelu22.toReal.nodeIdentifiable_iff_of_perfect_univ hfull] at hid
  exact hne (hid ({0, 1}, {0, 1}) h01)

/-- The perfect masks of `toyRelu32`: the full mask, and the mask that keeps every first-layer
neuron and the second-layer neurons `0, 1`. -/
theorem toyRelu32_perfect_iff (M : Finset (Fin 3) × Finset (Fin 3)) :
    toyRelu32.toReal.Perfect relu M.1 M.2 xorGate ↔
      M = (Finset.univ, {0, 1}) ∨ M = (Finset.univ, Finset.univ) := by
  rw [IntTwoLayerNet.perfect_toReal_relu_iff]
  revert M
  decide +kernel

/-- **Sanity check: upward closure holds in a non-trivial case.** The perfect masks of the ReLU
network `toyRelu32` are upward closed and include a proper mask. So the single-deletion test
applies, and it correctly finds the removable second-layer neuron `2`. -/
theorem upwardClosed_example :
    toyRelu32.toReal.PerfectUpwardClosed relu xorGate ∧
      toyRelu32.toReal.Perfect relu Finset.univ Finset.univ xorGate ∧
      ¬ toyRelu32.toReal.PassesSingleDeletionTest relu xorGate := by
  have hup : toyRelu32.toReal.PerfectUpwardClosed relu xorGate := by
    intro M₁ M₁' M₂ M₂' h₁ h₂ hM
    have hM' := (toyRelu32_perfect_iff (M₁, M₂)).1 hM
    clear hM
    refine (toyRelu32_perfect_iff (M₁', M₂')).2 ?_
    -- A finite check over all `8⁴` choices of `(M₁, M₁', M₂, M₂')`.
    revert M₁ M₁' M₂ M₂'
    decide +kernel
  have hfull := (toyRelu32_perfect_iff (Finset.univ, Finset.univ)).2 (Or.inr rfl)
  have hdrop : toyRelu32.toReal.Perfect relu Finset.univ (Finset.univ.erase 2) xorGate :=
    (toyRelu32_perfect_iff (Finset.univ, Finset.univ.erase 2)).2 (Or.inl (by decide +kernel))
  exact ⟨hup, hfull, fun ⟨_, hno₂⟩ ↦ hno₂ 2 hdrop⟩

end BooleanCircuits
