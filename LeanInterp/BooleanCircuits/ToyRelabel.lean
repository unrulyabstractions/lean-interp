import LeanInterp.BooleanCircuits.ToyRealizable

/-!
# Relabeling the neurons of a real network, for any activation

`ToyRealizable.lean` moves a witness's unique perfect pattern to any other pattern of the same
shape by relabeling the neurons of each layer (`toyWitness`). There, each relabeled integer
network is checked again by computation. That is fine for the ReLU, whose checks are cheap. For
`tanh` each check is costly, so here we prove once, for every activation, that relabeling moves
the unique perfect pattern.

Relabeling by injective maps `ρ₁, ρ₂` turns new neuron `i` into old neuron `ρ₁ i`. So the
relabeled network with mask `(M₁, M₂)` has the same logit as the old network with the image mask
`(ρ₁ M₁, ρ₂ M₂)` (`TwoLayerNet.logit_relabel`). If the image of pattern `k` is pattern `k₀`, and
`k₀` is the unique perfect pattern of the old network, then `k` is the unique perfect pattern of
the relabeled network (`TwoLayerNet.UniquePerfectPattern.relabel`). The relabelings
`layerRelabel` of `ToyRealizable.lean` send every pattern `k` of an allowed shape to the pattern
`firstPattern (toyShape k)` that keeps the first neurons of each layer
(`image_layerRelabel_toyNodeMask`).

## Main declarations

* `TwoLayerNet.relabel`, `TwoLayerNet.logit_relabel`, `TwoLayerNet.perfect_relabel`.
* `TwoLayerNet.UniquePerfectPattern.relabel`.
* `firstPattern`, `layerRelabel_injective`, `image_layerRelabel_toyNodeMask`.
-/

namespace BooleanCircuits

namespace TwoLayerNet

variable {h₁ h₂ : ℕ}

/-- **Relabeling** the neurons of a real network: new first-layer neuron `i` is old neuron `ρ₁ i`,
and new second-layer neuron `j` is old neuron `ρ₂ j`. This is `IntTwoLayerNet.relabel` for real
weights. -/
def relabel (N : TwoLayerNet h₁ h₂) (ρ₁ : Fin h₁ → Fin h₁) (ρ₂ : Fin h₂ → Fin h₂) :
    TwoLayerNet h₁ h₂ where
  inWeight i := N.inWeight (ρ₁ i)
  inBias i := N.inBias (ρ₁ i)
  midWeight j i := N.midWeight (ρ₂ j) (ρ₁ i)
  midBias j := N.midBias (ρ₂ j)
  outWeight j := N.outWeight (ρ₂ j)
  outBias := N.outBias

variable (σ : ℝ → ℝ) (N : TwoLayerNet h₁ h₂) {ρ₁ : Fin h₁ → Fin h₁} {ρ₂ : Fin h₂ → Fin h₂}

/-- **The relabeled network with mask `(M₁, M₂)` has the logit of the old network with the image
mask `(ρ₁ M₁, ρ₂ M₂)`**, for injective `ρ₁, ρ₂` and any activation. -/
theorem logit_relabel (hρ₁ : Function.Injective ρ₁) (hρ₂ : Function.Injective ρ₂)
    (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) :
    (N.relabel ρ₁ ρ₂).logit σ M₁ M₂ x = N.logit σ (M₁.image ρ₁) (M₂.image ρ₂) x := by
  have hpre : ∀ i, (N.relabel ρ₁ ρ₂).preact i x = N.preact (ρ₁ i) x := fun _ ↦ rfl
  have hhid : ∀ j, (N.relabel ρ₁ ρ₂).hidden₂ σ M₁ j x = N.hidden₂ σ (M₁.image ρ₁) (ρ₂ j) x := by
    intro j
    simp only [hidden₂, hpre, Finset.sum_image hρ₁.injOn]
    rfl
  simp only [logit, hhid, Finset.sum_image hρ₂.injOn]
  rfl

/-- A mask of the relabeled network is perfect exactly when its image mask is perfect in the old
network. -/
theorem perfect_relabel (hρ₁ : Function.Injective ρ₁) (hρ₂ : Function.Injective ρ₂)
    (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (g : Gate) :
    (N.relabel ρ₁ ρ₂).Perfect σ M₁ M₂ g ↔ N.Perfect σ (M₁.image ρ₁) (M₂.image ρ₂) g := by
  simp only [Perfect, N.logit_relabel σ hρ₁ hρ₂]

end TwoLayerNet

/-- An injective map of `Fin n` to itself sends the whole layer onto the whole layer. -/
theorem image_univ_of_injective {n : ℕ} {ρ : Fin n → Fin n} (hρ : Function.Injective ρ) :
    Finset.univ.image ρ = Finset.univ :=
  Finset.image_univ_of_surjective (Finite.surjective_of_injective hρ)

/-- The image of a pattern under injective relabelings is again a pattern. -/
theorem exists_toyNodeMask_image {ρ₁ ρ₂ : Fin 3 → Fin 3} (hρ₁ : Function.Injective ρ₁)
    (hρ₂ : Function.Injective ρ₂) (k : Fin 48) :
    ∃ j, toyNodeMask j = ((toyNodeMask k).1.image ρ₁, (toyNodeMask k).2.image ρ₂) := by
  have hne₁ : (toyNodeMask k).1.Nonempty := Finset.card_pos.1 (toy_layers_nonempty k).1
  have hne₂ : (toyNodeMask k).2.Nonempty := Finset.card_pos.1 (toy_layers_nonempty k).2
  refine exists_toyNodeMask _ (hne₁.image ρ₁).ne_empty (hne₂.image ρ₂).ne_empty ?_
  intro hfull
  simp only [Prod.mk.injEq] at hfull
  -- An injective image is the whole layer only if the set was the whole layer.
  have h₁ : (toyNodeMask k).1 = Finset.univ := by
    rw [← image_univ_of_injective hρ₁] at hfull
    exact (Finset.image_injective hρ₁) hfull.1
  have h₂ : (toyNodeMask k).2 = Finset.univ := by
    rw [← image_univ_of_injective hρ₂] at hfull
    exact (Finset.image_injective hρ₂) hfull.2
  exact toyNodeMask_ne_univ k (Prod.ext h₁ h₂)

/-- **Relabeling moves the unique perfect pattern**, for any activation. If `k₀` is the unique
perfect pattern of `N`, and the injective relabelings `ρ₁, ρ₂` send pattern `k` onto pattern `k₀`,
then `k` is the unique perfect pattern of the relabeled network. -/
theorem TwoLayerNet.UniquePerfectPattern.relabel {σ : ℝ → ℝ} {N : TwoLayerNet 3 3} {g : Gate}
    {k₀ k : Fin 48} (h : N.UniquePerfectPattern σ g k₀) {ρ₁ ρ₂ : Fin 3 → Fin 3}
    (hρ₁ : Function.Injective ρ₁) (hρ₂ : Function.Injective ρ₂)
    (hk : ((toyNodeMask k).1.image ρ₁, (toyNodeMask k).2.image ρ₂) = toyNodeMask k₀) :
    (N.relabel ρ₁ ρ₂).UniquePerfectPattern σ g k := by
  refine ⟨?_, fun k' ↦ ?_⟩
  · rw [N.perfect_relabel σ hρ₁ hρ₂, image_univ_of_injective hρ₁, image_univ_of_injective hρ₂]
    exact h.1
  · obtain ⟨j, hj⟩ := exists_toyNodeMask_image hρ₁ hρ₂ k'
    rw [N.perfect_relabel σ hρ₁ hρ₂]
    have hperf : N.Perfect σ ((toyNodeMask k').1.image ρ₁) ((toyNodeMask k').2.image ρ₂) g ↔
        N.Perfect σ (toyNodeMask j).1 (toyNodeMask j).2 g := by rw [hj]
    rw [hperf, h.2 j]
    constructor
    · -- If the image of `k'` is `k₀`, the image of `k`, then `k' = k` by injectivity.
      rintro rfl
      rw [← hk, Prod.mk.injEq] at hj
      exact toyNodeMask_injective (Prod.ext ((Finset.image_injective hρ₁) hj.1)
        ((Finset.image_injective hρ₂) hj.2)).symm
    · rintro rfl
      exact toyNodeMask_injective (hj.trans hk)

/-- The pattern that keeps the first `n₁` first-layer neurons and the first `n₂` second-layer
neurons. Its layer masks are `2ⁿ¹ - 1` and `2ⁿ² - 1`. The base witnesses keep these neurons. -/
def firstPattern (s : ℕ × ℕ) : Fin 48 := Fin.ofNat 48 ((2 ^ s.1 - 2) * 7 + (2 ^ s.2 - 2))

/-- Every `layerRelabel m` is injective: it is the identity or a permutation. -/
theorem layerRelabel_injective (m : ℕ) : Function.Injective (layerRelabel m) := by
  unfold layerRelabel
  split <;> decide

/-- **`layerRelabel` sends every allowed pattern to the first pattern of its shape.** -/
theorem image_layerRelabel_toyNodeMask :
    ∀ k : Fin 48, toyShape k ≠ (1, 1) →
      ((toyNodeMask k).1.image (layerRelabel (toyLayerMasks k).1),
        (toyNodeMask k).2.image (layerRelabel (toyLayerMasks k).2)) =
        toyNodeMask (firstPattern (toyShape k)) := by
  decide

/-- **Sanity check: relabeling is not the identity.** Pattern `11` keeps first-layer neuron `1`
and second-layer neurons `0, 2`. Its relabeling sends it to pattern `2`, which keeps neuron `0`
and neurons `0, 1`. -/
theorem firstPattern_example :
    toyNodeMask 11 = ({1}, {0, 2}) ∧ firstPattern (toyShape 11) = 2 ∧
      toyNodeMask 2 = ({0}, {0, 1}) := by
  decide

end BooleanCircuits
