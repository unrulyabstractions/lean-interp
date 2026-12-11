import LeanInterp.NonLinearRepresentation.Assumptions

/-!
# Lemma 6: uncountably many activations per class (Sutter et al., Appendix F)

**Lemma 6** says that under Assumption 3, for every class `y⋆`, uncountably many activations of
layer `ℓ` predict `y⋆`. Its proof uses that the network is continuous: a small enough change of an
activation keeps `y⋆` the strict maximiser. We prove the lemma for a continuous network with
finitely many classes and at least one neuron in layer `ℓ` (`lemma6`).

The proof of Theorem 1 needs a little more (`FreshRoom`): the activations that predict `y⋆` must
reach uncountably many points of the last hidden layer. We derive it from continuity and
Assumptions 2 and 3 (`freshRoom_of_continuous`). The set of points that layer `ℓ` reaches in the
last hidden layer is connected, and it contains the images of two distinct inputs. A nonempty open
part of a connected set with two points is uncountable.

## Main declarations

* `not_countable_inter_of_isPreconnected`: a nonempty open part of a connected set with two points
  in a metric space is uncountable.
* `Network.continuous_fwd`, `Network.isOpen_strictSet`: continuity and openness.
* `lemma6`: Lemma 6.
* `freshRoom_of_continuous`: the room for fresh activations used by Theorem 1.
-/

namespace NonLinearRepresentation

open Cardinal

variable {X Y : Type}

/-- **A nonempty open part of a connected set with two points is uncountable.** Let `S` be a
preconnected set in a metric space, `U` an open set, `p ∈ S ∩ U`, and `q ∈ S` another point. The
distances from `p` to the points of `S` fill the interval from `0` to `dist p q`, so the points of
`S ∩ U` close to `p` already have uncountably many distances from `p`. -/
theorem not_countable_inter_of_isPreconnected {E : Type} [MetricSpace E] {S U : Set E}
    (hS : IsPreconnected S) (hU : IsOpen U) {p q : E} (hp : p ∈ S ∩ U) (hq : q ∈ S)
    (hpq : p ≠ q) : ¬ (S ∩ U).Countable := by
  intro hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hp.2
  set d := min r (dist p q) with hd
  have hd0 : 0 < d := lt_min hr (dist_pos.2 hpq)
  have himg : IsPreconnected ((fun z ↦ dist p z) '' S) :=
    hS.image _ (continuous_const.dist continuous_id).continuousOn
  have hIcc : Set.Icc 0 (dist p q) ⊆ (fun z ↦ dist p z) '' S :=
    himg.Icc_subset ⟨p, hp.1, dist_self p⟩ ⟨q, hq, rfl⟩
  -- every distance in `(0, d)` is the distance from `p` to a point of `S ∩ U`
  have hsub : Set.Ioo 0 d ⊆ (fun z ↦ dist p z) '' (S ∩ U) := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := hIcc ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
    refine ⟨z, ⟨hz, hball ?_⟩, rfl⟩
    rw [Metric.mem_ball, dist_comm]
    exact ht.2.trans_le (min_le_left _ _)
  have := (hc.image (fun z ↦ dist p z)).mono hsub
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Ioo_real hd0] at this
  exact absurd this (not_le.2 aleph0_lt_continuum)

namespace Network

variable (N : Network X Y)

/-- With continuous layers, running forward from a hidden layer to the last one is continuous. -/
theorem continuous_fwd (hCont : LayersContinuous N) {ℓ : ℕ} (hL : ℓ ≤ N.L) :
    1 ≤ ℓ → Continuous (N.fwd ℓ) := by
  induction hL using Nat.decreasingInduction with
  | self => exact fun _ ↦ continuous_id.congr fun h ↦ (N.fwd_L h).symm
  | of_succ ℓ hℓ ih =>
    intro h1
    exact ((ih (by omega)).comp (hCont.1 ℓ h1 hℓ)).congr fun h ↦ (N.fwd_step hℓ h).symm

/-- With a continuous head and finitely many classes, the activations of the last hidden layer
that predict `y` form an open set: finitely many strict inequalities between continuous scores. -/
theorem isOpen_strictSet_L [Finite Y] (hCont : LayersContinuous N) (y : Y) :
    IsOpen (N.strictSet N.L y) := by
  have hset : N.strictSet N.L y = ⋂ y' : {y' // y' ≠ y}, {h | N.head h y' < N.head h y} := by
    ext h
    simp [Network.strictSet, N.rest_L]
  rw [hset]
  exact isOpen_iInter_of_finite fun y' ↦
    isOpen_lt ((continuous_apply _).comp hCont.2) ((continuous_apply _).comp hCont.2)

/-- With continuous layers and finitely many classes, the activations of hidden layer `ℓ` that
predict `y` form an open set. -/
theorem isOpen_strictSet [Finite Y] (hCont : LayersContinuous N) {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (hL : ℓ ≤ N.L) (y : Y) : IsOpen (N.strictSet ℓ y) := by
  have hset : N.strictSet ℓ y = N.fwd ℓ ⁻¹' N.strictSet N.L y := by
    ext h
    exact (N.fwd_mem_strictSet hL).symm
  rw [hset]
  exact (N.isOpen_strictSet_L hCont y).preimage (N.continuous_fwd hCont hL h1)

end Network

/-- **Lemma 6.** Let the network be continuous with finitely many classes, and let it satisfy
Assumption 3. Then for every hidden layer `ℓ` with at least one neuron and every class `y`,
uncountably many activations of layer `ℓ` predict `y`. -/
theorem lemma6 [Finite Y] {N : Network X Y} (hCont : LayersContinuous N)
    (hSurj : StrictOutputSurjective N) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hL : ℓ ≤ N.L)
    (hw : 0 < N.width ℓ) (y : Y) : ¬ (N.strictSet ℓ y).Countable := by
  intro hc
  obtain ⟨h0, hh0⟩ := hSurj ℓ h1 hL y
  -- a second activation: move the first neuron by one
  set i : Fin (N.width ℓ) := ⟨0, hw⟩
  have hne : h0 ≠ Function.update h0 i (h0 i + 1) := by
    intro h
    have := congrFun h i
    simp at this
  refine not_countable_inter_of_isPreconnected isPreconnected_univ
    (N.isOpen_strictSet hCont h1 hL y) ⟨Set.mem_univ _, hh0⟩ (Set.mem_univ _) hne
    (hc.mono Set.inter_subset_right)

/-- **Room for fresh activations.** Let the network be continuous with finitely many classes, and
let it satisfy Assumptions 2 and 3. Then either there is at most one input (`Subsingleton X`), or
from every hidden layer each class reaches uncountably many points of the last hidden layer
(`FreshRoom`). -/
theorem freshRoom_of_continuous [Finite Y] {N : Network X Y} (hCont : LayersContinuous N)
    (hInj : InputInjective N) (hSurj : StrictOutputSurjective N) :
    Subsingleton X ∨ FreshRoom N := by
  by_cases hX : Subsingleton X
  · exact Or.inl hX
  right
  obtain ⟨x, x', hxx'⟩ := (not_subsingleton_iff_nontrivial.1 hX).exists_pair_ne
  intro ℓ h1 hL y hc
  obtain ⟨h0, hh0⟩ := hSurj ℓ h1 hL y
  have hp : N.fwd ℓ h0 ∈ Set.range (N.fwd ℓ) ∩ N.strictSet N.L y :=
    ⟨⟨h0, rfl⟩, (N.fwd_mem_strictSet hL).2 hh0⟩
  -- two distinct inputs reach two distinct points of the last hidden layer
  have hne : N.hidden x N.L ≠ N.hidden x' N.L := fun h ↦ hxx' (hInj N.L N.one_le_L le_rfl h)
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ Set.range (N.fwd ℓ), N.fwd ℓ h0 ≠ q := by
    by_cases h : N.fwd ℓ h0 = N.hidden x N.L
    · exact ⟨_, ⟨N.hidden x' ℓ, N.fwd_hidden x' h1 hL⟩, h ▸ hne⟩
    · exact ⟨_, ⟨N.hidden x ℓ, N.fwd_hidden x h1 hL⟩, h⟩
  refine not_countable_inter_of_isPreconnected
    (isPreconnected_range (N.continuous_fwd hCont hL h1)) (N.isOpen_strictSet_L hCont y) hp hq hpq
    (hc.mono ?_)
  rintro z ⟨⟨h, rfl⟩, hz⟩
  exact ⟨h, (N.fwd_mem_strictSet hL).1 hz, rfl⟩

end NonLinearRepresentation
