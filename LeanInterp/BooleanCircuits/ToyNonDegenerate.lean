import LeanInterp.BooleanCircuits.ToyStrictStep

/-!
# Non-degenerate unique perfect patterns

A unique perfect pattern is meant as evidence of a second, smaller circuit. Most witnesses of
`ToyWitnesses.lean` do not give such evidence. Seven of the twelve drop a neuron that is
constant on the four inputs, or has zero outgoing weight, and three more have a pattern with the
very same logits as the full network. Then the pattern is the full network minus inert parts.

A realization of the mask `(M₁, M₂)` is **non-degenerate** (`TwoLayerNet.NonDegenerate`) when:

* no first-layer neuron is constant on the four inputs (so none is dead);
* no second-layer neuron of the full network is constant on the four inputs;
* no two neurons of one layer compute the same function on the four inputs (no copies);
* every first-layer neuron has a nonzero weight into some second-layer neuron;
* every second-layer neuron has a nonzero output weight;
* the logit vector of `(M₁, M₂)` differs from that of the full mask on some input.

`NonDegenerate` checks second-layer liveness and distinctness only under the full first layer
`Finset.univ`, and does not check individual causal activity in the full network. So a
`NonDegenerate` witness can still keep a constant, disconnected, or duplicated second-layer neuron
inside `(M₁, M₂)`, or drop a neuron that is causally inert in the full network
(`ToyNonDegenerateClass.lean` exhibits both). We therefore add the stronger notion
`TwoLayerNet.StronglyNonDegenerate`, which extends `NonDegenerate` with:

* every kept second-layer neuron `k ∈ M₂` is non-constant under `M₁` (which implies it reads some
  `i ∈ M₁` with nonzero weight, `StronglyNonDegenerate.patternSecondRead`);
* no two distinct kept second-layer neurons `k, k' ∈ M₂` compute the same function under `M₁`;
* deleting any single first- or second-layer neuron changes the full network's logit on some input.

**Scope of `StronglyNonDegenerate`.** Distinctness checks raw pointwise activation inequality (`≠`)
on the four Boolean inputs, not affine independence, positive-rescaling equivalence, or a minimum
spread margin. Thus rescaled/negated copies (`q₁ = 2 q₀` or `-q₀`), pairwise affine copies (such as
`strongRelu13` under `M₁ = {0}`), cancelling complements (`liveStep22.halfShift` under `univ`), and
low-spread saturated neurons (the dropped neuron of `tanhNet22`) are not excluded by
`StronglyNonDegenerate`.

Pattern `k` is **non-degenerately realizable** (`NonDegeneratePatternRealizable`) when some
network has `k` as its strict unique perfect pattern and is a non-degenerate realization of `k`,
and **strongly non-degenerately realizable** (`StronglyNonDegeneratePatternRealizable`) when the
realization satisfies `StronglyNonDegenerate`. Then `k` is the unique minimal perfect mask, and it
computes a different logit function from the full network
(`TwoLayerNet.UniquePerfectPattern.minimalPerfect_iff`,
`TwoLayerNet.NonDegenerate.not_logitEquivalent`).

This file gives the definitions, the transfer from integer networks
(`IntTwoLayerNet.nondegB`), and the logit `2 L - 1` that makes integer ReLU witnesses strict
(`IntTwoLayerNet.oddOut`). `ToyLiveWitnesses.lean` gives new witnesses, and
`ToyNonDegenerateClass.lean` proves that the classification does not change for the ReLU and the
Heaviside step.

## Main declarations

* `TwoLayerNet.NonDegenerate`, `TwoLayerNet.NonDegenerate.relabel`,
  `TwoLayerNet.NonDegenerate.negOut`.
* `TwoLayerNet.StronglyNonDegenerate`, `TwoLayerNet.StronglyNonDegenerate.patternSecondRead`,
  `TwoLayerNet.StronglyNonDegenerate.relabel`, `TwoLayerNet.StronglyNonDegenerate.negOut`.
* `TwoLayerNet.MinimalPerfect`, `TwoLayerNet.LogitEquivalent`,
  `TwoLayerNet.UniquePerfectPattern.minimalPerfect_iff`,
  `TwoLayerNet.NonDegenerate.not_logitEquivalent`.
* `NonDegeneratePatternRealizable`, `nonDegeneratePatternRealizable_of_base`,
  `StronglyNonDegeneratePatternRealizable`, `stronglyNonDegeneratePatternRealizable_of_base`.
* `IntTwoLayerNet.nondegB`, `IntTwoLayerNet.nonDegenerate_of_nondegB`,
  `IntTwoLayerNet.strongNondegB`, `IntTwoLayerNet.stronglyNonDegenerate_of_strongNondegB`,
  `IntTwoLayerNet.oddOut`, `IntTwoLayerNet.strictUniquePattern_oddOut`.
-/

namespace BooleanCircuits

open Identifiability (relu)

namespace TwoLayerNet

variable {h₁ h₂ : ℕ}

/-- A **non-degenerate realization** of the mask `(M₁, M₂)`: no neuron is constant on the four
inputs in the full network, no two neurons of a layer are copies in the full network, every neuron
has a nonzero outgoing weight, and the mask computes a logit vector other than the full network's.
Because `secondLive` and `secondDistinct` evaluate layer two only under `Finset.univ`, a
`NonDegenerate` witness can still keep constant or duplicate layer-two neurons under `M₁`, or drop
a causally inert neuron. See `StronglyNonDegenerate` for the pattern-masked and causally active
strengthening. -/
structure NonDegenerate (σ : ℝ → ℝ) (N : TwoLayerNet h₁ h₂) (M₁ : Finset (Fin h₁))
    (M₂ : Finset (Fin h₂)) : Prop where
  /-- Every first-layer neuron takes two different values on the four inputs. -/
  firstLive : ∀ i, ∃ x y, σ (N.preact i x) ≠ σ (N.preact i y)
  /-- Every second-layer neuron of the full network takes two different values. -/
  secondLive : ∀ k, ∃ x y, N.hidden₂ σ Finset.univ k x ≠ N.hidden₂ σ Finset.univ k y
  /-- Two different first-layer neurons differ on some input. -/
  firstDistinct : ∀ i i', i ≠ i' → ∃ x, σ (N.preact i x) ≠ σ (N.preact i' x)
  /-- Two different second-layer neurons of the full network differ on some input. -/
  secondDistinct : ∀ k k', k ≠ k' →
    ∃ x, N.hidden₂ σ Finset.univ k x ≠ N.hidden₂ σ Finset.univ k' x
  /-- Every first-layer neuron feeds some second-layer neuron with a nonzero weight. -/
  firstRead : ∀ i, ∃ k, N.midWeight k i ≠ 0
  /-- Every second-layer neuron has a nonzero output weight. -/
  outWeight_ne_zero : ∀ k, N.outWeight k ≠ 0
  /-- The mask's logit differs from the full network's on some input. -/
  differs : ∃ x, N.logit σ M₁ M₂ x ≠ N.logit σ Finset.univ Finset.univ x

variable {σ : ℝ → ℝ}

/-- A relabeled second-layer value is the old value of the relabeled neuron, with the image mask
in the first layer. -/
theorem hidden₂_relabel (N : TwoLayerNet h₁ h₂) {ρ₁ : Fin h₁ → Fin h₁} (ρ₂ : Fin h₂ → Fin h₂)
    (hρ₁ : Function.Injective ρ₁) (M₁ : Finset (Fin h₁)) (k : Fin h₂) (x : Input) :
    (N.relabel ρ₁ ρ₂).hidden₂ σ M₁ k x = N.hidden₂ σ (M₁.image ρ₁) (ρ₂ k) x := by
  have hpre : ∀ i, (N.relabel ρ₁ ρ₂).preact i x = N.preact (ρ₁ i) x := fun _ ↦ rfl
  simp only [hidden₂, hpre, Finset.sum_image hρ₁.injOn]
  rfl

/-- **Relabeling keeps non-degeneracy**, with the image mask. -/
theorem NonDegenerate.relabel {N : TwoLayerNet h₁ h₂} {ρ₁ : Fin h₁ → Fin h₁}
    {ρ₂ : Fin h₂ → Fin h₂} (hρ₁ : Function.Injective ρ₁) (hρ₂ : Function.Injective ρ₂)
    {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)}
    (h : N.NonDegenerate σ (M₁.image ρ₁) (M₂.image ρ₂)) :
    (N.relabel ρ₁ ρ₂).NonDegenerate σ M₁ M₂ where
  firstLive i := h.firstLive (ρ₁ i)
  secondLive k := by
    obtain ⟨x, y, hxy⟩ := h.secondLive (ρ₂ k)
    refine ⟨x, y, ?_⟩
    rwa [N.hidden₂_relabel ρ₂ hρ₁, N.hidden₂_relabel ρ₂ hρ₁, image_univ_of_injective hρ₁]
  firstDistinct i i' hne := h.firstDistinct (ρ₁ i) (ρ₁ i') (hρ₁.ne hne)
  secondDistinct k k' hne := by
    obtain ⟨x, hx⟩ := h.secondDistinct (ρ₂ k) (ρ₂ k') (hρ₂.ne hne)
    refine ⟨x, ?_⟩
    rwa [N.hidden₂_relabel ρ₂ hρ₁, N.hidden₂_relabel ρ₂ hρ₁, image_univ_of_injective hρ₁]
  firstRead i := by
    obtain ⟨k', hk'⟩ := h.firstRead (ρ₁ i)
    obtain ⟨k, rfl⟩ := Finite.surjective_of_injective hρ₂ k'
    exact ⟨k, hk'⟩
  outWeight_ne_zero k := h.outWeight_ne_zero (ρ₂ k)
  differs := by
    obtain ⟨x, hx⟩ := h.differs
    refine ⟨x, ?_⟩
    rwa [N.logit_relabel σ hρ₁ hρ₂, N.logit_relabel σ hρ₁ hρ₂, image_univ_of_injective hρ₁,
      image_univ_of_injective hρ₂]

/-- **Negating the output layer keeps non-degeneracy.** The hidden layers do not change, and every
logit is negated. -/
theorem NonDegenerate.negOut {N : TwoLayerNet h₁ h₂} {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)}
    (h : N.NonDegenerate σ M₁ M₂) : N.negOut.NonDegenerate σ M₁ M₂ where
  firstLive := h.firstLive
  secondLive := h.secondLive
  firstDistinct := h.firstDistinct
  secondDistinct := h.secondDistinct
  firstRead := h.firstRead
  outWeight_ne_zero k := neg_ne_zero.2 (h.outWeight_ne_zero k)
  differs := by
    obtain ⟨x, hx⟩ := h.differs
    exact ⟨x, by rwa [logit_negOut, logit_negOut, ne_eq, neg_inj]⟩

/-- A **strongly non-degenerate realization** of `(M₁, M₂)`: extends `NonDegenerate` by requiring
every kept second-layer neuron to remain non-constant and pairwise distinct under the pattern mask
`M₁`, and every single neuron of both layers to be individually causally active in the full
network. Distinctness checks raw pointwise activation inequality (`≠`), not affine independence or
a quantitative spread margin. -/
structure StronglyNonDegenerate (σ : ℝ → ℝ) (N : TwoLayerNet h₁ h₂) (M₁ : Finset (Fin h₁))
    (M₂ : Finset (Fin h₂)) : Prop extends N.NonDegenerate σ M₁ M₂ where
  /-- Every kept second-layer neuron is non-constant on the four inputs under `M₁`. -/
  patternSecondLive : ∀ k ∈ M₂, ∃ x y, N.hidden₂ σ M₁ k x ≠ N.hidden₂ σ M₁ k y
  /-- Distinct kept second-layer neurons differ on some input under `M₁`. -/
  patternSecondDistinct : ∀ k ∈ M₂, ∀ k' ∈ M₂, k ≠ k' →
    ∃ x, N.hidden₂ σ M₁ k x ≠ N.hidden₂ σ M₁ k' x
  /-- Deleting any first-layer neuron changes the full network's logit on some input. -/
  firstActive : ∀ i,
    ∃ x, N.logit σ (Finset.univ.erase i) Finset.univ x ≠ N.logit σ Finset.univ Finset.univ x
  /-- Deleting any second-layer neuron changes the full network's logit on some input. -/
  secondActive : ∀ k,
    ∃ x, N.logit σ Finset.univ (Finset.univ.erase k) x ≠ N.logit σ Finset.univ Finset.univ x

/-- Every kept second-layer neuron of a strongly non-degenerate realization has a nonzero weight
from some kept first-layer neuron. -/
theorem StronglyNonDegenerate.patternSecondRead {N : TwoLayerNet h₁ h₂} {M₁ : Finset (Fin h₁)}
    {M₂ : Finset (Fin h₂)} (h : N.StronglyNonDegenerate σ M₁ M₂) {k : Fin h₂} (hk : k ∈ M₂) :
    ∃ i ∈ M₁, N.midWeight k i ≠ 0 := by
  by_contra hzero
  push Not at hzero
  obtain ⟨x, y, hxy⟩ := h.patternSecondLive k hk
  have hconst : ∀ z, N.hidden₂ σ M₁ k z = σ (N.midBias k) := fun z ↦ by
    unfold hidden₂
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_mul], add_zero]
  exact hxy (by rw [hconst x, hconst y])

/-- Image of `univ.erase i` under an injective self-map of a finite type is `univ.erase (ρ i)`. -/
private theorem image_univ_erase_of_injective {n : ℕ} {ρ : Fin n → Fin n}
    (hρ : Function.Injective ρ) (i : Fin n) :
    (Finset.univ.erase i).image ρ = Finset.univ.erase (ρ i) := by
  have hsurj : Function.Surjective ρ := Finite.surjective_of_injective hρ
  ext a
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨j, hji, rfl⟩
    exact hρ.ne hji
  · intro ha
    obtain ⟨j, rfl⟩ := hsurj a
    exact ⟨j, fun hji ↦ ha (congrArg ρ hji), rfl⟩

/-- **Relabeling keeps strong non-degeneracy**, with the image mask. -/
theorem StronglyNonDegenerate.relabel {N : TwoLayerNet h₁ h₂} {ρ₁ : Fin h₁ → Fin h₁}
    {ρ₂ : Fin h₂ → Fin h₂} (hρ₁ : Function.Injective ρ₁) (hρ₂ : Function.Injective ρ₂)
    {M₁ : Finset (Fin h₁)} {M₂ : Finset (Fin h₂)}
    (h : N.StronglyNonDegenerate σ (M₁.image ρ₁) (M₂.image ρ₂)) :
    (N.relabel ρ₁ ρ₂).StronglyNonDegenerate σ M₁ M₂ where
  toNonDegenerate := h.toNonDegenerate.relabel hρ₁ hρ₂
  patternSecondLive k hk := by
    obtain ⟨x, y, hxy⟩ := h.patternSecondLive (ρ₂ k) (Finset.mem_image_of_mem ρ₂ hk)
    refine ⟨x, y, ?_⟩
    rwa [N.hidden₂_relabel ρ₂ hρ₁, N.hidden₂_relabel ρ₂ hρ₁]
  patternSecondDistinct k hk k' hk' hne := by
    obtain ⟨x, hx⟩ := h.patternSecondDistinct (ρ₂ k) (Finset.mem_image_of_mem ρ₂ hk)
      (ρ₂ k') (Finset.mem_image_of_mem ρ₂ hk') (hρ₂.ne hne)
    refine ⟨x, ?_⟩
    rwa [N.hidden₂_relabel ρ₂ hρ₁, N.hidden₂_relabel ρ₂ hρ₁]
  firstActive i := by
    obtain ⟨x, hx⟩ := h.firstActive (ρ₁ i)
    refine ⟨x, ?_⟩
    rwa [N.logit_relabel σ hρ₁ hρ₂, N.logit_relabel σ hρ₁ hρ₂,
      image_univ_erase_of_injective hρ₁ i, image_univ_of_injective hρ₁,
      image_univ_of_injective hρ₂]
  secondActive k := by
    obtain ⟨x, hx⟩ := h.secondActive (ρ₂ k)
    refine ⟨x, ?_⟩
    rwa [N.logit_relabel σ hρ₁ hρ₂, N.logit_relabel σ hρ₁ hρ₂,
      image_univ_of_injective hρ₁, image_univ_erase_of_injective hρ₂ k,
      image_univ_of_injective hρ₂]

/-- **Negating the output layer keeps strong non-degeneracy.** -/
theorem StronglyNonDegenerate.negOut {N : TwoLayerNet h₁ h₂} {M₁ : Finset (Fin h₁)}
    {M₂ : Finset (Fin h₂)} (h : N.StronglyNonDegenerate σ M₁ M₂) :
    N.negOut.StronglyNonDegenerate σ M₁ M₂ where
  toNonDegenerate := h.toNonDegenerate.negOut
  patternSecondLive := h.patternSecondLive
  patternSecondDistinct := h.patternSecondDistinct
  firstActive i := by
    obtain ⟨x, hx⟩ := h.firstActive i
    exact ⟨x, by rwa [logit_negOut, logit_negOut, ne_eq, neg_inj]⟩
  secondActive k := by
    obtain ⟨x, hx⟩ := h.secondActive k
    exact ⟨x, by rwa [logit_negOut, logit_negOut, ne_eq, neg_inj]⟩

/-! ## Minimal perfect masks up to equivalence -/

/-- A node mask `(M₁, M₂)` is **minimal perfect** when it is perfect and no smaller mask, smaller
in each layer and different, is perfect. -/
def MinimalPerfect (N : TwoLayerNet h₁ h₂) (σ : ℝ → ℝ) (M₁ : Finset (Fin h₁))
    (M₂ : Finset (Fin h₂)) (g : Gate) : Prop :=
  N.Perfect σ M₁ M₂ g ∧ ∀ M₁' M₂', M₁' ⊆ M₁ → M₂' ⊆ M₂ → (M₁', M₂') ≠ (M₁, M₂) →
    ¬ N.Perfect σ M₁' M₂' g

/-- Two node masks are **logit equivalent** when they have the same logit on all four inputs. -/
def LogitEquivalent (N : TwoLayerNet h₁ h₂) (σ : ℝ → ℝ) (M₁ : Finset (Fin h₁))
    (M₂ : Finset (Fin h₂)) (M₁' : Finset (Fin h₁)) (M₂' : Finset (Fin h₂)) : Prop :=
  ∀ x, N.logit σ M₁ M₂ x = N.logit σ M₁' M₂' x

/-- **A unique perfect pattern is the unique minimal perfect mask.** For a non-constant gate, the
perfect masks are the full mask and pattern `k`, and pattern `k` lies inside the full mask. -/
theorem UniquePerfectPattern.minimalPerfect_iff {N : TwoLayerNet 3 3} {g : Gate} {k : Fin 48}
    (h : N.UniquePerfectPattern σ g k) (hg : ¬ IsConstantGate g) (M₁ M₂ : Finset (Fin 3)) :
    N.MinimalPerfect σ M₁ M₂ g ↔ (M₁, M₂) = toyNodeMask k := by
  -- Every perfect mask is the full mask or pattern `k`.
  have hperf : ∀ M₁' M₂', N.Perfect σ M₁' M₂' g →
      (M₁', M₂') = (Finset.univ, Finset.univ) ∨ (M₁', M₂') = toyNodeMask k := by
    intro M₁' M₂' hp
    obtain ⟨hne₁, hne₂⟩ := N.layers_ne_empty_of_perfect hg (M := (M₁', M₂')) hp
    by_cases hfull : (M₁', M₂') = (Finset.univ, Finset.univ)
    · exact Or.inl hfull
    · obtain ⟨k', hk'⟩ := exists_toyNodeMask (M₁', M₂') hne₁ hne₂ hfull
      have hpk' : N.Perfect σ (toyNodeMask k').1 (toyNodeMask k').2 g := by rw [hk']; exact hp
      rw [← hk', (h.2 k').1 hpk']
      exact Or.inr rfl
  have hpk : N.Perfect σ (toyNodeMask k).1 (toyNodeMask k).2 g := (h.2 k).2 rfl
  constructor
  · rintro ⟨hp, hmin⟩
    rcases hperf M₁ M₂ hp with hfull | hk
    · -- The full mask is not minimal: pattern `k` lies inside it.
      simp only [Prod.mk.injEq] at hfull
      obtain ⟨rfl, rfl⟩ := hfull
      exact absurd hpk (hmin _ _ (Finset.subset_univ _) (Finset.subset_univ _)
        (toyNodeMask_ne_univ k))
    · exact hk
  · intro hk
    have h₁ : M₁ = (toyNodeMask k).1 := congrArg Prod.fst hk
    have h₂ : M₂ = (toyNodeMask k).2 := congrArg Prod.snd hk
    subst h₁ h₂
    refine ⟨hpk, fun M₁' M₂' hs₁ hs₂ hne hp ↦ ?_⟩
    rcases hperf M₁' M₂' hp with hfull | hk'
    · -- A pattern is never the full mask, so no full mask lies inside it.
      simp only [Prod.mk.injEq] at hfull
      obtain ⟨rfl, rfl⟩ := hfull
      exact toyNodeMask_ne_univ k (Prod.ext (Finset.univ_subset_iff.1 hs₁)
        (Finset.univ_subset_iff.1 hs₂))
    · exact hne hk'

/-- **A non-degenerate pattern computes a different function from the full network.** -/
theorem NonDegenerate.not_logitEquivalent {N : TwoLayerNet h₁ h₂} {M₁ : Finset (Fin h₁)}
    {M₂ : Finset (Fin h₂)} (h : N.NonDegenerate σ M₁ M₂) :
    ¬ N.LogitEquivalent σ M₁ M₂ Finset.univ Finset.univ := fun heq ↦
  let ⟨x, hx⟩ := h.differs
  hx (heq x)

/-- Every kept first-layer neuron of a minimal perfect mask is causally active inside the mask. -/
theorem MinimalPerfect.patternFirstActive {N : TwoLayerNet h₁ h₂} {M₁ : Finset (Fin h₁)}
    {M₂ : Finset (Fin h₂)} {g : Gate} (h : N.MinimalPerfect σ M₁ M₂ g) {i : Fin h₁} (hi : i ∈ M₁) :
    ∃ x, N.logit σ (M₁.erase i) M₂ x ≠ N.logit σ M₁ M₂ x := by
  by_contra hsame
  push Not at hsame
  have hne : (M₁.erase i, M₂) ≠ (M₁, M₂) := fun heq ↦ by
    have h1 : M₁.erase i = M₁ := congrArg Prod.fst heq
    exact Finset.notMem_erase i M₁ (h1.symm ▸ hi)
  exact h.2 (M₁.erase i) M₂ (Finset.erase_subset i M₁) Finset.Subset.rfl hne fun x ↦ by
    rw [hsame x]; exact h.1 x

/-- Every kept second-layer neuron of a minimal perfect mask is causally active inside the mask. -/
theorem MinimalPerfect.patternSecondActive {N : TwoLayerNet h₁ h₂} {M₁ : Finset (Fin h₁)}
    {M₂ : Finset (Fin h₂)} {g : Gate} (h : N.MinimalPerfect σ M₁ M₂ g) {k : Fin h₂} (hk : k ∈ M₂) :
    ∃ x, N.logit σ M₁ (M₂.erase k) x ≠ N.logit σ M₁ M₂ x := by
  by_contra hsame
  push Not at hsame
  have hne : (M₁, M₂.erase k) ≠ (M₁, M₂) := fun heq ↦ by
    have h2 : M₂.erase k = M₂ := congrArg Prod.snd heq
    exact Finset.notMem_erase k M₂ (h2.symm ▸ hk)
  exact h.2 M₁ (M₂.erase k) Finset.Subset.rfl (Finset.erase_subset k M₂) hne fun x ↦ by
    rw [hsame x]; exact h.1 x

end TwoLayerNet

/-! ## Non-degenerate realizability -/

/-- Pattern `k` is **non-degenerately realizable** for `σ` and `g` when some `2 → 3 → 3 → 1`
network has `k` as its strict unique perfect pattern and is a non-degenerate realization of `k`.
-/
def NonDegeneratePatternRealizable (σ : ℝ → ℝ) (g : Gate) (k : Fin 48) : Prop :=
  ∃ N : TwoLayerNet 3 3, N.StrictUniquePattern σ g k ∧
    N.NonDegenerate σ (toyNodeMask k).1 (toyNodeMask k).2

/-- A non-degenerately realizable pattern is strictly realizable. -/
theorem NonDegeneratePatternRealizable.strictPatternRealizable {σ : ℝ → ℝ} {g : Gate}
    {k : Fin 48} (h : NonDegeneratePatternRealizable σ g k) : StrictPatternRealizable σ g k :=
  let ⟨N, hN, _⟩ := h
  ⟨N, hN⟩

/-- **In a non-degenerate realization, pattern `k` is the unique minimal perfect mask, and it is
not logit equivalent to the full network.** So it is a different and smaller explanation. -/
theorem NonDegeneratePatternRealizable.exists_unique_minimal {σ : ℝ → ℝ} {g : Gate} {k : Fin 48}
    (h : NonDegeneratePatternRealizable σ g k) (hg : ¬ IsConstantGate g) :
    ∃ N : TwoLayerNet 3 3, (∀ M₁ M₂, N.MinimalPerfect σ M₁ M₂ g ↔ (M₁, M₂) = toyNodeMask k) ∧
      ¬ N.LogitEquivalent σ (toyNodeMask k).1 (toyNodeMask k).2 Finset.univ Finset.univ := by
  obtain ⟨N, hN, hnd⟩ := h
  exact ⟨N, hN.uniquePerfectPattern.minimalPerfect_iff hg, hnd.not_logitEquivalent⟩

/-- **One non-degenerate strict witness per shape gives every pattern of the shape**, for XOR and
XNOR and any activation. -/
theorem nonDegeneratePatternRealizable_of_base {σ : ℝ → ℝ} {N : TwoLayerNet 3 3} {k : Fin 48}
    (hk : toyShape k ≠ (1, 1)) (hN : N.StrictUniquePattern σ xorGate (firstPattern (toyShape k)))
    (hnd : N.NonDegenerate σ (toyNodeMask (firstPattern (toyShape k))).1
      (toyNodeMask (firstPattern (toyShape k))).2) {g : Gate} (hg : IsXorLike g) :
    NonDegeneratePatternRealizable σ g k := by
  have hρ₁ := layerRelabel_injective (toyLayerMasks k).1
  have hρ₂ := layerRelabel_injective (toyLayerMasks k).2
  have himage := image_layerRelabel_toyNodeMask k hk
  have h₁ := congrArg Prod.fst himage
  have h₂ := congrArg Prod.snd himage
  simp only at h₁ h₂
  rw [← h₁, ← h₂] at hnd
  rcases hg with rfl | rfl
  · exact ⟨_, hN.relabel hρ₁ hρ₂ himage, hnd.relabel hρ₁ hρ₂⟩
  · have hneg : N.negOut.StrictUniquePattern σ xnorGate (firstPattern (toyShape k)) := hN.negOut
    exact ⟨_, hneg.relabel hρ₁ hρ₂ himage, hnd.negOut.relabel hρ₁ hρ₂⟩

/-- Pattern `k` is **strongly non-degenerately realizable** for `σ` and `g` when some
`2 → 3 → 3 → 1` network has `k` as its strict unique perfect pattern and is a strongly
non-degenerate realization of `k`. -/
def StronglyNonDegeneratePatternRealizable (σ : ℝ → ℝ) (g : Gate) (k : Fin 48) : Prop :=
  ∃ N : TwoLayerNet 3 3, N.StrictUniquePattern σ g k ∧
    N.StronglyNonDegenerate σ (toyNodeMask k).1 (toyNodeMask k).2

/-- A strongly non-degenerately realizable pattern is non-degenerately realizable. -/
theorem StronglyNonDegeneratePatternRealizable.nonDegenerate {σ : ℝ → ℝ} {g : Gate} {k : Fin 48}
    (h : StronglyNonDegeneratePatternRealizable σ g k) : NonDegeneratePatternRealizable σ g k :=
  let ⟨N, hN, hsnd⟩ := h
  ⟨N, hN, hsnd.toNonDegenerate⟩

/-- **One strongly non-degenerate strict witness per shape gives every pattern of the shape**, for
XOR and XNOR and any activation. -/
theorem stronglyNonDegeneratePatternRealizable_of_base {σ : ℝ → ℝ} {N : TwoLayerNet 3 3}
    {k : Fin 48} (hk : toyShape k ≠ (1, 1))
    (hN : N.StrictUniquePattern σ xorGate (firstPattern (toyShape k)))
    (hsnd : N.StronglyNonDegenerate σ (toyNodeMask (firstPattern (toyShape k))).1
      (toyNodeMask (firstPattern (toyShape k))).2) {g : Gate} (hg : IsXorLike g) :
    StronglyNonDegeneratePatternRealizable σ g k := by
  have hρ₁ := layerRelabel_injective (toyLayerMasks k).1
  have hρ₂ := layerRelabel_injective (toyLayerMasks k).2
  have himage := image_layerRelabel_toyNodeMask k hk
  have h₁ := congrArg Prod.fst himage
  have h₂ := congrArg Prod.snd himage
  simp only at h₁ h₂
  rw [← h₁, ← h₂] at hsnd
  rcases hg with rfl | rfl
  · exact ⟨_, hN.relabel hρ₁ hρ₂ himage, hsnd.relabel hρ₁ hρ₂⟩
  · have hneg : N.negOut.StrictUniquePattern σ xnorGate (firstPattern (toyShape k)) := hN.negOut
    exact ⟨_, hneg.relabel hρ₁ hρ₂ himage, hsnd.negOut.relabel hρ₁ hρ₂⟩

/-! ## Integer networks: a Boolean test of non-degeneracy -/

namespace IntTwoLayerNet

variable {h₁ h₂ : ℕ} (N : IntTwoLayerNet h₁ h₂) (τ : ℤ → ℤ)

/-- A Boolean test of non-degeneracy for an integer network: the seven conditions of
`TwoLayerNet.NonDegenerate`, checked on the four inputs. -/
def nondegB (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) : Bool :=
  (List.finRange h₁).all (fun i ↦ allInputs.any fun x ↦ allInputs.any fun y ↦
      τ (N.preact i x) != τ (N.preact i y)) &&
    (List.finRange h₂).all (fun k ↦ allInputs.any fun x ↦ allInputs.any fun y ↦
      N.hidden₂ τ Finset.univ k x != N.hidden₂ τ Finset.univ k y) &&
    (List.finRange h₁).all (fun i ↦ (List.finRange h₁).all fun i' ↦ i == i' ||
      allInputs.any fun x ↦ τ (N.preact i x) != τ (N.preact i' x)) &&
    (List.finRange h₂).all (fun k ↦ (List.finRange h₂).all fun k' ↦ k == k' ||
      allInputs.any fun x ↦ N.hidden₂ τ Finset.univ k x != N.hidden₂ τ Finset.univ k' x) &&
    (List.finRange h₁).all (fun i ↦ (List.finRange h₂).any fun k ↦ N.midWeight k i != 0) &&
    (List.finRange h₂).all (fun k ↦ N.outWeight k != 0) &&
    allInputs.any fun x ↦ N.logit τ M₁ M₂ x != N.logit τ Finset.univ Finset.univ x

variable {N τ} {σ : ℝ → ℝ}

/-- **The test transfers to the real network.** If `σ` agrees with `τ` on integers and the test
passes, the real network is a non-degenerate realization of `(M₁, M₂)`. -/
theorem nonDegenerate_of_nondegB (hστ : ∀ z : ℤ, σ z = τ z) {M₁ : Finset (Fin h₁)}
    {M₂ : Finset (Fin h₂)} (h : N.nondegB τ M₁ M₂ = true) : N.toReal.NonDegenerate σ M₁ M₂ := by
  simp only [nondegB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, beq_iff_eq, bne_iff_ne, ne_eq, true_and, forall_const] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h1'⟩, h2'⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun i ↦ ?_, fun k ↦ ?_, fun i i' hne ↦ ?_, fun k k' hne ↦ ?_, fun i ↦ ?_, fun k ↦ ?_, ?_⟩
  · obtain ⟨x, -, y, -, hxy⟩ := h1 i
    refine ⟨x, y, ?_⟩
    rwa [toReal_preact, toReal_preact, hστ, hστ, ne_eq, Int.cast_inj]
  · obtain ⟨x, -, y, -, hxy⟩ := h2 k
    refine ⟨x, y, ?_⟩
    rwa [N.toReal_hidden₂ hστ, N.toReal_hidden₂ hστ, ne_eq, Int.cast_inj]
  · obtain ⟨x, -, hx⟩ := (h1' i i').resolve_left (by simpa using hne)
    refine ⟨x, ?_⟩
    rwa [toReal_preact, toReal_preact, hστ, hστ, ne_eq, Int.cast_inj]
  · obtain ⟨x, -, hx⟩ := (h2' k k').resolve_left (by simpa using hne)
    refine ⟨x, ?_⟩
    rwa [N.toReal_hidden₂ hστ, N.toReal_hidden₂ hστ, ne_eq, Int.cast_inj]
  · obtain ⟨k, hk⟩ := h3 i
    exact ⟨k, Int.cast_ne_zero.2 hk⟩
  · exact Int.cast_ne_zero.2 (h4 k)
  · obtain ⟨x, -, hx⟩ := h5
    refine ⟨x, ?_⟩
    rwa [N.logit_toReal hστ, N.logit_toReal hστ, ne_eq, Int.cast_inj]

/-- A Boolean test of `TwoLayerNet.StronglyNonDegenerate` for an integer network: combines
`nondegB` with pattern-masked second-layer liveness and distinctness and single-neuron causal
activity in the full network. -/
def strongNondegB (N : IntTwoLayerNet h₁ h₂) (τ : ℤ → ℤ) (M₁ : Finset (Fin h₁))
    (M₂ : Finset (Fin h₂)) : Bool :=
  N.nondegB τ M₁ M₂ &&
    (List.finRange h₂).all (fun k ↦ !(k ∈ M₂) ||
      allInputs.any fun x ↦ allInputs.any fun y ↦ N.hidden₂ τ M₁ k x != N.hidden₂ τ M₁ k y) &&
    (List.finRange h₂).all (fun k ↦ (List.finRange h₂).all fun k' ↦
      !(k ∈ M₂) || !(k' ∈ M₂) || k == k' ||
        allInputs.any fun x ↦ N.hidden₂ τ M₁ k x != N.hidden₂ τ M₁ k' x) &&
    (List.finRange h₁).all (fun i ↦ allInputs.any fun x ↦
      N.logit τ (Finset.univ.erase i) Finset.univ x !=
        N.logit τ Finset.univ Finset.univ x) &&
    (List.finRange h₂).all (fun k ↦ allInputs.any fun x ↦
      N.logit τ Finset.univ (Finset.univ.erase k) x !=
        N.logit τ Finset.univ Finset.univ x)

/-- **Soundness of `strongNondegB`.** -/
theorem stronglyNonDegenerate_of_strongNondegB (hστ : ∀ z : ℤ, σ z = τ z) {M₁ : Finset (Fin h₁)}
    {M₂ : Finset (Fin h₂)} (h : N.strongNondegB τ M₁ M₂ = true) :
    N.toReal.StronglyNonDegenerate σ M₁ M₂ := by
  simp only [strongNondegB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hnd, hpl⟩, hpd⟩, hfa⟩, hsa⟩ := h
  refine ⟨nonDegenerate_of_nondegB hστ hnd, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, bne_iff_ne, ne_eq, forall_const] at hpl
    obtain ⟨x, -, y, -, hxy⟩ := (hpl k).resolve_left (not_not.2 hk)
    refine ⟨x, y, ?_⟩
    rwa [N.toReal_hidden₂ hστ, N.toReal_hidden₂ hστ, ne_eq, Int.cast_inj]
  · intro k hk k' hk' hne
    simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq, List.any_eq_true, bne_iff_ne, ne_eq,
      forall_const] at hpd
    rcases hpd k k' with ((h1 | h2) | h3) | ⟨x, -, hx⟩
    · exact absurd hk h1
    · exact absurd hk' h2
    · exact absurd h3 hne
    · refine ⟨x, ?_⟩
      rwa [N.toReal_hidden₂ hστ, N.toReal_hidden₂ hστ, ne_eq, Int.cast_inj]
  · intro i
    simp only [List.all_eq_true, List.mem_finRange, List.any_eq_true, bne_iff_ne, ne_eq,
      forall_const] at hfa
    obtain ⟨x, -, hx⟩ := hfa i
    refine ⟨x, ?_⟩
    rwa [N.logit_toReal hστ, N.logit_toReal hστ, ne_eq, Int.cast_inj]
  · intro k
    simp only [List.all_eq_true, List.mem_finRange, List.any_eq_true, bne_iff_ne, ne_eq,
      forall_const] at hsa
    obtain ⟨x, -, hx⟩ := hsa k
    refine ⟨x, ?_⟩
    rwa [N.logit_toReal hστ, N.logit_toReal hστ, ne_eq, Int.cast_inj]

/-! ## The ReLU: logit `2 L - 1` -/

variable (N)

/-- The network with logit `2 L - 1`: output weights doubled, output bias `c` sent to `2c - 1`.
This is `IntTwoLayerNet.oddRat` with integer weights. -/
def oddOut : IntTwoLayerNet h₁ h₂ :=
  { N with outWeight := fun k ↦ 2 * N.outWeight k, outBias := 2 * N.outBias - 1 }

/-- The logit `L` becomes `2 L - 1`, for every activation and every mask. -/
theorem oddOut_logit (τ : ℤ → ℤ) (M₁ : Finset (Fin h₁)) (M₂ : Finset (Fin h₂)) (x : Input) :
    N.oddOut.logit τ M₁ M₂ x = 2 * N.logit τ M₁ M₂ x - 1 := by
  have hhid : ∀ k, N.oddOut.hidden₂ τ M₁ k x = N.hidden₂ τ M₁ k x := fun _ ↦ rfl
  simp only [logit, hhid]
  simp only [oddOut, mul_add, Finset.mul_sum, mul_assoc]
  ring

/-- `2 L - 1` keeps every output bit. -/
theorem uniqueB_oddOut (N : IntTwoLayerNet 3 3) (τ : ℤ → ℤ) (g : Gate) (k : Fin 48) :
    N.oddOut.uniqueB τ g k = N.uniqueB τ g k := by
  have hB : ∀ M₁ M₂, N.oddOut.perfectB τ M₁ M₂ g = N.perfectB τ M₁ M₂ g := fun M₁ M₂ ↦ by
    simp only [perfectB, oddOut_logit]
    refine List.all_congr rfl fun x ↦ ?_
    have hpos : (0 < 2 * N.logit τ M₁ M₂ x - 1) ↔ 0 < N.logit τ M₁ M₂ x := by omega
    rw [decide_eq_decide.2 hpos]
  simp only [uniqueB, hB]

/-- **A witness with logit `2 L - 1` is strict**, for every activation that agrees with `τ` on
integers. -/
theorem strictUniquePattern_oddOut {N : IntTwoLayerNet 3 3} (hστ : ∀ z : ℤ, σ z = τ z)
    {g : Gate} {k : Fin 48} (h : N.uniqueB τ g k = true) :
    N.oddOut.toReal.StrictUniquePattern σ g k := by
  have hu := N.oddOut.uniquePerfectPattern_of_uniqueB hστ (by rwa [uniqueB_oddOut])
  refine hu.strictUniquePattern fun M₁ M₂ x ↦ ?_
  rw [N.oddOut.logit_toReal hστ, Int.cast_ne_zero, oddOut_logit]
  omega

end IntTwoLayerNet

end BooleanCircuits
