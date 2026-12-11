import Mathlib

/-!
# Random embeddings are injective almost surely (Sutter et al., Appendix G)

Theorem 2 of the paper says that transformers with weights drawn independently from continuous
distributions are injective on their inputs almost surely, layer by layer. Its proof rests on
Lemmas 7 to 11. We formalize the two fundamental lemmas and the embedding lemma.

* **Lemma 10** says that a layer is injective on a set `H` exactly when distinct points have
  distinct images. The two events are equal (`lemma10`).
* **Lemma 11** says that countably many almost sure events hold together almost surely
  (`lemma11`, `lemma11_measure`).
* **Lemma 7** says that a random embedding is injective almost surely. Its core is that two
  independent real random variables, one with an atomless law, are equal with probability `0`
  (`prob_eq_eq_zero_of_indepFun`). We prove that an embedding of countably many tokens whose first
  coordinates are pairwise independent with atomless laws is injective almost surely
  (`lemma7`). Equation (55) of the paper applies this position by position.

Lemmas 8 and 9 (MLP and attention blocks with layer norm) and Theorem 2 itself need a model of the
transformer block, and they are out of scope.
-/

namespace NonLinearRepresentation.AppendixG

open MeasureTheory ProbabilityTheory

/-- **Lemma 10.** For a family of layer maps `f θ`, the event "for all `h₁, h₂ ∈ H`, `h₁ ≠ h₂`
implies `f h₁ ≠ f h₂`" is the event "`f θ` is injective on `H`". -/
theorem lemma10 {Θ H' K : Type} (f : Θ → H' → K) (H : Set H') :
    {θ | ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → f θ h₁ ≠ f θ h₂} = {θ | Set.InjOn (f θ) H} := by
  ext θ
  simp only [Set.mem_ofPred_eq, Set.InjOn]
  constructor
  · intro h h₁ h₁H h₂ h₂H heq
    by_contra hne
    exact h h₁ h₁H h₂ h₂H hne heq
  · intro h h₁ h₁H h₂ h₂H hne heq
    exact hne (h h₁H h₂H heq)

/-- **Lemma 11.** Countably many almost sure events hold together almost surely. -/
theorem lemma11 {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Countable ι]
    {p : ι → Ω → Prop} (h : ∀ i, ∀ᵐ ω ∂μ, p i ω) : ∀ᵐ ω ∂μ, ∀ i, p i ω :=
  ae_all_iff.2 h

/-- **Lemma 11**, with probabilities: if countably many events have probability `1`, so does their
intersection. -/
theorem lemma11_measure {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable ι] {s : ι → Set Ω} (hs : ∀ i, MeasurableSet (s i)) (h : ∀ i, μ (s i) = 1) :
    μ (⋂ i, s i) = 1 := by
  rw [← prob_compl_eq_zero_iff (MeasurableSet.iInter hs), Set.compl_iInter]
  exact measure_iUnion_null fun i ↦ (prob_compl_eq_zero_iff (hs i)).2 (h i)

/-- **The core of Lemma 7.** Two independent real random variables, the second with an atomless
law (every single point has probability `0`), are equal with probability `0`. The joint law is a
product, and each vertical slice of the diagonal is a single point. -/
theorem prob_eq_eq_zero_of_indepFun {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) [NullSingletonClass (μ.map Y)] : μ {ω | X ω = Y ω} = 0 := by
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
  have hpre : {ω | X ω = Y ω} = (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hpre, ← Measure.map_apply (hX.prodMk hY) hdiag,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind,
    Measure.prod_apply hdiag]
  have hslice : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := fun x ↦ by
    ext y
    simp [eq_comm]
  simp only [hslice]
  have hzero : ∀ x : ℝ, (μ.map Y) {x} = 0 := fun x ↦ measure_singleton x
  simp only [hzero, lintegral_zero]

/-- **Lemma 7** (embeddings are injective almost surely). Let `E ω a` be the random embedding of
token `a`, with countably many tokens. Suppose the first coordinates of the embeddings of two
distinct tokens are independent, and each has an atomless law. Then almost surely distinct tokens
get distinct embeddings. -/
theorem lemma7 {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Countable V] {d : ℕ} (E : Ω → V → Fin (d + 1) → ℝ)
    (hmeas : ∀ a, Measurable fun ω ↦ E ω a 0)
    (hind : ∀ a b, a ≠ b → IndepFun (fun ω ↦ E ω a 0) (fun ω ↦ E ω b 0) μ)
    (hatom : ∀ b, NullSingletonClass (μ.map fun ω ↦ E ω b 0)) :
    ∀ᵐ ω ∂μ, Function.Injective (E ω) := by
  -- for each pair of distinct tokens, the first coordinates differ almost surely
  have hpair : ∀ p : V × V, ∀ᵐ ω ∂μ, p.1 ≠ p.2 → E ω p.1 0 ≠ E ω p.2 0 := by
    rintro ⟨a, b⟩
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hab h
    · have := prob_eq_eq_zero_of_indepFun (hmeas a) (hmeas b) (hind a b hab)
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) this
      simp only [Set.mem_ofPred_eq, not_imp, not_not] at hω
      exact hω.2
  filter_upwards [lemma11 hpair] with ω hω a b hab
  by_contra hne
  exact hω (a, b) hne (congrFun hab 0)

end NonLinearRepresentation.AppendixG
