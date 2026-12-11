import LeanInterp.Common.LanguageModel
import LeanInterp.Bridges.WanderingsZhu

/-!
# Bridge: a concept edit on a hidden state is ill-defined until a complement is added

Zhu, Garrido Mejia and Janzing ask when an intervention on an aggregate has a definite effect.
Interpretability asks the same about **concept edits**. A concept is a direction in the hidden
state, read by a probe `p`. To edit it is to change the hidden state so that the probe reads a
new value. Many hidden states do that, and they can give different outputs. Zhu et al.'s remedy
is a **complementary variable** `q`, the macro noise, that an edit must leave fixed.

This file applies their definitions (`ConstructiveAbstraction/`) to a transformer
(`LeanInterp.ResidualLM`) and the Wanderings bridge (`Bridges/WanderingsZhu.lean`).

**The model.** The micro structural causal model has state `(h, y)`, a hidden vector and a
logit vector, and noise `n`, a prompt (`microModel`). The hidden vector is the transformer's final
stream vector at the last position of the prompt. The logits are the unembedding of the hidden
vector. So the solution at a prompt is the transformer's run (`solution_microModel`). The
aggregation keeps the probe reading and the logits (`conceptAggregation`). The edit shifts the
probe reading by `δ` (`shiftConcept`).

**The results.**

* `concept_edit_ill_defined`: with no complement, the edit "shift the concept by `δ`" is not
  well-defined, as soon as two hidden-state shifts move the probe equally and the logits
  differently. For every macro model, an implementation has a nonzero Wanderings defect
  (`concept_edit_gap`).
* `concept_edit_wellDefined`: with the complement `q` that records the part of the logits the
  concept does not explain, the edit is well-defined, and every implementation moves the logits by
  `δ • β` (`logits_of_implementation`). The macro model has zero defect (`concept_edit_closes`).
* `exampleProbe_ill_defined`, `exampleProbe_wellDefined`: a two-dimensional instance in which
  both hypotheses hold.

The identification of the edited hidden vector with the state of an SCM, and of the prompt with
its noise, is a modelling choice. The theorems are about that SCM.
-/

noncomputable section

namespace Bridges.LLMZhu

open CategoryTheory ConstructiveAbstraction Bridges.WanderingsZhu LeanInterp

variable {A : Type*} [Fintype A] {H : Type*} [AddCommMonoid H] (m : ResidualLM A H)

/-- The logit vectors. -/
abbrev Logits (A : Type*) := Option A → ℝ

/-- **The final hidden vector** of a prompt: the stream after the last layer, at the last
position. -/
def hidden (prompt : List A) : H :=
  m.stage (m.inputStream prompt) m.depth (ResidualLM.lastPosition prompt)

/-- The logits are the unembedding of the hidden vector. -/
theorem logits_eq_unembed_hidden (prompt : List A) :
    m.logits prompt = m.unembed (hidden m prompt) :=
  rfl

/-- **The micro model.** The state is a hidden vector and a logit vector. The noise is the prompt.
The hidden vector is the transformer's, and the logits are the unembedding of the hidden vector
in the state. -/
def microModel : SCM (H × Logits A) (List A) :=
  ⟨fun x prompt ↦ (hidden m prompt, m.unembed x.1)⟩

/-- **The solution is the run of the transformer.** -/
theorem isSolution_microModel_iff (prompt : List A) (x : H × Logits A) :
    (microModel m).IsSolution prompt x ↔ x = (hidden m prompt, m.logits prompt) := by
  constructor
  · intro h
    have h1 : x.1 = hidden m prompt := congrArg Prod.fst h
    have h2 : x.2 = m.unembed x.1 := congrArg Prod.snd h
    exact Prod.ext h1 (by rw [h2, h1]; rfl)
  · rintro rfl
    rfl

/-- The micro model has a unique solution at every prompt. -/
theorem uniquelySolvable_microModel : (microModel m).UniquelySolvable := fun prompt ↦
  ⟨(hidden m prompt, m.logits prompt), (isSolution_microModel_iff m prompt _).2 rfl,
    fun x hx ↦ (isSolution_microModel_iff m prompt x).1 hx⟩

/-- The solution of the micro model at a prompt is the transformer's hidden vector and logits. -/
theorem solution_microModel (prompt : List A) :
    (microModel m).solution prompt = (hidden m prompt, m.logits prompt) :=
  SCM.eq_solution (uniquelySolvable_microModel m) ((isSolution_microModel_iff m prompt _).2 rfl)
    |>.symm

variable (probe : H →+ ℝ)

/-- **The aggregation**: the probe reading of the hidden vector, and the logits. -/
def conceptAggregation : H × Logits A → ℝ × Logits A := fun x ↦ (probe x.1, x.2)

/-- **The edit "shift the concept by `δ`"**: it moves the probe reading and leaves the logits
slot alone. The macro model decides what the logits do. -/
def shiftConcept (δ : ℝ) : ℝ × Logits A → ℝ × Logits A := fun c ↦ (c.1 + δ, c.2)

/-- **A hidden-state shift** by `d`: the micro intervention that adds `d` to the hidden vector. -/
def shiftHidden (d : H) : H × Logits A → H × Logits A := fun x ↦ (x.1 + d, x.2)

/-- The intervened micro model has a unique solution, and it is the run with `d` added to the
hidden vector. -/
theorem isSolution_shiftHidden_iff (d : H) (prompt : List A) (x : H × Logits A) :
    ((microModel m).intervene (shiftHidden d)).IsSolution prompt x ↔
      x = (hidden m prompt + d, m.unembed (hidden m prompt + d)) := by
  constructor
  · intro h
    have h1 : x.1 = hidden m prompt + d := congrArg Prod.fst h
    have h2 : x.2 = m.unembed x.1 := congrArg Prod.snd h
    exact Prod.ext h1 (by rw [h2, h1])
  · rintro rfl
    rfl

/-- The solution of the model with `d` added to the hidden vector. -/
theorem solution_shiftHidden (d : H) (prompt : List A) :
    ((microModel m).intervene (shiftHidden d)).solution prompt =
      (hidden m prompt + d, m.unembed (hidden m prompt + d)) :=
  (isSolution_shiftHidden_iff m d prompt _).1
    (SCM.solution_isSolution_of_exists ⟨_, (isSolution_shiftHidden_iff m d prompt _).2 rfl⟩)

/-! ### Without a complement the edit is ill-defined -/

/-- **No complement**: the trivial macro noise carries no information. -/
def trivialNoise : H × Logits A → List A → Unit := fun _ _ ↦ ()

/-- A hidden-state shift `d` that moves the probe by `δ` implements the concept edit, when the
macro noise is trivial. -/
theorem isImplementation_shiftHidden_trivial (δ : ℝ) (d : H) (hd : probe d = δ) :
    IsImplementation (microModel m) (conceptAggregation probe) (trivialNoise (A := A) (H := H))
      (shiftConcept δ) (shiftHidden d) where
  solvable prompt :=
    ⟨_, (isSolution_shiftHidden_iff m d prompt _).2 rfl, fun x hx ↦
      (isSolution_shiftHidden_iff m d prompt x).1 hx⟩
  macro_target x := by simp [conceptAggregation, shiftConcept, shiftHidden, hd]
  noise_preservation _ := rfl

/-- **A concept edit with no complement is ill-defined.** If two hidden-state shifts move the probe
by the same `δ` and move the logits differently, the edit "shift the concept by `δ`" is not
well-defined in the sense of Zhu et al.'s Definition 4: two implementations have different macro
effects on the logits. -/
theorem concept_edit_ill_defined (δ : ℝ) (d₁ d₂ : H) (h₁ : probe d₁ = δ)
    (h₂ : probe d₂ = δ) (hne : m.unembed d₁ ≠ m.unembed d₂) :
    ¬ IsWellDefinedIntervention (microModel m) (conceptAggregation probe)
      (trivialNoise (A := A) (H := H)) (shiftConcept δ) := by
  intro hwd
  have h := hwd.effect_unique _ _ (isImplementation_shiftHidden_trivial m probe δ d₁ h₁)
    (isImplementation_shiftHidden_trivial m probe δ d₂ h₂) []
  rw [solution_shiftHidden, solution_shiftHidden] at h
  have h2 : m.unembed (hidden m [] + d₁) = m.unembed (hidden m [] + d₂) := congrArg Prod.snd h
  rw [map_add, map_add] at h2
  exact hne (add_left_cancel h2)

/-- **The gap no macro model closes.** For every macro model, some implementation of the concept
edit has a nonzero defect in the Wanderings sense
(`WanderingsZhu.exists_residual_ne_zero_of_ill_defined`). -/
theorem concept_edit_gap (δ : ℝ) (d₁ d₂ : H) (h₁ : probe d₁ = δ)
    (h₂ : probe d₂ = δ) (hne : m.unembed d₁ ≠ m.unembed d₂)
    (Mbar : SCM (ℝ × Logits A) Unit) :
    ∃ i, IsImplementation (microModel m) (conceptAggregation probe)
        (trivialNoise (A := A) (H := H)) (shiftConcept δ) i ∧
      (zhuArm (microModel m) (conceptAggregation probe) trivialNoise Mbar (shiftConcept δ)
        i).residual macroMetric (𝟭 _) ≠ 0 :=
  exists_residual_ne_zero_of_ill_defined
    ⟨_, isImplementation_shiftHidden_trivial m probe δ d₁ h₁⟩
    (concept_edit_ill_defined m probe δ d₁ d₂ h₁ h₂ hne) Mbar

/-! ### With a complement it is well-defined -/

variable (β : Logits A)

/-- **The complementary variable** of Equation (3). It records the probe reading of the prompt's
hidden vector, and the part of the logits that the concept does not explain: the logits minus the
probe reading times the coefficient `β`. -/
def complementNoise : H × Logits A → List A → ℝ × Logits A := fun x prompt ↦
  (probe (hidden m prompt), fun k ↦ m.unembed x.1 k - probe x.1 * β k)

/-- **The macro model**: the logits are the probe reading times `β` plus the macro noise. -/
def macroModel : SCM (ℝ × Logits A) (ℝ × Logits A) :=
  ⟨fun c nbar ↦ (nbar.1, fun k ↦ c.1 * β k + nbar.2 k)⟩

/-- **Equation (4) holds**: the aggregated mechanism factors through the macro state and the
complement. -/
theorem macroFactorization :
    MacroFactorization (microModel m) (conceptAggregation probe) (complementNoise m probe β)
      (macroModel β) := fun x prompt ↦ by
  refine Prod.ext rfl (funext fun k ↦ ?_)
  simp [microModel, macroModel, conceptAggregation, complementNoise]

omit [Fintype A] in
/-- The intervened macro equation has at most one solution. -/
theorem macroUnique (δ : ℝ) (nbar : ℝ × Logits A) :
    MacroUnique (macroModel β) (shiftConcept δ) nbar := by
  intro x y hx hy
  have hx1 : x.1 = nbar.1 + δ := congrArg Prod.fst hx
  have hy1 : y.1 = nbar.1 + δ := congrArg Prod.fst hy
  have hx2 : x.2 = fun k ↦ x.1 * β k + nbar.2 k := congrArg Prod.snd hx
  have hy2 : y.2 = fun k ↦ y.1 * β k + nbar.2 k := congrArg Prod.snd hy
  exact Prod.ext (hx1.trans hy1.symm) (by rw [hx2, hy2, hx1, hy1])

/-- A hidden-state shift whose logits move by `δ • β` implements the concept edit, when the
macro noise is the complement. -/
theorem isImplementation_shiftHidden_complement (δ : ℝ) (d : H) (hd : probe d = δ)
    (hdβ : m.unembed d = fun k ↦ δ * β k) :
    IsImplementation (microModel m) (conceptAggregation probe) (complementNoise m probe β)
      (shiftConcept δ) (shiftHidden d) where
  solvable prompt :=
    ⟨_, (isSolution_shiftHidden_iff m d prompt _).2 rfl, fun x hx ↦
      (isSolution_shiftHidden_iff m d prompt x).1 hx⟩
  macro_target x := by simp [conceptAggregation, shiftConcept, shiftHidden, hd]
  noise_preservation prompt := by
    rw [solution_shiftHidden, solution_microModel]
    refine Prod.ext rfl (funext fun k ↦ ?_)
    have hk : m.unembed d k = δ * β k := congrFun hdβ k
    simp only [complementNoise, map_add, Pi.add_apply, hk, hd]
    ring

/-- **A concept edit with the complement is well-defined** (Definition 4), provided the macro
coefficient is realizable: some hidden-state shift moves the probe by `δ` and the logits by
`δ • β`. -/
theorem concept_edit_wellDefined (δ : ℝ) (d : H) (hd : probe d = δ)
    (hdβ : m.unembed d = fun k ↦ δ * β k) :
    IsWellDefinedIntervention (microModel m) (conceptAggregation probe)
      (complementNoise m probe β) (shiftConcept δ) :=
  isWellDefinedIntervention_of_factorization (macroFactorization m probe β)
    ⟨_, isImplementation_shiftHidden_complement m probe β δ d hd hdβ⟩ (macroUnique β δ)

/-- **Every implementation moves the logits by `δ • β`.** Whatever hidden-state edit implements
the concept edit and keeps the complement fixed, the probe reads `δ` more and the logits are the
original logits plus `δ • β`. -/
theorem logits_of_implementation (δ : ℝ) {i : H × Logits A → H × Logits A}
    (hi : IsImplementation (microModel m) (conceptAggregation probe) (complementNoise m probe β)
      (shiftConcept δ) i) (prompt : List A) :
    conceptAggregation probe (((microModel m).intervene i).solution prompt) =
      (probe (hidden m prompt) + δ, fun k ↦ m.logits prompt k + δ * β k) := by
  rw [macroEffect_eq_macroSolution (macroFactorization m probe β) hi prompt (macroUnique β δ _)]
  have hsol : (SCM.intervene (macroModel β) (shiftConcept δ)).IsSolution
      (complementNoise m probe β ((microModel m).solution prompt) prompt)
      (probe (hidden m prompt) + δ, fun k ↦ m.logits prompt k + δ * β k) := by
    refine Prod.ext rfl (funext fun k ↦ ?_)
    simp only [SCM.intervene, solution_microModel, complementNoise, macroModel, shiftConcept,
      logits_eq_unembed_hidden]
    ring
  exact ((SCM.eq_solution_of_subsingleton (macroUnique β δ _) hsol)).symm

/-- **The macro model has zero defect on the implementation** (Wanderings Equation 6.20). -/
theorem concept_edit_closes (δ : ℝ) {i : H × Logits A → H × Logits A}
    (hi : IsImplementation (microModel m) (conceptAggregation probe) (complementNoise m probe β)
      (shiftConcept δ) i) :
    (zhuArm (microModel m) (conceptAggregation probe) (complementNoise m probe β)
      (macroModel β) (shiftConcept δ) i).residual fullMetric (𝟭 _) = 0 :=
  zhuArm_residual_eq_zero_of_factorization (macroFactorization m probe β) hi
    (fun _ ↦ macroUnique β δ _)

/-! ### A concrete instance

The hidden state is a point `(a, b)` of the plane. The token scores `a` and the end symbol scores
`b`. The concept reads the sum `a + b`. Shifting the hidden state by `(1, 0)` and by `(0, 1)` both
move the concept by `1`, and they move the token score differently. -/

section Example

/-- A model with no layers and a two-dimensional hidden state. -/
def planeModel : ResidualLM Unit (ℝ × ℝ) where
  depth := 0
  bos := 0
  embed := fun _ ↦ 0
  layer := fun k ↦ k.elim0
  unembed :=
    { toFun := fun h c ↦ c.elim h.2 fun _ ↦ h.1
      map_zero' := by funext c; cases c <;> rfl
      map_add' := fun _ _ ↦ by funext c; cases c <;> rfl }

/-- The concept probe `a + b`. -/
def planeProbe : ℝ × ℝ →+ ℝ := AddMonoidHom.fst ℝ ℝ + AddMonoidHom.snd ℝ ℝ

/-- **Sanity instance: the edit is ill-defined without a complement.** The shifts `(1, 0)` and
`(0, 1)` both raise the concept by `1` and give the token different scores. -/
theorem planeModel_ill_defined :
    ¬ IsWellDefinedIntervention (microModel planeModel) (conceptAggregation planeProbe)
      (trivialNoise (A := Unit) (H := ℝ × ℝ)) (shiftConcept 1) :=
  concept_edit_ill_defined planeModel planeProbe 1 (1, 0) (0, 1) (by simp [planeProbe])
    (by simp [planeProbe]) fun h ↦ by
      have := congrFun h (some ())
      simp [planeModel] at this

/-- **Sanity instance: the edit is well-defined with the complement** for the macro coefficient
`β = 1/2`. The shift `(1/2, 1/2)` realizes it. -/
theorem planeModel_wellDefined :
    IsWellDefinedIntervention (microModel planeModel) (conceptAggregation planeProbe)
      (complementNoise planeModel planeProbe fun _ ↦ 1 / 2) (shiftConcept 1) :=
  concept_edit_wellDefined planeModel planeProbe _ 1 (1 / 2, 1 / 2) (by simp [planeProbe]; norm_num)
    (by funext c; cases c <;> simp [planeModel])

end Example

end Bridges.LLMZhu
