import LeanInterp.CausalAbstraction.ExactTransformation

/-!
# Bijective translations (Geiger et al., Section 2.3.1)

A **bijective translation** views one causal model in a new coordinate system. We have a
bijection `τ` between total settings of the old signature and total settings of a new signature.
The translated model `τ(M)` computes in the new coordinates by going back to the old ones,
running the old mechanisms, and coming forward again (Definition 28):

  `F*(v*) = τ(F(τ⁻¹(v*)))`.

Nothing is lost: `τ(M)` is a lossless re-description of `M`. Its variables need not be the old
variables. For example, `τ` can rotate a vector of neurons so that each new variable is a direction
in activation space (Example 3, Section 3.6).

Hard interventions on the new variables pull back to interventionals on the old model (Remark 29):
translate the old step forward, overwrite the targeted new variables, and translate back. These
interventionals form an intervention algebra isomorphic to the hard interventions on the new
signature. Theorem 30 says that the translation is an exact transformation for them.

## Main declarations

* `CausalModel.ofStep`: a model given by a single update map `Val_V → Val_V`.
* `CausalModel.translate`: Definition 28.
* `CausalModel.solutions_translate`: `τ(M)` has exactly the translated solutions of `M`.
* `translatedHard`: Remark 29, the interventional on `M` behind a hard intervention on `τ(M)`.
* `translatedHard_mul`, `translatedHard_injective`: Remark 29, the algebra is that of hard
  interventions.
* `solutions_translatedHard`: Theorem 30, the commuting diagram.
* `translate_isExactTransformation`: Theorem 30 with every condition of Definition 25.
-/

namespace CausalAbstraction

universe u v u' v'

variable {V : Type u} {Val : V → Type v} {V' : Type u'} {Val' : V' → Type v'}

namespace CausalModel

/-- The model whose mechanisms read off the components of a single update map `f`. -/
def ofStep (f : TotalSetting Val → TotalSetting Val) : CausalModel Val := ⟨fun X v ↦ f v X⟩

/-- The update map of `ofStep f` is `f`. -/
@[simp] theorem step_ofStep (f : TotalSetting Val → TotalSetting Val) : (ofStep f).step = f :=
  rfl

/-- A solution of `ofStep f` is a fixed point of `f`. -/
theorem mem_solutions_ofStep (f : TotalSetting Val → TotalSetting Val) (v : TotalSetting Val) :
    v ∈ (ofStep f).solutions ↔ f v = v :=
  mem_solutions_iff_step _

/-- Under a hard intervention, one update step is the old step followed by overwriting the
fixed variables. -/
theorem step_intervene_hard (M : CausalModel Val) (i : PartialSetting Val) (v : TotalSetting Val) :
    (M.intervene (hard i)).step v = i.overwrite (M.step v) := by
  funext X
  simp only [step, intervene_mech, PartialSetting.overwrite]
  cases h : i X with
  | none => rw [hard_apply_of_none h]; rfl
  | some x => rw [hard_apply_of_some h]; rfl

/-- **Definition 28 (bijective translation).** The model `τ(M)` on the new signature. Its update
map goes back through `τ⁻¹`, applies the mechanisms of `M`, and comes forward through `τ`. -/
def translate (τ : TotalSetting Val ≃ TotalSetting Val') (M : CausalModel Val) :
    CausalModel Val' :=
  ofStep fun v' ↦ τ (M.step (τ.symm v'))

/-- The solutions of `τ(M)` are exactly the translations of the solutions of `M`. -/
theorem solutions_translate (τ : TotalSetting Val ≃ TotalSetting Val') (M : CausalModel Val) :
    (M.translate τ).solutions = τ '' M.solutions := by
  ext v'
  rw [Equiv.image_eq_preimage_symm, Set.mem_preimage, mem_solutions_iff_step,
    mem_solutions_iff_step, translate, step_ofStep, ← Equiv.apply_eq_iff_eq τ.symm,
    Equiv.symm_apply_apply]

end CausalModel

/-! ## Remark 29: the interventionals behind hard interventions on `τ(M)` -/

/-- The mechanisms read off an update map. -/
def mechanismsOfStep (f : TotalSetting Val → TotalSetting Val) : Mechanisms Val :=
  fun X v ↦ f v X

/-- The update map of a family of mechanisms. -/
def stepOfMechanisms (F : Mechanisms Val) (v : TotalSetting Val) : TotalSetting Val :=
  fun X ↦ F X v

/-- **Remark 29.** The interventional on the old model that corresponds to the hard intervention
`i'` on the new model. It takes the old mechanisms `F`, translates their output to the new
coordinates, overwrites the variables fixed by `i'`, and translates back:

  `I⟨F⟩ = v ↦ τ⁻¹ (Proj_{V* \ I*}(τ(F(v))) ∪ i')`. -/
def translatedHard (τ : TotalSetting Val ≃ TotalSetting Val') (i' : PartialSetting Val') :
    Interventional Val :=
  ⟨fun F ↦ mechanismsOfStep fun v ↦ τ.symm (i'.overwrite (τ (stepOfMechanisms F v)))⟩

/-- Remark 29 on update maps: the translated hard intervention updates by translating, overwriting,
and translating back. -/
theorem step_intervene_translatedHard (τ : TotalSetting Val ≃ TotalSetting Val')
    (M : CausalModel Val) (i' : PartialSetting Val') (v : TotalSetting Val) :
    (M.intervene (translatedHard τ i')).step v = τ.symm (i'.overwrite (τ (M.step v))) :=
  rfl

/-- **Remark 29.** Composing translated hard interventions is translating the composition. -/
theorem translatedHard_mul (τ : TotalSetting Val ≃ TotalSetting Val') (i j : PartialSetting Val') :
    translatedHard τ i * translatedHard τ j = translatedHard τ (i * j) := by
  ext F X v
  change τ.symm (j.overwrite (τ (τ.symm (i.overwrite (τ (stepOfMechanisms F v)))))) X =
    τ.symm ((i * j).overwrite (τ (stepOfMechanisms F v))) X
  rw [Equiv.apply_symm_apply, PartialSetting.overwrite_mul]

/-- Remark 29: the empty hard intervention on the new signature translates to the identity
interventional. -/
theorem translatedHard_one (τ : TotalSetting Val ≃ TotalSetting Val') :
    translatedHard τ 1 = 1 := by
  ext F X v
  change τ.symm ((PartialSetting.empty).overwrite (τ (stepOfMechanisms F v))) X = F X v
  rw [PartialSetting.overwrite_empty, Equiv.symm_apply_apply]
  rfl

/-- Remark 29 as a monoid map from hard-intervention syntax on the new signature. -/
def translatedHardHom (τ : TotalSetting Val ≃ TotalSetting Val') :
    PartialSetting Val' →* Interventional Val where
  toFun := translatedHard τ
  map_one' := translatedHard_one τ
  map_mul' i j := (translatedHard_mul τ i j).symm

/-- When every variable has two values, a partial setting is determined by how it overwrites
total settings. -/
theorem PartialSetting.overwrite_injective [∀ X, Nontrivial (Val X)] :
    Function.Injective (PartialSetting.overwrite : PartialSetting Val → _) := by
  intro i j h
  funext X
  have key : ∀ v, i.overwrite v X = j.overwrite v X := fun v ↦ by rw [h]
  have hne : ∀ x : Val X, ∃ v : TotalSetting Val, v X ≠ x := by
    intro x
    obtain ⟨y, hy⟩ := exists_ne x
    classical
    exact ⟨fun Y ↦ if h : Y = X then h ▸ y else Classical.arbitrary _, by simpa using hy⟩
  simp only [PartialSetting.overwrite] at key
  cases hi : i X with
  | none =>
    cases hj : j X with
    | none => rfl
    | some y =>
      obtain ⟨v, hv⟩ := hne y
      have := key v; rw [hi, hj] at this; exact absurd this hv
  | some x =>
    cases hj : j X with
    | none =>
      obtain ⟨v, hv⟩ := hne x
      have := key v; rw [hi, hj] at this; exact absurd this.symm hv
    | some y =>
      have := key (fun _ ↦ Classical.arbitrary _)
      rw [hi, hj, Option.getD_some, Option.getD_some] at this
      rw [this]

/-- **Remark 29.** Different hard interventions on the new signature give different
interventionals on the old model, as long as every new variable has two values. -/
theorem translatedHard_injective [∀ X, Nonempty (Val X)] [∀ X, Nontrivial (Val' X)]
    (τ : TotalSetting Val ≃ TotalSetting Val') : Function.Injective (translatedHard τ) := by
  intro i j h
  apply PartialSetting.overwrite_injective
  funext w
  have h' : τ.symm (i.overwrite (τ (τ.symm w))) = τ.symm (j.overwrite (τ (τ.symm w))) := by
    funext X
    exact congrArg (fun I : Interventional Val ↦
      I.apply (mechanismsOfStep fun _ ↦ τ.symm w) X (Classical.arbitrary (TotalSetting Val))) h
  rwa [τ.symm.injective.eq_iff, τ.apply_symm_apply] at h'

/-! ## Theorem 30 -/

/-- **Theorem 30 (the commuting diagram).** For every hard intervention `i'` on the new signature,
the translated solutions of `M` under the corresponding interventional are exactly the solutions
of `τ(M)` under `i'`. -/
theorem solutions_translatedHard (τ : TotalSetting Val ≃ TotalSetting Val') (M : CausalModel Val)
    (i' : PartialSetting Val') :
    τ '' (M.intervene (translatedHard τ i')).solutions =
      ((M.translate τ).intervene (hard i')).solutions := by
  ext v'
  rw [Equiv.image_eq_preimage_symm, Set.mem_preimage, CausalModel.mem_solutions_iff_step,
    CausalModel.mem_solutions_iff_step, step_intervene_translatedHard,
    CausalModel.step_intervene_hard, CausalModel.translate, CausalModel.step_ofStep,
    τ.symm.injective.eq_iff]

/-- Theorem 30 in the form of Equation (3), with `τ` viewed as a (total) partial map. -/
theorem solutionsCorrespond_translatedHard (τ : TotalSetting Val ≃ TotalSetting Val')
    (M : CausalModel Val) (i' : PartialSetting Val') :
    SolutionsCorrespond (fun v ↦ some (τ v)) M (translatedHard τ i') (M.translate τ) (hard i') := by
  unfold SolutionsCorrespond
  rw [← solutions_translatedHard, ← Set.image_comp]
  rfl

/-! ### Theorem 30 with every condition of Definition 25 -/

section Full

variable {W : Type u} {ValW : W → Type u} {W' : Type u} {ValW' : W' → Type u}

/-- The range of an injective monoid map out of `Φ` is an intervention algebra. -/
theorem isInterventionAlgebra_mrange (f : HardIntervention ValW' →* Interventional ValW)
    (hf : Function.Injective f) :
    IsInterventionAlgebra (MonoidHom.mrange f).toSubsemigroup := by
  refine ⟨W', ValW', ⟨?_⟩⟩
  have e := MulEquiv.ofBijective f.mrangeRestrict ⟨fun a b h ↦ hf (congrArg Subtype.val h),
    MonoidHom.mrangeRestrict_surjective f⟩
  exact e.trans
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- The functional hard interventions `Φ*` on a signature, as a set of interventionals. -/
def hardAlgebra (ValW : W → Type u) : Subsemigroup (Interventional ValW) :=
  (MonoidHom.mrange
    (hardHom.comp (PartialSetting.finiteSupport (Val := ValW)).subtype)).toSubsemigroup

/-- The set `Ψ` of Remark 29: interventionals on `M` that come from finite hard interventions on
the new signature. -/
def translatedAlgebra (τ : TotalSetting ValW ≃ TotalSetting ValW') :
    Subsemigroup (Interventional ValW) :=
  (MonoidHom.mrange ((translatedHardHom τ).comp
    (PartialSetting.finiteSupport (Val := ValW')).subtype)).toSubsemigroup

/-- The map `ω` of Remark 29: the interventional behind `i'` goes to the hard intervention `i'`. -/
noncomputable def translationMap (τ : TotalSetting ValW ≃ TotalSetting ValW') :
    Interventional ValW → Option (Interventional ValW') :=
  syntaxMap {i : PartialSetting ValW' | i.support.Finite} (translatedHard τ) hard

/-- **Theorem 30 (bijective translations are exact transformations).** With `Ψ`, `Φ*` and `ω` as
in Remark 29, the bijective translation `τ(M)` is an exact transformation of `M` in the full sense
of Definition 25. We assume that every value set is nonempty and every new variable has two
values, so that the syntax of interventions matches their effect. -/
theorem translate_isExactTransformation [∀ X, Nonempty (ValW X)] [∀ X, Nontrivial (ValW' X)]
    (τ : TotalSetting ValW ≃ TotalSetting ValW') (M : CausalModel ValW) :
    IsExactTransformation M (M.translate τ) (translatedAlgebra τ) (hardAlgebra ValW')
      (fun v ↦ some (τ v)) (translationMap τ) where
  source_algebra := isInterventionAlgebra_mrange _
    (fun a b h ↦ Subtype.ext (translatedHard_injective τ h))
  target_algebra := isInterventionAlgebra_mrange _
    (fun a b h ↦ Subtype.ext (hard_injective h))
  maps_into I I' h := by
    obtain ⟨s, hs, rfl, rfl⟩ := syntaxMap_eq_some h
    exact ⟨Submonoid.mem_toSubsemigroup.2 (MonoidHom.mem_mrange.2 ⟨⟨s, hs⟩, rfl⟩),
      Submonoid.mem_toSubsemigroup.2 (MonoidHom.mem_mrange.2 ⟨⟨s, hs⟩, rfl⟩)⟩
  τ_surjective v' := ⟨τ.symm v', by simp⟩
  ω_surjective I' hI' := by
    obtain ⟨⟨s, hs⟩, rfl⟩ := MonoidHom.mem_mrange.1 (Submonoid.mem_toSubsemigroup.1 hI')
    exact ⟨_, syntaxMap_realize (translatedHard_injective τ).injOn hs⟩
  ω_monotone I J I' J' hI hJ hle := by
    obtain ⟨s, -, rfl, rfl⟩ := syntaxMap_eq_some hI
    obtain ⟨t, -, rfl, rfl⟩ := syntaxMap_eq_some hJ
    unfold InterventionLE at *
    rw [translatedHard_mul] at hle
    rw [hard_mul, translatedHard_injective τ hle]
  commutes := by
    rw [translationMap, commutes_syntaxMap_iff (translatedHard_injective τ).injOn]
    intro s _
    exact solutionsCorrespond_translatedHard τ M s

end Full

end CausalAbstraction
