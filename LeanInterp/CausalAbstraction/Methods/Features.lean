import LeanInterp.CausalAbstraction.BijectiveTranslation

/-!
# Modular features as bijective translations (Geiger et al., Sections 3.1 and 3.6)

Individual neurons are often polysemantic, so the units of analysis may instead be directions,
subspaces or nonlinear features of the activations. The paper proposes one definition that covers
all of these.

**Modular features** are the variables of an intervention algebra that is reached through a
bijective translation (Section 3.1). We define `IsModularFeatures Ψ`: the set `Ψ` of interventionals
is the set `Ψ` of Remark 29 for some bijective translation `τ`. We prove that modular features
always form an intervention algebra (`IsModularFeatures.isInterventionAlgebra`) and that the
neurons themselves are modular features (`isModularFeatures_neurons`).

Section 3.6 reads several feature-learning methods as bijective translations that act on one block
of neurons and leave the rest alone (`blockTranslation`).
* **PCA**, **probes** and **Distributed Alignment Search** all rotate the block by an orthogonal
  matrix (`rotation`, `rotationTranslation`). Every such translation is an exact transformation
  (`rotationTranslation_isExactTransformation`).
* A **sparse autoencoder** that reconstructs perfectly gives a bijection only onto the range of its
  encoder (`saeTranslation`). With a linear decoder and more features than neurons, the encoder
  can never be onto the feature space (`sae_encoder_not_surjective`). So an SAE does not give a
  bijective translation onto its whole feature space. The paper says that a perfectly
  reconstructing SAE is a bijective translation with the decoder as inverse; this is false for a
  linear decoder with `k > n`.
-/

namespace CausalAbstraction

universe u

/-! ## Modular features (Section 3.1) -/

section Modular

variable {W : Type u} {ValW : W → Type u}

/-- **Modular features** (Section 3.1). A set `Ψ` of interventionals on the signature `ValW`
consists of modular features when some bijective translation `τ` onto a new signature `ValW'` makes
`Ψ` exactly the hard interventions on the new variables, pulled back along `τ` (Remark 29). We ask
that every new variable has two values, so that distinct interventions have distinct effects. -/
def IsModularFeatures (Ψ : Subsemigroup (Interventional ValW)) : Prop :=
  ∃ (W' : Type u) (ValW' : W' → Type u) (_ : ∀ X, Nontrivial (ValW' X))
    (τ : TotalSetting ValW ≃ TotalSetting ValW'), Ψ = translatedAlgebra τ

/-- **Modular features form an intervention algebra.** Their interventions commute on distinct
features and later ones overwrite earlier ones on the same feature. -/
theorem IsModularFeatures.isInterventionAlgebra [∀ X, Nonempty (ValW X)]
    {Ψ : Subsemigroup (Interventional ValW)} (h : IsModularFeatures Ψ) :
    IsInterventionAlgebra Ψ := by
  obtain ⟨W', ValW', _, τ, rfl⟩ := h
  exact isInterventionAlgebra_mrange _ (fun a b hab ↦ Subtype.ext (translatedHard_injective τ hab))

/-- The identity translation reaches exactly the hard interventions on neurons. -/
theorem translatedAlgebra_refl : translatedAlgebra (Equiv.refl (TotalSetting ValW)) =
    hardAlgebra ValW := by
  have : translatedHard (Equiv.refl (TotalSetting ValW)) = hard := by
    funext i
    ext F X v
    change (i.overwrite (stepOfMechanisms F v)) X = (i X).elim (F X) (fun x _ ↦ x) v
    rcases h : i X with _ | x <;> simp [PartialSetting.overwrite, h, stepOfMechanisms]
  unfold translatedAlgebra hardAlgebra
  congr 2
  ext i
  simp [translatedHardHom, hardHom, this]

/-- **The neurons are modular features** when every neuron has two values. -/
theorem isModularFeatures_neurons [∀ X, Nontrivial (ValW X)] :
    IsModularFeatures (hardAlgebra ValW) :=
  ⟨W, ValW, inferInstance, Equiv.refl _, translatedAlgebra_refl.symm⟩

end Modular

/-! ## Translations that act on one block of neurons (Section 3.6) -/

section Block

variable {R : Type u} {ValR : R → Type u} {B B' : Type u} {β β' : Type u}

/-- The signature of a model whose variables are the **rest** `R` and a **block** `B` of neurons
that all take values in `β`. -/
abbrev BlockVal (ValR : R → Type u) (B : Type u) (β : Type u) : R ⊕ B → Type u :=
  Sum.elim ValR fun _ ↦ β

/-- The values of the block of neurons in a total setting. -/
def blockPart (v : TotalSetting (BlockVal ValR B β)) : B → β := fun b ↦ v (.inr b)

/-- **Block translation** (Section 3.6): `τ(v) = Proj_{V \ H}(v) ∪ e(Proj_H(v))`. The rest is left
alone and the block of neurons is translated into a block of features by the bijection `e`. -/
def blockTranslation (e : (B → β) ≃ (B' → β')) :
    TotalSetting (BlockVal ValR B β) ≃ TotalSetting (BlockVal ValR B' β') where
  toFun v := fun
    | .inl r => v (.inl r)
    | .inr b' => e (blockPart v) b'
  invFun w := fun
    | .inl r => w (.inl r)
    | .inr b => e.symm (blockPart w) b
  left_inv v := by
    funext X
    cases X with
    | inl r => rfl
    | inr b =>
      change e.symm (e (blockPart v)) b = v (.inr b)
      rw [e.symm_apply_apply]
      rfl
  right_inv w := by
    funext X
    cases X with
    | inl r => rfl
    | inr b' =>
      change e (e.symm (blockPart w)) b' = w (.inr b')
      rw [e.apply_symm_apply]
      rfl

/-- A block translation leaves the rest of the variables alone. -/
@[simp] theorem blockTranslation_inl (e : (B → β) ≃ (B' → β'))
    (v : TotalSetting (BlockVal ValR B β)) (r : R) :
    blockTranslation e v (.inl r) = v (.inl r) := rfl

/-- A block translation applies `e` to the block of neurons. -/
@[simp] theorem blockTranslation_inr (e : (B → β) ≃ (B' → β'))
    (v : TotalSetting (BlockVal ValR B β)) (b' : B') :
    blockTranslation e v (.inr b') = e (blockPart v) b' := rfl

/-- Every block translation is an exact transformation (Theorem 30), as soon as every new
variable has two values. -/
theorem blockTranslation_isExactTransformation [∀ X, Nonempty (BlockVal ValR B β X)]
    [∀ X, Nontrivial (BlockVal ValR B' β' X)] (e : (B → β) ≃ (B' → β'))
    (M : CausalModel (BlockVal ValR B β)) :
    IsExactTransformation M (M.translate (blockTranslation e))
      (translatedAlgebra (blockTranslation e)) (hardAlgebra (BlockVal ValR B' β'))
      (fun v ↦ some (blockTranslation e v))
      (translationMap (blockTranslation e)) :=
  translate_isExactTransformation _ M

/-- The features reached by a block translation are modular features. -/
theorem blockTranslation_isModularFeatures [∀ X, Nontrivial (BlockVal ValR B' β' X)]
    (e : (B → β) ≃ (B' → β')) :
    IsModularFeatures (translatedAlgebra (blockTranslation (ValR := ValR) e)) :=
  ⟨R ⊕ B', BlockVal ValR B' β', inferInstance, _, rfl⟩

end Block

/-! ## Rotations: PCA, probes and Distributed Alignment Search -/

section Rotation

variable {n : ℕ}

/-- The rotation `y ↦ Qᵀ y` of an orthogonal matrix `Q`, as a bijection with inverse `y ↦ Q y`. -/
def rotation (Q : Matrix.orthogonalGroup (Fin n) ℝ) : (Fin n → ℝ) ≃ (Fin n → ℝ) where
  toFun y := Q.val.transpose.mulVec y
  invFun y := Q.val.mulVec y
  left_inv y := by
    simp only [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).1 Q.property,
      Matrix.one_mulVec]
  right_inv y := by
    simp only [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).1 Q.property,
      Matrix.one_mulVec]

variable {R : Type} {ValR : R → Type}

/-- **Rotation translation** (Section 3.6): `τ(v) = Proj_{V \ H}(v) ∪ Qᵀ Proj_H(v)` for an
orthogonal matrix `Q`. The three methods of Section 3.6 differ only in how they choose `Q`.
* **PCA**: the rows of `Q` are the principal components of the activations of `H`.
* **Probe**: the first rows span the row space of the probe weights and the rest span its null
  space.
* **Distributed Alignment Search**: `Q` is learned so that distributed interchange interventions
  on the new coordinates match a high-level model. -/
def rotationTranslation (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    TotalSetting (BlockVal ValR (Fin n) ℝ) ≃ TotalSetting (BlockVal ValR (Fin n) ℝ) :=
  blockTranslation (rotation Q)

/-- With real neurons, every variable of the block signature has two values. -/
instance blockVal_real_nontrivial [∀ r, Nontrivial (ValR r)] (X : R ⊕ Fin n) :
    Nontrivial (BlockVal ValR (Fin n) ℝ X) := by
  cases X <;> simp only [BlockVal, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- With real neurons, every variable of the block signature has a value. -/
instance blockVal_real_nonempty [∀ r, Nonempty (ValR r)] (X : R ⊕ Fin n) :
    Nonempty (BlockVal ValR (Fin n) ℝ X) := by
  cases X <;> simp only [BlockVal, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- **PCA, probes and DAS give exact transformations.** Rotating a block of real neurons is a
bijective translation, so the rotated model is an exact transformation of the original one, and
the rotated coordinates are modular features. -/
theorem rotationTranslation_isExactTransformation [∀ r, Nontrivial (ValR r)]
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (M : CausalModel (BlockVal ValR (Fin n) ℝ)) :
    IsExactTransformation M (M.translate (rotationTranslation Q))
      (translatedAlgebra (rotationTranslation Q)) (hardAlgebra (BlockVal ValR (Fin n) ℝ))
      (fun v ↦ some (rotationTranslation Q v)) (translationMap (rotationTranslation Q)) :=
  translate_isExactTransformation _ M

end Rotation

/-! ## Sparse autoencoders -/

section SAE

variable {n k : ℕ}

/-- **A perfect sparse autoencoder** (Section 3.6.1). If the decoder undoes the encoder, the
encoder is a bijection from activations onto its range. -/
noncomputable def saeTranslation (enc : (Fin n → ℝ) → (Fin k → ℝ))
    (dec : (Fin k → ℝ) → (Fin n → ℝ)) (h : ∀ y, dec (enc y) = y) : (Fin n → ℝ) ≃ Set.range enc :=
  Equiv.ofInjective enc (Function.LeftInverse.injective h)

/-- **An SAE feature space is too large for a bijection.** With a linear decoder that undoes the
encoder and more features `k` than neurons `n`, the encoder cannot reach every point of the
feature space. So a sparse autoencoder is a bijective translation only onto the range of its
encoder, never onto all of `ℝᵏ`. -/
theorem sae_encoder_not_surjective (enc : (Fin n → ℝ) → (Fin k → ℝ))
    (dec : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (h : ∀ y, dec (enc y) = y) (hnk : n < k) :
    ¬ Function.Surjective enc := by
  intro hs
  have hinj : Function.Injective dec := by
    intro a b hab
    obtain ⟨x, rfl⟩ := hs a
    obtain ⟨y, rfl⟩ := hs b
    rw [h, h] at hab
    rw [hab]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at this
  omega

end SAE

end CausalAbstraction
