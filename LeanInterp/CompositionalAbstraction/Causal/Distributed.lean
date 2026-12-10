import LeanInterp.CompositionalAbstraction.Causal.ExactTransformation
import LeanInterp.CausalAbstraction.BijectiveTranslation

/-!
# Model induction and distributed abstraction (Lorenz and Tull, Section 5.5.1)

Constructive abstraction is local: each high-level variable reads a disjoint block of low-level
variables. Distributed abstractions first re-describe the low-level model through an isomorphism
`ρ` of its whole state space, for example a rotation of a vector of neurons, and only then
abstract.

* The **parallel mechanism channel** `F_M` (Definition 39) updates every non-input variable by its
  mechanism and leaves every input alone.
* **Lemma 40**: a total setting is the run of the model on its own inputs exactly when it is a
  fixed point of `F_M`.
* **Model induction** (Definition 42): given an isomorphism `ρ` of total settings that splits as
  `ρ_in ⊗ ρ_in⊥` (Equation (41)), the channel `ρ ∘ F_M ∘ ρ⁻¹` defines a new model `ρ(M)`
  (Equation (40)).
* **Proposition 43**: `ρ_in⊥ ∘ M⃗ = ρ(M)⃗ ∘ ρ_in`, so induction is a bijective upward
  abstraction (an exact transformation) for any family of intervened models.

## Bridge to Geiger et al.

The induced model is, by definition, Geiger et al.'s **bijective translation** (their
Definition 28, `CausalModel.translate`) of the model whose update map is `F_M`
(`OpenModel.induce_model_eq`). Their `solutions_translate` then describes its solutions
(`OpenModel.induce_solutions`).

## The deterministic setting

We work in the category of functions, so "deterministic isomorphism" means a bijection, given as
an `Equiv`. The paper's converse half of Definition 39, which recovers minimal parent sets from a
channel, is not needed: a Geiger causal model is just a family of mechanisms, and its update map
is the channel. Acyclicity of `F_{ρ(M)}` becomes the assumption that the induced model is
recursive, where, as in the paper, the new inputs carry no mechanism.

## Main declarations

* `OpenModel.parallel`, `OpenModel.parallelModel`: Definition 39.
* `OpenModel.run_eq_self_iff`, `OpenModel.ioChannel_eq_iff`: Lemma 40.
* `SplitIso`, `OpenModel.Respects`, `OpenModel.induce`: Definition 42 and Equation (41).
* `OpenModel.induce_parallel`: the induced channel leaves the new inputs alone, a consequence of
  Equation (41).
* `OpenModel.induce_ioChannel`, `inductionTransformation`: Proposition 43.
* `OpenModel.induce_parallelModel_eq`, `OpenModel.induce_solutions`: the bridge to Geiger et al.
-/

namespace CompositionalAbstraction.Causal

open CategoryTheory CausalAbstraction OpenModel

universe u

/-! ## Definition 39 and Lemma 40 -/

namespace OpenModel

variable {V : Type u} {Val : V → Type u} (M : OpenModel Val)

open Classical in
/-- **Definition 39 (parallel mechanism channel)** `F_M : V → V`. It applies the mechanism of every
non-input variable (Equation (36)) and the identity on every input variable (Equation (37)). -/
noncomputable def parallel (v : TotalSetting Val) : TotalSetting Val :=
  fun X ↦ if X ∈ M.inputs then v X else M.model.mech X v

/-- The causal model, in the sense of Geiger et al., whose update map is `F_M`. -/
noncomputable def parallelModel : CausalModel Val := CausalModel.ofStep M.parallel

/-- A total setting solves the model with its own inputs fixed exactly when `F_M` fixes it. -/
theorem mem_solutions_fix_iff {A : Set V} (hA : M.inputs = A) (v : TotalSetting Val) :
    v ∈ (M.model.intervene (hard (fix A (TotalSetting.toSetting A v)))).solutions ↔
      M.parallel v = v := by
  subst hA
  rw [mem_solutions_hard]
  constructor
  · rintro ⟨-, h⟩
    funext X
    by_cases hX : X ∈ M.inputs
    · simp [parallel, hX]
    · simp only [parallel, hX, ↓reduceIte]
      exact (h X (fix_of_not_mem _ hX)).symm
  · intro h
    refine ⟨fun X x hx ↦ ?_, fun X hX ↦ ?_⟩
    · by_cases hXA : X ∈ M.inputs
      · rw [fix_of_mem _ hXA] at hx
        exact (Option.some_injective _ hx).symm.trans rfl |>.symm
      · rw [fix_of_not_mem _ hXA] at hx
        cases hx
    · have hXA : X ∉ M.inputs := fun hXA ↦ by rw [fix_of_mem _ hXA] at hX; cases hX
      have := congrFun h X
      simp only [parallel, hXA, ↓reduceIte] at this
      exact this.symm

variable [∀ X, Nonempty (Val X)]

/-- **Lemma 40, run form.** A total setting `v` is the run of the model on the inputs of `v`
exactly when `v` is a fixed point of the parallel mechanism channel: `F_M ∘ v = v`. -/
theorem run_eq_self_iff {A : Set V} (hA : M.inputs = A) (v : TotalSetting Val) :
    M.run (fix A (TotalSetting.toSetting A v)) = v ↔ M.parallel v = v := by
  rw [← M.mem_solutions_fix_iff hA]
  constructor
  · intro h
    rw [← h]
    conv_lhs => rw [h]
    exact M.run_mem_solutions _
  · exact M.run_eq_of_mem

/-- **Lemma 40.** For a sharp state `v = (i, o)` of `V_in ⊗ V_in⊥`, the input-output channel sends
`i` to `o` exactly when `v` is a fixed point of `F_M`. -/
theorem ioChannel_eq_iff {A : Set V} (hA : M.inputs = A) (v : TotalSetting Val) :
    M.ioChannel A Aᶜ (TotalSetting.toSetting A v) = TotalSetting.toSetting Aᶜ v ↔
      M.parallel v = v := by
  rw [← M.run_eq_self_iff hA]
  constructor
  · intro h
    funext X
    by_cases hX : X ∈ A
    · exact M.run_eq_of_fix (fix_of_mem _ hX)
    · exact congrFun h ⟨X, hX⟩
  · intro h
    funext X
    exact congrFun h X

end OpenModel

/-! ## Definition 42: model induction -/

variable {V V' : Type u} {Val : V → Type u} {Val' : V' → Type u}

/-- **Equation (41).** An isomorphism `ρ` of total settings **splits** along the input sets `Vin`
and `Win`: it is `ρ_in ⊗ ρ_in⊥` for isomorphisms `ρ_in` of input settings and `ρ_in⊥` of
non-input settings. -/
structure SplitIso (Vin : Set V) (Win : Set V') (ρ : TotalSetting Val ≃ TotalSetting Val') where
  /-- The isomorphism `ρ_in` on inputs. -/
  rhoIn : Setting Val Vin ≃ Setting Val' Win
  /-- The isomorphism `ρ_in⊥` on non-inputs. -/
  rhoOut : Setting Val Vinᶜ ≃ Setting Val' Winᶜ
  /-- On inputs, `ρ` acts through `ρ_in`. -/
  split_in : ∀ v, TotalSetting.toSetting Win (ρ v) = rhoIn (TotalSetting.toSetting Vin v)
  /-- On non-inputs, `ρ` acts through `ρ_in⊥`. -/
  split_out : ∀ v, TotalSetting.toSetting Winᶜ (ρ v) = rhoOut (TotalSetting.toSetting Vinᶜ v)

namespace OpenModel

variable (M : OpenModel Val) (ρ : TotalSetting Val ≃ TotalSetting Val')

/-- **Equation (40).** The induced channel `F_{ρ(M)} = ρ ∘ F_M ∘ ρ⁻¹`. -/
noncomputable def inducedChannel (w : TotalSetting Val') : TotalSetting Val' :=
  ρ (M.parallel (ρ.symm w))

variable [∀ X, Nonempty (Val' X)]

open Classical in
/-- The mechanisms of the induced model `ρ(M)` (Definition 42). A non-input `X ∉ Win` gets the
`X` component of the induced channel `F_{ρ(M)}`. An input `X ∈ Win` gets no real mechanism, as
in the paper: we give it a constant one, which no run reads, because a run always fixes the
inputs. -/
noncomputable def inducedModel (Win : Set V') : CausalModel Val' :=
  ⟨fun X w ↦ if X ∈ Win then Classical.arbitrary (Val' X) else M.inducedChannel ρ w X⟩

/-- A non-input of the induced model has the induced channel as its mechanism. -/
theorem inducedModel_mech_of_not_mem {Win : Set V'} {X : V'} (hX : X ∉ Win)
    (w : TotalSetting Val') : (M.inducedModel ρ Win).mech X w = M.inducedChannel ρ w X := by
  simp [inducedModel, hX]

/-- **Definition 42 (`ρ` respects `M`).** Given a splitting of `ρ` along `Vin` and `Win`
(Equation (41)), `M` has the inputs `Vin`, and the induced channel is acyclic. In the
deterministic setting we take acyclic to mean: the induced model `inducedModel`, whose non-inputs
follow `F_{ρ(M)}` and whose inputs have no mechanism, is recursive. As in the paper, the inputs'
own component of `F_{ρ(M)}` (the identity, by `induce_parallel`) plays no role. An earlier version
asked the model with update map `F_{ρ(M)}` itself to be recursive; that forced every input to have
a single value, because the identity component of an input reads the input itself. -/
def Respects {Vin : Set V} {Win : Set V'} (_ : SplitIso Vin Win ρ) : Prop :=
  M.inputs = Vin ∧ (M.inducedModel ρ Win).IsRecursive

variable {ρ} {Vin : Set V} {Win : Set V'} {s : SplitIso Vin Win ρ}

/-- **Definition 42 (induced model)** `ρ(M)`: the model whose non-input mechanisms are the
components of `F_{ρ(M)} = ρ ∘ F_M ∘ ρ⁻¹`, with inputs `Win` and outputs `Win⊥`. -/
noncomputable def induce (h : M.Respects ρ s) : OpenModel Val' where
  model := M.inducedModel ρ Win
  inputs := Win
  outputs := Winᶜ
  recursive := h.2

/-- The induced channel leaves the new inputs alone, as Definition 42 requires ("with inputs
`W_in`"). This follows from the splitting (41): `F_M` leaves the old inputs alone. So the
parallel mechanism channel of `ρ(M)` is `F_{ρ(M)}` itself. -/
theorem induce_parallel (h : M.Respects ρ s) : (M.induce h).parallel = M.inducedChannel ρ := by
  funext w X
  by_cases hX : X ∈ Win
  · simp only [parallel, induce, show X ∈ Win from hX, ↓reduceIte]
    have hpar : TotalSetting.toSetting Vin (M.parallel (ρ.symm w)) =
        TotalSetting.toSetting Vin (ρ.symm w) := by
      funext Y
      have hY : (Y : V) ∈ M.inputs := by rw [h.1]; exact Y.property
      simp [TotalSetting.toSetting, parallel, hY]
    have key := congrFun (s.split_in (M.parallel (ρ.symm w))) ⟨X, hX⟩
    rw [hpar, ← s.split_in, Equiv.apply_symm_apply] at key
    exact key.symm
  · simp only [parallel, induce, show X ∉ Win from hX, ↓reduceIte]
    exact M.inducedModel_mech_of_not_mem ρ hX w

/-- **Bridge to Geiger et al.** The parallel-mechanism model of `ρ(M)` (the model whose update map
is `F_{ρ(M)}`) is Geiger et al.'s bijective translation (their Definition 28) of the
parallel-mechanism model of `M`. -/
theorem induce_parallelModel_eq (h : M.Respects ρ s) :
    (M.induce h).parallelModel = M.parallelModel.translate ρ := by
  rw [parallelModel, induce_parallel]
  rfl

/-- **Bridge to Geiger et al.** The fixed points of the induced channel `F_{ρ(M)}` are the images
under `ρ` of the fixed points of `F_M` (Geiger et al.'s `solutions_translate`). -/
theorem induce_solutions (h : M.Respects ρ s) :
    (M.induce h).parallelModel.solutions = ρ '' M.parallelModel.solutions := by
  rw [induce_parallelModel_eq]
  exact CausalModel.solutions_translate ρ _

variable [∀ X, Nonempty (Val X)]

/-- **Proposition 43, one model.** `ρ_in⊥ ∘ M⃗ = ρ(M)⃗ ∘ ρ_in`: inducing commutes with running.
The proof follows Appendix A: the run `v` of `M` is a fixed point of `F_M` (Lemma 40), so `ρ v`
is a fixed point of `F_{ρ(M)}`, so it is the run of `ρ(M)` on its inputs (Lemma 40 again). -/
theorem induce_ioChannel (h : M.Respects ρ s) (i : Setting Val Vin) :
    s.rhoOut (M.ioChannel Vin Vinᶜ i) = (M.induce h).ioChannel Win Winᶜ (s.rhoIn i) := by
  set v := M.run (fix Vin i) with hv
  have hvin : TotalSetting.toSetting Vin v = i := by
    funext X
    exact M.run_eq_of_fix (fix_of_mem _ X.property)
  have hfix : M.parallel v = v := by
    rw [← M.run_eq_self_iff h.1, hvin]
  have hfix' : (M.induce h).parallel (ρ v) = ρ v := by
    rw [induce_parallel, inducedChannel, Equiv.symm_apply_apply, hfix]
  have hrun := ((M.induce h).run_eq_self_iff (A := Win) rfl (ρ v)).2 hfix'
  rw [s.split_in, hvin] at hrun
  have hout : M.ioChannel Vin Vinᶜ i = TotalSetting.toSetting Vinᶜ v := rfl
  rw [hout, ← s.split_out]
  funext X
  exact (congrFun hrun X).symm

end OpenModel

/-- A family of deterministic open models indexed by interventions `σ ∈ I`, read as an
intervention set with inputs `A` and outputs `O` (Section 3.2.2). The model `M σ` is the
intervened model `M_σ`. -/
noncomputable def familySet {I : Type u} {V : Type u} {Val : V → Type u} [∀ X, Nonempty (Val X)]
    (M : I → OpenModel Val) (A O : Set V) : InterventionSet.{u} (Type u) where
  Index := I
  inObj := Setting Val A
  outObj := Setting Val O
  sem σ := TypeCat.ofHom ((M σ).ioChannel A O)

/-- **Proposition 43.** If `ρ` splits along the inputs and respects every intervened model `M_σ`,
then `(ρ_in, ρ_in⊥)` with `ω(σ) = ρ(σ)` is an exact transformation from the intervened models to
the induced ones. It is bijective: `ω` is the identity on indices and both `τ` maps are
bijections. -/
noncomputable def inductionTransformation [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)]
    {ρ : TotalSetting Val ≃ TotalSetting Val'} {Vin : Set V} {Win : Set V'}
    (s : SplitIso Vin Win ρ) {I : Type u} (M : I → OpenModel Val)
    (h : ∀ σ, (M σ).Respects ρ s) :
    ExactTransformation (familySet M Vin Vinᶜ) (familySet (fun σ ↦ (M σ).induce (h σ)) Win Winᶜ)
    where
  tauIn := TypeCat.ofHom s.rhoIn
  tauOut := TypeCat.ofHom s.rhoOut
  tauIn_epi := (types_epi_iff _).2 s.rhoIn.surjective
  tauOut_epi := (types_epi_iff _).2 s.rhoOut.surjective
  tauIn_deterministic := inferInstance
  tauOut_deterministic := inferInstance
  omega σ := some σ
  omega_surjective σ := ⟨σ, rfl⟩
  commutes σ σ' hσ := by
    cases Option.some_injective _ hσ
    ext i
    exact (M σ).induce_ioChannel (h σ) i

end CompositionalAbstraction.Causal
