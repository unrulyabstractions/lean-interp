import LeanInterp.CausalAbstraction.InterventionAlgebra

/-!
# Exact transformations (Geiger et al., Section 2.3, Definition 25)

When do two causal models describe the same causal situation? Definition 25 answers with a
**commuting diagram**. We have a map `τ` from total settings of the first model `M` to total
settings of the second model `M*`, and a map `ω` from interventionals on `M` to interventionals
on `M*`. Then `M*` is an **exact transformation** of `M` when, for every interventional `I` in the
domain of `ω`,

  `τ (Solve (M_I)) = Solve (M*_{ω(I)})`     (Equation 3).

In words: intervening on `M` and translating the result gives the same settings as translating
the intervention and running `M*`.

Both maps may be partial. We model a partial map as a function into `Option`, with `none` for
"undefined". Footnote 5 says that a solution outside the domain of `τ` is sent to a distinguished
element `⊥`; `none` plays that role, so such a solution breaks Equation (3), as in the paper.

The full Definition 25 also asks that the interventionals form intervention algebras, that `τ`
and `ω` are surjective, and that `ω` preserves the order of Definition 24. We bundle all of this in
`IsExactTransformation`. The heart of the definition, Equation (3) alone, is
`SolutionsCorrespond`; most later results are statements about it.

## Main declarations

* `SolutionsCorrespond`: Equation (3) for one pair of interventionals.
* `IsExactTransformation`: Definition 25.
* `IsExactTransformationUnder`: the existential variant of Remark 26.
* `IsExactTransformation.comp`: Remark 27, exact transformations compose.
* `syntaxMap`: a tool to define `ω` from a map on the syntax of interventions.
-/

namespace CausalAbstraction

universe u v u' v' u'' v''

variable {V : Type u} {Val : V → Type v} {V' : Type u'} {Val' : V' → Type v'}
  {V'' : Type u''} {Val'' : V'' → Type v''}

/-- **Equation (3).** The interventional `I` on `M` and the interventional `I'` on `M'` produce
corresponding solutions under the translation `τ`: translating every solution of `M_I` gives
exactly the solutions of `M'_{I'}`. A solution that `τ` cannot translate gives `none`, which is
not of the form `some v'`, so the equation then fails. -/
def SolutionsCorrespond (τ : TotalSetting Val → Option (TotalSetting Val'))
    (M : CausalModel Val) (I : Interventional Val)
    (M' : CausalModel Val') (I' : Interventional Val') : Prop :=
  τ '' (M.intervene I).solutions = some '' (M'.intervene I').solutions

/-- **Definition 25 (exact transformation).** `M'` is an exact transformation of `M` under the
partial maps `τ` (on total settings) and `ω` (on interventionals), relative to the sets of
interventionals `Ψ` and `Ψ'`, when:

* `Ψ` and `Ψ'` are intervention algebras under composition;
* `ω` maps elements of `Ψ` to elements of `Ψ'`, and both `τ` and `ω` are surjective;
* `ω` preserves the order of Definition 24;
* the diagram commutes: Equation (3) holds for every interventional in the domain of `ω`. -/
structure IsExactTransformation (M : CausalModel Val) (M' : CausalModel Val')
    (Ψ : Subsemigroup (Interventional Val)) (Ψ' : Subsemigroup (Interventional Val'))
    (τ : TotalSetting Val → Option (TotalSetting Val'))
    (ω : Interventional Val → Option (Interventional Val')) : Prop where
  /-- The source interventionals form an intervention algebra. -/
  source_algebra : IsInterventionAlgebra Ψ
  /-- The target interventionals form an intervention algebra. -/
  target_algebra : IsInterventionAlgebra Ψ'
  /-- `ω` is a partial map from `Ψ` to `Ψ'`. -/
  maps_into : ∀ I I', ω I = some I' → I ∈ Ψ ∧ I' ∈ Ψ'
  /-- `τ` is surjective: every target setting is the translation of some source setting. -/
  τ_surjective : ∀ v', ∃ v, τ v = some v'
  /-- `ω` is surjective onto `Ψ'`. -/
  ω_surjective : ∀ I' ∈ Ψ', ∃ I, ω I = some I'
  /-- `ω` preserves the order of Definition 24. -/
  ω_monotone : ∀ I J I' J', ω I = some I' → ω J = some J' →
    InterventionLE I J → InterventionLE I' J'
  /-- The diagram commutes (Equation 3). -/
  commutes : ∀ I I', ω I = some I' → SolutionsCorrespond τ M I M' I'

/-- **Remark 26.** Rubenstein et al. call `M'` an exact transformation of `M` under `τ` when some
`ω` makes the diagram commute. -/
def IsExactTransformationUnder (M : CausalModel Val) (M' : CausalModel Val')
    (Ψ : Subsemigroup (Interventional Val)) (Ψ' : Subsemigroup (Interventional Val'))
    (τ : TotalSetting Val → Option (TotalSetting Val')) : Prop :=
  ∃ ω, IsExactTransformation M M' Ψ Ψ' τ ω

/-! ## Composition (Remark 27) -/

/-- Compose two partial maps: apply `f`, then `g` if `f` was defined. -/
def composePartial {α β γ : Type*} (f : α → Option β) (g : β → Option γ) : α → Option γ :=
  fun a ↦ (f a).bind g

/-- Composing partial maps is defined at `a` exactly when both steps are defined along the way. -/
theorem composePartial_eq_some {α β γ : Type*} {f : α → Option β} {g : β → Option γ} {a : α}
    {c : γ} : composePartial f g a = some c ↔ ∃ b, f a = some b ∧ g b = some c := by
  simp [composePartial, Option.bind_eq_some_iff]

/-- Equation (3) composes: if `τ₁` carries the solutions of `M_I` to those of `M'_{I'}`, and `τ₂`
carries those to the solutions of `M''_{I''}`, then the composite does the whole trip. -/
theorem SolutionsCorrespond.comp {τ₁ : TotalSetting Val → Option (TotalSetting Val')}
    {τ₂ : TotalSetting Val' → Option (TotalSetting Val'')}
    {M : CausalModel Val} {M' : CausalModel Val'} {M'' : CausalModel Val''}
    {I : Interventional Val} {I' : Interventional Val'} {I'' : Interventional Val''}
    (h₁ : SolutionsCorrespond τ₁ M I M' I') (h₂ : SolutionsCorrespond τ₂ M' I' M'' I'') :
    SolutionsCorrespond (composePartial τ₁ τ₂) M I M'' I'' := by
  unfold SolutionsCorrespond at *
  have : composePartial τ₁ τ₂ = (fun o ↦ o.bind τ₂) ∘ τ₁ := rfl
  rw [this, Set.image_comp, h₁, ← h₂, ← Set.image_comp]
  rfl

/-- **Remark 27.** The composition of exact transformations is an exact transformation. -/
theorem IsExactTransformation.comp {M : CausalModel Val} {M' : CausalModel Val'}
    {M'' : CausalModel Val''} {Ψ : Subsemigroup (Interventional Val)}
    {Ψ' : Subsemigroup (Interventional Val')} {Ψ'' : Subsemigroup (Interventional Val'')}
    {τ₁ : TotalSetting Val → Option (TotalSetting Val')}
    {τ₂ : TotalSetting Val' → Option (TotalSetting Val'')}
    {ω₁ : Interventional Val → Option (Interventional Val')}
    {ω₂ : Interventional Val' → Option (Interventional Val'')}
    (h₁ : IsExactTransformation M M' Ψ Ψ' τ₁ ω₁)
    (h₂ : IsExactTransformation M' M'' Ψ' Ψ'' τ₂ ω₂) :
    IsExactTransformation M M'' Ψ Ψ'' (composePartial τ₁ τ₂) (composePartial ω₁ ω₂) where
  source_algebra := h₁.source_algebra
  target_algebra := h₂.target_algebra
  maps_into I I'' h := by
    obtain ⟨I', h1, h2⟩ := composePartial_eq_some.1 h
    exact ⟨(h₁.maps_into I I' h1).1, (h₂.maps_into I' I'' h2).2⟩
  τ_surjective v'' := by
    obtain ⟨v', hv'⟩ := h₂.τ_surjective v''
    obtain ⟨v, hv⟩ := h₁.τ_surjective v'
    exact ⟨v, composePartial_eq_some.2 ⟨v', hv, hv'⟩⟩
  ω_surjective I'' hI'' := by
    obtain ⟨I', hI'⟩ := h₂.ω_surjective I'' hI''
    obtain ⟨I, hI⟩ := h₁.ω_surjective I' (h₂.maps_into I' I'' hI').1
    exact ⟨I, composePartial_eq_some.2 ⟨I', hI, hI'⟩⟩
  ω_monotone I J I'' J'' hI hJ hle := by
    obtain ⟨I', hI1, hI2⟩ := composePartial_eq_some.1 hI
    obtain ⟨J', hJ1, hJ2⟩ := composePartial_eq_some.1 hJ
    exact h₂.ω_monotone _ _ _ _ hI2 hJ2 (h₁.ω_monotone _ _ _ _ hI1 hJ1 hle)
  commutes I I'' h := by
    obtain ⟨I', h1, h2⟩ := composePartial_eq_some.1 h
    exact (h₁.commutes I I' h1).comp (h₂.commutes I' I'' h2)

/-! ## Defining `ω` from syntax -/

section SyntaxMap

variable {S : Type*}

open Classical in
/-- In practice `ω` is described on the syntax of interventions: a set `D` of names, a map
`realize` that turns a name into an interventional on the source model, and a map `target` that
gives the interventional on the target model. This is the partial map on interventionals that
these data define: an interventional of the form `realize s` with `s ∈ D` goes to `target s`.
When `realize` is injective on `D`, this is well defined (`syntaxMap_realize`). -/
noncomputable def syntaxMap (D : Set S) (realize : S → Interventional Val)
    (target : S → Interventional Val') (I : Interventional Val) : Option (Interventional Val') :=
  if h : ∃ s ∈ D, realize s = I then some (target h.choose) else none

/-- On its domain, the syntax map sends the realization of a name to the target of that name. -/
theorem syntaxMap_realize {D : Set S} {realize : S → Interventional Val}
    {target : S → Interventional Val'} (hinj : Set.InjOn realize D) {s : S} (hs : s ∈ D) :
    syntaxMap D realize target (realize s) = some (target s) := by
  have h : ∃ t ∈ D, realize t = realize s := ⟨s, hs, rfl⟩
  rw [syntaxMap, dite_eq_left h, hinj h.choose_spec.1 hs h.choose_spec.2]

/-- Every value of the syntax map comes from a name in its domain. -/
theorem syntaxMap_eq_some {D : Set S} {realize : S → Interventional Val}
    {target : S → Interventional Val'} {I : Interventional Val} {I' : Interventional Val'}
    (h : syntaxMap D realize target I = some I') :
    ∃ s ∈ D, realize s = I ∧ target s = I' := by
  unfold syntaxMap at h
  split_ifs at h with hI
  exact ⟨hI.choose, hI.choose_spec.1, hI.choose_spec.2, Option.some_injective _ h⟩

/-- With an injective syntax map, the commuting condition of Definition 25 reduces to the
syntax: it suffices to check Equation (3) for each name `s ∈ D`. -/
theorem commutes_syntaxMap_iff {D : Set S} {realize : S → Interventional Val}
    {target : S → Interventional Val'} (hinj : Set.InjOn realize D)
    (τ : TotalSetting Val → Option (TotalSetting Val')) (M : CausalModel Val)
    (M' : CausalModel Val') :
    (∀ I I', syntaxMap D realize target I = some I' → SolutionsCorrespond τ M I M' I') ↔
      ∀ s ∈ D, SolutionsCorrespond τ M (realize s) M' (target s) := by
  constructor
  · intro h s hs
    exact h _ _ (syntaxMap_realize hinj hs)
  · intro h I I' hI
    obtain ⟨s, hs, rfl, rfl⟩ := syntaxMap_eq_some hI
    exact h s hs

end SyntaxMap

end CausalAbstraction
