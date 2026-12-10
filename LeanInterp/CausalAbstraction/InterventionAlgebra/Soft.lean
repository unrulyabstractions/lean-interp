import LeanInterp.CausalAbstraction.InterventionAlgebra.Hard

/-!
# Atomic soft interventions form an intervention algebra (Geiger et al., Theorem 21)

A soft intervention replaces the mechanisms of some variables by new mechanisms (Definition 10).
It is **atomic** when it targets one variable. Atomic soft interventions obey the same two laws as
hard ones: on different variables they commute, and a later one on a variable erases an earlier
one. Theorem 21 concludes that the compositions of any set `Ψ₀` of atomic soft interventions form
an intervention algebra. The signature `Σ*` has one variable for each targeted variable, and the
new mechanisms offered for it as values.

The paper says "the closure of `Ψ₀` under function composition". We read this closure as including
the empty composition, the identity (`Submonoid.closure`). This reading is needed: without the
identity, two soft interventions on one Boolean variable already give a counterexample
(`not_isInterventionAlgebra_without_one`). Every intervention algebra has a two-sided identity,
the image of the empty hard intervention (`IsInterventionAlgebra.exists_identity`), and the
compositions of two such atoms have none.

## Main declarations

* `softAtom`: the atomic soft intervention that gives a variable a new mechanism.
* `softRealize`: read a hard intervention on `Σ*` as a composition of soft interventions.
* `isInterventionAlgebra_soft`: Theorem 21.
* `IsInterventionAlgebra.exists_identity`: every intervention algebra has an identity.
* `not_isInterventionAlgebra_without_one`: Theorem 21 fails without the identity.
-/

namespace CausalAbstraction

universe u

open PartialSetting

/-! ## Atomic soft interventions generate an intervention algebra (Theorem 21) -/

section Soft

variable {V : Type u} {Val : V → Type u}

/-- The variables targeted by some atomic soft intervention in `Ψ₀`. -/
abbrev SoftVar (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) := {X : V // ∃ f, ⟨X, f⟩ ∈ Ψ₀}

/-- The new mechanisms that `Ψ₀` offers for the variable `X`: these are the values of `X` in the
signature `Σ*` of Theorem 21. -/
abbrev SoftVal (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) (X : SoftVar Ψ₀) : Type u :=
  {f : TotalSetting Val → Val X.val // ⟨X.val, f⟩ ∈ Ψ₀}

/-- The atomic soft intervention that gives `X` the mechanism `f`. -/
def softAtom [DecidableEq V] (p : Σ X, TotalSetting Val → Val X) : Interventional Val :=
  soft (.single (Val := fun X ↦ TotalSetting Val → Val X) p.1 p.2)

/-- Atomic soft interventions on distinct variables commute. -/
theorem softAtom_comm [DecidableEq V] {X Y : V} (h : X ≠ Y) (f : TotalSetting Val → Val X)
    (g : TotalSetting Val → Val Y) : Commute (softAtom ⟨X, f⟩) (softAtom ⟨Y, g⟩) :=
  soft_single_comm h f g

/-- An atomic soft intervention annihilates an earlier one on the same variable. -/
theorem softAtom_annihilate [DecidableEq V] (X : V) (f g : TotalSetting Val → Val X) :
    softAtom ⟨X, f⟩ * softAtom ⟨X, g⟩ = softAtom ⟨X, g⟩ :=
  soft_single_annihilate X f g

open Classical in
/-- Read a hard intervention on `Σ*` as the composition of the soft interventions it names. -/
noncomputable def softRealize (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    HardIntervention (SoftVal Ψ₀) →* Interventional Val :=
  HardIntervention.lift (g := fun X f ↦ softAtom ⟨X.val, f.val⟩)
    (fun _ _ hXY f g ↦ softAtom_comm (fun h ↦ hXY (Subtype.ext h)) f.val g.val)
    (fun X f g ↦ softAtom_annihilate X.val f.val g.val)

open Classical in
/-- Embed the syntax of a hard intervention on `Σ*` into soft-intervention syntax on `Σ`. -/
noncomputable def softEmbedFun (Ψ₀ : Set (Σ X, TotalSetting Val → Val X))
    (i : PartialSetting (SoftVal Ψ₀)) : SoftSyntax Val :=
  fun X ↦ if h : ∃ f, ⟨X, f⟩ ∈ Ψ₀ then (i ⟨X, h⟩).map Subtype.val else none

/-- On a variable that has atoms, the embedding reads the chosen atom's function. -/
theorem softEmbedFun_of_mem {Ψ₀ : Set (Σ X, TotalSetting Val → Val X)}
    (i : PartialSetting (SoftVal Ψ₀)) {X : V} (h : ∃ f, ⟨X, f⟩ ∈ Ψ₀) :
    softEmbedFun Ψ₀ i X = (i ⟨X, h⟩).map Subtype.val := by
  simp [softEmbedFun, h]

/-- On a variable without atoms, the embedding fixes nothing. -/
theorem softEmbedFun_of_not_mem {Ψ₀ : Set (Σ X, TotalSetting Val → Val X)}
    (i : PartialSetting (SoftVal Ψ₀)) {X : V} (h : ¬ ∃ f, ⟨X, f⟩ ∈ Ψ₀) :
    softEmbedFun Ψ₀ i X = none := by
  simp [softEmbedFun, h]

/-- The embedding into soft-intervention syntax preserves products. -/
theorem softEmbedFun_mul (Ψ₀ : Set (Σ X, TotalSetting Val → Val X))
    (i j : PartialSetting (SoftVal Ψ₀)) :
    softEmbedFun Ψ₀ (i * j) = softEmbedFun Ψ₀ i * softEmbedFun Ψ₀ j := by
  funext X
  rw [PartialSetting.mul_apply]
  by_cases h : ∃ f, ⟨X, f⟩ ∈ Ψ₀
  · rw [softEmbedFun_of_mem _ h, softEmbedFun_of_mem _ h, softEmbedFun_of_mem _ h,
      PartialSetting.mul_apply]
    cases j ⟨X, h⟩ <;> cases i ⟨X, h⟩ <;> rfl
  · rw [softEmbedFun_of_not_mem _ h, softEmbedFun_of_not_mem _ h, softEmbedFun_of_not_mem _ h]
    rfl

/-- The embedding into soft-intervention syntax is injective. -/
theorem softEmbedFun_injective (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    Function.Injective (softEmbedFun Ψ₀) := by
  intro i j h
  funext ⟨X, hX⟩
  have := congrFun h X
  rw [softEmbedFun_of_mem _ hX, softEmbedFun_of_mem _ hX] at this
  exact Option.map_injective Subtype.val_injective this

/-- The soft intervention named by a hard intervention on `Σ*`, written directly. -/
noncomputable def softDirect (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    HardIntervention (SoftVal Ψ₀) →* Interventional Val where
  toFun i := soft (softEmbedFun Ψ₀ i.val)
  map_one' := by
    ext F X v
    change (softEmbedFun Ψ₀ 1 X).getD (F X) v = F X v
    by_cases h : ∃ f, ⟨X, f⟩ ∈ Ψ₀
    · rw [softEmbedFun_of_mem _ h]; rfl
    · rw [softEmbedFun_of_not_mem _ h]; rfl
  map_mul' i j := by
    change soft (softEmbedFun Ψ₀ (i.val * j.val)) = _
    rw [softEmbedFun_mul, ← soft_mul]

/-- The realization of atomic soft interventions equals the direct soft intervention. -/
theorem softRealize_eq (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    softRealize Ψ₀ = softDirect Ψ₀ := by
  classical
  apply HardIntervention.hom_ext
  rintro ⟨X, hX⟩ ⟨f, hf⟩
  rw [softRealize, HardIntervention.lift_atom]
  change soft _ = soft (softEmbedFun Ψ₀ (PartialSetting.single _ _))
  congr 1
  funext Y
  by_cases hY : Y = X
  · subst hY
    rw [softEmbedFun_of_mem _ hX]
    simp
  · rw [PartialSetting.single_ne _ hY]
    by_cases h : ∃ f, ⟨Y, f⟩ ∈ Ψ₀
    · rw [softEmbedFun_of_mem _ h,
        PartialSetting.single_ne _ (fun e ↦ hY (congrArg Subtype.val e))]
      rfl
    · rw [softEmbedFun_of_not_mem _ h]

/-- Theorem 21: when every variable has two values, distinct syntax gives distinct soft
interventions. -/
theorem softRealize_injective [∀ X, Nontrivial (Val X)] (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    Function.Injective (softRealize Ψ₀) := by
  intro i j h
  rw [softRealize_eq] at h
  exact Subtype.ext (softEmbedFun_injective Ψ₀ (soft_injective h))

open Classical in
/-- **Theorem 21.** Let `Ψ₀` be a set of atomic soft interventions and let `Ψ` be its closure
under composition. Then `(Ψ, ◦)` is an intervention algebra. The signature `Σ*` has one variable
for each targeted variable, and the new mechanisms offered for it as values.

We make two assumptions explicit.
* The closure includes the empty composition, that is, the identity (`Submonoid.closure`). The
  paper needs this: without it, two soft interventions on one variable already give a
  counterexample (`not_isInterventionAlgebra_without_one`).
* Every variable has at least two values (`Nontrivial`). This is a convenience of our proof, which
  keeps every targeted variable in `Σ*`. A soft intervention on a one-valued variable is the
  identity, so the paper's statement should also hold without this assumption by dropping such
  variables from `Σ*`. We have not formalized that version. -/
theorem isInterventionAlgebra_soft [∀ X, Nontrivial (Val X)]
    (Ψ₀ : Set (Σ X, TotalSetting Val → Val X)) :
    IsInterventionAlgebra (Submonoid.closure (softAtom '' Ψ₀)) := by
  refine ⟨SoftVar Ψ₀, SoftVal Ψ₀, ⟨?_⟩⟩
  have hrange : MonoidHom.mrange (softRealize Ψ₀) = Submonoid.closure (softAtom '' Ψ₀) := by
    rw [MonoidHom.mrange_eq_map, ← HardIntervention.closure_atoms_eq_top, MonoidHom.map_mclosure]
    congr 1
    ext I
    constructor
    · rintro ⟨_, ⟨⟨X, f⟩, rfl⟩, rfl⟩
      rw [softRealize, HardIntervention.lift_atom]
      exact ⟨⟨X.val, f.val⟩, f.property, rfl⟩
    · rintro ⟨⟨X, f⟩, hf, rfl⟩
      refine ⟨HardIntervention.atom ⟨X, f, hf⟩ ⟨f, hf⟩, ⟨⟨⟨X, f, hf⟩, ⟨f, hf⟩⟩, rfl⟩, ?_⟩
      rw [softRealize, HardIntervention.lift_atom]
  exact (MulEquiv.ofBijective (softRealize Ψ₀).mrangeRestrict
    ⟨fun i j h ↦ softRealize_injective Ψ₀ (congrArg Subtype.val h),
      MonoidHom.mrangeRestrict_surjective _⟩).trans (MulEquiv.submonoidCongr hrange)

end Soft


/-! ## The closure must contain the identity -/

/-- Every intervention algebra has a two-sided identity: the image of the empty hard
intervention under the isomorphism of Definition 15. -/
theorem IsInterventionAlgebra.exists_identity {Λ : Type u} [Mul Λ] (h : IsInterventionAlgebra Λ) :
    ∃ e : Λ, ∀ x, e * x = x ∧ x * e = x := by
  obtain ⟨V, Val, ⟨φ⟩⟩ := h
  refine ⟨φ 1, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := φ.surjective x
  rw [← map_mul, ← map_mul, one_mul, mul_one]
  exact ⟨rfl, rfl⟩

/-- The signature of the counterexample: one variable that takes Boolean values. -/
abbrev BoolVal : Unit → Type := fun _ ↦ Bool

/-- Two atomic soft interventions on the one Boolean variable: "always `true`" and
"always `false`". -/
def constantAtoms : Set (Σ X : Unit, TotalSetting BoolVal → BoolVal X) :=
  {⟨(), fun _ ↦ true⟩, ⟨(), fun _ ↦ false⟩}

/-- The soft intervention "always `b`" on the one Boolean variable. -/
def constantAtom (b : Bool) : Interventional BoolVal := softAtom ⟨(), fun _ ↦ b⟩

/-- The two constant soft interventions differ. -/
theorem constantAtom_injective : Function.Injective constantAtom := by
  intro b c h
  have := congrArg (fun I : Interventional BoolVal ↦ I.apply (fun _ _ ↦ b) () (fun _ ↦ b)) h
  simpa [constantAtom, softAtom, soft] using this

/-- Composing with a constant soft intervention gives that constant soft intervention: the later
one erases the earlier one. -/
theorem mul_constantAtom (b c : Bool) : constantAtom b * constantAtom c = constantAtom c :=
  softAtom_annihilate () _ _

/-- Every composition of the two constant atoms is one of them. -/
theorem mem_closure_constantAtoms {I : Interventional BoolVal}
    (hI : I ∈ Subsemigroup.closure (softAtom '' constantAtoms)) : ∃ b, I = constantAtom b := by
  induction hI using Subsemigroup.closure_induction with
  | mem J hJ =>
    obtain ⟨p, hp, rfl⟩ := hJ
    rcases hp with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  | mul J K _ _ _ hK =>
    obtain ⟨c, rfl⟩ := hK
    obtain ⟨b, rfl⟩ := ‹∃ b, J = constantAtom b›
    exact ⟨c, mul_constantAtom b c⟩

/-- **Theorem 21 needs the identity.** Take the two atomic soft interventions "always `true`" and
"always `false`" on one Boolean variable. Their compositions, without the empty composition, are
just the two atoms, and each erases the other. This structure has no identity, so it is not an
intervention algebra. With the identity added, Theorem 21 holds for the same atoms
(`isInterventionAlgebra_constantAtoms`). -/
theorem not_isInterventionAlgebra_without_one :
    ¬ IsInterventionAlgebra (Subsemigroup.closure (softAtom '' constantAtoms)) := by
  intro h
  obtain ⟨e, he⟩ := h.exists_identity
  have hmem : ∀ b, constantAtom b ∈ Subsemigroup.closure (softAtom '' constantAtoms) := by
    intro b
    apply Subsemigroup.subset_closure
    cases b
    · exact ⟨_, Or.inr rfl, rfl⟩
    · exact ⟨_, Or.inl rfl, rfl⟩
  obtain ⟨b, hb⟩ := mem_closure_constantAtoms e.property
  -- `e` would be a right identity for the atom with the other value, but it erases that atom
  have hright : constantAtom (!b) * e.val = constantAtom (!b) :=
    congrArg Subtype.val (he ⟨constantAtom !b, hmem !b⟩).2
  rw [hb, mul_constantAtom] at hright
  have hbb : b = !b := constantAtom_injective hright
  cases b <;> simp at hbb

/-- The same two atoms do form an intervention algebra once the identity is included, as
Theorem 21 says. -/
theorem isInterventionAlgebra_constantAtoms :
    IsInterventionAlgebra (Submonoid.closure (softAtom '' constantAtoms)) :=
  by convert isInterventionAlgebra_soft constantAtoms

end CausalAbstraction
