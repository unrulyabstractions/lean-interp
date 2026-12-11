import LeanInterp.CategoricalLyapunov.Stability

/-!
# The converse Lyapunov theorem for flows

Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I: Stability of Flows*
(arXiv 2502.15276), Section 3.3 (Definitions 14 to 16, Theorem 2).

If an equilibrium is stable, the "worst distance the trajectory ever reaches" is a Lyapunov
function: `V(x) = sup_t ‖ϕ(t, x)‖`. To build it in a category we need suprema in `R`.

**Local suprema.** Take `f : A ⊗ B ⟶ R`. Think of `f(a, b)` as a number depending on a state
`b` and a parameter `a`. An upper bound for `A` is a morphism `β : B ⟶ R` with
`f(a, b) ≤ β(b)`. If an upper bound exists, `R` has a least one, `sup_A f`. The supremum
**commutes with whiskering** if renaming the state `b = r(c)` commutes with taking the supremum.

Main declarations:

* `LocalSuprema`: Definitions 14 to 16, packaged as a structure on `R`.
* `lyapunovOfStable`: the morphism `V = sup_T ‖ϕ‖`.
* `exists_lyapunov`: **Theorem 2**, the converse Lyapunov theorem.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace LeanInterp.CategoricalLyapunov

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- **Upper bound for `A`** of `f : A ⊗ B ⟶ R` (Paper I, Definition 14): `f(a, b) ≤ β(b)`. -/
def IsUpperBound {R A B : C} [PosetalObject R] (f : A ⊗ B ⟶ R) (β : B ⟶ R) : Prop :=
  f ≤ snd A B ≫ β

/-- **Local suprema commuting with whiskering** (Paper I, Definitions 15 and 16). Whenever
`f : A ⊗ B ⟶ R` has an upper bound, `sup f` is its least upper bound, and for every
`r : D ⟶ B` the composite `r ≫ sup f` is the least upper bound of `f` precomposed with `A ◁ r`. -/
structure LocalSuprema (R : C) [PosetalObject R] where
  /-- The supremum `sup_A f : B ⟶ R` of a map that has an upper bound. -/
  sup : ∀ {A B : C} (f : A ⊗ B ⟶ R), (∃ β, IsUpperBound f β) → (B ⟶ R)
  /-- The supremum is an upper bound. -/
  isUpperBound_sup : ∀ {A B : C} (f : A ⊗ B ⟶ R) (h : ∃ β, IsUpperBound f β),
    IsUpperBound f (sup f h)
  /-- The supremum is below every upper bound. -/
  sup_le : ∀ {A B : C} (f : A ⊗ B ⟶ R) (h : ∃ β, IsUpperBound f β) (β : B ⟶ R),
    IsUpperBound f β → sup f h ≤ β
  /-- Definition 16: `(sup_A f) ∘ r = sup_A (f ∘ (id ⊗ r))`. -/
  sup_whisker : ∀ {A B D : C} (f : A ⊗ B ⟶ R) (h : ∃ β, IsUpperBound f β) (r : D ⟶ B)
    (h' : ∃ β, IsUpperBound (A ◁ r ≫ f) β), r ≫ sup f h = sup (A ◁ r ≫ f) h'

namespace StabilitySetting

variable {T E R : C} [MonObj T] [PosetalObject R] {S : StabilitySetting T E R}

/-- **Theorem 2, converse Lyapunov theorem.** Let `R` have local suprema commuting with
whiskering. If `x*` is a stable equilibrium of the flow `φ`, then `V = sup_T ‖ϕ‖` is a Lyapunov
morphism for `φ` at `x*`. We state it as existence of such a `V`. -/
theorem exists_lyapunov (hR : LocalSuprema R) {φ : Flow T E} {x : 𝟙_ C ⟶ E}
    (hst : S.IsStable φ x) : ∃ V : E ⟶ R, Nonempty (S.LyapunovMorphism φ x V) := by
  obtain ⟨-, α, hα⟩ := hst
  have hb : ∃ β, IsUpperBound (φ.act ≫ S.norm x) β := ⟨S.norm x ≫ α.toHom, hα⟩
  have hup : φ.act ≫ S.norm x ≤ snd T E ≫ hR.sup _ hb := hR.isUpperBound_sup _ hb
  have hlow : S.norm x ≫ (ClassK.id R S.zero).toHom ≤ hR.sup _ hb := by
    have h := PosetalObject.precomp_mono (lift (toUnit E ≫ MonObj.one (X := T)) (𝟙 E)) hup
    rw [← Category.assoc, Flow.zero_act, Category.id_comp, ← Category.assoc, lift_snd,
      Category.id_comp] at h
    simpa [ClassK.id] using h
  refine ⟨hR.sup _ hb, ⟨⟨⟨ClassK.id R S.zero, α, hlow, hR.sup_le _ hb _ hα⟩, ?_⟩⟩⟩
  · have hbound : IsUpperBound (T ◁ φ.act ≫ φ.act ≫ S.norm x) (snd T E ≫ hR.sup _ hb) := by
      have h := PosetalObject.precomp_mono
        ((α_ T T E).inv ≫ MonObj.mul (X := T) ▷ E) hup
      rw [IsUpperBound, ← Category.assoc, Flow.act_act]
      simpa [Category.assoc] using h
    have hb' : ∃ β, IsUpperBound (T ◁ φ.act ≫ φ.act ≫ S.norm x) β := ⟨_, hbound⟩
    rw [hR.sup_whisker _ hb φ.act hb']
    exact hR.sup_le _ hb' _ hbound

end StabilitySetting

end LeanInterp.CategoricalLyapunov
