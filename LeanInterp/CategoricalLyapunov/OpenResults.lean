import LeanInterp.CategoricalLyapunov.ConverseSystems

/-!
# Statements of Paper II that are not proved here

Ames, Mattenet, Moeller, *Categorical Lyapunov Theory II: Stability of Systems*
(arXiv 2505.22968), Sections 6 and 7.

The proofs of Section 6 rest on Yoneda arguments for the monoid structure of `T` (Lemma 6.6) and
on the equivalence between `T`-flows and `T`-complete systems (Theorem 6.4). We state the
elementwise content of these results as named propositions. They are not proved in Lean, so
nothing in `ConverseSystems.lean` depends on them. Theorem 7.7 takes the solution flow as a
hypothesis instead of building it as `∫ f`.

* `ExistenceOfSolutionFlow`: Theorem 6.4 (1) and Lemma 6.6.
* `UniquenessOfSolutionFlow`: Theorem 6.4 (2), Lemma 6.12.
* `FlowEquilibriumIsSystemEquilibrium`: Lemma 7.4.
* `SystemEquilibriumIsFlowEquilibrium`: Lemma 7.5.

Not stated at all: the functoriality of `∫` and `D` and the isomorphism of categories
`T-Sys_F ≃ T-Flow` (Theorem 6.4, Corollary 6.5), which need the categories of flows and of
complete systems.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace LeanInterp.CategoricalLyapunov

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

namespace MonoidalDynamicSetting

variable {F : C ⥤ C} {T E R : C} [MonObj T] [PosetalObject R] [PosetalObject (F.obj R)]

/-- **Open (Paper II, Theorem 6.4 (1), Lemma 6.6).** If the unit clock is `T`-complete, every
`T`-complete system `f : A ⟶ F A` has a solution that is a `T`-flow (the integral `∫ f`). -/
def ExistenceOfSolutionFlow (D : MonoidalDynamicSetting F T E R) : Prop :=
  D.IsComplete D.clock → ∀ {A : C} (f : A ⟶ F.obj A), D.IsComplete f →
    ∃ φ : Flow T A, D.IsSolution f φ.act

/-- **Open (Paper II, Theorem 6.4 (2), Lemma 6.12).** If the derivative of every flow is
`T`-complete, a system has at most one solution flow. -/
def UniquenessOfSolutionFlow (D : MonoidalDynamicSetting F T E R) : Prop :=
  (∀ {A : C} (φ : Flow T A), D.IsComplete (D.derivative φ)) →
    ∀ {A : C} (f : A ⟶ F.obj A) (φ ψ : Flow T A),
      D.IsSolution f φ.act → D.IsSolution f ψ.act → φ.act = ψ.act

end MonoidalDynamicSetting

namespace ConverseSetting

variable {F : C ⥤ C} {T E R : C} [MonObj T] [PosetalObject R] [PosetalObject (F.obj R)]

/-- **Open (Paper II, Lemma 7.4).** An equilibrium of a solution flow is an equilibrium of the
system: `0_1 ≫ F x* = x* ≫ f`. -/
def FlowEquilibriumIsSystemEquilibrium (D : ConverseSetting F T E R) : Prop :=
  ∀ {f : E ⟶ F.obj E} {φ : Flow T E}, D.IsSolution f φ.act → ∀ {x : 𝟙_ C ⟶ E},
    φ.IsEquilibrium x → D.zeroSys (𝟙_ C) ≫ F.map x = x ≫ f

/-- **Open (Paper II, Lemma 7.5).** For a `T`-complete system, an equilibrium of the system is an
equilibrium of its solution flow. -/
def SystemEquilibriumIsFlowEquilibrium (D : ConverseSetting F T E R) : Prop :=
  ∀ {f : E ⟶ F.obj E}, D.IsComplete f → ∀ {φ : Flow T E}, D.IsSolution f φ.act →
    ∀ {x : 𝟙_ C ⟶ E}, D.zeroSys (𝟙_ C) ≫ F.map x = x ≫ f → φ.IsEquilibrium x

end ConverseSetting

end LeanInterp.CategoricalLyapunov
