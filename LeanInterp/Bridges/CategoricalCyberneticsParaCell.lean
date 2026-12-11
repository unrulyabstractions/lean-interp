import LeanInterp.CategoricalCybernetics.ParaLaws
import LeanInterp.GradientLearning.ParaCell

/-!
# Bridge: Cruttwell's `Para(M)` is `Para` of the self-action

Cruttwell, Gavranović, Ghani, Wilson and Zanasi define `Para(M)` for a monoidal category `M`
(`GradientLearning.ParaCell`). Capucci et al. define `Para(C)` for a category `C` acted on by `M`
(`CategoricalCybernetics.ParaHom`). A monoidal category acts on itself by the tensor product, and
we show that the first construction is the second one for this action.

* `toParaHom`, `ofParaHom`: the two translations, inverse to each other.
* `toParaHom_comp`, `toParaHom_id`: composition and identities agree (by `rfl`).
* `toParaHom_equiv_iff`: the two notions of equality up to reparametrisation agree.
* `toParaHom_reparam`: reparametrisation agrees.

So every law that holds for the general `ParaHom` also holds for `ParaCell`, and the paper of
Capucci et al. generalises the construction used for gradient-based learning.
-/

namespace LeanInterp.Bridges

open CategoryTheory MonoidalCategory

universe v u

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- **A cell of Cruttwell's `Para(M)` as a cell of `Para` for the self-action.** -/
def toParaHom {A B : M} (f : GradientLearning.ParaCell M A B) :
    CategoricalCybernetics.ParaHom M A B := ⟨f.param, f.map⟩

/-- **A cell of `Para` for the self-action as a cell of Cruttwell's `Para(M)`.** -/
def ofParaHom {A B : M} (f : CategoricalCybernetics.ParaHom M A B) :
    GradientLearning.ParaCell M A B := ⟨f.param, f.map⟩

/-- The two translations are inverse. -/
theorem ofParaHom_toParaHom {A B : M} (f : GradientLearning.ParaCell M A B) :
    ofParaHom (toParaHom f) = f := rfl

/-- The two translations are inverse. -/
theorem toParaHom_ofParaHom {A B : M} (f : CategoricalCybernetics.ParaHom M A B) :
    toParaHom (ofParaHom f) = f := rfl

/-- **Composition agrees**: the parameters are `n ⊗ m` and the map is
`α ; (n ◁ f) ; g` in both constructions. -/
theorem toParaHom_comp {A B C : M} (f : GradientLearning.ParaCell M A B)
    (g : GradientLearning.ParaCell M B C) :
    toParaHom (f.comp g) = (toParaHom f).comp (toParaHom g) := rfl

/-- **Identities agree.** -/
theorem toParaHom_id (A : M) :
    toParaHom (GradientLearning.ParaCell.id A) = CategoricalCybernetics.ParaHom.id A := rfl

/-- **Equality up to reparametrisation agrees**: both ask for an isomorphism of parameters that
carries one map to the other. -/
theorem toParaHom_equiv_iff {A B : M} (f g : GradientLearning.ParaCell M A B) :
    f.Equiv g ↔ (toParaHom f).Equiv (toParaHom g) := Iff.rfl

/-- **Reparametrisation agrees** (Definition 2.3 against Remark 3). -/
theorem toParaHom_reparam {A B : M} (f : GradientLearning.ParaCell M A B) {Q : M}
    (r : Q ⟶ f.param) : toParaHom (f.reparam r) = (toParaHom f).reparam r := rfl

end LeanInterp.Bridges
