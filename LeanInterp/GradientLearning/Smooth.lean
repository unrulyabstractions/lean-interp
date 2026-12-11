import LeanInterp.GradientLearning.Euclid
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# The category `Smooth` (Cruttwell, Gavranović, Ghani, Wilson and Zanasi, Examples 2.2 and 2.8)

The objects are Euclidean spaces and the morphisms are smooth maps. The paper writes the objects
as natural numbers `n` standing for `ℝⁿ`. We use bundled inner product spaces instead, so that
the product of two objects is again an object (`Euclid.prod`, the `L²` product).

* `SmoothCat`: the category of Euclidean spaces and smooth maps.
* `SmoothCat.instCartesianMonoidalCategory`: the cartesian structure. The product is
  `Euclid.prod` and the terminal object is `Euclid.unit = ℝ⁰`.
-/

open CategoryTheory Limits MonoidalCategory
open scoped ContDiff

namespace LeanInterp.GradientLearning

namespace Euclid

namespace Smooth

variable {U V W : Euclid}

/-- Smooth maps are equal when their underlying functions are. -/
@[ext] theorem ext {f g : Smooth V W} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; simpa using h

/-- The identity smooth map. -/
protected def id (V : Euclid) : Smooth V V := ⟨_root_.id, contDiff_id⟩

/-- The composite of two smooth maps. -/
protected def comp (f : Smooth U V) (g : Smooth V W) : Smooth U W :=
  ⟨g.toFun ∘ f.toFun, g.smooth.comp f.smooth⟩

/-- First projection `V ⊕₂ W → V` is smooth. -/
theorem contDiff_fst (V W : Euclid) :
    ContDiff ℝ ∞ (fun x : WithLp 2 (V × W) ↦ (WithLp.ofLp x).1) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V W).contDiff.fst

/-- Second projection `V ⊕₂ W → W` is smooth. -/
theorem contDiff_snd (V W : Euclid) :
    ContDiff ℝ ∞ (fun x : WithLp 2 (V × W) ↦ (WithLp.ofLp x).2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V W).contDiff.snd

/-- Pairing `V → V ⊕₂ W` of two smooth maps is smooth. -/
theorem contDiff_toLp {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {V W : Euclid}
    {f : T → V} {g : T → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t ↦ (WithLp.toLp 2 (f t, g t) : WithLp 2 (V × W))) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.contDiff.comp (hf.prodMk hg)

end Smooth

end Euclid

/-- **The category `Smooth`** (Example 2.2): Euclidean spaces and smooth maps. -/
instance SmoothCat : Category Euclid where
  Hom V W := Euclid.Smooth V W
  id V := Euclid.Smooth.id V
  comp f g := Euclid.Smooth.comp f g

noncomputable section

namespace SmoothCat

variable {U V W : Euclid}

/-- The identity morphism of `SmoothCat` is the identity function. -/
@[simp] theorem id_apply (v : V) : (𝟙 V : V ⟶ V).toFun v = v := rfl

/-- Composition in `SmoothCat` is composition of functions. -/
@[simp] theorem comp_apply (f : U ⟶ V) (g : V ⟶ W) (u : U) :
    (f ≫ g).toFun u = g.toFun (f.toFun u) := rfl

/-- The projection `V ⊕₂ W → V`. -/
def fst (V W : Euclid) : Euclid.prod V W ⟶ V :=
  ⟨fun x ↦ (WithLp.ofLp x).1, Euclid.Smooth.contDiff_fst V W⟩

/-- The projection `V ⊕₂ W → W`. -/
def snd (V W : Euclid) : Euclid.prod V W ⟶ W :=
  ⟨fun x ↦ (WithLp.ofLp x).2, Euclid.Smooth.contDiff_snd V W⟩

/-- Pairing of two smooth maps. -/
def lift {T : Euclid} (f : T ⟶ V) (g : T ⟶ W) : T ⟶ Euclid.prod V W :=
  ⟨fun t ↦ WithLp.toLp 2 (f.toFun t, g.toFun t), Euclid.Smooth.contDiff_toLp f.smooth g.smooth⟩

/-- The unique map to the zero space. -/
def toUnit (V : Euclid) : V ⟶ Euclid.unit := ⟨fun _ ↦ 0, contDiff_const⟩

/-- `ℝ⁰` is terminal. -/
def isTerminalUnit : IsTerminal Euclid.unit :=
  IsTerminal.ofUniqueHom toUnit fun _ _ ↦ Euclid.Smooth.ext (funext fun _ ↦
    @Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) inferInstance _ _)

/-- `V ⊕₂ W` is the categorical product. -/
def isLimitProd (V W : Euclid) : IsLimit (BinaryFan.mk (fst V W) (snd V W)) :=
  BinaryFan.isLimitMk (fun s ↦ lift s.fst s.snd) (fun _ ↦ rfl) (fun _ ↦ rfl) fun s m h₁ h₂ ↦
    Euclid.Smooth.ext (funext fun t ↦ by
      have h₁' := congrArg (fun k : _ ⟶ V ↦ k.toFun t) h₁
      have h₂' := congrArg (fun k : _ ⟶ W ↦ k.toFun t) h₂
      exact WithLp.ofLp_injective 2 (Prod.ext h₁' h₂'))

/-- **`Smooth` is cartesian monoidal** with product `Euclid.prod` and unit `ℝ⁰`. -/
instance instCartesianMonoidalCategory : CartesianMonoidalCategory Euclid :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨_, isTerminalUnit⟩ fun V W ↦ ⟨_, isLimitProd V W⟩

end SmoothCat

end

end LeanInterp.GradientLearning
