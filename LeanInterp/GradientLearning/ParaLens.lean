import LeanInterp.GradientLearning.SmoothCRDC
import LeanInterp.GradientLearning.LensMonoidal
import LeanInterp.GradientLearning.ParaCell

/-!
# Parametrised lenses and gradient update
(Cruttwell, Gavranović, Ghani, Wilson and Zanasi, Sections 2.3, 3 and 4.1)

* `SmoothCat.paraR`: **`Para(R)`** (equation 8). A parametrised smooth map `(P, f)` becomes the
  parametrised lens `((P, P), R(f))`.
* `SmoothCat.scaleMap`, `SmoothCat.rateLens`: the learning rate `α` (Definition 3.8, Example 3.9):
  the lens with `get = 1` and `put(b, b') = α b'`.
* `SmoothCat.updateLens`: the **gradient update** lens `G` (Definition 3.11) with `get = 1` and
  `put(p, p') = p + p'`.
* `SmoothCat.reparam_put`: reparametrising a model by `G` gives the put map
  `((p, a), w) ↦ (p + p', a')` where `(p', a') = R[f](p, a, w)`.
* `SmoothCat.supervisedPut`: the put map of the closed system of Example 4.1.

Not formalised: the full closed system as one composite of model, loss and rate lenses (it needs
RD.4 for the pairing of the target `b_t` with the model output), momentum (Example 3.15) and deep
dreaming (Example 4.5).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace LeanInterp.GradientLearning

namespace SmoothCat

/-- **`Para(R)`** (equation 8): `R` applied to the map part of a parametrised smooth map. -/
noncomputable def paraR {A B : Euclid} (f : ParaCell Euclid A B) :
    ParaCell (Lens Euclid) ⟨A, A⟩ ⟨B, B⟩ :=
  ⟨⟨f.param, f.param⟩, rLens.map f.map⟩

/-- Scaling by a real number, as a smooth map. -/
noncomputable def scaleMap (V : Euclid) (α : ℝ) : V ⟶ V :=
  ⟨fun x ↦ α • x, contDiff_const.smul contDiff_id⟩

/-- **Learning rate** `α` (Definitions 3.8 and 3.9): `get = 1`, `put(b, b') = α b'`. -/
noncomputable def rateLens (B : Euclid) (α : ℝ) : (⟨B, B⟩ : Lens Euclid) ⟶ ⟨B, B⟩ :=
  ⟨𝟙 B, snd B B ≫ scaleMap B α⟩

/-- **Gradient update** (Definition 3.11): `get = 1`, `put(p, p') = p + p'`. -/
noncomputable def updateLens (P : Euclid) : (⟨P, P⟩ : Lens Euclid) ⟶ ⟨P, P⟩ :=
  ⟨𝟙 P, fst P P + snd P P⟩

/-- The put map of the rate lens multiplies by `α`. -/
theorem rateLens_put_apply (B : Euclid) (α : ℝ) (b b' : B.carrier) :
    (rateLens B α).put.toFun (WithLp.toLp 2 (b, b')) = α • b' := rfl

/-- The put map of the gradient update adds. -/
theorem updateLens_put_apply (P : Euclid) (p p' : P.carrier) :
    (updateLens P).put.toFun (WithLp.toLp 2 (p, p')) = p + p' := rfl

/-- **Reparametrising a model by the gradient update** (Example 4.1): the put map of
`(G ⊗ 1) ; R(f)` sends `((p, a), w)` to `(p + p', a')`, where `(p', a') = R[f](p, a, w)`. -/
theorem reparam_put {P A B : Euclid} (f : (P ⊗ A : Euclid) ⟶ B) (p : P.carrier)
    (a : A.carrier) (w : B.carrier) :
    ((updateLens P ▷ (⟨A, A⟩ : Lens Euclid)) ≫ rLens.map f).put.toFun
        (WithLp.toLp 2 (WithLp.toLp 2 (p, a), w)) =
      WithLp.toLp 2 (p + ((reverse f).toFun (WithLp.toLp 2 (WithLp.toLp 2 (p, a), w))).ofLp.1,
        ((reverse f).toFun (WithLp.toLp 2 (WithLp.toLp 2 (p, a), w))).ofLp.2) := by
  rfl

/-- **Put map of the closed supervised system** (Example 4.1): for input `a`, parameter `p`,
target `b_t` and learning rate `α`, `put(a, p, b_t) = p + p'` where
`(p', a') = R[f](p, a, α · (f(p, a) - b_t))`. -/
noncomputable def supervisedPut {P A B : Euclid} (f : (P ⊗ A : Euclid) ⟶ B) (α : ℝ)
    (a : A.carrier) (p : P.carrier) (bt : B.carrier) : P.carrier :=
  p + ((reverse f).toFun (WithLp.toLp 2 (WithLp.toLp 2 (p, a),
    α • (f.toFun (WithLp.toLp 2 (p, a)) - bt)))).ofLp.1


end SmoothCat

end LeanInterp.GradientLearning
