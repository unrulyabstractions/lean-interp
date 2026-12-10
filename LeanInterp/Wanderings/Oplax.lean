import LeanInterp.Wanderings.Diagram

/-!
# Interpretations are oplax transformations (Section 5, footnote 32)

Equation 5.12 gives an interpretation one 2-cell `φ_f : 𝘐_b ∘ 𝔻_t(f) ⇒ 𝔻_p(f) ∘ 𝘐_a` for
each of the five generating arrows `f` of the shape `𝒮`. Footnote 32 says that this makes an
interpretation an *oplax natural transformation* `diag(𝔼_t) ⇒ diag(𝔼_p)`. Such a
transformation needs a 2-cell at every arrow of `𝒮`, not only at the generators, and these
2-cells must fit together: the 2-cell at an identity arrow is the identity, and the 2-cell
at a composite arrow is the pasting of the 2-cells at its parts.

An arrow of `𝒮` is a path of generating arrows. We build the 2-cell at a path by pasting
the generator 2-cells one step at a time: at the path `p` followed by `e`, the component at
`x` is `φ_e` at the end of `p`, followed by `𝔻_p(e)` applied to the component of the 2-cell
at `p`. We then check Mathlib's three coherence axioms for `Oplax.OplaxTrans`. The 2-cell at a
one-step path is the gap itself, so nothing is lost.

The construction works for any quiver of generators and any two diagrams in `Cat`, so we do
it in that generality first (namespace `PathPasting`) and then specialize.

Notation. `t` marks the target explanation and `p` the proxy. `𝔻_t` and `𝔻_p` are their
diagrams: functors from the shape `𝒮` to the category of categories `Cat`. The shape has four
objects and five generating arrows (evaluation, observation, mechanism, analysis, synthesis).
A *transport* `𝘐_a : 𝔻_t(a) → 𝔻_p(a)` is the Lean field `app a`. A *gap* or *2-cell*
`φ_f` is a natural transformation between two composite functors; it is the Lean field `gap f`.
*Pasting* two 2-cells means composing them side by side along a common functor. In Lean, `≫`
composes left to right, so `Dt.map f ≫ app b` is the paper's `𝘐_b ∘ 𝔻_t(f)`. A path
`Path.cons p e` is the path `p` followed by the arrow `e`.

Main declarations:

* `PathPasting.pathGap`: the 2-cell pasted along a path.
* `PathPasting.toOplaxTrans`: the oplax transformation, with all coherence axioms proved.
* `PathPasting.toOplaxTrans_naturality_toPath`: at a generating arrow, the 2-cell is the gap.
* `Interpretation.toOplaxTrans`, `interpretationExtendsToOplax`: footnote 32.
* `Interpretation.toOplaxTrans_naturality_prediction`: at the arrow "evaluation, then
  mechanism", the pasted 2-cell is the prediction gap `φℤ` of Equation 5.13.
* `MechanismGapExample.oplax_prediction_component`: a non-strict example.

One technical point. Mathlib's `Paths.lift D` sends a path to a functor by recursion on the
path. We restate that recursion as `PathPasting.pathMap`, whose type mentions `D.obj a`
directly, because Lean's rewriting tactics work better with that type. The two agree by
definition (`PathPasting.pathMap_eq`).
-/

namespace Wanderings

open CategoryTheory

universe v u w w'

namespace PathPasting

variable {V : Type w} [Quiver.{w'} V]

/-- The functor `𝔻(p)` along a path `p` of generating arrows: the composite of the functors
at its steps. This is the same recursion as Mathlib's `Paths.lift D` (`pathMap_eq`). -/
def pathMap (D : V ⥤q Cat.{v, u}) {a b : V} (p : Quiver.Path a b) : D.obj a ⟶ D.obj b :=
  @Quiver.Path.rec V _ a (fun b _ => D.obj a ⟶ D.obj b) (𝟙 (D.obj a))
    (fun _ f ihp => ihp ≫ D.map f) b p

/-- `pathMap` is the action of `Paths.lift D` on arrows, by definition. -/
theorem pathMap_eq (D : V ⥤q Cat.{v, u}) {a b : V} (p : Quiver.Path a b) :
    (Paths.lift D).map p = pathMap D p := rfl

/-- The functor along a composite path is the composite of the functors. -/
theorem pathMap_comp (D : V ⥤q Cat.{v, u}) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    pathMap D (p.comp q) = pathMap D p ≫ pathMap D q :=
  (Paths.lift D).map_comp p q

/-- `pathMap_comp` on objects. -/
theorem pathMap_comp_obj (D : V ⥤q Cat.{v, u}) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) (x : D.obj a) :
    (pathMap D (p.comp q)).toFunctor.obj x =
      (pathMap D q).toFunctor.obj ((pathMap D p).toFunctor.obj x) :=
  congrArg (fun F : D.obj a ⟶ D.obj c => F.toFunctor.obj x) (pathMap_comp D p q)

/-- The cast identifying `𝔻(p then q then e)` with `𝔻(e)` applied to the cast for
`p then q`. It is the step `pathGapApp_comp` needs on both sides. -/
theorem eqToHom_pathMap_comp_cons (D : V ⥤q Cat.{v, u}) {a b c d : V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) (e : c ⟶ d) (y : D.obj a) :
    eqToHom (pathMap_comp_obj D p (q.cons e) y) =
      (D.map e).toFunctor.map (eqToHom (pathMap_comp_obj D p q y)) := by
  rw [eqToHom_map]
  rfl

/-! ### Pasting the generator 2-cells along a path -/

/- Throughout, `app a : 𝔻_t(a) → 𝔻_p(a)` are the transports and
`gap f : 𝘐_b ∘ 𝔻_t(f) ⇒ 𝔻_p(f) ∘ 𝘐_a` the 2-cells at the generating arrows (Equation 5.12). -/
variable {Dt Dp : V ⥤q Cat.{v, u}}
  (app : ∀ a, Dt.obj a ⟶ Dp.obj a)
  (gap : ∀ {a b : V} (f : a ⟶ b), Dt.map f ≫ app b ⟶ app a ≫ Dp.map f)

/-- **The component at `x` of the 2-cell pasted along a path** `p : a → b`. It goes from
`𝘐_b(𝔻_t(p)(x))` to `𝔻_p(p)(𝘐_a(x))`. On the empty path it is the identity. On `p` followed
by `e` it is the gap `φ_e` at `𝔻_t(p)(x)`, followed by `𝔻_p(e)` applied to the component
along `p`. -/
def pathGapApp {a : V} (x : Dt.obj a) : ∀ {b : V} (p : Quiver.Path a b),
    (app b).toFunctor.obj ((pathMap Dt p).toFunctor.obj x) ⟶
      (pathMap Dp p).toFunctor.obj ((app a).toFunctor.obj x)
  | _, .nil => 𝟙 _
  | _, .cons p e =>
      (gap e).toNatTrans.app ((pathMap Dt p).toFunctor.obj x) ≫
        (Dp.map e).toFunctor.map (pathGapApp x p)

/-- The pasted components are natural in `x`, because each gap is. -/
theorem pathGapApp_naturality {a : V} {x y : Dt.obj a} (u : x ⟶ y) :
    ∀ {b : V} (p : Quiver.Path a b),
    (app b).toFunctor.map ((pathMap Dt p).toFunctor.map u) ≫ pathGapApp app gap y p =
      pathGapApp app gap x p ≫ (pathMap Dp p).toFunctor.map ((app a).toFunctor.map u)
  | _, .nil => (Category.comp_id ((app a).toFunctor.map u)).trans
        (Category.id_comp ((app a).toFunctor.map u)).symm
  | c, .cons p e => by
      have h : (app c).toFunctor.map ((Dt.map e).toFunctor.map
            ((pathMap Dt p).toFunctor.map u)) ≫
            (gap e).toNatTrans.app ((pathMap Dt p).toFunctor.obj y) =
          (gap e).toNatTrans.app ((pathMap Dt p).toFunctor.obj x) ≫
            (Dp.map e).toFunctor.map ((app _).toFunctor.map ((pathMap Dt p).toFunctor.map u)) :=
        (gap e).toNatTrans.naturality ((pathMap Dt p).toFunctor.map u)
      have ih := pathGapApp_naturality u p
      -- Unfold one step of `pathGapApp` and of `pathMap` on `p.cons e`.
      change (app c).toFunctor.map ((Dt.map e).toFunctor.map ((pathMap Dt p).toFunctor.map u)) ≫
          ((gap e).toNatTrans.app ((pathMap Dt p).toFunctor.obj y) ≫
            (Dp.map e).toFunctor.map (pathGapApp app gap y p)) =
        ((gap e).toNatTrans.app ((pathMap Dt p).toFunctor.obj x) ≫
            (Dp.map e).toFunctor.map (pathGapApp app gap x p)) ≫
          (Dp.map e).toFunctor.map ((pathMap Dp p).toFunctor.map ((app a).toFunctor.map u))
      rw [reassoc_of% h, Category.assoc, ← Functor.map_comp, ih, Functor.map_comp]

/-- One step of the induction in `pathGapApp_comp`, in an arbitrary category. In that use,
`F` is `𝔻_p(e)` for the last arrow `e`, `m` is the cell pasted along `p` then `q`, `E` and `N`
are the casts that identify `𝔻(p then q)` with `𝔻(q) ∘ 𝔻(p)`, `A`, `P`, `Q` are the three
factors of the induction hypothesis `ih`, and `G₁`, `G₂` are the gap `φ_e` at the two ends of
the cast. The step pushes `ih` through `F` and slides the cast past `φ_e` by naturality. -/
theorem paste_step {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X₁ X₂ : D} {Y₁ Y₂ Y₃ Y₄ Y₅ : C}
    {m : Y₁ ⟶ Y₂} {E : Y₂ ⟶ Y₃} {A : Y₁ ⟶ Y₄} {P : Y₄ ⟶ Y₅} {Q : Y₅ ⟶ Y₃}
    {G₁ : X₁ ⟶ F.obj Y₁} {G₂ : X₂ ⟶ F.obj Y₄} {N : X₁ ⟶ X₂}
    (ih : m ≫ E = A ≫ P ≫ Q) (hnat : N ≫ G₂ = G₁ ≫ F.map A) :
    (G₁ ≫ F.map m) ≫ F.map E = N ≫ (G₂ ≫ F.map P) ≫ F.map Q := by
  rw [Category.assoc, ← F.map_comp, ih, Category.assoc, reassoc_of% hnat]
  simp only [Functor.map_comp]

/-- **Pasting is compatible with composing paths.** The 2-cell along `p` then `q` is the
2-cell along `q` (at the end of `p`), followed by `𝔻_p(q)` applied to the 2-cell along `p`,
up to the identification `𝔻(p then q) = 𝔻(q) ∘ 𝔻(p)`. This is the content of the coherence
axiom `naturality_comp`. We prove it by induction on `q`. -/
theorem pathGapApp_comp {a b : V} (x : Dt.obj a) (p : Quiver.Path a b) :
    ∀ {c : V} (q : Quiver.Path b c),
    pathGapApp app gap x (p.comp q) ≫ eqToHom (pathMap_comp_obj Dp p q ((app a).toFunctor.obj x)) =
      (app c).toFunctor.map (eqToHom (pathMap_comp_obj Dt p q x)) ≫
        pathGapApp app gap ((pathMap Dt p).toFunctor.obj x) q ≫
          (pathMap Dp q).toFunctor.map (pathGapApp app gap x p)
  | _, .nil => by
      change pathGapApp app gap x p ≫ 𝟙 _ =
        (app _).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ pathGapApp app gap x p
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.id_comp]
  | _, .cons q e => by
      have ih := pathGapApp_comp x p q
      have proxyCast := eqToHom_pathMap_comp_cons Dp p q e ((app a).toFunctor.obj x)
      have targetCast := eqToHom_pathMap_comp_cons Dt p q e x
      have hnat : (app _).toFunctor.map ((Dt.map e).toFunctor.map
            (eqToHom (pathMap_comp_obj Dt p q x))) ≫
            (gap e).toNatTrans.app ((pathMap Dt q).toFunctor.obj ((pathMap Dt p).toFunctor.obj x)) =
          (gap e).toNatTrans.app ((pathMap Dt (p.comp q)).toFunctor.obj x) ≫
            (Dp.map e).toFunctor.map ((app _).toFunctor.map
              (eqToHom (pathMap_comp_obj Dt p q x))) :=
        (gap e).toNatTrans.naturality _
      -- Unfold one step of `pathGapApp` and of `pathMap` on `q.cons e`.
      change ((gap e).toNatTrans.app ((pathMap Dt (p.comp q)).toFunctor.obj x) ≫
          (Dp.map e).toFunctor.map (pathGapApp app gap x (p.comp q))) ≫
          eqToHom (pathMap_comp_obj Dp p (q.cons e) ((app a).toFunctor.obj x)) =
        (app _).toFunctor.map (eqToHom (pathMap_comp_obj Dt p (q.cons e) x)) ≫
          ((gap e).toNatTrans.app ((pathMap Dt q).toFunctor.obj ((pathMap Dt p).toFunctor.obj x)) ≫
            (Dp.map e).toFunctor.map (pathGapApp app gap ((pathMap Dt p).toFunctor.obj x) q)) ≫
          (Dp.map e).toFunctor.map ((pathMap Dp q).toFunctor.map (pathGapApp app gap x p))
      -- The casts match the goal only up to unfolding `pathMap` on `cons`, hence `erw`.
      erw [proxyCast, targetCast]
      exact paste_step (Dp.map e).toFunctor ih hnat

/-- `pathGapApp_comp` in the form the coherence axiom `naturality_comp` takes. Each `𝟙 _` is
the component of one of Mathlib's associators or unitors in `Cat`, which are identities. -/
theorem pathGapApp_comp_coherence {a b c : V} (x : Dt.obj a) (p : Quiver.Path a b)
    (q : Quiver.Path b c) :
    pathGapApp app gap x (p.comp q) ≫
        (eqToHom (pathMap_comp Dp p q)).toNatTrans.app ((app a).toFunctor.obj x) =
      (app c).toFunctor.map ((eqToHom (pathMap_comp Dt p q)).toNatTrans.app x) ≫ 𝟙 _ ≫
        pathGapApp app gap ((pathMap Dt p).toFunctor.obj x) q ≫ 𝟙 _ ≫
          (pathMap Dp q).toFunctor.map (pathGapApp app gap x p) ≫ 𝟙 _ := by
  rw [Cat.eqToHom_app, Cat.eqToHom_app]
  simp only [Category.id_comp, Category.comp_id]
  exact pathGapApp_comp app gap x p q

/-- The coherence axiom `naturality_id` on components: the 2-cell at an identity arrow is the
identity. The `𝟙 _` are again the identity components of unitors. -/
theorem pathGapApp_id_coherence {a : V} (x : Dt.obj a) :
    pathGapApp app gap x (Quiver.Path.nil : Quiver.Path a a) ≫ 𝟙 _ =
      (app a).toFunctor.map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.id_comp]
  rfl

/-- The axiom `naturality_naturality` on components. The only 2-cells of the shape are
identities, so it reduces to `𝘐_b` preserving identities. -/
theorem pathGapApp_naturality_coherence {a b : V} (x : Dt.obj a) (p : Quiver.Path a b) :
    (app b).toFunctor.map (𝟙 ((pathMap Dt p).toFunctor.obj x)) ≫ pathGapApp app gap x p =
      pathGapApp app gap x p ≫ 𝟙 _ := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- **The 2-cell pasted along a path** `p : a → b`:
`φ_p : 𝘐_b ∘ 𝔻_t(p) ⇒ 𝔻_p(p) ∘ 𝘐_a` (footnote 32, the direction of Equation 5.12). -/
def pathGap {a b : V} (p : Quiver.Path a b) :
    pathMap Dt p ≫ app b ⟶ app a ≫ pathMap Dp p :=
  NatTrans.toCatHom₂
    { app := fun x => pathGapApp app gap x p
      naturality := fun _ _ u => pathGapApp_naturality app gap u p }

/-- **The oplax transformation of footnote 32.** Its components are the transports, its 2-cell
at an arrow of the free category is the pasted 2-cell `pathGap`, and all three coherence
axioms of Mathlib's `Oplax.OplaxTrans` hold. -/
def toOplaxTrans :
    Oplax.OplaxTrans (Paths.lift Dt).toOplaxFunctor' (Paths.lift Dp).toOplaxFunctor' where
  app a := app a.as
  naturality f := pathGap app gap f.as
  naturality_naturality := by
    -- The arrows of the shape are wrapped by `LocallyDiscrete`; `.as` unwraps them. Its only
    -- 2-cells are identities, so `η` is one.
    intro a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 f)]
    apply Cat.Hom₂.ext
    ext x
    exact pathGapApp_naturality_coherence app gap x f.as
  naturality_id := by
    intro a
    apply Cat.Hom₂.ext
    ext x
    exact pathGapApp_id_coherence app gap x
  naturality_comp := by
    intro a b c f g
    apply Cat.Hom₂.ext
    ext x
    exact pathGapApp_comp_coherence app gap x f.as g.as

/-- **Nothing is lost at the generators.** At a generating arrow `f`, seen as a path of length
one, the 2-cell of `toOplaxTrans` is the given gap `φ_f`. The types differ only by the
definitional identification `𝔻(f as a path) = 𝔻(f)`, hence the heterogeneous equality. -/
theorem toOplaxTrans_naturality_toPath {a b : V} (f : a ⟶ b) :
    HEq ((toOplaxTrans app gap).naturality ⟨(Paths.of V).map f⟩) (gap f) := by
  apply heq_of_eq
  apply Cat.Hom₂.ext
  ext x
  -- The pasted cell along a one-step path is `φ_f` followed by `𝔻_p(f)` of an identity.
  have gapThenIdentity (y : Dt.obj a) :
      (gap f).toNatTrans.app y ≫ (Dp.map f).toFunctor.map (𝟙 _) = (gap f).toNatTrans.app y := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  exact gapThenIdentity x

end PathPasting

/-! ### Interpretations (footnote 32) -/

/-- **A transformation on generators as an oplax transformation** (footnote 32). The data
of Equation 5.12 on the five generating arrows extends to all arrows of the shape `𝒮`. -/
def GeneratorTransformation.toOplaxTrans {Dt Dp : ShapeObject ⥤q Cat.{v, u}}
    {hIndex : Dt.obj .index = Dp.obj .index} (A : GeneratorTransformation Dt Dp hIndex) :
    Oplax.OplaxTrans (Paths.lift Dt).toOplaxFunctor' (Paths.lift Dp).toOplaxFunctor' :=
  PathPasting.toOplaxTrans A.app A.gap

variable {Index Xt Yt Zt Xp Yp Zp : Type u} [Category.{v} Index] [Category.{v} Xt]
  [Category.{v} Yt] [Category.{v} Zt] [Category.{v} Xp] [Category.{v} Yp] [Category.{v} Zp]
  {Et : Explanation Index Xt Yt Zt} {Ep : Explanation Index Xp Yp Zp}

/-- **An interpretation as an oplax transformation** `diag(𝔼_t) ⇒ diag(𝔼_p)` (footnote 32).
Its components are the transports `𝘐𝕏, 𝘐𝕐, 𝘐ℤ` (and the identity at `ℐ`), and its 2-cells at
the generating arrows are the gaps `φ𝕏, φ𝕐, φ𝕄, φΔ, φΣ`. -/
def Interpretation.toOplaxTrans (I : Interpretation Et Ep) :
    Oplax.OplaxTrans Et.diagram.toOplaxFunctor' Ep.diagram.toOplaxFunctor' :=
  I.toGeneratorTransformation.toOplaxTrans

/-- **Footnote 32, proved.** "This is an oplax natural transformation, so interpretations are
the arrows of the oplax version of `[𝒮, Cat]`." Every interpretation extends to a Mathlib
`Oplax.OplaxTrans` between the diagrams, whose components are the transports and whose
2-cells at the generating arrows are the gaps. No hypothesis is added. The statement
`InterpretationExtendsToOplax` is in `Diagram`; this theorem is its proof. -/
theorem interpretationExtendsToOplax : InterpretationExtendsToOplax.{v, u} :=
  fun I => ⟨I.toOplaxTrans, fun _ => rfl, fun f =>
    PathPasting.toOplaxTrans_naturality_toPath _ (fun f => I.toGeneratorTransformation.gap f) f⟩

/-- The arrow "evaluation, then mechanism" of the shape. The diagram sends it to the
prediction functor `ℤ = 𝕄 ∘ 𝕏` (`Explanation.diagram_map_prediction`). -/
def evaluationThenMechanism :
    (Paths.of ShapeObject).obj .index ⟶ (Paths.of ShapeObject).obj .prediction :=
  (Paths.of ShapeObject).map ShapeArrow.evaluation ≫ (Paths.of ShapeObject).map ShapeArrow.mechanism

/-- **The pasted 2-cell at `ℤ` is the prediction gap** (footnote 32 and Equation 5.13). At
the arrow "evaluation, then mechanism", the 2-cell of the oplax transformation is the
canonical `φℤ = (id_{𝕄_p} ∗ φ𝕏) · (φ𝕄 ∗ id_{𝕏_t})` of Equation 5.13. So the pasting the
oplax structure forces is the one the paper chose. -/
theorem Interpretation.toOplaxTrans_naturality_prediction (I : Interpretation Et Ep) (i : Index) :
    (I.toOplaxTrans.naturality (a := ⟨.index⟩) (b := ⟨.prediction⟩)
      ⟨evaluationThenMechanism⟩).toNatTrans.app i =
      I.predictionGap.app i := by
  -- Both sides unfold to the same composite; the left one carries `𝕄_p` of an identity.
  have pasted : I.mechanismGap.app (Et.evaluation.obj i) ≫
      Ep.mechanism.map (I.evaluationGap.app i ≫ Ep.evaluation.map (𝟙 i)) =
        I.predictionGap.app i := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Interpretation.predictionGap_app]
  exact pasted

namespace MechanismGapExample

/-- **A non-strict example.** Take the interpretation of `selfExplanation` in itself whose
mechanism gap is multiplication by `2` (all other data are identities). Its oplax
transformation has, at the arrow "evaluation, then mechanism", the 2-cell "multiply by `2`".
In `SingleObj ℕ` the arrows are natural numbers under multiplication, so the identity arrow
is `1`. The 2-cell `2` is therefore not the identity: this interpretation is not strict, and
the oplax structure carries real information. -/
theorem oplax_prediction_component :
    (((identityInterpretation.withMechanismGap (scalarGap 2)).toOplaxTrans.naturality
      (a := ⟨.index⟩) (b := ⟨.prediction⟩) ⟨evaluationThenMechanism⟩).toNatTrans.app
        (SingleObj.star ℕ) : ℕ) = (2 : ℕ) := by
  rw [Interpretation.toOplaxTrans_naturality_prediction]
  rfl

end MechanismGapExample

end Wanderings
