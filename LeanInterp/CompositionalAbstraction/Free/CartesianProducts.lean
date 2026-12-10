import LeanInterp.CompositionalAbstraction.Free.CartesianUniversal
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# The canonical functor out of `Cart(S)` preserves products (Definition 50, Cartesian case)

`Free/CartesianUniversal.lean` builds the canonical functor `F : Cart(S) → C` of an interpretation
and shows that it preserves projections onto single variables and tuples into lists. This file
shows that `F` also preserves the Cartesian monoidal structure of `Cart(S)` from
`Free/CartesianMonoidal.lean`: the product `X ⊗ Y = X ++ Y`, its two projections, its pairing,
and the terminal object.

The product of `X ++ Y` in `C` is the right fold over the concatenated list. It is not the same
object as the product of the fold over `X` with the fold over `Y`, only isomorphic to it
(`appendIso`). Under this isomorphism:

* `F` sends the first and second projections of `Cart(S)` to those of `C` (`functor_map_fst`,
  `functor_map_snd`);
* `F` sends a pairing to the pairing of the images (`functor_map_lift`);
* `F` sends the empty list to the unit `𝟙`, which is terminal.

So `F` preserves binary products and the terminal object, hence all finite products, in the
sense of Mathlib (`CartInterp.preservesFiniteProducts`).
-/

namespace CompositionalAbstraction.Free

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe u v w

section Append

variable {S : CausalSignature.{u}} {C : Type w} [Category.{v} C] [CartesianMonoidalCategory C]
  (A : S.Var → C)

open FreeCart (leftPos rightPos getElem_leftPos getElem_rightPos)

/-- Projections at equal positions agree, after moving their targets to a common object. -/
theorem listProj_eqToHom_congr {L : List S.Var} {i i' : Fin L.length} (e : i = i') {B : C}
    (h : A L[i] = B) (h' : A L[i'] = B) :
    listProj A L i ≫ eqToHom h = listProj A L i' ≫ eqToHom h' := by
  subst e
  rfl

/-- A position of `X ++ Y` that is not a left position, read as a position of `Y`. -/
def rightIndex (X Y : List S.Var) (k : Fin (X ++ Y).length) (h : ¬ k.val < X.length) :
    Fin Y.length :=
  ⟨k - X.length, by have := k.isLt; simp only [List.length_append] at this; omega⟩

/-- The right position of the index `rightIndex k` is `k` itself. -/
theorem rightPos_rightIndex (X Y : List S.Var) (k : Fin (X ++ Y).length)
    (h : ¬ k.val < X.length) : rightPos X Y (rightIndex X Y k h) = k :=
  Fin.ext (by simp only [rightPos, rightIndex]; omega)

/-- **Split** the product over `X ++ Y` into the product over `X` times the product over `Y`:
read the left positions into the first factor and the right positions into the second. -/
def appendSplit (X Y : List S.Var) : listProd A (X ++ Y) ⟶ listProd A X ⊗ listProd A Y :=
  lift (listLift A X fun i ↦ listProj A (X ++ Y) (leftPos X Y i) ≫
      eqToHom (congrArg A (getElem_leftPos X Y i)))
    (listLift A Y fun j ↦ listProj A (X ++ Y) (rightPos X Y j) ≫
      eqToHom (congrArg A (getElem_rightPos X Y j)))

/-- **Merge** the product over `X` and the product over `Y` into the product over `X ++ Y`:
position `k` reads from the first factor when `k` is a left position, and from the second
otherwise. -/
def appendMerge (X Y : List S.Var) : listProd A X ⊗ listProd A Y ⟶ listProd A (X ++ Y) :=
  listLift A (X ++ Y) fun k ↦
    if h : k.val < X.length then
      fst _ _ ≫ listProj A X ⟨k, h⟩ ≫ eqToHom (congrArg A (List.getElem_append_left h).symm)
    else
      snd _ _ ≫ listProj A Y (rightIndex X Y k h) ≫
        eqToHom (congrArg A ((getElem_rightPos X Y _).symm.trans
          (congrArg (fun k : Fin (X ++ Y).length ↦ (X ++ Y)[k]) (rightPos_rightIndex X Y k h))))

/-- Splitting, then projecting onto position `i` of `X`, projects onto the matching left
position of `X ++ Y`. -/
@[reassoc]
theorem appendSplit_fst_listProj (X Y : List S.Var) (i : Fin X.length) :
    appendSplit A X Y ≫ fst _ _ ≫ listProj A X i =
      listProj A (X ++ Y) (leftPos X Y i) ≫ eqToHom (congrArg A (getElem_leftPos X Y i)) := by
  simp only [appendSplit, lift_fst_assoc, listLift_listProj]

/-- Splitting, then projecting onto position `j` of `Y`, projects onto the matching right
position of `X ++ Y`. -/
@[reassoc]
theorem appendSplit_snd_listProj (X Y : List S.Var) (j : Fin Y.length) :
    appendSplit A X Y ≫ snd _ _ ≫ listProj A Y j =
      listProj A (X ++ Y) (rightPos X Y j) ≫ eqToHom (congrArg A (getElem_rightPos X Y j)) := by
  simp only [appendSplit, lift_snd_assoc, listLift_listProj]

/-- Merging, then projecting onto a left position of `X ++ Y`, reads the first factor. -/
theorem appendMerge_listProj_left (X Y : List S.Var) (i : Fin X.length) :
    appendMerge A X Y ≫ listProj A (X ++ Y) (leftPos X Y i) =
      fst _ _ ≫ listProj A X i ≫ eqToHom (congrArg A (getElem_leftPos X Y i)).symm := by
  rw [appendMerge, listLift_listProj,
    dite_eq_left (show (leftPos X Y i).val < X.length from i.isLt)]
  rfl

/-- Merging, then projecting onto a right position of `X ++ Y`, reads the second factor. -/
theorem appendMerge_listProj_right (X Y : List S.Var) (j : Fin Y.length) :
    appendMerge A X Y ≫ listProj A (X ++ Y) (rightPos X Y j) =
      snd _ _ ≫ listProj A Y j ≫ eqToHom (congrArg A (getElem_rightPos X Y j)).symm := by
  have h : ¬ (rightPos X Y j).val < X.length := by simp [rightPos]
  rw [appendMerge, listLift_listProj, dite_eq_right h]
  exact congrArg _ (listProj_eqToHom_congr A (Fin.ext (by simp [rightIndex, rightPos])) _ _)

/-- Splitting, then merging, does nothing. -/
theorem appendSplit_merge (X Y : List S.Var) : appendSplit A X Y ≫ appendMerge A X Y = 𝟙 _ :=
  listProd_hom_ext A _ fun k ↦ by
    rw [Category.assoc, Category.id_comp, appendMerge, listLift_listProj]
    split_ifs with h
    · rw [appendSplit_fst_listProj_assoc, eqToHom_trans]
      exact (listProj_eqToHom_congr A rfl _ rfl).trans (Category.comp_id _)
    · rw [appendSplit_snd_listProj_assoc, eqToHom_trans]
      exact (listProj_eqToHom_congr A (rightPos_rightIndex X Y k h) _ rfl).trans
        (Category.comp_id _)

/-- Merging, then splitting, does nothing. -/
theorem appendMerge_split (X Y : List S.Var) : appendMerge A X Y ≫ appendSplit A X Y = 𝟙 _ := by
  ext
  · refine listProd_hom_ext A _ fun i ↦ ?_
    rw [Category.assoc, Category.assoc, appendSplit_fst_listProj, Category.id_comp,
      ← Category.assoc, appendMerge_listProj_left, Category.assoc, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  · refine listProd_hom_ext A _ fun j ↦ ?_
    rw [Category.assoc, Category.assoc, appendSplit_snd_listProj, Category.id_comp,
      ← Category.assoc, appendMerge_listProj_right, Category.assoc, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]

/-- **The product over `X ++ Y` is the product over `X` times the product over `Y`.** -/
def appendIso (X Y : List S.Var) : listProd A (X ++ Y) ≅ listProd A X ⊗ listProd A Y where
  hom := appendSplit A X Y
  inv := appendMerge A X Y
  hom_inv_id := appendSplit_merge A X Y
  inv_hom_id := appendMerge_split A X Y

end Append

namespace CartInterp

variable {S : CausalSignature.{u}} {C : Type w} [Category.{v} C] [CartesianMonoidalCategory C]
  (I : CartInterp S C)

/-- The meaning of a retyped term is the meaning of the term, retyped in `C`. -/
theorem termMap_cast {X : List S.Var} {V W : S.Var} (h : V = W) (t : Term S X V) :
    I.termMap (t.cast h) = I.termMap t ≫ eqToHom (congrArg I.obj h) := by
  subst h
  simp

/-- **The canonical functor preserves the first projection**: the image of `X ⊗ Y → X` is the
split `appendIso`, then the first projection of `C`. -/
theorem functor_map_fst (X Y : FreeCart S) :
    I.functor.map (fst X Y) = (appendIso I.obj X.vars Y.vars).hom ≫ fst _ _ :=
  listProd_hom_ext I.obj _ fun i ↦ by
    refine (I.functor_map_comp_listProj _ i).trans ?_
    refine Eq.trans ?_
      ((Category.assoc _ _ _).trans (appendSplit_fst_listProj I.obj X.vars Y.vars i)).symm
    rw [FreeCart.fst_eq]
    exact I.termMap_cast _ _

/-- **The canonical functor preserves the second projection**: the image of `X ⊗ Y → Y` is the
split `appendIso`, then the second projection of `C`. -/
theorem functor_map_snd (X Y : FreeCart S) :
    I.functor.map (snd X Y) = (appendIso I.obj X.vars Y.vars).hom ≫ snd _ _ :=
  listProd_hom_ext I.obj _ fun j ↦ by
    refine (I.functor_map_comp_listProj _ j).trans ?_
    refine Eq.trans ?_
      ((Category.assoc _ _ _).trans (appendSplit_snd_listProj I.obj X.vars Y.vars j)).symm
    rw [FreeCart.snd_eq]
    exact I.termMap_cast _ _

/-- **The canonical functor preserves pairing**: the image of the pairing of `f` and `g`,
followed by the split `appendIso`, is the pairing in `C` of the images of `f` and `g`. -/
theorem functor_map_lift {T X Y : FreeCart S} (f : T ⟶ X) (g : T ⟶ Y) :
    I.functor.map (lift f g) ≫ (appendIso I.obj X.vars Y.vars).hom =
      lift (I.functor.map f) (I.functor.map g) := by
  ext
  · refine ((Category.assoc _ _ _).trans ?_).trans (lift_fst _ _).symm
    exact (congrArg (I.functor.map (lift f g) ≫ ·) (I.functor_map_fst X Y).symm).trans
      ((I.functor.map_comp _ _).symm.trans (congrArg I.functor.map (lift_fst f g)))
  · refine ((Category.assoc _ _ _).trans ?_).trans (lift_snd _ _).symm
    exact (congrArg (I.functor.map (lift f g) ≫ ·) (I.functor_map_snd X Y).symm).trans
      ((I.functor.map_comp _ _).symm.trans (congrArg I.functor.map (lift_snd f g)))

/-- The canonical functor sends the unit of `Cart(S)`, the empty list, to the unit of `C`. -/
theorem functor_obj_tensorUnit : I.functor.obj (𝟙_ (FreeCart S)) = 𝟙_ C := rfl

/-- The canonical functor preserves binary products. -/
instance preservesLimit_pair (X Y : FreeCart S) : PreservesLimit (pair X Y) I.functor :=
  preservesLimit_of_preserves_limit_cone (tensorProductIsBinaryProduct X Y) <|
    (isLimitMapConeBinaryFanEquiv _ _ _).symm <|
      IsLimit.ofIsoLimit (tensorProductIsBinaryProduct _ _) <|
        BinaryFan.ext (appendIso I.obj X.vars Y.vars).symm
          ((Iso.inv_hom_id_assoc _ _).symm.trans
            (congrArg ((appendIso I.obj X.vars Y.vars).inv ≫ ·) (I.functor_map_fst X Y).symm))
          ((Iso.inv_hom_id_assoc _ _).symm.trans
            (congrArg ((appendIso I.obj X.vars Y.vars).inv ≫ ·) (I.functor_map_snd X Y).symm))

/-- The canonical functor preserves the terminal object. -/
instance preservesLimit_empty : PreservesLimit (Functor.empty.{0} (FreeCart S)) I.functor :=
  preservesLimit_of_preserves_limit_cone FreeCart.terminalCone.isLimit <|
    (isLimitMapConeEmptyConeEquiv _ _).symm isTerminalTensorUnit

/-- The canonical functor preserves all limits of pairs. -/
instance preservesLimitsOfShape_pair :
    PreservesLimitsOfShape (Discrete WalkingPair) I.functor :=
  ⟨fun {K} ↦ preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩

/-- The canonical functor preserves all limits of the empty diagram. -/
instance preservesLimitsOfShape_empty : PreservesLimitsOfShape (Discrete PEmpty.{1}) I.functor :=
  preservesLimitsOfShape_pempty_of_preservesTerminal _

/-- **The canonical functor preserves finite products** (Definition 50, Cartesian case). This is
the Mathlib form of "the functor given by the universal property is Cartesian". -/
instance preservesFiniteProducts : PreservesFiniteProducts I.functor :=
  .of_preserves_binary_and_terminal _

end CartInterp

end CompositionalAbstraction.Free
