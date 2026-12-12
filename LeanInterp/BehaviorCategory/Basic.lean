import LeanInterp.Homogenization.AxisWhitening

/-!
# The category of behavior characterizations

A response `y` is one output of a model, and `Y` is the finite set of responses. A **behavior
characterization** `B : Y → [0, 1]^n` scores a response on `n` questions, called **axes**
(Rios-Sialer, *The Homogenization Problem in LLMs*, Eq. 1). The **default behavior** of `B` under
a distribution `P` on responses is the average score vector `E_{y ∼ P} B(y)` (Eq. 6). The
**orientation** of a response is `B(y)` minus the default behavior (Eq. 10). Several papers in
this library use the same object. The covert differential treatment draft calls it `Λ`, and the
measures of the swarm collusion draft are default behaviors of one.

A **category** is a collection of objects with arrows between them that compose. Here the objects
are characterizations, and the arrows rewrite one score vector into another without looking at
the response.

* **Objects.** A characterization on a fixed response space `Y`, with any number of axes.
* **Morphisms.** A **re-encoding** of the axes: an affine map `f : ℝ^n → ℝ^m` that sends every
  score vector of `B` to the score vector of `B'`, that is `f (B y) = B' y` for every response
  `y`. Re-encoding never looks at the response itself. It only rewrites the answers.
* **Examples.** Permuting the axes, duplicating an axis, negating an axis (`b ↦ 1 - b`) and
  halving every axis are morphisms (`permute`, `duplicate`, `negate`, `halve`). So is any affine
  map that keeps scores in `[0, 1]` (`reencode`). Halving is invertible but shrinks distances.
  `Invariants.lean` uses it to show that the deviance is not an isomorphism invariant.
* **Isomorphisms.** A morphism is invertible exactly when its affine map is a bijection
  (`isIso_iff_bijective`). Then both characterizations have the same number of axes
  (`axes_eq_of_isIso`). A duplication is never invertible, but it has a retraction
  (`duplicate_isSplitMono`, `not_isIso_duplicate`): dropping the copy undoes it.
* **The default behavior commutes with re-encoding.** The default behavior of `B'` is `f`
  applied to the default behavior of `B` (`defaultBehavior_map`), and orientations move by the
  linear part of `f` (`orientation_map`). In category terms the default behavior is natural. The
  pushforward bound of `Alteration.lean` and the examples of `Bridge.lean` use this fact.
* **Changing the response space.** A map `τ : L → H` sends a low-level outcome `l` (for example
  a network state) to the high-level outcome `τ l` it abstracts to. A characterization of `H` then
  scores `l` by scoring `τ l` (`pullbackChar`). This is a functor (`pullbackFunctor`). It is the
  map behind the interpretability bound `BehaviorDynamics.alteration_bound`.

Morphisms between two objects need not be unique. Two affine maps can agree on every score vector
that `B` produces and differ elsewhere. Both are then morphisms with the same source and target.
-/

namespace LeanInterp.BehaviorCategory

open CategoryTheory LeanInterp.Homogenization

universe u v

/-! ### Objects and morphisms -/

/-- **An object of the category**: a behavior characterization on the response space `Y`,
together with its number of axes. -/
structure CharCat (Y : Type u) where
  /-- The number `n` of behavior axes. -/
  {n : ℕ}
  /-- The characterization `B : Y → [0, 1]^n` (Homogenization, Eq. 1). -/
  char : BehaviorCharacterization Y n

variable {Y : Type u}

/-- **A morphism of characterizations**: an affine re-encoding of the axes. The affine map
`map : ℝ^n → ℝ^m` sends the score vector of every response under the source to its score vector
under the target. -/
@[ext]
structure ReEncoding (X X' : CharCat Y) where
  /-- The affine map of value spaces. -/
  map : (Fin X.n → ℝ) →ᵃ[ℝ] (Fin X'.n → ℝ)
  /-- The map commutes with the characterizations: `map (B y) = B' y`. -/
  map_score : ∀ y, map (X.char.score y) = X'.char.score y

/-- **The category of behavior characterizations on `Y`.** Composition composes the affine maps,
and the identity is the identity map. -/
instance : Category (CharCat Y) where
  Hom := ReEncoding
  id X := ⟨AffineMap.id ℝ _, fun _ => rfl⟩
  comp f g := ⟨g.map.comp f.map, fun y => by
    simp only [AffineMap.coe_comp, Function.comp_apply, f.map_score, g.map_score]⟩

/-- Two morphisms are equal when their affine maps are equal. -/
@[ext]
theorem hom_ext {X X' : CharCat Y} {f g : X ⟶ X'} (h : f.map = g.map) : f = g :=
  ReEncoding.ext h

/-- The affine map of the identity morphism is the identity. -/
@[simp]
theorem id_map (X : CharCat Y) : (𝟙 X : X ⟶ X).map = AffineMap.id ℝ _ := rfl

/-- The affine map of a composite is the composite of the affine maps. -/
@[simp]
theorem comp_map {X X' X'' : CharCat Y} (f : X ⟶ X') (g : X' ⟶ X'') :
    (f ≫ g).map = g.map.comp f.map := rfl

/-- A characterization is determined by its scores. -/
theorem char_ext {n : ℕ} {B B' : BehaviorCharacterization Y n} (h : B.score = B'.score) :
    B = B' := by
  cases B
  cases B'
  cases h
  rfl

/-! ### An affine map from a matrix -/

/-- The affine map `v ↦ A v + c` of a matrix `A` and a vector `c`. -/
noncomputable def affineOfMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) :
    (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ) :=
  (Matrix.toLin' A).toAffineMap + AffineMap.const ℝ _ c

/-- `affineOfMatrix A c` sends `v` to `A v + c`. -/
@[simp]
theorem affineOfMatrix_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (v : Fin n → ℝ) : affineOfMatrix A c v = A.mulVec v + c := by
  simp [affineOfMatrix, Matrix.toLin'_apply']

/-- **The matrix of the linear part** of an affine map `ℝ^n → ℝ^m`. -/
noncomputable def linearMatrix {n m : ℕ} (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) :
    Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix' f.linear

/-- **Every affine map is a matrix plus a shift**: `f v = A v + f 0`, with `A` the matrix of the
linear part of `f`. -/
theorem affine_eq_matrix {n m : ℕ} (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (v : Fin n → ℝ) :
    f v = (linearMatrix f).mulVec v + f 0 := by
  rw [linearMatrix, LinearMap.toMatrix'_mulVec]
  exact congrFun (AffineMap.decomp f) v

/-- The scores of the target of a morphism are an affine image `A B(y) + c` of the scores of
the source. -/
theorem score_eq_matrix {X X' : CharCat Y} (f : X ⟶ X') :
    X'.char.score = fun y => (linearMatrix f.map).mulVec (X.char.score y) + f.map 0 := by
  funext y
  rw [← f.map_score, affine_eq_matrix]

/-! ### Re-encodings: permute, duplicate, negate, and any affine map into `[0, 1]` -/

/-- The object of a characterization. -/
abbrev obj {n : ℕ} (B : BehaviorCharacterization Y n) : CharCat Y := ⟨B⟩

/-- **Reindexing as a morphism.** New axis `i` asks old question `s i`; the affine map is
`v ↦ v ∘ s`. -/
noncomputable def reindex {n m : ℕ} (B : BehaviorCharacterization Y n) (s : Fin m → Fin n) :
    obj B ⟶ obj (reindexAxes B s) :=
  ⟨(LinearMap.funLeft ℝ ℝ s).toAffineMap, fun _ => rfl⟩

/-- **Permuting the axes** as a morphism. -/
noncomputable def permute {n : ℕ} (B : BehaviorCharacterization Y n) (σ : Equiv.Perm (Fin n)) :
    obj B ⟶ obj (permuteAxes B σ) :=
  reindex B σ

/-- **Duplicating axis `k`** as a morphism into a characterization with one more axis. -/
noncomputable def duplicate {n : ℕ} (B : BehaviorCharacterization Y n) (k : Fin n) :
    obj B ⟶ obj (duplicateAxisAt B k) :=
  reindex B (duplicateIndex k)

/-- **Negating axis `k`** as a morphism: the affine map flips coordinate `k` to `1 - v k`. -/
noncomputable def negate {n : ℕ} (B : BehaviorCharacterization Y n) (k : Fin n) :
    obj B ⟶ obj (negateAxisAt B k) :=
  ⟨affineOfMatrix (flipSign k) (Pi.single k 1), fun y => by
    rw [affineOfMatrix_apply, negateAxisAt_score_eq]⟩

/-- The affine map of `negate B k` flips coordinate `k` to `1 - v k` and keeps the others. -/
theorem negate_map_apply {n : ℕ} (B : BehaviorCharacterization Y n) (k : Fin n)
    (v : Fin n → ℝ) (i : Fin n) :
    (negate B k).map v i = if i = k then 1 - v i else v i := by
  by_cases h : i = k
  · subst h
    simp only [negate, affineOfMatrix_apply, Pi.add_apply, flipSign, Matrix.mulVec_diagonal,
      ite_true, Pi.single_eq_same]
    ring
  · simp [negate, flipSign, Matrix.mulVec_diagonal, h]

/-- **Re-encoding by an affine map** that keeps every score in `[0, 1]`: the new characterization
scores `y` by `f (B y)`. -/
def reencodeChar {n m : ℕ} (B : BehaviorCharacterization Y n)
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (hf : ∀ y i, f (B.score y) i ∈ Set.Icc (0 : ℝ) 1) :
    BehaviorCharacterization Y m where
  score y := f (B.score y)
  score_mem := hf

/-- The morphism of `reencodeChar`: the affine map `f` itself. -/
def reencode {n m : ℕ} (B : BehaviorCharacterization Y n)
    (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) (hf : ∀ y i, f (B.score y) i ∈ Set.Icc (0 : ℝ) 1) :
    obj B ⟶ obj (reencodeChar B f hf) :=
  ⟨f, fun _ => rfl⟩

/-- **Halving every axis**: score `y` by `B(y) / 2`. -/
noncomputable def halveChar {n : ℕ} (B : BehaviorCharacterization Y n) :
    BehaviorCharacterization Y n where
  score y := (1 / 2 : ℝ) • B.score y
  score_mem y i := by
    have h := B.score_mem y i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Halving as a morphism**: the linear map `v ↦ v / 2`. It is invertible
(`isIso_halve`) and it halves every distance. -/
noncomputable def halve {n : ℕ} (B : BehaviorCharacterization Y n) : obj B ⟶ obj (halveChar B) :=
  ⟨((1 / 2 : ℝ) • LinearMap.id).toAffineMap, fun _ => rfl⟩

/-- The affine map of `halve` sends `v` to `v / 2`. -/
theorem halve_map_apply {n : ℕ} (B : BehaviorCharacterization Y n) (v : Fin n → ℝ) :
    (halve B).map v = (1 / 2 : ℝ) • v := rfl

/-! ### Isomorphisms -/

/-- **A morphism is an isomorphism exactly when its affine map is a bijection.** The inverse of
a bijective affine map is affine, and it sends the target scores back to the source scores. -/
theorem isIso_iff_bijective {X X' : CharCat Y} (f : X ⟶ X') :
    IsIso f ↔ Function.Bijective f.map := by
  constructor
  · intro hf
    have left : ∀ v, (inv f).map (f.map v) = v := fun v =>
      congrArg (fun g : X ⟶ X => g.map v) (IsIso.hom_inv_id f)
    have right : ∀ v, f.map ((inv f).map v) = v := fun v =>
      congrArg (fun g : X' ⟶ X' => g.map v) (IsIso.inv_hom_id f)
    exact ⟨Function.LeftInverse.injective left, Function.RightInverse.surjective right⟩
  · intro hf
    let e := AffineEquiv.ofBijective hf
    have he : ∀ v, e v = f.map v := fun _ => rfl
    let g : X' ⟶ X := ⟨e.symm.toAffineMap, fun y => by
      rw [AffineEquiv.coe_toAffineMap, ← f.map_score, ← he, AffineEquiv.symm_apply_apply]⟩
    refine ⟨g, ?_, ?_⟩
    · ext1
      refine AffineMap.ext fun v => ?_
      simp only [comp_map, AffineMap.coe_comp, Function.comp_apply, id_map, AffineMap.coe_id,
        id_eq, g, AffineEquiv.coe_toAffineMap, ← he, AffineEquiv.symm_apply_apply]
    · ext1
      refine AffineMap.ext fun v => ?_
      simp only [comp_map, AffineMap.coe_comp, Function.comp_apply, id_map, AffineMap.coe_id,
        id_eq, g, AffineEquiv.coe_toAffineMap, ← he, AffineEquiv.apply_symm_apply]

/-- **Isomorphic characterizations have the same number of axes.** A bijective affine map
`ℝ^n → ℝ^m` has a bijective linear part, and linear bijections keep the dimension. -/
theorem axes_eq_of_isIso {X X' : CharCat Y} (f : X ⟶ X') [IsIso f] : X.n = X'.n := by
  have hf := (isIso_iff_bijective f).1 inferInstance
  have h := (AffineEquiv.ofBijective hf).linear.finrank_eq
  simpa only [Module.finrank_fin_fun] using h

/-- **The linear part of an isomorphism is invertible**: its matrix has a nonzero determinant.
The statement uses one `n` for both sides so that the matrix is square; `axes_eq_of_isIso` shows
that the numbers of axes always agree. -/
theorem isUnit_det_of_isIso {n : ℕ} {B B' : BehaviorCharacterization Y n}
    (f : obj B ⟶ obj B') [IsIso f] : IsUnit (linearMatrix f.map).det := by
  have hf := (isIso_iff_bijective f).1 inferInstance
  have hlin : Function.Bijective f.map.linear := (AffineEquiv.ofBijective hf).linear.bijective
  rw [linearMatrix, LinearMap.det_toMatrix', ← LinearMap.isUnit_iff_isUnit_det]
  exact (Module.End.isUnit_iff _).2 hlin

/-- **Negating an axis is an isomorphism.** Negating twice gives back every score. -/
instance isIso_negate {n : ℕ} (B : BehaviorCharacterization Y n) (k : Fin n) :
    IsIso (negate B k) := by
  rw [isIso_iff_bijective]
  have invol : ∀ v, (negate B k).map ((negate B k).map v) = v := fun v => by
    simp only [negate, affineOfMatrix_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      flipSign_mul_self, Matrix.one_mulVec]
    funext i
    by_cases h : i = k <;> simp [h, flipSign]
  exact ⟨Function.LeftInverse.injective invol, Function.RightInverse.surjective invol⟩

/-- **Permuting the axes is an isomorphism.** The inverse permutation undoes it. -/
instance isIso_permute {n : ℕ} (B : BehaviorCharacterization Y n) (σ : Equiv.Perm (Fin n)) :
    IsIso (permute B σ) := by
  rw [isIso_iff_bijective]
  have hmap : ∀ v, (permute B σ).map v = v ∘ σ := fun _ => rfl
  refine ⟨fun v w h => ?_, fun w => ⟨w ∘ σ.symm, ?_⟩⟩
  · rw [hmap, hmap] at h
    funext i
    simpa using congrFun h (σ.symm i)
  · rw [hmap]
    funext i
    simp

/-- **Halving is an isomorphism.** Doubling undoes it. -/
instance isIso_halve {n : ℕ} (B : BehaviorCharacterization Y n) : IsIso (halve B) := by
  rw [isIso_iff_bijective]
  refine ⟨fun v w h => ?_, fun w => ⟨(2 : ℝ) • w, ?_⟩⟩
  · rw [halve_map_apply, halve_map_apply] at h
    exact smul_right_injective _ (by norm_num) h
  · rw [halve_map_apply, smul_smul]
    norm_num

/-- The retraction of a duplication: forget the extra last axis. -/
noncomputable def forgetDuplicate {n : ℕ} (B : BehaviorCharacterization Y n) (k : Fin n) :
    obj (duplicateAxisAt B k) ⟶ obj B :=
  ⟨(LinearMap.funLeft ℝ ℝ Fin.castSucc).toAffineMap, fun y => by
    funext i
    simp [LinearMap.funLeft_apply, duplicateAxisAt_score, duplicateIndex_castSucc]⟩

/-- **A duplication has a retraction**, so it is a split monomorphism. Forgetting the copy gives
back the original characterization. -/
instance duplicate_isSplitMono {n : ℕ} (B : BehaviorCharacterization Y n) (k : Fin n) :
    IsSplitMono (duplicate B k) :=
  IsSplitMono.mk' ⟨forgetDuplicate B k, by
    ext1
    refine AffineMap.ext fun v => ?_
    change (fun i => v (duplicateIndex k (Fin.castSucc i))) = v
    simp only [duplicateIndex_castSucc]⟩

/-- **A duplication is not an isomorphism**: it adds an axis, and isomorphisms keep the number of
axes. -/
theorem not_isIso_duplicate {n : ℕ} (B : BehaviorCharacterization Y n) (k : Fin n) :
    ¬ IsIso (duplicate B k) := fun h => by
  have := axes_eq_of_isIso (duplicate B k)
  simp at this

/-! ### Naturality of the default behavior -/

variable [Finite Y]

/-- **The default behavior is natural.** For a morphism `f : B ⟶ B'` and any response
distribution `P`, the default behavior of `B'` is `f` applied to the default behavior of `B`.
An affine map commutes with expectations (`meanVec_affine`). -/
theorem defaultBehavior_map (P : PMF Y) {X X' : CharCat Y} (f : X ⟶ X') :
    defaultBehavior P X'.char = f.map (defaultBehavior P X.char) := by
  have h := meanVec_affine P X.char.score (linearMatrix f.map) (f.map 0)
  rw [← score_eq_matrix f] at h
  rw [affine_eq_matrix f.map]
  exact h

/-- **Orientations move by the linear part.** The orientation `B'(y) - ⟨B'⟩` of a response under
the target is the linear part of `f` applied to its orientation `B(y) - ⟨B⟩` under the source.
The shift of `f` cancels. -/
theorem orientation_map (P : PMF Y) {X X' : CharCat Y} (f : X ⟶ X') (y : Y) :
    orientation X'.char (defaultBehavior P X'.char) y =
      f.map.linear (orientation X.char (defaultBehavior P X.char) y) := by
  have h : orientation X'.char (defaultBehavior P X'.char) y =
      X'.char.score y - defaultBehavior P X'.char := rfl
  rw [h, defaultBehavior_map P f, ← f.map_score y, ← vsub_eq_sub, ← AffineMap.linear_apply_vsub]
  rfl

/-! ### Changing the response space -/

/-- **Pulling a characterization back** along a map of response spaces `τ : L → H`: score a
low-level outcome `l` by the score of its image `τ l`. -/
def pullbackChar {L : Type u} {H : Type v} (τ : L → H) {n : ℕ} (B : BehaviorCharacterization H n) :
    BehaviorCharacterization L n where
  score l := B.score (τ l)
  score_mem l := B.score_mem (τ l)

/-- **Pullback is a functor.** A map of response spaces `τ : L → H` sends every characterization
of `H` to one of `L`, and every re-encoding to the same affine map. -/
def pullbackFunctor {L : Type u} {H : Type v} (τ : L → H) : CharCat H ⥤ CharCat L where
  obj X := ⟨pullbackChar τ X.char⟩
  map f := ⟨f.map, fun l => f.map_score (τ l)⟩

end LeanInterp.BehaviorCategory
