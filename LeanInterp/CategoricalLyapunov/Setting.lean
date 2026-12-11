import LeanInterp.CategoricalLyapunov.Posetal
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Settings for stability

Ames, Moeller, Tabuada, *Categorical Lyapunov Theory I: Stability of Flows*
(arXiv 2502.15276), Section 2 (Definitions 1 to 5, 8, Lemmas 1 and 3).

To "do Lyapunov theory" in a category `C` with finite products we need four ingredients.

* a **time** object `T` that is a monoid (`ℕ` or `ℝ≥0` in sets);
* a **space** object `E` (the states);
* a **stable object** `R`, posetal, with a point `0 : 1 ⟶ R` (the numbers `ℝ≥0`);
* a **distance** `d : E × E ⟶ R` that is positive and separates points: the diagonal
  `E ⟶ E × E` is the equalizer of `d` and the constant `0` (Axiom S4).

From a point `x* : 1 ⟶ E` we get the **norm** `‖y‖ = d(y, x*)`. A morphism `V : E ⟶ R` is
**positive definite** if it is squeezed between two class K morphisms applied to the norm.

Everything is stated for morphisms, not for points, so `C` need not be a category of sets.
Morphisms out of an object `A` play the role of "generalized points" of `E`.

Main declarations:

* `StabilitySetting`: Definition 4. The monoid `T` is an argument so that `Flow`, `IsStable` and
  `LyapunovMorphism` can refer to it; no field uses it. The `dist` is not assumed symmetric and has
  no triangle inequality: it is nonnegative and its kernel is the diagonal.
* `StabilitySetting.norm`: Definition 5. `norm_nonneg` and `norm_eq_zero_iff` are Lemma 1.
* `StabilitySetting.PosDef`: Definition 8. `PosDef.nonneg` and `PosDef.eq_of_eq_zero` are Lemma 3.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace LeanInterp.CategoricalLyapunov

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The diagonal `E ⟶ E ⊗ E`. -/
abbrev diag (E : C) : E ⟶ E ⊗ E := lift (𝟙 E) (𝟙 E)

/-- **Setting for stability** (Paper I, Definition 4). The time monoid `T`, the space `E` and the
posetal stable object `R` are the parameters. The structure holds the point `zero` of `R` and the
distance `dist : E × E ⟶ R` (Axiom S4). -/
structure StabilitySetting (T E R : C) [MonObj T] [PosetalObject R] where
  /-- The distinguished point `0 : 1 ⟶ R` (Axiom S3). -/
  zero : 𝟙_ C ⟶ R
  /-- The distance `d : E × E ⟶ R` (Axiom S4). -/
  dist : E ⊗ E ⟶ R
  /-- `d` is positive: `0 ≤ d` (Paper I writes `d ⇒ 0`). -/
  dist_nonneg : toUnit (E ⊗ E) ≫ zero ≤ dist
  /-- The distance from a point to itself is `0`. -/
  dist_diag : diag E ≫ dist = toUnit E ≫ zero
  /-- The kernel of `d` is the diagonal: `Δ` is the equalizer of `d` and the constant `0`. -/
  dist_ker : IsLimit (Fork.ofι (f := dist) (g := toUnit (E ⊗ E) ≫ zero) (diag E)
    (by rw [dist_diag, ← Category.assoc, comp_toUnit]))

namespace StabilitySetting

variable {T E R : C} [MonObj T] [PosetalObject R] (S : StabilitySetting T E R)

/-- Points of `E × E` at distance `0` lie on the diagonal: the separation half of Axiom S4,
read for generalized points `g, h : A ⟶ E`. -/
theorem eq_of_dist_eq_zero {A : C} {g h : A ⟶ E}
    (hgh : lift g h ≫ S.dist = toUnit A ≫ S.zero) : g = h := by
  have hfork : lift g h ≫ S.dist = lift g h ≫ (toUnit (E ⊗ E) ≫ S.zero) := by
    rw [hgh, ← Category.assoc, comp_toUnit]
  let k := S.dist_ker.lift (Fork.ofι (lift g h) hfork)
  have hk : k ≫ diag E = lift g h := S.dist_ker.fac (Fork.ofι (lift g h) hfork) .zero
  have h1 : g = k := by simpa using congrArg (· ≫ fst E E) hk.symm
  have h2 : h = k := by simpa using congrArg (· ≫ snd E E) hk.symm
  rw [h1, h2]

/-- **Norm** relative to a point `x : 1 ⟶ E` (Paper I, Definition 5): `‖y‖ = d(y, x)`. -/
def norm (x : 𝟙_ C ⟶ E) : E ⟶ R := lift (𝟙 E) (toUnit E ≫ x) ≫ S.dist

/-- The norm of a generalized point `g : A ⟶ E` is `d(g, x*)`. -/
theorem comp_norm (x : 𝟙_ C ⟶ E) {A : C} (g : A ⟶ E) :
    g ≫ S.norm x = lift g (toUnit A ≫ x) ≫ S.dist := by
  have : g ≫ lift (𝟙 E) (toUnit E ≫ x) = lift g (toUnit A ≫ x) := by
    rw [comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit]
  rw [norm, ← Category.assoc, this]

/-- **Lemma 1, positivity.** The norm is nonnegative. -/
theorem norm_nonneg (x : 𝟙_ C ⟶ E) : toUnit E ≫ S.zero ≤ S.norm x := by
  have h := PosetalObject.precomp_mono (lift (𝟙 E) (toUnit E ≫ x)) S.dist_nonneg
  simpa [norm, ← Category.assoc, comp_toUnit] using h

/-- **Lemma 1, point separation.** A generalized point `g : A ⟶ E` has norm `0` exactly when it
is the constant point `x*`. This is the universal property of `x*` as the kernel of the norm. -/
theorem norm_eq_zero_iff (x : 𝟙_ C ⟶ E) {A : C} (g : A ⟶ E) :
    g ≫ S.norm x = toUnit A ≫ S.zero ↔ g = toUnit A ≫ x := by
  constructor
  · intro h
    exact S.eq_of_dist_eq_zero (by rwa [comp_norm] at h)
  · rintro rfl
    have hx : lift (toUnit A ≫ x) (toUnit A ≫ x) ≫ S.dist = toUnit A ≫ S.zero := by
      have h1 : (toUnit A ≫ x) ≫ diag E = lift (toUnit A ≫ x) (toUnit A ≫ x) := by
        rw [comp_lift, Category.comp_id]
      rw [← h1, Category.assoc, S.dist_diag, ← Category.assoc, comp_toUnit]
    rw [comp_norm]
    exact hx

/-- **Positive definite** (Paper I, Definition 8). There are class K morphisms `αLow, αUp` with
`αLow(‖y‖) ≤ V(y) ≤ αUp(‖y‖)`. -/
structure PosDef (x : 𝟙_ C ⟶ E) (V : E ⟶ R) where
  /-- The lower class K bound. -/
  lower : ClassK R S.zero
  /-- The upper class K bound. -/
  upper : ClassK R S.zero
  /-- `α(‖y‖) ≤ V(y)`. -/
  lower_le : S.norm x ≫ lower.toHom ≤ V
  /-- `V(y) ≤ ᾱ(‖y‖)`. -/
  le_upper : V ≤ S.norm x ≫ upper.toHom

variable {S}

/-- **Lemma 3, positivity.** A positive definite morphism is nonnegative. -/
theorem PosDef.nonneg {x : 𝟙_ C ⟶ E} {V : E ⟶ R} (h : S.PosDef x V) :
    toUnit E ≫ S.zero ≤ V := by
  have h1 := h.lower.mono (S.norm_nonneg x)
  rw [Category.assoc, h.lower.zero_toHom] at h1
  exact h1.trans h.lower_le

/-- **Lemma 3, point separation.** A positive definite morphism vanishes on a generalized point
only when that point is `x*`. -/
theorem PosDef.eq_of_eq_zero {x : 𝟙_ C ⟶ E} {V : E ⟶ R} (h : S.PosDef x V) {A : C}
    {g : A ⟶ E} (hg : g ≫ V = toUnit A ≫ S.zero) : g = toUnit A ≫ x := by
  rw [← S.norm_eq_zero_iff x g]
  have h1 : g ≫ S.norm x ≫ h.lower.toHom ≤ toUnit A ≫ S.zero :=
    hg ▸ PosetalObject.precomp_mono g h.lower_le
  have h2 := h.lower.inv_mono h1
  rw [Category.assoc, Category.assoc, h.lower.toHom_invHom, Category.comp_id, Category.assoc,
    h.lower.zero_invHom] at h2
  have h3 := PosetalObject.precomp_mono g (S.norm_nonneg x)
  rw [← Category.assoc, comp_toUnit] at h3
  exact le_antisymm h2 h3

end StabilitySetting

end LeanInterp.CategoricalLyapunov
