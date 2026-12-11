import LeanInterp.GradientLearning.Smooth
import LeanInterp.GradientLearning.CRDC

/-!
# Smooth maps form a cartesian left additive category
(Cruttwell et al., Definitions A.2 to A.4 and Example 2.8)

Smooth maps between Euclidean spaces add pointwise. Precomposition preserves sums, and the
projections are linear, hence additive. We also record how the cartesian structure of `Smooth`
acts on points, so that later files can compute with it.

* `SmoothCat.instAddCommMonoid`: sums and the zero map.
* `SmoothCat.instCartesianLeftAdditive`: the left additive structure.
* `SmoothCat.fst_apply`, `SmoothCat.snd_apply`, `SmoothCat.lift_apply`,
  `SmoothCat.tensorHom_apply`: the cartesian structure on points.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped ContDiff

namespace LeanInterp.GradientLearning

namespace Euclid.Smooth

variable {V W : Euclid}

/-- The zero smooth map. -/
instance : Zero (Smooth V W) := ⟨⟨fun _ ↦ 0, contDiff_const⟩⟩

/-- The sum of smooth maps, pointwise. -/
instance : Add (Smooth V W) := ⟨fun f g ↦ ⟨fun x ↦ f.toFun x + g.toFun x, f.smooth.add g.smooth⟩⟩

/-- Natural-number multiples of a smooth map, as repeated sums. -/
instance : SMul ℕ (Smooth V W) :=
  ⟨fun n f ↦ ⟨fun x ↦ n • f.toFun x, by
    simpa only [← Nat.cast_smul_eq_nsmul ℝ] using f.smooth.const_smul (n : ℝ)⟩⟩

/-- The underlying function of the zero map is constant zero. -/
@[simp] theorem zero_toFun : (0 : Smooth V W).toFun = fun _ ↦ 0 := rfl

/-- The underlying function of a sum is the pointwise sum. -/
@[simp] theorem add_toFun (f g : Smooth V W) : (f + g).toFun = fun x ↦ f.toFun x + g.toFun x :=
  rfl

/-- Smooth maps form a commutative monoid under pointwise addition. -/
instance instAddCommMonoid : AddCommMonoid (Smooth V W) :=
  Function.Injective.addCommMonoid Smooth.toFun (fun _ _ h ↦ Smooth.ext h) rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

end Euclid.Smooth

namespace SmoothCat

variable {T U V W : Euclid}

/-- The hom-sets of `SmoothCat` are the commutative monoids of smooth maps. -/
instance instHomAddCommMonoid (V W : Euclid) : AddCommMonoid (V ⟶ W) :=
  Euclid.Smooth.instAddCommMonoid

/-- The first projection, on points. -/
@[simp] theorem fst_apply (x : (V ⊗ W : Euclid)) :
    (fst V W).toFun x = (WithLp.ofLp x).1 := rfl

/-- The second projection, on points. -/
@[simp] theorem snd_apply (x : (V ⊗ W : Euclid)) :
    (snd V W).toFun x = (WithLp.ofLp x).2 := rfl

/-- The first projection on a pair. -/
@[simp] theorem fst_toLp (v : V) (w : W) : (fst V W).toFun (WithLp.toLp 2 (v, w)) = v := rfl

/-- The second projection on a pair. -/
@[simp] theorem snd_toLp (v : V) (w : W) : (snd V W).toFun (WithLp.toLp 2 (v, w)) = w := rfl

/-- The product of two maps on a pair. -/
@[simp] theorem tensorHom_toLp (f : T ⟶ V) (g : U ⟶ W) (t : T) (u : U) :
    (f ⊗ₘ g).toFun (WithLp.toLp 2 (t, u)) = WithLp.toLp 2 (f.toFun t, g.toFun u) := rfl

/-- The sum of two maps out of a product, on a pair. -/
theorem add_toLp (f g : (V ⊗ W : Euclid) ⟶ T) (v : V) (w : W) :
    (f + g).toFun (WithLp.toLp 2 (v, w)) =
      f.toFun (WithLp.toLp 2 (v, w)) + g.toFun (WithLp.toLp 2 (v, w)) := rfl

/-- Pairing, on points. -/
@[simp] theorem lift_apply (f : T ⟶ V) (g : T ⟶ W) (t : T) :
    (lift f g).toFun t = WithLp.toLp 2 (f.toFun t, g.toFun t) := rfl

/-- The product of two maps, on points. -/
@[simp] theorem tensorHom_apply (f : T ⟶ V) (g : U ⟶ W) (x : (T ⊗ U : Euclid)) :
    (f ⊗ₘ g).toFun x = WithLp.toLp 2 (f.toFun (WithLp.ofLp x).1, g.toFun (WithLp.ofLp x).2) :=
  rfl

/-- The sum of two smooth maps, on points. -/
@[simp] theorem add_apply (f g : V ⟶ W) (x : V) :
    (f + g).toFun x = f.toFun x + g.toFun x := rfl

/-- The zero map, on points. -/
@[simp] theorem zero_apply (x : V) : (0 : V ⟶ W).toFun x = 0 := rfl

/-- **Smooth maps are a cartesian left additive category** (Definitions A.2 to A.4). -/
instance instCartesianLeftAdditive : CartesianLeftAdditive Euclid where
  homAddCommMonoid := instHomAddCommMonoid
  comp_add _ _ _ := rfl
  comp_zero _ := rfl
  add_comp_fst _ _ := rfl
  add_comp_snd _ _ := rfl

end SmoothCat

end LeanInterp.GradientLearning
