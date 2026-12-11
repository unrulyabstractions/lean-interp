import LeanInterp.FunctorialDynamics.Lyapunov
import LeanInterp.FunctorialDynamics.TypeNbhd

/-!
# The classical Lyapunov method as an instance

Wang, *Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes*
(arXiv 2607.17455), Examples 4.6 and 4.12.

In `Type`, take `R = ℝ≥0`, the zero point, the sublevels `[0, ε)` for `ε > 0`, and the pointwise
order. This is the **standard measurement datum** (`realMeasurement`). A system on `B ℕ` with an
equilibrium and a classical Lyapunov function `L` then gives a categorical Lyapunov function
(Example 4.12). The categorical Lyapunov decay says that for every `ε > 0` the values `L (fⁿ x)`
eventually lie below `ε`, which is the classical condition.

The file ends with a concrete system, the halving map `x ↦ x / 2` on `ℝ≥0` with `L = id`. We use
it to check that the theorems of Section 4 are not vacuous.

* The sublevel neighbourhoods are proper: the point `1` lies outside the sublevel `[0, 1/2)`.
* The state `1` is never absorbed by the equilibrium `{0}`, since `1 / 2ⁿ ≠ 0`.
* The state `1` converges to `0` by Theorem 4.11, since `1 / 2ⁿ < ε` eventually.

## Main declarations

* `realMeasurement` (Example 4.6): the standard measurement datum in `Type`.
* `halve`, `halvingSystem`, `halvingZero`, `halvingFunction`: the example system, its equilibrium
  and its Lyapunov function.
* `halving_stable`, `halving_converges`: stability and convergence from Section 4.
* `halving_not_absorbed`, `halving_initial_outside`: non-degeneracy checks.
-/

namespace LeanInterp.FunctorialDynamics

open CategoryTheory TypeSubobject

noncomputable section

/-- **The standard measurement datum in `Type`** (Example 4.6 of Wang). The measurement object is
`ℝ≥0`, zero is the point `0`, the sublevels are `[0, ε)` for `ε > 0`, and maps are ordered
pointwise. -/
def realMeasurement : MeasurementDatum Type where
  R := NNReal
  zero := TypeCat.ofHom fun _ => 0
  Index := {ε : NNReal // 0 < ε}
  level ε := setSub (Set.Iio ε.val)
  le {Y} h k := ∀ y, h y ≤ k y
  le_refl _ _ := le_rfl
  le_trans h k y := (h y).trans (k y)
  le_comp := fun {Y Z} f {h k} hle y => hle (f y)
  zero_mem ε := by
    refine (factors_iff_forall_mem _ _).2 fun a => ?_
    exact (mem_setSub _ _).2 ε.property
  downward ε {Y} {h k} hle hk := by
    refine (factors_iff_forall_mem _ _).2 fun y => ?_
    have := (mem_setSub _ _).1 ((factors_iff_forall_mem _ _).1 hk y)
    exact (mem_setSub _ _).2 (lt_of_le_of_lt (hle y) this)

/-! ## The halving system -/

/-- The halving map `x ↦ x / 2` on `ℝ≥0`, as a morphism of types. -/
def halve : (NNReal : Type) ⟶ (NNReal : Type) := TypeCat.ofHom (· / 2)

/-- **The halving system**: the autonomous system of `halve` on the shape `B ℕ`. -/
def halvingSystem : SingleObj (Multiplicative ℕ) ⥤ Type := autonomous halve

/-- `n` steps of the halving system divide by `2ⁿ`. -/
theorem iter_halve (n : ℕ) (x : NNReal) : (iter halve n) x = x / 2 ^ n := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih =>
    change (iter halve n) (x / 2) = _
    rw [ih, pow_succ]
    ring

/-- The evolution `m` acts on the halving system by dividing by `2^m`. -/
theorem halvingSystem_map (n : ℕ) (x : NNReal) : halvingSystem.map (evN n) x = x / 2 ^ n :=
  iter_halve n x

/-- The point `0` as a morphism from the one-point type to the state space of the halving
system. -/
def halvingZeroPoint : (PUnit : Type) ⟶ halvingSystem.obj (SingleObj.star _) :=
  pt (0 : NNReal)

instance : Mono halvingZeroPoint :=
  (mono_iff_injective _).2 fun (a b : PUnit) _ => by cases a; cases b; rfl

/-- The halving map fixes `0`, so every evolution acts trivially on the point `0`. -/
theorem halvingZeroPoint_fixed (m : Multiplicative ℕ) :
    halvingZeroPoint ≫ halvingSystem.map (show SingleObj.star _ ⟶ SingleObj.star _ from m) =
      halvingZeroPoint := by
  ext
  change (iter halve (Multiplicative.toAdd m)) 0 = 0
  rw [iter_halve]
  simp

/-- **The equilibrium `0`** of the halving system, as an invariant subsystem on the one-point
type. -/
def halvingZero : InvariantSubsystem halvingSystem :=
  InvariantSubsystem.ofFixed halvingZeroPoint halvingZeroPoint_fixed

/-- **The Lyapunov function `L = id`** for the halving system, as Lyapunov data in the standard
measurement datum. It vanishes at `0` and does not increase, because `x / 2ⁿ ≤ x`. -/
def halvingData : LyapunovData realMeasurement halvingZero where
  L _ := TypeCat.ofHom id
  vanishes _ := by
    ext
    rfl
  nonincreasing {s t} α y := by
    have h := iter_halve (Multiplicative.toAdd (α : Multiplicative ℕ)) y
    change (iter halve (Multiplicative.toAdd (α : Multiplicative ℕ))) y ≤ y
    rw [h]
    exact div_le_self zero_le (one_le_pow₀ one_le_two)

/-- The levels `[0, ε)` are directed: `[0, min ε ε')` lies below both. -/
theorem realMeasurement_directed (ε ε' : realMeasurement.Index) :
    ∃ ε'' : realMeasurement.Index, realMeasurement.level ε'' ≤ realMeasurement.level ε ∧
      realMeasurement.level ε'' ≤ realMeasurement.level ε' := by
  refine ⟨⟨min ε.val ε'.val, lt_min ε.property ε'.property⟩, ?_, ?_⟩
  · refine (setSub_le_iff _ _).2 fun y hy => (mem_setSub _ _).2 ?_
    exact lt_of_lt_of_le (Set.mem_Iio.1 hy) (min_le_left _ _)
  · refine (setSub_le_iff _ _).2 fun y hy => (mem_setSub _ _).2 ?_
    exact lt_of_lt_of_le (Set.mem_Iio.1 hy) (min_le_right _ _)

instance : Nonempty realMeasurement.Index := ⟨⟨1, one_pos⟩⟩

/-- **The neighbourhood filter of `0`** generated by the sublevels `{x | x < ε}`. -/
def halvingFilter : NbhdFilter halvingZero :=
  halvingData.generatedFilter realMeasurement_directed

/-- **Example 4.12 of Wang.** The halving map with `L = id` is a categorical Lyapunov
function. -/
def halvingFunction : LyapunovFunction realMeasurement halvingZero halvingFilter :=
  halvingData.toFunction realMeasurement_directed

/-- **Lemma 4.4 and Theorem 4.9 on the example.** The equilibrium `0` of the halving system is
Lyapunov stable. -/
theorem halving_stable : LyapunovStable halvingFilter := halvingFunction.stable

/-- **Theorem 4.11 on the example.** Every initial state `x` converges to `0`. The decay
condition is that `x / 2ⁿ < ε` from some `n` on. -/
theorem halving_converges (x : NNReal) :
    Converges tailFilterBN halvingFilter (pt x : PUnit ⟶ halvingSystem.obj (SingleObj.star _)) := by
  refine converges_of_lyapunovDecay halvingFunction fun ε => ?_
  rw [eventually_tailFilterBN_iff]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (x / ε.val) (one_lt_two (α := NNReal))
  refine ⟨N, fun n hn => (factors_iff_forall_mem _ _).2 fun _ => (mem_setSub _ _).2 ?_⟩
  have hε : (0 : NNReal) < 2 ^ n := pow_pos two_pos n
  have e : @Eq NNReal (halvingSystem.map (evN n) x) (x / 2 ^ n) := halvingSystem_map n x
  have hlt : x / 2 ^ n < ε.val := by
    rw [div_lt_iff₀ hε]
    rw [div_lt_iff₀ ε.property] at hN
    calc x < 2 ^ N * ε.val := hN
      _ ≤ 2 ^ n * ε.val := by gcongr; exact one_le_two
      _ = ε.val * 2 ^ n := mul_comm _ _
  have hlt' : @LT.lt NNReal _ (halvingSystem.map (evN n) x) ε.val := e ▸ hlt
  exact hlt'

/-- **Convergence is strictly weaker than absorption.** The state `1` converges to `0` but is
never absorbed by `{0}`, since `1 / 2ⁿ ≠ 0` for every `n`. -/
theorem halving_not_absorbed :
    ¬ EventuallyAbsorbed tailFilterBN halvingZero
      (pt (1 : NNReal) : PUnit ⟶ halvingSystem.obj (SingleObj.star _)) := by
  rw [eventuallyAbsorbed_BN_iff]
  rintro ⟨N, hN⟩
  obtain ⟨y, hy⟩ := hN N le_rfl PUnit.unit
  have h0 : (0 : NNReal) = 1 / 2 ^ N :=
    (show (0 : NNReal) = _ from hy).trans (halvingSystem_map N 1)
  have : (1 / 2 ^ N : NNReal) ≠ 0 := by positivity
  exact this h0.symm

/-- **The sublevel neighbourhoods are proper.** The state `1` lies outside the sublevel
`{x | x < 1/2}` at the initial stage, so the convergence above is not vacuous. -/
theorem halving_initial_outside :
    ¬ ((halvingData.sublevel ⟨1 / 2, by positivity⟩).sub (SingleObj.star _)).Factors
      (pt (1 : NNReal)) := by
  intro h
  have := (halvingData.factors_sublevelSub_iff ⟨1 / 2, by positivity⟩ (SingleObj.star _) _).1 h
  have hm := (mem_setSub _ _).1 ((factors_iff_forall_mem _ _).1 this PUnit.unit)
  change (1 : NNReal) < 1 / 2 at hm
  have : (1 / 2 : NNReal) < 1 := by
    rw [div_lt_one two_pos]; exact one_lt_two
  exact absurd hm (not_lt.2 this.le)

end

end LeanInterp.FunctorialDynamics
