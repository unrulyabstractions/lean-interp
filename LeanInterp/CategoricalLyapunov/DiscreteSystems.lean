import LeanInterp.CategoricalLyapunov.ConverseSystems
import LeanInterp.CategoricalLyapunov.Discrete

/-!
# Discrete-time systems as coalgebras of the identity functor

Ames, Mattenet, Moeller, *Categorical Lyapunov Theory II: Stability of Systems*
(arXiv 2505.22968), Examples 3.4, 4.7, 5.3 and Section 7 for `F = id`.

A coalgebra of the identity functor on `Type` is a map `f : E → E`, a discrete-time system.
Every axiom of the monoidal and converse settings holds for it:

* the unit clock is `n ↦ n + 1`, the stable system is the identity on `ℝ≥0`;
* the comparison lemma says a nonincreasing sequence stays below its first term;
* the laxator is the identity and the stationary system `0_A` is the identity.

This file builds the converse setting `discreteConverseSetting` and so shows that the
hypotheses of Theorems 4.5, 5.10 and 7.7 are met by a non-trivial family of systems. The
resulting statements for `F = id` are `discrete_lyapunov_of_system` (Theorem 5.10) and
`discrete_exists_system_lyapunov` (Theorem 7.7).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory NNReal

namespace LeanInterp.CategoricalLyapunov.TypeSetting

attribute [local simp] types_tensorObj_def types_tensorUnit_def

/-- `F ℝ≥0 = ℝ≥0` for the identity functor, so it is posetal (Axiom D3). -/
instance idPosetal : PosetalObject ((𝟭 Type).obj (NNReal : Type)) := nnrealPosetal

/-- A sequence that never increases stays below its first term. -/
theorem le_zero_of_succ_le (γ : ℕ → ℝ≥0) (h : ∀ n, γ (n + 1) ≤ γ n) (n : ℕ) : γ n ≤ γ 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (h n).trans ih

variable (E : Type) [MetricSpace E]

/-- **Minimal dynamic setting for discrete time** (Paper II, Example 4.7). -/
def discreteDynamicSetting : DynamicSetting (𝟭 Type) ℕ E (NNReal : Type) where
  toStabilitySetting := metricSetting ℕ E
  clock := ↾Nat.succ
  stable := 𝟙 _
  comparison γ h := by
    intro n
    exact le_zero_of_succ_le (fun k => γ k) (fun k => h k) n

/-- **Monoidal dynamic setting for discrete time** (Paper II, Example 5.3): the laxator and the
stationary systems are identities. -/
def discreteMonoidalSetting : MonoidalDynamicSetting (𝟭 Type) ℕ E (NNReal : Type) where
  toDynamicSetting := discreteDynamicSetting E
  laxator A B := 𝟙 _
  laxator_natural f g := by simp
  laxator_assoc X Y Z := by simp
  zeroSys A := 𝟙 A
  zeroSys_natural f := by simp
  zeroSys_tensor A B := by simp
  stable_eq := rfl
  comparison' {A} γ h := by
    rintro ⟨n, a⟩
    have := le_zero_of_succ_le (fun k => γ (k, a)) (fun k => h (k, a)) n
    exact this

/-- **Converse setting for discrete time**: the axioms D7, D8, D9 hold for the identity functor. -/
def discreteConverseSetting : ConverseSetting (𝟭 Type) ℕ E (NNReal : Type) where
  toMonoidalDynamicSetting := discreteMonoidalSetting E
  laxator_left_unit X := by simp [discreteMonoidalSetting]
  laxator_right_unit X := by simp [discreteMonoidalSetting]
  zero_unit_complete {B} g := by
    refine ⟨toUnit _, ⟨?_, toUnit_unique _ _⟩, fun y _ => toUnit_unique _ _⟩
    exact toUnit_unique _ _
  map_mono h := h

/-- The flow `Fᵏ` solves the system `F`: `ϕ(k + 1, x) = F (ϕ(k, x))`. -/
theorem discreteFlow_isSolution (F : E → E) :
    (discreteMonoidalSetting E).IsSolution (X := E) (↾F : E ⟶ (𝟭 Type).obj E)
      (discreteFlow F).act := by
  ext ⟨n, x⟩
  exact Function.iterate_succ_apply' F n x

/-- **Theorem 5.10 for discrete time.** If `V` is positive definite and `V (F x) ≤ V x`, then `V` is
a Lyapunov morphism for the flow `Fᵏ`. The hypothesis is on `F` alone. -/
def discrete_lyapunov_of_system (F : E → E) {x : 𝟙_ Type ⟶ E} {V : E → ℝ≥0}
    (hV : (metricSetting ℕ E).PosDef x (↾V)) (hdec : ∀ y, V (F y) ≤ V y) :
    (metricSetting ℕ E).LyapunovMorphism (discreteFlow F) x (↾V) :=
  (discreteMonoidalSetting E).lyapunov_of_system hV (f := ↾F) (fun y => hdec y)
    (discreteFlow_isSolution E F)

/-- **Theorem 7.7 for discrete time.** A stable fixed point of `F` has a positive definite `V`
(squeezed between class K functions of the distance) with `V (F y) ≤ V y`. -/
theorem discrete_exists_system_lyapunov (F : E → E) (x : E) (h : DiscreteStable F x) :
    ∃ V : E → ℝ≥0, Nonempty ((metricSetting ℕ E).PosDef (pt x) (↾V)) ∧ ∀ y, V (F y) ≤ V y := by
  have hst := (discrete_isStable_iff F x).2 h
  obtain ⟨V, hVpos, hVdec⟩ := (discreteConverseSetting E).exists_lyapunov_system
    nnrealLocalSuprema (discreteFlow_isSolution E F) hst
  exact ⟨V, hVpos, fun y => hVdec y⟩

/-- The order on `ℝ≥0` is induced pointwise (Paper II, Definition 4.4): functions are compared by
their values at points. -/
theorem nnreal_pointwiseOrder : PointwiseOrder (NNReal : Type) := by
  intro A f g h a
  exact h (↾fun _ => a) PUnit.unit

/-- The flow `Fᵏ` is a trajectory flow of the system `F` (Paper II, Definition 4.3). -/
theorem discreteFlow_isTrajectoryFlow (F : E → E) :
    IsTrajectoryFlow (discreteDynamicSetting E) (discreteFlow F) (↾F : E ⟶ (𝟭 Type).obj E) :=
  fun x₀ => ⟨⟨lift (𝟙 ℕ) (toUnit ℕ ≫ x₀) ≫ (discreteFlow F).act, by
    ext n
    exact Function.iterate_succ_apply' F n (x₀ PUnit.unit)⟩, rfl⟩

/-- **Theorem 4.5 for discrete time.** A positive definite `V` with `V (F x) ≤ V x` is a Lyapunov
morphism for the trajectory flow `Fᵏ`. -/
def discrete_lyapunov_of_dynamics (F : E → E) {x : 𝟙_ Type ⟶ E} {V : E → ℝ≥0}
    (hV : (metricSetting ℕ E).PosDef x (↾V)) (hdec : ∀ y, V (F y) ≤ V y) :
    (metricSetting ℕ E).LyapunovMorphism (discreteFlow F) x (↾V) :=
  (discreteDynamicSetting E).lyapunov_of_dynamics nnreal_pointwiseOrder
    (discreteFlow_isTrajectoryFlow E F) hV (fun y => hdec y)

end LeanInterp.CategoricalLyapunov.TypeSetting
