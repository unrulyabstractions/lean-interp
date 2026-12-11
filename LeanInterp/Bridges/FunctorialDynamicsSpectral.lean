import LeanInterp.FunctorialDynamics.Examples
import LeanInterp.SpectralIdentifiability.Basic

/-!
# Bridge: the Koopman lift is a morphism of non-autonomous dynamical systems

Dhor and Chen (arXiv 2608.10172, Definition 4.1) read the forward pass as a controlled system
`x_{ℓ+1} = F(x_ℓ, u_ℓ)` with depth as time. Wang (arXiv 2607.17455, Example 2.7) reads a
non-autonomous system as a functor `(ℕ, ≤) ⥤ C`. Fix the control sequence `u`. Then:

* `depthSystem F u`: the forward pass is a Wang non-autonomous system in `Type`, with step
  `x ↦ F(x, u_ℓ)` at time `ℓ`. Its transition from time `0` to time `ℓ` is the trajectory of
  Dhor and Chen (`depthSystem_map_zero`).
* `liftedSystem A B control u`: the lifted recurrence `z ↦ A z + B u_ℓ` is a second such
  system, on the coordinate space `ι → 𝕜`.
* `koopmanLift`, `lift_commutes`: a finite Koopman realisation (Definition 4.6) makes the
  dictionary `Ψ` a natural transformation from the first system to the second. So the Koopman
  lift is a morphism of dynamical systems in Wang's sense. Naturality says that lifting commutes
  with evolving, for every pair of depths `i ≤ j`.

What the bridge does not prove: any transport of Wang's invariant subsystems or Lyapunov
functions along `Ψ`.
-/

namespace LeanInterp.Bridges.FunctorialDynamicsSpectral

open CategoryTheory LeanInterp FunctorialDynamics SpectralIdentifiability Matrix

universe u

variable {X U : Type u} {𝕜 : Type u} [Field 𝕜] {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- **The forward pass as a Wang system** (Definition 4.1 of Dhor and Chen, Example 2.7 of Wang).
With the controls `u` fixed, depth `ℓ` applies `x ↦ F(x, u_ℓ)`. -/
def depthSystem (F : X → U → X) (u : ℕ → U) : ℕ ⥤ Type u :=
  nonAutonomous (fun _ => X) (fun n => TypeCat.ofHom fun x => F x (u n))

/-- **The lifted recurrence as a Wang system**: depth `ℓ` applies `z ↦ A z + B control(u_ℓ)`. -/
def liftedSystem (A : Matrix ι ι 𝕜) (B : Matrix ι κ 𝕜) (control : U → κ → 𝕜) (u : ℕ → U) :
    ℕ ⥤ Type u :=
  nonAutonomous (fun _ => ι → 𝕜) (fun n => TypeCat.ofHom fun z => A *ᵥ z + B *ᵥ control (u n))

/-- **The Wang system computes the trajectory.** The transition from depth `0` to depth `ℓ` sends
the input `x₀` to `x_ℓ`. -/
theorem depthSystem_map_zero (F : X → U → X) (u : ℕ → U) (x₀ : X) (ℓ : ℕ) :
    (depthSystem F u).map (homOfLE (Nat.zero_le ℓ)) x₀ = trajectory F x₀ u ℓ := by
  induction ℓ with
  | zero => exact ConcreteCategory.congr_hom ((depthSystem F u).map_id 0) x₀
  | succ ℓ ih =>
    have hc : (depthSystem F u).map (homOfLE (Nat.zero_le (ℓ + 1))) =
        (depthSystem F u).map (homOfLE (Nat.zero_le ℓ)) ≫
          (depthSystem F u).map (homOfLE (Nat.le_add_right ℓ 1)) := by
      rw [← Functor.map_comp]
      rfl
    have hs : (depthSystem F u).map (homOfLE (Nat.le_add_right ℓ 1)) =
        TypeCat.ofHom fun x => F x (u ℓ) := nonAutonomous_map_succ _ _ ℓ
    rw [hc, hs, trajectory_succ]
    exact congrArg (fun x => F x (u ℓ)) ih

/-- **The Koopman lift is a morphism of Wang systems.** Under a finite Koopman realisation
(Definition 4.6), the dictionary `Ψ` is a natural transformation from the forward pass to the
lifted recurrence, for every fixed control sequence. Naturality on one step is the realisation
equation `Ψ(F(x, u)) = A Ψ(x) + B u`. -/
def koopmanLift {F : X → U → X} {Ψ : X → ι → 𝕜} {control : U → κ → 𝕜}
    {A : Matrix ι ι 𝕜} {B : Matrix ι κ 𝕜} (h : IsKoopmanRealisation F Ψ control A B)
    (u : ℕ → U) : depthSystem F u ⟶ liftedSystem A B control u :=
  NatTrans.ofSequence (fun _ => TypeCat.ofHom Ψ) fun n => by
    ext x
    simp only [depthSystem, liftedSystem, nonAutonomous_map_succ]
    exact h x (u n)

/-- **Lifting commutes with evolving.** For all depths `i ≤ j` and every state `x`, lifting
after `j - i` layers equals running the lifted recurrence on `Ψ(x)`. This is naturality of
`koopmanLift`. -/
theorem lift_commutes {F : X → U → X} {Ψ : X → ι → 𝕜} {control : U → κ → 𝕜}
    {A : Matrix ι ι 𝕜} {B : Matrix ι κ 𝕜} (h : IsKoopmanRealisation F Ψ control A B)
    (u : ℕ → U) {i j : ℕ} (hij : i ≤ j) (x : X) :
    Ψ ((depthSystem F u).map (homOfLE hij) x) =
      (liftedSystem A B control u).map (homOfLE hij) (Ψ x) :=
  ConcreteCategory.congr_hom ((koopmanLift h u).naturality (homOfLE hij)) x

/-- **Sanity check.** For the quadratic example of `SpectralIdentifiability.Basic`, lifting the
forward pass from depth `0` to depth `2` equals the lifted recurrence applied to `Ψ(x₀)`. -/
theorem quadratic_lift_two (u : ℕ → ℝ) (x₀ : Fin 2 → ℝ) :
    quadraticDictionary ((depthSystem quadraticLayer u).map (homOfLE (Nat.zero_le 2)) x₀) =
      (liftedSystem quadraticA quadraticB (fun v : ℝ => ![v]) u).map (homOfLE (Nat.zero_le 2))
        (quadraticDictionary x₀) :=
  lift_commutes quadraticExample u (Nat.zero_le 2) x₀

end LeanInterp.Bridges.FunctorialDynamicsSpectral
