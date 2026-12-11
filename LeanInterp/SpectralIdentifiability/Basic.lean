import Mathlib

/-!
# The forward pass as a controlled dynamical system, and its Koopman lift

Paper: Dhor and Chen, "Intrinsic Structure: Spectral Identifiability for Mechanistic
Interpretability", arXiv 2608.10172, Sections 3 and 4.

**The idea.** Fix one token position. Its residual-stream state `x` moves from layer to layer.
Read depth as time. The attention write `u` that the other positions send in is an outside
input, a **control**. One layer is then a map `F (x, u)` from the current state and control to
the next state (Definition 4.1). The map is nonlinear in the state.

The **Koopman operator** trades that nonlinearity for linearity in a bigger space. It acts on
**observables**, scalar functions `ψ` of the state, by composing them with the dynamics:
`(K ψ)(x, u) = ψ (F (x, u))` (Definition 4.4). This is linear in `ψ` even when `F` is not.

A **dictionary** `Ψ = (ψ₁, …, ψ_N)` is a finite list of observables. If its span is closed under
the dynamics (**Koopman invariance**, Definition 4.5), the lifted dynamics are exactly linear:
`Ψ (F (x, u)) = A Ψ(x) + B u` for matrices `A` and `B` (the **Koopman realisation**,
Definition 4.6). The eigenvalues of `A` are the object the paper identifies.

We use plain functions, so "the dictionary is closed under the dynamics" means equality at every
state. The paper works in `L²(μ)`, where equality holds outside a null set. On a measure with full
support the two agree; everywhere equality is the stronger requirement.

## Main declarations

* `depthLayerMap`: the residual layer map `x + u + m (x + u)` of Definition 4.1.
* `trajectory`: the states at every depth, given an initial state and controls.
* `koopman`, `koopmanAt`: the controlled Koopman operator (Definition 4.4), as linear maps.
* `dictionarySpan`, `KoopmanInvariant`: Definition 4.5 and Assumption 1.
* `DictionaryRich`: Definition 3.2, conditions (DR1) and (DR2).
* `IsKoopmanRealisation`: Definition 4.6.
* `lift_trajectory`: along a trajectory, the lifted states follow the linear recurrence
  `Ψ(x_{ℓ+1}) = A Ψ(x_ℓ) + B u_ℓ`, so `Ψ(x_ℓ) = Aˡ Ψ(x₀) + ∑ Aˡ⁻¹⁻ʲ B uⱼ`.
* `readout`: Definition 4.7.
* `quadraticExample`: a nonlinear layer with a three-function dictionary that realises it exactly.
-/

namespace LeanInterp.SpectralIdentifiability

open Matrix

variable {X U 𝕜 : Type*}

/-! ## The depth recurrence (Section 4.1) -/

/-- **The layer map of the controlled depth recurrence** (Definition 4.1, equation (7)). The
state `x` first receives the attention write `u`. The MLP sublayer `m` then reads the result and
adds its own write: `F (x, u) = x + u + m (x + u)`. -/
def depthLayerMap [Add X] (m : X → X) (x u : X) : X := x + u + m (x + u)

/-- **The trajectory of a controlled system.** Start at `x₀` and apply the layer map with the
control `u ℓ` at depth `ℓ`. Depth plays the role of time. -/
def trajectory (F : X → U → X) (x₀ : X) (u : ℕ → U) : ℕ → X
  | 0 => x₀
  | ℓ + 1 => F (trajectory F x₀ u ℓ) (u ℓ)

/-- The trajectory starts at the input: `x_0 = x₀`. -/
@[simp] theorem trajectory_zero (F : X → U → X) (x₀ : X) (u : ℕ → U) :
    trajectory F x₀ u 0 = x₀ := rfl

/-- One layer of the trajectory: `x_{ℓ+1} = F(x_ℓ, u_ℓ)` (Definition 4.1). -/
@[simp] theorem trajectory_succ (F : X → U → X) (x₀ : X) (u : ℕ → U) (ℓ : ℕ) :
    trajectory F x₀ u (ℓ + 1) = F (trajectory F x₀ u ℓ) (u ℓ) := rfl

/-! ## Observables and the Koopman operator (Section 4.2) -/

variable [Field 𝕜]

/-- **The controlled Koopman operator** (Definition 4.4, equation (8)). It sends an observable
`ψ` of the state to the observable `(x, u) ↦ ψ (F (x, u))` of state and control. It is linear in
`ψ`, whatever `F` is. -/
def koopman (F : X → U → X) : (X → 𝕜) →ₗ[𝕜] (X × U → 𝕜) :=
  LinearMap.funLeft 𝕜 𝕜 (fun p : X × U => F p.1 p.2)

/-- The Koopman operator evaluated at a state and a control: `(K ψ)(x, u) = ψ (F (x, u))`. -/
@[simp] theorem koopman_apply (F : X → U → X) (ψ : X → 𝕜) (p : X × U) :
    koopman F ψ p = ψ (F p.1 p.2) := rfl

/-- **The Koopman operator at a fixed control** (Section 4.2, `K_u`). Freezing the control at
`u` gives a linear map on observables of the state: `(K_u ψ)(x) = ψ (F (x, u))`. -/
def koopmanAt (F : X → U → X) (u : U) : Module.End 𝕜 (X → 𝕜) :=
  LinearMap.funLeft 𝕜 𝕜 (fun x => F x u)

/-- The Koopman operator at control `u`, evaluated at a state: `(K_u ψ)(x) = ψ (F (x, u))`. -/
@[simp] theorem koopmanAt_apply (F : X → U → X) (u : U) (ψ : X → 𝕜) (x : X) :
    koopmanAt F u ψ x = ψ (F x u) := rfl

/-- **The coordinate observables of a dictionary.** A vector-valued observable
`Ψ : X → (ι → 𝕜)` (Definition 4.3) has one scalar observable `x ↦ Ψ x i` per index `i`. -/
def coordinate {ι : Type*} (Ψ : X → ι → 𝕜) (i : ι) : X → 𝕜 := fun x => Ψ x i

/-- **The span of a dictionary** (Definition 4.5, `H_N`). All linear combinations of the
coordinate observables. -/
def dictionarySpan {ι : Type*} (Ψ : X → ι → 𝕜) : Submodule 𝕜 (X → 𝕜) :=
  Submodule.span 𝕜 (Set.range (coordinate Ψ))

/-- **Koopman invariance** (Definition 4.5, Assumption 1, and (DR2) of Definition 3.2). For
every control `u`, moving any observable of the span forward by one layer keeps it in the span.
We ask this for every control and every state; the paper asks it outside null sets. -/
def KoopmanInvariant {ι : Type*} (F : X → U → X) (Ψ : X → ι → 𝕜) : Prop :=
  ∀ u, ∀ ψ ∈ dictionarySpan Ψ, koopmanAt F u ψ ∈ dictionarySpan Ψ

/-- **Dictionary richness** (Definition 3.2). (DR1) the coordinate observables are linearly
independent; (DR2) their span is Koopman invariant. -/
structure DictionaryRich {ι : Type*} (F : X → U → X) (Ψ : X → ι → 𝕜) : Prop where
  /-- (DR1): no coordinate observable is a combination of the others. -/
  linearIndependent : LinearIndependent 𝕜 (coordinate Ψ)
  /-- (DR2): the span is closed under the dynamics. -/
  invariant : KoopmanInvariant F Ψ

/-- **The Koopman realisation** (Definition 4.6, equation (9)). Matrices `A` and `B` such that
the lifted next state is a linear function of the lifted state and the control:
`Ψ (F (x, u)) = A Ψ(x) + B u`. The map `control` turns a control into a vector in `𝕜ᵖ`. -/
def IsKoopmanRealisation {ι κ : Type*} [Fintype ι] [Fintype κ] (F : X → U → X)
    (Ψ : X → ι → 𝕜) (control : U → κ → 𝕜) (A : Matrix ι ι 𝕜) (B : Matrix ι κ 𝕜) : Prop :=
  ∀ x u, Ψ (F x u) = A *ᵥ Ψ x + B *ᵥ control u

/-- **A read-out** (Definition 4.7). A matrix `C` maps the lifted state at any layer to a
`q`-dimensional target, for example a set of logit directions. -/
def readout {ι ρ : Type*} [Fintype ι] (C : Matrix ρ ι 𝕜) (Ψ : X → ι → 𝕜) (x : X) : ρ → 𝕜 :=
  C *ᵥ Ψ x

/-- **The lift of one step.** Along a trajectory, a realisation turns the nonlinear step into the
linear step `Ψ(x_{ℓ+1}) = A Ψ(x_ℓ) + B u_ℓ`. -/
theorem lift_step {ι κ : Type*} [Fintype ι] [Fintype κ] {F : X → U → X} {Ψ : X → ι → 𝕜}
    {control : U → κ → 𝕜} {A : Matrix ι ι 𝕜} {B : Matrix ι κ 𝕜}
    (h : IsKoopmanRealisation F Ψ control A B) (x₀ : X) (u : ℕ → U) (ℓ : ℕ) :
    Ψ (trajectory F x₀ u (ℓ + 1)) = A *ᵥ Ψ (trajectory F x₀ u ℓ) + B *ᵥ control (u ℓ) :=
  h _ _

/-- **The lifted trajectory is a linear system** (Figure 1). A realisation unrolls to
`Ψ(x_ℓ) = Aˡ Ψ(x₀) + ∑_{j < ℓ} A^{ℓ-1-j} B u_j`. Every nonlinearity of the layers has moved
into the dictionary. -/
theorem lift_trajectory {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : X → U → X} {Ψ : X → ι → 𝕜} {control : U → κ → 𝕜} {A : Matrix ι ι 𝕜}
    {B : Matrix ι κ 𝕜} (h : IsKoopmanRealisation F Ψ control A B) (x₀ : X) (u : ℕ → U)
    (ℓ : ℕ) :
    Ψ (trajectory F x₀ u ℓ) =
      (A ^ ℓ) *ᵥ Ψ x₀ + ∑ j ∈ Finset.range ℓ, (A ^ (ℓ - 1 - j) * B) *ᵥ control (u j) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hsum : A *ᵥ ∑ j ∈ Finset.range ℓ, (A ^ (ℓ - 1 - j) * B) *ᵥ control (u j) =
        ∑ j ∈ Finset.range ℓ, (A ^ (ℓ + 1 - 1 - j) * B) *ᵥ control (u j) := by
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : ℓ + 1 - 1 - j = (ℓ - 1 - j) + 1 := by
        have := Finset.mem_range.1 hj
        omega
      rw [mulVec_mulVec, hj', pow_succ', Matrix.mul_assoc]
    rw [lift_step h, ih, Finset.sum_range_succ, mulVec_add, hsum, mulVec_mulVec, ← pow_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, add_assoc]

/-! ## A nonlinear layer with an exact realisation -/

/-- **A nonlinear layer for the sanity checks.** The state is a pair `(x₀, x₁)` of reals. The
layer halves `x₀`, and sets `x₁` to `x₁ / 3 + x₀² + u`, where the control `u` enters the second
coordinate only. The square makes the layer nonlinear. -/
noncomputable def quadraticLayer (x : Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![x 0 / 2, x 1 / 3 + x 0 ^ 2 + u]

/-- **A dictionary that linearises `quadraticLayer`.** The observables `x₀`, `x₁` and `x₀²`. -/
def quadraticDictionary (x : Fin 2 → ℝ) : Fin 3 → ℝ := ![x 0, x 1, x 0 ^ 2]

/-- The realisation matrix `A` of the quadratic example. -/
noncomputable def quadraticA : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, 0, 0; 0, 1 / 3, 1; 0, 0, 1 / 4]

/-- The control matrix `B` of the quadratic example: the control enters the second observable. -/
def quadraticB : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]

/-- **Sanity check for Definition 4.6.** The nonlinear `quadraticLayer` has the exact Koopman
realisation `(quadraticA, quadraticB)` on the dictionary `(x₀, x₁, x₀²)`. -/
theorem quadraticExample :
    IsKoopmanRealisation quadraticLayer quadraticDictionary (fun u => ![u]) quadraticA
      quadraticB := by
  intro x u
  ext i
  fin_cases i <;>
    simp [quadraticLayer, quadraticDictionary, quadraticA, quadraticB] <;> ring

end LeanInterp.SpectralIdentifiability
