import LeanInterp.FunctorialDynamics.Basic
import LeanInterp.FunctorialDynamics.Examples
import LeanInterp.Common.DStoch

/-!
# Stochastic systems: Markov chains as functors into `DStoch`

Wang, *Dynamical Systems as Functorial Realisations of Abstract Evolution Shapes*
(arXiv 2607.17455), Section 2.5 and Example 2.11.

A **stochastic system** of shape `S` is a functor `S ⥤ Stoch` into the category of measurable
spaces and Markov kernels. We use the discrete version `DStoch` of `Common/DStoch.lean`, the
Kleisli category of the probability monad `PMF`. A morphism is a function `α → PMF β`, and
composition sums over the middle value.

A time-homogeneous Markov chain with kernel `P : α → PMF α` is the autonomous system of `P` on the
shape `B ℕ`. The `n`-step transition kernel is `P` composed `n` times. A **state** of the system
is a distribution on `α`, a morphism `𝟙_ ⟶ α` in `DStoch`. An invariant state is a distribution
that every evolution fixes. This is exactly a **stationary distribution**.

## Main declarations

* `isTerminal_unit`: the one-point type is terminal in `DStoch`, so every state is monic.
* `markovChain`, `markovChain_map` (Example 2.11): the chain as a functor, and its `n`-step
  kernel as the iterated channel.
* `IsStationary`, `state_fixed_iff_isStationary`: stationary distributions are the states fixed
  by the evolution `1`, and so by every evolution.
* `stationaryInvariant`: a stationary distribution is an invariant subsystem in Wang's sense.
-/

namespace LeanInterp.FunctorialDynamics

noncomputable section

open CategoryTheory MonoidalCategory LeanInterp

universe u

/-- A probability distribution on one point is the point mass. -/
theorem pmf_punit_eq (p : PMF PUnit.{u + 1}) : p = PMF.pure PUnit.unit := by
  ext a
  cases a
  have h : p PUnit.unit = 1 := by simpa [tsum_fintype] using p.tsum_coe
  simpa using h

/-- **The one-point type is terminal in `DStoch`.** There is exactly one channel into the
one-point type, because a probability distribution on one point is the point mass. -/
def isTerminal_unit : Limits.IsTerminal (𝟙_ DStoch.{u}) :=
  Limits.IsTerminal.ofUniqueHom (fun _ => fun _ => PMF.pure PUnit.unit) fun _ _ =>
    DStoch.hom_ext fun _ => pmf_punit_eq _

/-- Every state `𝟙_ ⟶ X` of `DStoch` is a monomorphism, because its source is terminal. -/
instance mono_of_unit {X : DStoch.{u}} (μ : 𝟙_ DStoch.{u} ⟶ X) : Mono μ :=
  ⟨fun g h _ => isTerminal_unit.hom_ext g h⟩

variable {α : Type u}

/-- **A Markov chain as a stochastic dynamical system** (Example 2.11 of Wang). The chain with
transition kernel `P : α → PMF α` is the autonomous system of the channel `P` on `B ℕ`. -/
def markovChain (P : α → PMF α) : SingleObj (Multiplicative ℕ) ⥤ DStoch.{u} :=
  autonomous (DStoch.ofKernel P)

/-- The system of a chain sends the evolution `n` to the `n`-th iterated channel. -/
theorem markovChain_map (P : α → PMF α) (n : ℕ) :
    (markovChain P).map (evN n) = DStoch.iterate (DStoch.ofKernel P) n := by
  change iter (DStoch.ofKernel P) n = _
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih]; rfl

/-- **A stationary distribution** of the kernel `P`: running one step leaves it unchanged. -/
def IsStationary (P : α → PMF α) (μ : PMF α) : Prop := μ.bind P = μ

/-- Running a stationary distribution through `n` steps leaves it unchanged. -/
theorem IsStationary.bind_iterate {P : α → PMF α} {μ : PMF α} (h : IsStationary P μ) (n : ℕ) :
    μ.bind (DStoch.iterate (DStoch.ofKernel P) n) = μ := by
  induction n with
  | zero => exact PMF.bind_pure μ
  | succ n ih =>
    change μ.bind (fun a => (P a).bind (DStoch.iterate (DStoch.ofKernel P) n)) = μ
    rw [← PMF.bind_bind, h]
    exact ih

/-- **Stationary distributions are the states that every evolution fixes** (Section 3.1 of Wang,
shape `B ℕ`, in `DStoch`). A state `𝟙_ ⟶ α` is fixed by every iterate of the channel exactly when
its distribution is stationary. -/
theorem state_fixed_iff_isStationary (P : α → PMF α) (μ : PMF α) :
    (∀ n : ℕ, DStoch.ofPMF μ ≫ DStoch.iterate (DStoch.ofKernel P) n = DStoch.ofPMF μ) ↔
      IsStationary P μ := by
  constructor
  · intro h
    have h1 := congrFun (h 1) PUnit.unit
    change μ.bind (fun a => (P a).bind PMF.pure) = μ at h1
    have e : (fun a => (P a).bind PMF.pure) = P := funext fun a => PMF.bind_pure _
    rw [e] at h1
    exact h1
  · intro h n
    rw [DStoch.ofPMF_comp]
    exact congrArg DStoch.ofPMF (h.bind_iterate n)

/-- **A stationary distribution is an invariant subsystem** (Definition 3.1 of Wang) of the
chain, with underlying object the one-point type. -/
def stationaryInvariant (P : α → PMF α) (μ : PMF α) (h : IsStationary P μ) :
    InvariantSubsystem (markovChain P) where
  obj := 𝟙_ DStoch.{u}
  incl :=
    { app := fun _ => DStoch.ofPMF μ
      naturality := fun s t m => by
        have e : (markovChain P).map m =
            DStoch.iterate (DStoch.ofKernel P) (Multiplicative.toAdd (m : Multiplicative ℕ)) :=
          markovChain_map P (Multiplicative.toAdd (m : Multiplicative ℕ))
        have hfix := ((state_fixed_iff_isStationary P μ).2 h
          (Multiplicative.toAdd (m : Multiplicative ℕ))).symm
        simp only [Functor.const_obj_map]
        erw [Category.id_comp, e]
        exact hfix }
  mono := fun _ => mono_of_unit _

/-! ## A concrete chain -/

/-- The flip chain on `Bool`: from each state, move to the other state with probability one. -/
def flipChain : Bool → PMF Bool := fun b => PMF.pure (!b)

/-- The fair coin: each side of `Bool` has probability one half. -/
def fairCoin : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by
    rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

/-- **The fair coin is stationary** for the flip chain. -/
theorem flipChain_stationary : IsStationary flipChain fairCoin := by
  ext b
  cases b <;>
    simp [fairCoin, flipChain, PMF.bind_apply, tsum_fintype, PMF.pure_apply]

/-- **A point mass is not stationary** for the flip chain, so stationarity is not automatic. -/
theorem flipChain_not_stationary : ¬ IsStationary flipChain (PMF.pure true) := by
  intro h
  have := congrArg (fun p : PMF Bool => p true) h
  simp [flipChain] at this

end

end LeanInterp.FunctorialDynamics
