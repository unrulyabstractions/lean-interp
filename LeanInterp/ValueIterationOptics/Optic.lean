import LeanInterp.Common.DStoch
import LeanInterp.Common.Expectation

/-!
# Stochastic optics with real-valued feedback

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Sections 3.1 and 4.3. A Markov decision process has random transitions. The paper therefore
works with **mixed optics** in `Optic_{Mark,Conv}`: the forward pass is a Markov kernel, that
is a morphism of the Kleisli category `Mark` of the probability monad, and the backward pass is
an affine map on a convex set (Example 4).

**Vocabulary.** A **costate** of an output type `Y` is a payoff function `k : Y → ℝ`. Closing an
optic `X ⟶ Y` by `k` gives a payoff function on `X`: run forward, score the output with `k`, pass
the score back, and average. We write `ℓ ; m` for `ℓ.comp m`: run `ℓ`, then `m`.

**What we formalize.** We take the case the paper uses for every MDP, where the feedback
objects are the real line. Then:

* The forward pass is a morphism `X ⟶ Residual × Y` of `DStoch`, the Kleisli category of `PMF`
  from `Common.DStoch`. It also hands a **residual** to the backward pass.
* The backward pass is, for each residual value `m`, an affine map `r ↦ c + w r` on `ℝ`. The
  paper writes `g'(x, a)(r) = U(x, a) + β r`. The paper's backward pass takes a distribution over
  residuals and a payoff. Because it must respect averaging, a single residual determines it, so
  we store the per-residual affine map.

**What we leave out.** In the paper, two optics are equal when they differ only in how they
encode the residual. We do not identify them. We compare optics only through the payoff functions
they produce (their costates), which is what the paper uses. We do not need the monoidal structure
of optics.

**Plain intuition.** An optic is a two-way street with a random forward pass. The forward pass
turns an input into a random output and leaves a note (the residual). The backward pass reads
the note and turns feedback on the output into feedback on the input. For a Bellman backup the
feedback is a payoff: the future value comes back and the optic adds the reward now.

Main declarations:

* `RealAffine`: the backward maps `r ↦ c + w r`, with composition.
* `StochOptic`, `StochOptic.comp`, `StochOptic.id`, `StochOptic.pow`: optics and their
  composition.
* `StochOptic.costate`: closing an optic by a payoff function (the paper's continuation functor
  `K`). A value function is a costate.
* `StochOptic.costate_comp`, `StochOptic.costate_id`, `StochOptic.costate_pow`: `K` is a functor.
-/

namespace LeanInterp.ValueIterationOptics

open CategoryTheory

/-- **An affine map of the reals**, `r ↦ const + slope * r`. These are the backward passes of the
Bellman optics: the reward `const` is added now and the future payoff `r` is scaled by the
discount `slope`. -/
structure RealAffine where
  /-- The value at `r = 0`: the payoff collected now. -/
  const : ℝ
  /-- The factor on the incoming payoff `r`: the discount. -/
  slope : ℝ

/-- On a finite type, a constant factor comes out of an expectation. -/
theorem expectation_const_mul {ι : Type*} [Finite ι]
    (P : PMF ι) (c : ℝ) (h : ι → ℝ) :
    expectation P (fun i => c * h i) = c * expectation P h := by
  have := Fintype.ofFinite ι
  simp only [expectation_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace RealAffine

/-- Apply the affine map to a payoff. -/
def apply (f : RealAffine) (r : ℝ) : ℝ := f.const + f.slope * r

/-- The identity map `r ↦ r`. -/
def id : RealAffine := ⟨0, 1⟩

/-- **Composition** `(f ∘ g)(r) = f(g(r))`. Its constant is `f.const + f.slope * g.const`. -/
def comp (f g : RealAffine) : RealAffine := ⟨f.const + f.slope * g.const, f.slope * g.slope⟩

/-- The identity affine map acts as the identity. -/
@[simp] theorem id_apply (r : ℝ) : id.apply r = r := by simp [apply, id]

/-- Composing affine maps composes their action. -/
theorem comp_apply (f g : RealAffine) (r : ℝ) : (f.comp g).apply r = f.apply (g.apply r) := by
  simp only [apply, comp]
  ring

/-- **Affine maps commute with expectation.** On a finite type, the expected value of
`c + w h` is `c + w` times the expected value of `h`, because the weights add up to `1`. This is
the convexity structure (averaging commutes with the map) that makes the backward pass a
morphism of `Conv`. -/
theorem expectation_apply {ι : Type*} [Finite ι] (P : PMF ι) (f : RealAffine) (h : ι → ℝ) :
    expectation P (fun i => f.apply (h i)) = f.apply (expectation P h) := by
  have hsum : expectation P (fun i => f.const + f.slope * h i)
      = expectation P (fun _ => f.const) + expectation P (fun i => f.slope * h i) :=
    expectation_add P (fun _ => f.const) (fun i => f.slope * h i)
  simp only [apply]
  rw [hsum, expectation_const_mul, expectation_const]

end RealAffine

/-- The expectation of a function under a point mass is its value there. -/
theorem expectation_pure {ι : Type*} (a : ι) (f : ι → ℝ) : expectation (PMF.pure a) f = f a := by
  unfold expectation
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

/-- The expectation under a pushforward is the expectation of the composite. -/
theorem expectation_map {α β : Type*} [Finite α] [Finite β] (P : PMF α) (g : α → β)
    (f : β → ℝ) : expectation (P.map g) f = expectation P (fun a => f (g a)) := by
  rw [← PMF.bind_pure_comp, expectation_bind]
  simp only [Function.comp_apply, expectation_pure]

universe u

/-- **A stochastic optic** `X ⟶ Y` with real feedback, a morphism of `Optic_{Mark,Conv}` in the
case the paper uses (Section 4.3). The forward pass is a channel of `DStoch` that outputs a
residual `m` together with the value `y`. The backward pass is an affine map for each residual.
The residual set is finite, so that expectations are finite sums. -/
structure StochOptic (X Y : Type u) where
  /-- The **residual**: the note the forward pass hands to the backward pass. -/
  Residual : Type u
  /-- The residual set is finite. -/
  finite_residual : Finite Residual
  /-- The **forward pass**, a morphism of `DStoch`, the Kleisli category of the probability
  monad. -/
  forward : DStoch.of X ⟶ DStoch.of (Residual × Y)
  /-- The **backward pass**: for each residual, an affine map of payoffs. -/
  backward : Residual → RealAffine

noncomputable section

namespace StochOptic

variable {X Y Z : Type u}

/-- **The identity optic**: the forward pass returns the input with an empty residual and the
backward pass returns the payoff unchanged. -/
def id : StochOptic X X where
  Residual := PUnit
  finite_residual := inferInstance
  forward := DStoch.ofFun fun x => (PUnit.unit, x)
  backward := fun _ => RealAffine.id

/-- **Sequential composition of optics** (Section 3.1: "composition of optics works by taking
the monoidal product of the residuals"). The forward pass of `ℓ` feeds the forward pass of `m`
in `DStoch`, and the residual is the pair of residuals. The backward pass composes the affine
maps, with `m`'s applied first. The two orders differ on purpose: `StochOptic.comp` is
diagrammatic (the left optic runs first), while `RealAffine.comp` is function composition (the
right map acts first). So the backward pass runs in reverse. -/
def comp (ℓ : StochOptic X Y) (m : StochOptic Y Z) : StochOptic X Z where
  Residual := ℓ.Residual × m.Residual
  finite_residual := by
    have := ℓ.finite_residual
    have := m.finite_residual
    infer_instance
  forward := ℓ.forward ≫ DStoch.ofKernel fun my =>
    (m.forward my.2).map fun nz => ((my.1, nz.1), nz.2)
  backward := fun mn => (ℓ.backward mn.1).comp (m.backward mn.2)

/-- **The continuation functor `K`** (Section 3.1). Close the backward pass by a function
`k : Y → ℝ` that turns each output into a payoff. The result at `x` is the expected payoff,
`E_{(m, y) ∼ forward x} [backward m (k y)]`. A value function is such a costate. -/
noncomputable def costate (ℓ : StochOptic X Y) (k : Y → ℝ) : X → ℝ :=
  fun x => expectation (ℓ.forward x) fun my => (ℓ.backward my.1).apply (k my.2)

/-- **`K` preserves identities**: closing the identity optic by `k` gives `k`. -/
theorem costate_id (k : X → ℝ) : (StochOptic.id : StochOptic X X).costate k = k := by
  funext x
  simp [costate, id, expectation_pure]

/-- **`K` is functorial** (Section 3.1: `K` respects composition: scoring a composite
equals scoring the second optic, then feeding that score into the first):
`K(ℓ ; m)(k) = K(ℓ)(K(m)(k))`. The proof pushes the expectation through the two-stage
forward pass and uses that the backward maps are affine. -/
theorem costate_comp [Finite Y] [Finite Z] (ℓ : StochOptic X Y) (m : StochOptic Y Z) (k : Z → ℝ) :
    (ℓ.comp m).costate k = ℓ.costate (m.costate k) := by
  have := ℓ.finite_residual
  have := m.finite_residual
  funext x
  simp only [costate, comp, DStoch.comp_apply]
  rw [expectation_bind]
  refine congrArg (expectation (ℓ.forward x)) (funext fun my => ?_)
  change expectation (PMF.map _ (m.forward my.2)) _ = _
  rw [expectation_map, ← RealAffine.expectation_apply]
  refine congrArg (expectation (m.forward my.2)) (funext fun nz => ?_)
  exact RealAffine.comp_apply _ _ _

/-- The `n`-fold composite of an endo-optic with itself. -/
def pow (ℓ : StochOptic X X) : ℕ → StochOptic X X
  | 0 => StochOptic.id
  | n + 1 => ℓ.comp (pow ℓ n)

/-- **Iterated optic composition is iteration of the costate map.** Closing the `n`-fold
composite of `ℓ` by `k` applies `v ↦ K(ℓ)(v)` to `k` exactly `n` times. -/
theorem costate_pow [Finite X] (ℓ : StochOptic X X) (n : ℕ) (k : X → ℝ) :
    (ℓ.pow n).costate k = (fun v => ℓ.costate v)^[n] k := by
  induction n generalizing k with
  | zero => exact costate_id k
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact costate_comp ℓ (ℓ.pow n) k

end StochOptic

end

end LeanInterp.ValueIterationOptics
