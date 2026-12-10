import LeanInterp.ConstructiveAbstraction.SCM

/-!
# Well-defined macro causal models (Zhu, Garrido Mejia and Janzing, Sections 4 and 6)

A practitioner looks at a micro model through an **aggregation map** `p : X → X̄` and wants to
intervene on the macro variables `X̄`. A macro intervention `ī : X̄ → X̄` says what should happen to
the macro state. Many micro interventions realize it, and they can disagree about everything
else. The paper's remedy is a **complementary variable** `q : X × N → N̄`, the macro noise. It
records the causally relevant information that `p` throws away.

* An **implementation** of `ī` (Definition 3) is a micro intervention `i` that moves the macro
  state as `ī` says (`p ∘ i = ī ∘ p`) and leaves the macro noise unchanged.
* `ī` is **well-defined** (Definition 4) when it has an implementation and all implementations
  have the same macro effect.
* A **well-defined macro causal model** (Definition 5) is a macro mechanism `f̄` whose solutions
  predict the macro effect of every implementation.

Section 6 states the condition that makes all of this work for any model: the aggregated
mechanism factors through the macro state and the macro noise (Equation 4),
`p(f(x, n)) = f̄(p(x), q(x, n))`. Theorem 4 says that the macro noise then makes every macro
intervention well-defined. We prove it here, because the linear Theorem 2 is a special case.

## An added hypothesis in Theorem 4

The proof of Theorem 4 shows that `p(s⁽ⁱ⁾(n))` solves the intervened macro equation
`x̄ = ī(f̄(x̄, n̄))`, and then invokes "uniqueness (Assumption 1)". Assumption 1 is about the micro
model. The proof needs uniqueness of the **macro** intervened equation. We add that hypothesis,
and `theorem4_needs_macro_uniqueness` shows that it cannot be dropped: a model where every micro
equation has a unique solution, Equation (4) holds, and two implementations of the same macro
intervention have different macro effects.

## Main declarations

* `IsImplementation`: Definition 3.
* `IsWellDefinedIntervention`: Definition 4.
* `IsWellDefinedMacroModel`: Definition 5, relative to a class of macro interventions.
* `MacroFactorization`: Equation (4).
* `macroEffect_eq_macroSolution`, `implementations_agree`,
  `isWellDefinedIntervention_of_factorization`: Theorem 4.
* `theorem4_needs_macro_uniqueness`: the counterexample.
-/

namespace ConstructiveAbstraction

universe u v u' v'

variable {X : Type u} {N : Type v} {Xbar : Type u'} {Nbar : Type v'}

/-- **Definition 3 (implementation).** The micro intervention `i` **implements** the macro
intervention `ī` with respect to the aggregation map `p` and the macro noise `q` when

1. (macro target) `p ∘ i = ī ∘ p`: applying `i` and then aggregating is the same as aggregating
   and then applying `ī`;
2. (noise preservation) the macro noise of the intervened solution is the macro noise of the
   original solution, `q(s⁽ⁱ⁾(n), n) = q(s(n), n)` for every `n`.

The paper imposes Assumption 1 on every intervened model it considers. We build that into the
definition as a third field, so `s⁽ⁱ⁾` is a genuine solution function.

This definition takes `i` on the whole state space. Definition 3 asks `i` to act only on the
micro variables of one macro variable; `Block.lean` shows that such a block intervention is an
intervention on the whole space satisfying the macro target. -/
structure IsImplementation [Nonempty X] (M : SCM X N) (p : X → Xbar) (q : X → N → Nbar)
    (ibar : Xbar → Xbar) (i : X → X) : Prop where
  /-- Assumption 1 for the intervened micro model: `x = i(f(x, n))` has one solution. -/
  solvable : (M.intervene i).UniquelySolvable
  /-- Criterion 1, the macro target: `p ∘ i = ī ∘ p`. -/
  macro_target : ∀ x, p (i x) = ibar (p x)
  /-- Criterion 2, noise preservation: `q(s⁽ⁱ⁾(n), n) = q(s(n), n)`. -/
  noise_preservation : ∀ n, q ((M.intervene i).solution n) n = q (M.solution n) n

/-- **Definition 4 (well-defined macro intervention).** The macro intervention `ī` is well-defined
when it has at least one implementation and any two implementations `i`, `i'` have the same macro
effect: `p(s⁽ⁱ⁾(n)) = p(s⁽ⁱ'⁾(n))` for every noise value `n`. -/
structure IsWellDefinedIntervention [Nonempty X] (M : SCM X N) (p : X → Xbar)
    (q : X → N → Nbar) (ibar : Xbar → Xbar) : Prop where
  /-- Some micro intervention implements `ī`. -/
  exists_implementation : ∃ i, IsImplementation M p q ibar i
  /-- All implementations of `ī` have the same macro effect. -/
  effect_unique : ∀ i i', IsImplementation M p q ibar i → IsImplementation M p q ibar i' →
    ∀ n, p ((M.intervene i).solution n) = p ((M.intervene i').solution n)

/-- **Equation (4).** The aggregated mechanism **factors through** the macro state and the macro
noise: `p(f(x, n)) = f̄(p(x), q(x, n))` for every state `x` and noise `n`. The macro model
`M̄` has states `X̄`, noise `N̄` and mechanism `f̄`. -/
def MacroFactorization (M : SCM X N) (p : X → Xbar) (q : X → N → Nbar) (Mbar : SCM Xbar Nbar) :
    Prop :=
  ∀ x n, p (M.mechanism x n) = Mbar.mechanism (p x) (q x n)

/-- **Definition 5 (well-defined macro causal model)**, relative to a class `𝓘` of macro
interventions. The macro model `M̄`, with macro noise `q`, is a well-defined macro causal model
of `M` when

1. every macro state can be reached from every other by a well-defined macro intervention in `𝓘`;
2. for every implementation `i` of every `ī ∈ 𝓘`, the macro effect is the solution of the
   intervened macro model at the macro noise: `p(s⁽ⁱ⁾(n)) = s̄⁽ⁱ̄⁾(q(s(n), n))`.

The paper quantifies over "any macro-intervention" in criterion 2. We let the reader choose the
class `𝓘`. The reason is that criterion 2 needs a unique solution of the intervened macro model,
and for an arbitrary `ī` there may be none or several. Remark 2 uses the shift interventions. -/
structure IsWellDefinedMacroModel [Nonempty X] [Nonempty Xbar] (M : SCM X N) (p : X → Xbar)
    (q : X → N → Nbar) (Mbar : SCM Xbar Nbar) (𝓘 : Set (Xbar → Xbar)) : Prop where
  /-- Criterion 1: any macro state reaches any other through a well-defined intervention. -/
  reachable : ∀ xbar xbar' : Xbar,
    ∃ ibar ∈ 𝓘, IsWellDefinedIntervention M p q ibar ∧ ibar xbar = xbar'
  /-- Criterion 2: the macro model predicts the macro effect of every implementation. -/
  consistent : ∀ ibar ∈ 𝓘, ∀ i, IsImplementation M p q ibar i →
    ∀ n, p ((M.intervene i).solution n) = (Mbar.intervene ibar).solution (q (M.solution n) n)

/-- **A macro noise that is too rich leaves nothing to intervene on** (the "Interpretation"
paragraph after Definition 5). If the macro noise determines the micro state, as `q(x, n) = (x, n)`
does, then an implementation cannot move the micro solution at all, so it has no macro effect:
`p(s⁽ⁱ⁾(n)) = p(s(n))`. -/
theorem macroEffect_trivial_of_injective [Nonempty X] {M : SCM X N} {p : X → Xbar}
    {q : X → N → Nbar} {ibar : Xbar → Xbar} {i : X → X}
    (hq : ∀ n, Function.Injective fun x ↦ q x n) (hi : IsImplementation M p q ibar i) (n : N) :
    p ((M.intervene i).solution n) = p (M.solution n) :=
  congrArg p (hq n (hi.noise_preservation n))

/-! ## Theorem 4 -/

section Theorem4

variable [Nonempty X] [Nonempty Xbar] {M : SCM X N} {p : X → Xbar} {q : X → N → Nbar}
  {Mbar : SCM Xbar Nbar}
  {ibar : Xbar → Xbar} {i : X → X}

/-- The intervened macro structural equation `x̄ = ī(f̄(x̄, n̄))` has at most one solution. This is
the hypothesis that the proof of Theorem 4 needs and attributes to Assumption 1. -/
def MacroUnique (Mbar : SCM Xbar Nbar) (ibar : Xbar → Xbar) (nbar : Nbar) : Prop :=
  ∀ xbar ybar, (Mbar.intervene ibar).IsSolution nbar xbar →
    (Mbar.intervene ibar).IsSolution nbar ybar → xbar = ybar

omit [Nonempty Xbar] in
/-- The key step of Theorem 4. If Equation (4) holds and `i` implements `ī`, then the macro image
`p(s⁽ⁱ⁾(n))` of the intervened micro solution solves the intervened macro equation
`x̄ = ī(f̄(x̄, n̄))` at the macro noise `n̄ = q(s(n), n)` of the *unintervened* solution. -/
theorem macroImage_isSolution (hfac : MacroFactorization M p q Mbar)
    (hi : IsImplementation M p q ibar i) (n : N) :
    (Mbar.intervene ibar).IsSolution (q (M.solution n) n) (p ((M.intervene i).solution n)) := by
  set x := (M.intervene i).solution n
  have hx : x = i (M.mechanism x n) := SCM.solution_isSolution hi.solvable n
  change p x = ibar (Mbar.mechanism (p x) (q (M.solution n) n))
  calc p x = p (i (M.mechanism x n)) := congrArg p hx
    _ = ibar (p (M.mechanism x n)) := hi.macro_target _
    _ = ibar (Mbar.mechanism (p x) (q x n)) := by rw [hfac]
    _ = ibar (Mbar.mechanism (p x) (q (M.solution n) n)) := by rw [hi.noise_preservation n]

/-- **Theorem 4 (well-defined macro interventions, nonlinear case).** Suppose the macro noise `q`
satisfies Equation (4) and `i` implements `ī`. If the intervened macro equation has at most one
solution at the macro noise `q(s(n), n)`, then the macro effect of `i` is that solution:
`p(s⁽ⁱ⁾(n)) = s̄⁽ⁱ̄⁾(q(s(n), n))`.

The macro uniqueness hypothesis `hM̄` is added; see the module docstring and
`theorem4_needs_macro_uniqueness`. -/
theorem macroEffect_eq_macroSolution (hfac : MacroFactorization M p q Mbar)
    (hi : IsImplementation M p q ibar i) (n : N)
    (hMbar : MacroUnique Mbar ibar (q (M.solution n) n)) :
    p ((M.intervene i).solution n) = (Mbar.intervene ibar).solution (q (M.solution n) n) :=
  SCM.eq_solution_of_subsingleton hMbar (macroImage_isSolution hfac hi n)

/-- **Theorem 4, invariance over implementations.** Under Equation (4) and macro uniqueness, any two
implementations of the same macro intervention have the same macro effect. -/
theorem implementations_agree (hfac : MacroFactorization M p q Mbar) {i i' : X → X}
    (hi : IsImplementation M p q ibar i) (hi' : IsImplementation M p q ibar i') (n : N)
    (hMbar : MacroUnique Mbar ibar (q (M.solution n) n)) :
    p ((M.intervene i).solution n) = p ((M.intervene i').solution n) := by
  rw [macroEffect_eq_macroSolution hfac hi n hMbar, macroEffect_eq_macroSolution hfac hi' n hMbar]

/-- **Theorem 4, in the language of Definition 4.** Under Equation (4), a macro intervention with
at least one implementation is well-defined, provided its intervened macro equation has at most
one solution at every macro noise value. -/
theorem isWellDefinedIntervention_of_factorization (hfac : MacroFactorization M p q Mbar)
    (hex : ∃ i, IsImplementation M p q ibar i) (hMbar : ∀ nbar, MacroUnique Mbar ibar nbar) :
    IsWellDefinedIntervention M p q ibar where
  exists_implementation := hex
  effect_unique _ _ hi hi' n := implementations_agree hfac hi hi' n (hMbar _)

/-- **Theorem 4 gives Definition 5.** Under Equation (4), the macro model is a well-defined macro
causal model for the class `𝓘` as soon as (a) every macro intervention in `𝓘` has unique macro
solutions and (b) every macro state reaches every other through some `ī ∈ 𝓘` that has an
implementation. -/
theorem isWellDefinedMacroModel_of_factorization (hfac : MacroFactorization M p q Mbar)
    {𝓘 : Set (Xbar → Xbar)} (hMbar : ∀ ibar ∈ 𝓘, ∀ nbar, MacroUnique Mbar ibar nbar)
    (hreach : ∀ xbar xbar' : Xbar,
      ∃ ibar ∈ 𝓘, (∃ i, IsImplementation M p q ibar i) ∧ ibar xbar = xbar') :
    IsWellDefinedMacroModel M p q Mbar 𝓘 where
  reachable xbar xbar' := by
    obtain ⟨ibar, hibar, hex, happ⟩ := hreach xbar xbar'
    exact ⟨ibar, hibar,
      isWellDefinedIntervention_of_factorization hfac hex (hMbar ibar hibar), happ⟩
  consistent ibar hibar _ hi n := macroEffect_eq_macroSolution hfac hi n (hMbar ibar hibar _)

end Theorem4

/-! ## Macro uniqueness cannot be dropped from Theorem 4 -/

namespace MacroUniquenessCounterexample

/-- The micro states: a Boolean macro coordinate and an integer coordinate that `p` forgets. -/
abbrev MicroState := Bool × ℤ

/-- The micro mechanism. The first coordinate copies itself. The second one solves `z = -z` when
the first coordinate is `false` and `z = z + 1` when it is `true`. So the only solution is
`(false, 0)`. There is no noise (`N = Unit`). -/
def microModel : SCM MicroState Unit :=
  ⟨fun x _ ↦ (x.1, if x.1 then x.2 + 1 else -x.2)⟩

/-- The aggregation map keeps the Boolean coordinate. -/
def aggregation : MicroState → Bool := Prod.fst

/-- The macro noise is trivial. -/
def macroNoise : MicroState → Unit → Unit := fun _ _ ↦ ()

/-- The macro model copies the macro state: `x̄ = x̄`. Every macro state solves it. -/
def macroModel : SCM Bool Unit := ⟨fun xbar _ ↦ xbar⟩

/-- A second micro intervention: `(b, z) ↦ (b, 1 - z)`. It keeps the macro state, so it
implements the identity macro intervention. Under it the only solution is `(true, 0)`. -/
def flip : MicroState → MicroState := fun y ↦ (y.1, 1 - y.2)

/-- Equation (4) holds: the macro state of `f(x, n)` is the macro state of `x`. -/
theorem factorization : MacroFactorization microModel aggregation macroNoise macroModel :=
  fun _ _ ↦ rfl

/-- The micro model without intervention has exactly one solution, `(false, 0)`. -/
theorem micro_isSolution_iff (x : MicroState) : microModel.IsSolution () x ↔ x = (false, 0) := by
  obtain ⟨b, z⟩ := x
  cases b
  · simp only [SCM.IsSolution, microModel]; simp; omega
  · simp [SCM.IsSolution, microModel]

/-- Under `flip` the micro model has exactly one solution, `(true, 0)`. -/
theorem flip_isSolution_iff (x : MicroState) :
    (microModel.intervene flip).IsSolution () x ↔ x = (true, 0) := by
  obtain ⟨b, z⟩ := x
  cases b
  · simp [SCM.IsSolution, microModel, flip]
  · simp only [SCM.IsSolution, SCM.intervene_mechanism, microModel, flip]; simp; omega

/-- Assumption 1 for a model whose solution set is one point. -/
theorem uniquelySolvable_of_iff {M : SCM MicroState Unit} {x₀ : MicroState}
    (h : ∀ x, M.IsSolution () x ↔ x = x₀) : M.UniquelySolvable :=
  fun _ ↦ ⟨x₀, (h x₀).2 rfl, fun x hx ↦ (h x).1 hx⟩

/-- The identity intervention implements the identity macro intervention. -/
theorem id_isImplementation : IsImplementation microModel aggregation macroNoise id id where
  solvable := uniquelySolvable_of_iff micro_isSolution_iff
  macro_target _ := rfl
  noise_preservation _ := rfl

/-- `flip` implements the identity macro intervention too. -/
theorem flip_isImplementation : IsImplementation microModel aggregation macroNoise id flip where
  solvable := uniquelySolvable_of_iff flip_isSolution_iff
  macro_target _ := rfl
  noise_preservation _ := rfl

/-- **Theorem 4 needs macro uniqueness.** In this model every micro equation we use has a unique
solution and Equation (4) holds. Yet the identity and `flip` both implement the identity macro
intervention and have different macro effects (`false` and `true`). So the identity macro
intervention is not well-defined. The missing ingredient is uniqueness for the macro equation
`x̄ = x̄`, which every macro state solves. -/
theorem theorem4_needs_macro_uniqueness :
    MacroFactorization microModel aggregation macroNoise macroModel ∧
      microModel.UniquelySolvable ∧
      IsImplementation microModel aggregation macroNoise id id ∧
      IsImplementation microModel aggregation macroNoise id flip ∧
      aggregation ((microModel.intervene id).solution ()) ≠
        aggregation ((microModel.intervene flip).solution ()) ∧
      ¬ IsWellDefinedIntervention microModel aggregation macroNoise id := by
  have h0 : (microModel.intervene id).solution () = (false, 0) :=
    (micro_isSolution_iff _).1 (SCM.solution_isSolution id_isImplementation.solvable ())
  have h1 : (microModel.intervene flip).solution () = (true, 0) :=
    (flip_isSolution_iff _).1 (SCM.solution_isSolution flip_isImplementation.solvable ())
  have hne : aggregation ((microModel.intervene id).solution ()) ≠
      aggregation ((microModel.intervene flip).solution ()) := by
    rw [h0, h1]; decide
  refine ⟨factorization, id_isImplementation.solvable, id_isImplementation,
    flip_isImplementation, hne, fun hwd ↦ hne ?_⟩
  exact hwd.effect_unique _ _ id_isImplementation flip_isImplementation ()

end MacroUniquenessCounterexample

end ConstructiveAbstraction
