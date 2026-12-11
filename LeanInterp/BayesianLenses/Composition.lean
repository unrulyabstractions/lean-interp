import LeanInterp.BayesianLenses.Inversion

/-!
# Bayesian updates compose optically

Smithe, *Bayesian Updates Compose Optically*, Theorem 5.2 and Section 5.1 (the discrete case);
thesis, Chapter 4.

Take two channels in a row, `c : X ⟶ Y` and `d : Y ⟶ Z`, and a prior `π` on `X`. We can invert
the composite `c ≫ d` in one step. Or we can invert in two steps. First invert `d` with respect to
the pushed-forward prior `c ∘ π`, which undoes the last stage and gives a belief about `Y`. Then
invert `c` with respect to `π`, which turns that belief into one about `X`. The theorem says the
two ways agree:

`(d ∘ c)†_π = c†_π ∘ d†_{c ∘ π}`.

**Notation.** In prose, `d ∘ c` means first `c`, then `d`; in Lean this is `c ≫ d`. The prior
`c ∘ π` pushed through `c` is `π.bind c`. A channel `c : X ⟶ Y` is a function `X → PMF Y`, and
`c x y` is the probability `c(y | x)`. `PMF` is Mathlib's probability mass function.
A **lens** is a forward map paired with a backward map that runs the other way.

This is the **lens law of composition**: the forward channels compose in the order `c, d`, and the
backward inversions compose in the opposite order, and the backward step for `d` uses the prior
that `c` produced. In `DStoch` the composite of two inversions is exactly an inversion of the
composite. Any other inversion of the composite agrees with it up to almost-equality, because
inversions are only unique that way.

## Main declarations

* `BayesianLenses.IsInversion.comp`: the composite of two inversions inverts the composite
  (Theorem 5.2, the product-rule form).
* `BayesianLenses.bayes_updates_compose`: every inversion of `c ≫ d` is almost-equal to
  `d†_{c ∘ π} ≫ c†_π` (Theorem 5.2).
* `BayesianLenses.bayesUpdate_comp`: the update along the composite is the two-step update.
* `BayesianLenses.IsInversion.id`: the identity channel is its own inversion.
* `BayesianLenses.not_unique_example`: a case where two inversions differ (so almost-equality
  cannot be improved to equality). `noisy_comp_two_step` in `BayesianLenses/Examples.lean` is a
  two-stage case with a
  prior of full support.
-/

namespace LeanInterp

open CategoryTheory

open scoped ENNReal

universe u

namespace BayesianLenses

noncomputable section

variable {X Y Z : DStoch.{u}}

/-- Pushing a prior through two channels in a row is pushing it through their composite. -/
theorem bind_comp (π : PMF X) (c : X ⟶ Y) (d : Y ⟶ Z) :
    π.bind (c ≫ d) = (π.bind c).bind d := (PMF.bind_bind π c d).symm

/-- **The composite of two inversions inverts the composite** (Theorem 5.2, discrete case). If `c'`
inverts `c` with respect to `π`, and `d'` inverts `d` with respect to `c ∘ π`, then `d' ≫ c'`
inverts `c ≫ d` with respect to `π`. The proof multiplies the two product rules and sums over the
middle value `y`. -/
theorem IsInversion.comp {c : X ⟶ Y} {d : Y ⟶ Z} {π : PMF X} {c' : Y ⟶ X} {d' : Z ⟶ Y}
    (hc : IsInversion c π c') (hd : IsInversion d (π.bind c) d') :
    IsInversion (c ≫ d) π (d' ≫ c') := by
  intro x z
  rw [bind_comp, DStoch.comp_apply_apply c d x z, DStoch.comp_apply, PMF.bind_apply (d' z) c' x,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  calc π x * (c x y * d y z) = d y z * (π x * c x y) := by ring
    _ = d y z * ((π.bind c) y * c' y x) := by rw [hc x y]
    _ = ((π.bind c) y * d y z) * c' y x := by ring
    _ = (((π.bind c).bind d) z * d' z y) * c' y x := by rw [hd y z]
    _ = ((π.bind c).bind d) z * (d' z y * c' y x) := by ring

/-- **Bayesian updates compose optically** (Theorem 5.2). Let `c'` and `d'` be inversions of `c`
and `d`, as above. Then every inversion `e` of the composite `c ≫ d` is almost-equal, with respect
to the output distribution `(c ≫ d) ∘ π`, to the lens composite `d' ≫ c'`. -/
theorem bayes_updates_compose {c : X ⟶ Y} {d : Y ⟶ Z} {π : PMF X} {c' : Y ⟶ X} {d' : Z ⟶ Y}
    {e : Z ⟶ X} (hc : IsInversion c π c') (hd : IsInversion d (π.bind c) d')
    (he : IsInversion (c ≫ d) π e) : AlmostEq (π.bind (c ≫ d)) e (d' ≫ c') :=
  he.almostEq (hc.comp hd)

/-- **Theorem 5.2 for the canonical inversions.** The canonical inversion of a composite is
almost-equal to the composite of the canonical inversions, in the order of the lens law,
`(d ∘ c)†_π ∼ c†_π ∘ d†_{c ∘ π}`. -/
theorem bayesInverse_comp (c : X ⟶ Y) (d : Y ⟶ Z) (π : PMF X) :
    AlmostEq (π.bind (c ≫ d)) (bayesInverse (c ≫ d) π)
      (bayesInverse d (π.bind c) ≫ bayesInverse c π) :=
  bayes_updates_compose (isInversion_bayesInverse c π) (isInversion_bayesInverse d (π.bind c))
    (isInversion_bayesInverse (c ≫ d) π)

/-- **The update along a composite is the two-step update.** Given an observation `z` that can
happen, the posterior over `X` is the posterior over `Y` (from inverting `d`), pushed back through
the inversion of `c`. -/
theorem bayesUpdate_comp (c : X ⟶ Y) (d : Y ⟶ Z) (π : PMF X) {z : Z}
    (hz : (π.bind (c ≫ d)) z ≠ 0) :
    bayesUpdate (c ≫ d) π z = (bayesUpdate d (π.bind c) z).bind (bayesInverse c π) :=
  bayesInverse_comp c d π z ((PMF.mem_support_iff _ _).2 hz)

/-- **The identity channel is its own inversion.** Observing a value gives no information beyond
the value. -/
theorem IsInversion.id (π : PMF X) : IsInversion (𝟙 X) π (𝟙 X) := by
  intro x y
  rw [DStoch.id_apply, DStoch.id_apply, show π.bind (𝟙 X) = π from PMF.bind_pure π]
  by_cases h : x = y
  · subst h; simp
  · rw [PMF.pure_apply_of_ne _ _ h, PMF.pure_apply_of_ne _ _ (Ne.symm h)]; simp

/-! ## Sanity checks -/

/-- Make the type `Bool` an object of `DStoch`. -/
abbrev boolObj : DStoch.{0} := DStoch.of Bool

/-- **Inversions can differ off the support, so almost-equality is the right notion.** With the
prior concentrated on `true` and the identity channel on `Bool`, the observation `false` never
happens. The channel returning `true` always, and the identity channel, are both inversions of
the identity. They disagree at `false`. This shows that inversions of one channel can be
distinct, so the almost-equality of Theorem 5.2 cannot be strengthened to equality. -/
theorem not_unique_example :
    IsInversion (𝟙 boolObj) (PMF.pure true) (𝟙 boolObj) ∧
    IsInversion (𝟙 boolObj) (PMF.pure true) (fun _ => PMF.pure true) ∧
    (𝟙 boolObj : boolObj ⟶ boolObj) ≠ (fun _ => PMF.pure true : boolObj ⟶ boolObj) := by
  refine ⟨IsInversion.id _, ?_, ?_⟩
  · intro x y
    rw [DStoch.id_apply, show (PMF.pure true).bind (𝟙 boolObj) = PMF.pure true from
      PMF.bind_pure _]
    cases x <;> cases y <;> simp
  · intro h
    have := congrFun h false
    simp only [DStoch.id_apply] at this
    exact Bool.false_ne_true (DStoch.pure_injective this)

end

end BayesianLenses

end LeanInterp
