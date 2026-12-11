import LeanInterp.Common.DStoch

/-!
# Bayesian inversion of a channel

Smithe, *Bayesian Updates Compose Optically*, Section 2.1 (and the thesis, Chapter 4,
*Compositional approximate Bayesian inference*): Definitions 2.3 and 2.5, Equation (8) and
Remark 2.1.

A channel `c : X ⟶ Y` turns a cause `x` into a random effect `y`. Bayes' rule runs this the other
way. Given a **prior** belief `π` about `x` and an observed `y`, it returns a **posterior** belief
about `x`. The rule is

`π(x) · c(y | x) = (c ∘ π)(y) · c†(x | y)`,

where `(c ∘ π)(y)` is the probability of seeing `y` at all. A channel `c† : Y ⟶ X` that satisfies
this rule is a **Bayesian inversion** of `c` with respect to `π`. It depends on `π`, and it is
only pinned down where `y` can actually happen: at a `y` of probability zero the rule says
nothing. So inversions are unique only up to **almost-equality**, agreement on the points of
positive probability.

## Main declarations

* `BayesianLenses.IsInversion`: the product rule (8).
* `BayesianLenses.AlmostEq`: almost-equality of two channels with respect to a prior (Def. 2.5).
* `BayesianLenses.IsInversion.almostEq`: inversions are unique up to almost-equality.
* `BayesianLenses.bayesInverse`: a canonical inversion, defined everywhere (it falls back to the
  prior at impossible observations), with `BayesianLenses.isInversion_bayesInverse`.
* `BayesianLenses.jointState`, `BayesianLenses.isInversion_iff_joint`: the product rule as the
  equality of two ways of writing one joint distribution (Equation (2)).
-/

namespace LeanInterp

open CategoryTheory

open scoped ENNReal

universe u

namespace BayesianLenses

noncomputable section

variable {X Y Z : DStoch.{u}}

/-- **Bayesian inversion** (Definition 2.3, Equation (8)). The channel `c' : Y ⟶ X` inverts
`c : X ⟶ Y` with respect to the prior `π` when the joint probability of cause `x` and effect `y`
is the same whichever way we read it: `π(x) c(y | x) = (c ∘ π)(y) c'(x | y)`. -/
def IsInversion (c : X ⟶ Y) (π : PMF X) (c' : Y ⟶ X) : Prop :=
  ∀ (x : X) (y : Y), π x * c x y = (π.bind c) y * c' y x

/-- **Almost-equality** (Definition 2.5). Two channels out of `X` are `π`-almost-equal when they
give the same distribution at every input that has positive probability under `π`. -/
def AlmostEq (π : PMF X) (f g : X ⟶ Y) : Prop :=
  ∀ x ∈ π.support, f x = g x

/-- Almost-equality is reflexive. -/
theorem AlmostEq.refl (π : PMF X) (f : X ⟶ Y) : AlmostEq π f f := fun _ _ => rfl

/-- Almost-equality is symmetric. -/
theorem AlmostEq.symm {π : PMF X} {f g : X ⟶ Y} (h : AlmostEq π f g) : AlmostEq π g f :=
  fun x hx => (h x hx).symm

/-- Almost-equality is transitive. -/
theorem AlmostEq.trans {π : PMF X} {f g h : X ⟶ Y} (h₁ : AlmostEq π f g) (h₂ : AlmostEq π g h) :
    AlmostEq π f h :=
  fun x hx => (h₁ x hx).trans (h₂ x hx)

/-- **Inversions are unique up to almost-equality** (Smithe 2020, Proposition 2.9;
thesis, Proposition 4.1.29). Two
inversions of `c` with respect to `π` agree wherever the observation has positive probability
under `c ∘ π`. They may differ at observations that never happen. -/
theorem IsInversion.almostEq {c : X ⟶ Y} {π : PMF X} {c₁ c₂ : Y ⟶ X} (h₁ : IsInversion c π c₁)
    (h₂ : IsInversion c π c₂) : AlmostEq (π.bind c) c₁ c₂ := by
  intro y hy
  have hne : (π.bind c) y ≠ 0 := (PMF.mem_support_iff _ _).1 hy
  have hfin : (π.bind c) y ≠ ∞ := PMF.apply_ne_top _ _
  ext x
  have h := (h₁ x y).symm.trans (h₂ x y)
  exact (ENNReal.mul_right_inj hne hfin).1 h

/-- The weight `π(x) c(y | x)` of each cause `x` that could have produced the effect `y`. Its sum
over `x` is the probability of `y`. -/
def causeWeight (c : X ⟶ Y) (π : PMF X) (y : Y) (x : X) : ℝ≥0∞ := π x * c x y

/-- The total weight of all causes of `y` is the probability of `y` under `c ∘ π`. -/
theorem tsum_causeWeight (c : X ⟶ Y) (π : PMF X) (y : Y) :
    ∑' x, causeWeight c π y x = (π.bind c) y := (PMF.bind_apply _ _ _).symm

/-- **The canonical Bayesian inversion** (Equation (3), Bayes' theorem). At an observation `y` of
positive probability, the posterior gives each cause `x` the weight `π(x) c(y | x)` divided by
the probability of `y`. At an observation that cannot happen, the rule says nothing, and we
return the prior `π`. -/
def bayesInverse (c : X ⟶ Y) (π : PMF X) : Y ⟶ X := fun y =>
  if h : (π.bind c) y = 0 then π
  else PMF.normalize (causeWeight c π y)
    (by rwa [tsum_causeWeight])
    (by rw [tsum_causeWeight]; exact PMF.apply_ne_top _ _)

/-- At an observation of positive probability, the canonical inversion is Bayes' formula
`c†(x | y) = π(x) c(y | x) / (c ∘ π)(y)` (Equation (3)). -/
theorem bayesInverse_apply (c : X ⟶ Y) (π : PMF X) {y : Y} (hy : (π.bind c) y ≠ 0) (x : X) :
    bayesInverse c π y x = ((π.bind c) y)⁻¹ * (π x * c x y) := by
  simp only [bayesInverse, hy, ↓reduceDIte, PMF.normalize_apply, causeWeight]
  exact mul_comm _ _

/-- **The canonical inversion is a Bayesian inversion.** Every channel admits an inversion with
respect to every prior (Definition 2.3 holds in `DStoch` without further hypotheses). -/
theorem isInversion_bayesInverse (c : X ⟶ Y) (π : PMF X) : IsInversion c π (bayesInverse c π) := by
  intro x y
  by_cases hy : (π.bind c) y = 0
  · have : causeWeight c π y x ≤ (π.bind c) y := by
      rw [← tsum_causeWeight]
      exact le_tsum (causeWeight c π y) x
    have h0 : π x * c x y = 0 := le_antisymm (hy ▸ this) bot_le
    rw [h0, hy, zero_mul]
  · have hfin : (π.bind c) y ≠ ∞ := PMF.apply_ne_top _ _
    rw [bayesInverse_apply c π hy, ← mul_assoc, ENNReal.mul_inv_cancel hy hfin, one_mul]

/-- The **Bayesian update** of the prior `π` along `c` given the observation `y` (Remark 2.1): the
posterior distribution over causes. -/
def bayesUpdate (c : X ⟶ Y) (π : PMF X) (y : Y) : PMF X := bayesInverse c π y

/-! ## The product rule as one joint distribution -/

/-- The **joint distribution** of cause and effect: draw `x` from `π`, then draw `y` from
`c(- | x)`. This is the left side of Equation (2). -/
def jointState (c : X ⟶ Y) (π : PMF X) : PMF (X × Y) :=
  π.bind fun x => (c x).map (Prod.mk x)

/-- The joint distribution gives the pair `(x, y)` the probability `π(x) c(y | x)`. -/
theorem jointState_apply (c : X ⟶ Y) (π : PMF X) (x : X) (y : Y) :
    jointState c π (x, y) = π x * c x y := by
  rw [jointState, PMF.bind_apply]
  refine (tsum_eq_single x fun x' hx' => ?_).trans ?_
  · rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun b => ?_)
    simp [Ne.symm hx']
  · rw [PMF.map_apply, tsum_eq_single y] <;> simp

/-- **The product rule as an equality of joint states** (Equation (2), Definition 2.3). `c'`
inverts `c` exactly when the joint state of `c` and `π`, and the swapped joint state of `c'` and
`c ∘ π`, are the same distribution on pairs. -/
theorem isInversion_iff_joint (c : X ⟶ Y) (π : PMF X) (c' : Y ⟶ X) :
    IsInversion c π c' ↔ jointState c π = (jointState c' (π.bind c)).map Prod.swap := by
  have key : ∀ (x : X) (y : Y), ((jointState c' (π.bind c)).map Prod.swap) (x, y) =
      (π.bind c) y * c' y x := by
    intro x y
    rw [PMF.map_apply]
    rw [tsum_eq_single (y, x)]
    · simp [jointState_apply]
    · intro p hp
      have hne : (x, y) ≠ Prod.swap p := fun h => hp (by rw [← Prod.swap_swap p, ← h]; rfl)
      simp [hne]
  constructor
  · intro h
    ext ⟨x, y⟩
    rw [jointState_apply, key]
    exact h x y
  · intro h x y
    have := congrArg (fun μ => μ (x, y)) h
    simpa only [jointState_apply, key] using this

end

end BayesianLenses

end LeanInterp
