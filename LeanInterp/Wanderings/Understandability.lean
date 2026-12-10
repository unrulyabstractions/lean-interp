import Mathlib.Order.Basic
import Mathlib.Algebra.Order.Group.Nat

/-!
# Understandability (Section 5, opening; Equations 5.1 and 6.2)

The paper starts Section 5 with a claim about people, not about models.
An explanation is more or less understandable to a given subject in a given context.
There is no single ordering that works for everyone.

We model this with one function.
`Understandability Subject Expl V` gives, for every subject (a person in a context) and every
explanation, a value in an ordered set `V`.
Higher means easier to understand for that subject.

Main declarations:

* `Understandability`: the family `Und_x(𝔼)` of the paper.
* `Understandability.IsImprovementFor`: Equation 5.1. Interpreting the target as the proxy
  does not lower understandability for the subject `x`.
* `Understandability.InherentlyInterpretable`: Equation 6.2. Every subject finds the
  explanation well above a reference level.
* `Understandability.not_absolute`: a precise reading of "there is no absolute ordering
  for understandability". If two subjects rank two explanations in opposite strict
  orders, then no subject-independent order agrees with both.
* `fahrenheitCelsius`: the paper's weather forecast example, checked.
-/

namespace Wanderings

/-- **Understandability** (Section 5).
For every subject `x` (a person in a context) and every explanation `𝔼`, the paper writes
`Und_x(𝔼)` for how understandable `𝔼` is to `x`.
We take the values in any preorder `V`. Bigger values mean easier to understand. -/
structure Understandability (Subject Expl V : Type*) [Preorder V] where
  /-- `und x e` is `Und_x(e)`: how well subject `x` understands explanation `e`. -/
  und : Subject → Expl → V

namespace Understandability

variable {Subject Expl V : Type*} [Preorder V] (U : Understandability Subject Expl V)

/-- **Equation 5.1.** Interpretation maps a target explanation `target` to a proxy `proxy`.
For the subject `x` this is an improvement when the proxy is at least as understandable
as the target: `Und_x(𝔼_t) ≤ Und_x(𝔼_p)`. -/
def IsImprovementFor (x : Subject) (target proxy : Expl) : Prop :=
  U.und x target ≤ U.und x proxy

/-- Improvements chain: if `e₁ → e₂` and `e₂ → e₃` are improvements for `x`, so is
`e₁ → e₃`. This is why interpretations can be composed (Section 7, Equation 7.15) without
losing understandability for a fixed subject. -/
theorem IsImprovementFor.trans {x : Subject} {e₁ e₂ e₃ : Expl}
    (h₁₂ : U.IsImprovementFor x e₁ e₂) (h₂₃ : U.IsImprovementFor x e₂ e₃) :
    U.IsImprovementFor x e₁ e₃ :=
  le_trans h₁₂ h₂₃

/-- **Equation 6.2.** An explanation is *inherently interpretable* with respect to a
reference level `reference` (the paper's `R_U`) when every subject understands it far
better than the reference.
The paper writes `R_U ≪ Und_i(𝔼)`. "Much less than" has no fixed meaning, so we take the
relation `muchBelow` as a parameter. Taking `muchBelow := (· < ·)` gives the weakest
reading. -/
def InherentlyInterpretable (muchBelow : V → V → Prop) (reference : V) (e : Expl) : Prop :=
  ∀ x, muchBelow reference (U.und x e)

/-- **"There is no absolute ordering for understandability"** (Section 5).
Our precise reading: suppose subject `x₁` strictly prefers `e₂` to `e₁`, and subject `x₂`
strictly prefers `e₁` to `e₂`. Then no single relation `absolute` on explanations can
record every subject's strict preference as a strict preference of its own. -/
theorem not_absolute {x₁ x₂ : Subject} {e₁ e₂ : Expl}
    (h₁ : U.und x₁ e₁ < U.und x₁ e₂) (h₂ : U.und x₂ e₂ < U.und x₂ e₁) :
    ¬ ∃ absolute : Expl → Expl → Prop,
      (∀ x a b, U.und x a < U.und x b → absolute a b ∧ ¬ absolute b a) := by
  rintro ⟨absolute, h⟩
  exact (h x₁ e₁ e₂ h₁).2 (h x₂ e₂ e₁ h₂).1

/-- The weather example of Section 5. Two subjects (a Peruvian reader and John Smith), two
explanations (a forecast in Fahrenheit or in Celsius). Understandability is `1` for the
familiar unit and `0` for the other. -/
inductive Reader
  /-- The reader from Peru, used to Celsius. -/
  | peruvian
  /-- John Smith, used to Fahrenheit. -/
  | johnSmith
  deriving DecidableEq

/-- The two weather forecasts of Section 5. -/
inductive Forecast
  /-- The forecast in degrees Fahrenheit. -/
  | fahrenheit
  /-- The forecast in degrees Celsius. -/
  | celsius
  deriving DecidableEq

/-- Understandability for the weather example, valued in `ℕ`. -/
def fahrenheitCelsius : Understandability Reader Forecast ℕ where
  und
    | .peruvian, .celsius => 1
    | .peruvian, .fahrenheit => 0
    | .johnSmith, .fahrenheit => 1
    | .johnSmith, .celsius => 0

/-- The two displayed inequalities of Section 5 hold in the weather example:
`Und_me(𝔼_Fahrenheit) ≤ Und_me(𝔼_Celsius)` and
`Und_john(𝔼_Celsius) ≤ Und_john(𝔼_Fahrenheit)`. -/
example :
    fahrenheitCelsius.IsImprovementFor .peruvian .fahrenheit .celsius ∧
      fahrenheitCelsius.IsImprovementFor .johnSmith .celsius .fahrenheit := by
  simp [IsImprovementFor, fahrenheitCelsius]

/-- In the weather example no absolute ordering exists, by `not_absolute`. -/
example : ¬ ∃ absolute : Forecast → Forecast → Prop,
    (∀ x a b, fahrenheitCelsius.und x a < fahrenheitCelsius.und x b →
      absolute a b ∧ ¬ absolute b a) :=
  fahrenheitCelsius.not_absolute (x₁ := .peruvian) (x₂ := .johnSmith)
    (e₁ := .fahrenheit) (e₂ := .celsius) (by decide) (by decide)

end Understandability

end Wanderings
