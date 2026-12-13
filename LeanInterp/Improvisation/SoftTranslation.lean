import Mathlib

/-!
# Soft translation: the round trip through a noisy code

This file formalizes the finite algebraic part of result M14 of the improvisation design.

Saketopoulou and Pellegrini treat the fit between a translation and what it translates as a
matter of degree (Gender Without Identity, pp. 64 to 65). We model a graded translation as a
channel `Q` from signals to meanings, with a law `p` on signals. Reading a meaning back gives the
Bayesian inverse `Q†`, and the **round trip** `K = Q Q†` is a Markov kernel on signals: from `x`,
draw a meaning `n` by `Q`, then draw a signal from the posterior given `n`.

`K` is the signal half of a two-block data-augmentation Gibbs sampler (Liu, Wong and Kong 1994).
We prove the finite facts:

* `K` is reversible for `p`, and each of its rows sums to one.
* A deterministic code gives an idempotent round trip: one round already lands in the posterior
  of the meaning, and a second round changes nothing.
* The converse fails: a channel whose rows are all equal is far from deterministic, yet its round
  trip is idempotent too.

The spectral facts of M14 (eigenvalues in `[0, 1]`, the second one equal to the squared maximal
correlation, convergence of `K^t`) are not formalized here.

**Where the reading stops.** Iterated without fresh input from the other, the round trip forgets
which signal it started from. The limit loses discrimination; it does not re-center the self.

## Main declarations

* `Improvisation.meaningMass`, `Improvisation.roundTrip`.
* `Improvisation.roundTrip_reversible`, `Improvisation.sum_roundTrip`.
* `Improvisation.roundTrip_idempotent_of_deterministic`.
* `Improvisation.uniformChannel_roundTrip_idempotent`: the converse fails.
-/

namespace LeanInterp.Improvisation

open Finset

variable {X Nn : Type*} [Fintype X] [Fintype Nn]

/-- **The mass of a meaning**: the chance `r n = ∑_x p(x) Q(n | x)` that the translation produces
meaning `n`. -/
def meaningMass (p : X → ℝ) (Q : X → Nn → ℝ) (n : Nn) : ℝ := ∑ x, p x * Q x n

/-- **The round trip** `K = Q Q†`: from signal `x`, draw a meaning by `Q`, then draw a signal from
the posterior `p(y) Q(n | y) / r(n)`. -/
noncomputable def roundTrip (p : X → ℝ) (Q : X → Nn → ℝ) (x y : X) : ℝ :=
  ∑ n, Q x n * (p y * Q y n / meaningMass p Q n)

/-- **The round trip is reversible** for the law on signals: `p(x) K(x, y) = p(y) K(y, x)`. -/
theorem roundTrip_reversible (p : X → ℝ) (Q : X → Nn → ℝ) (x y : X) :
    p x * roundTrip p Q x y = p y * roundTrip p Q y x := by
  simp only [roundTrip, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  ring

/-- **Each row of the round trip sums to one**, when every meaning has positive mass and every row
of the channel sums to one. -/
theorem sum_roundTrip (p : X → ℝ) (Q : X → Nn → ℝ) (hQ : ∀ x, ∑ n, Q x n = 1)
    (hr : ∀ n, 0 < meaningMass p Q n) (x : X) : ∑ y, roundTrip p Q x y = 1 := by
  simp only [roundTrip]
  rw [sum_comm]
  have hpost : ∀ n, ∑ y, p y * Q y n / meaningMass p Q n = 1 := fun n ↦ by
    rw [← sum_div]
    exact div_self (hr n).ne'
  simp only [← mul_sum, hpost, mul_one, hQ]

/-- **The channel of a deterministic code** `f`: meaning `f x` with certainty. -/
def codeChannel [DecidableEq Nn] (f : X → Nn) (x : X) (n : Nn) : ℝ := if f x = n then 1 else 0

/-- The round trip of a deterministic code: from `x`, draw `y` from the law `p` restricted to the
fibre of `f x`. -/
theorem roundTrip_codeChannel [DecidableEq Nn] (p : X → ℝ) (f : X → Nn) (x y : X) :
    roundTrip p (codeChannel f) x y =
      if f y = f x then p y / meaningMass p (codeChannel f) (f x) else 0 := by
  simp only [roundTrip, codeChannel, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
    mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

/-- **A deterministic code gives an idempotent round trip** (M14), when the law on signals has
full support. One round lands in the posterior of the meaning; a second changes nothing. -/
theorem roundTrip_idempotent_of_deterministic [DecidableEq Nn] (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (f : X → Nn) (x y : X) :
    ∑ z, roundTrip p (codeChannel f) x z * roundTrip p (codeChannel f) z y =
      roundTrip p (codeChannel f) x y := by
  have hmass : meaningMass p (codeChannel f) (f x) = ∑ z ∈ univ.filter (f · = f x), p z := by
    simp only [meaningMass, codeChannel, mul_ite, mul_one, mul_zero, sum_ite, sum_const_zero,
      add_zero]
  have hpos : 0 < meaningMass p (codeChannel f) (f x) :=
    hmass ▸ sum_pos (fun z _ ↦ hp z) ⟨x, mem_filter.2 ⟨mem_univ x, rfl⟩⟩
  simp only [roundTrip_codeChannel]
  have hterm : ∀ z, (if f z = f x then p z / meaningMass p (codeChannel f) (f x) else 0) *
      (if f y = f z then p y / meaningMass p (codeChannel f) (f z) else 0) =
      (if f z = f x then p z / meaningMass p (codeChannel f) (f x) else 0) *
      (if f y = f x then p y / meaningMass p (codeChannel f) (f x) else 0) := fun z ↦ by
    by_cases hz : f z = f x
    · rw [hz]
    · simp only [hz, ite_false, zero_mul]
  rw [sum_congr rfl fun z _ ↦ hterm z, ← sum_mul, sum_ite, sum_const_zero, add_zero, ← sum_div,
    ← hmass, div_self hpos.ne', one_mul]

/-- **The converse fails** (M14). The channel that sends each of two signals to each of two
meanings with chance `1/2` is not deterministic. Under the uniform law its round trip is the
constant kernel `1/2`, which is idempotent. So an idempotent round trip need not come from a
deterministic code. -/
theorem uniformChannel_roundTrip_idempotent :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let Q : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    (∀ x y, roundTrip p Q x y = 1 / 2) ∧
      (∀ x y, ∑ z, roundTrip p Q x z * roundTrip p Q z y = roundTrip p Q x y) ∧
      ¬ ∃ f : Fin 2 → Fin 2, ∀ x n, Q x n = if f x = n then 1 else 0 := by
  intro p Q
  have hK : ∀ x y, roundTrip p Q x y = 1 / 2 := fun x y ↦ by
    simp only [roundTrip, meaningMass, p, Q, Fin.sum_univ_two]
    norm_num
  refine ⟨hK, fun x y ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · simp only [hK, Fin.sum_univ_two]
    norm_num
  · have h := hf 0 (f 0)
    simp only [Q, ite_true] at h
    norm_num at h

end LeanInterp.Improvisation
