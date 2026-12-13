import Mathlib

/-!
# Self-conditioning chains

A model that reads its own output runs a loop. In a **state** `s` it has a **predictive** law on
the next token. It samples a token `k`, appends it to its context, and moves to the state
`update s k`. A Pólya urn, a Bayesian posterior over modes, and an intervened model that ignores its
own tokens are all loops of this kind. This file gives the shared machinery.

## How the chain is encoded

We do not build a measure on paths. As in `BehaviorDynamics.Retraining`, one step acts on an
**observable** `f` of the state by

  `(step f)(s) = ∑_k pred(s, k) f(update s k)`,

the expected value of `f` after one token. Its `t`-fold iterate `expect t f s` is the expected
value of `f` after `t` tokens from the state `s`. The Markov property is built in: `t + 1` tokens
are one token and then `t` more (`expect_succ`).

A set `V` of **valid** states is one on which the predictive is a law, and which the loop never
leaves along a token of positive probability (`IsValid`). Expectations are monotone and keep
constants on valid states.

## Main declarations

* `SelfChain`, `SelfChain.step`, `SelfChain.expect`, `SelfChain.seqProb`.
* `SelfChain.IsValid`: the predictive is a law, and valid states lead to valid states.
* `expect_add`, `expect_const_mul`, `expect_sub`, `step_sum`: expectation is linear.
* `expect_mono`, `expect_congr`, `expect_const`: on valid states it is monotone and keeps
  constants.
* `expect_eq_of_martingale`: **a martingale keeps its expectation at every step.**
* `expect_le_of_contract`: an observable that one step shrinks by `ρ` shrinks by `ρ^t` in `t`
  steps.
* `expect_of_update_eq_self`: a loop that never moves keeps every observable surely.
-/

namespace LeanInterp.SeeingDoing

open Finset

/-- A **self-conditioning chain**: in state `s` the model predicts the next token with `pred s`,
samples a token `k`, and moves to `update s k`. -/
structure SelfChain (S Tok : Type*) where
  /-- The predictive law `pred s k` of the next token `k` in state `s`. -/
  pred : S → Tok → ℝ
  /-- The state after the model appends token `k` to its context. -/
  update : S → Tok → S

namespace SelfChain

variable {S Tok : Type*} [Fintype Tok] (C : SelfChain S Tok)

/-- **One token**, acting on an observable: `(step f)(s) = ∑_k pred(s, k) f(update s k)`, the
expected value of `f` after the model writes one more token. -/
def step (f : S → ℝ) (s : S) : ℝ := ∑ k, C.pred s k * f (C.update s k)

/-- **The expected value of `f` after `t` tokens** from state `s`: the `t`-fold iterate of
`step`. -/
def expect (t : ℕ) (f : S → ℝ) : S → ℝ := C.step^[t] f

/-- **The probability of a token sequence**: the product of the predictive probabilities along the
loop that writes it. -/
def seqProb : S → List Tok → ℝ
  | _, [] => 1
  | s, k :: ks => C.pred s k * seqProb (C.update s k) ks

/-- After no tokens the expected value is the value now. -/
@[simp] theorem expect_zero (f : S → ℝ) : C.expect 0 f = f := rfl

/-- **The Markov property, by definition**: `t + 1` tokens are one token, then `t` more from the
new state. -/
theorem expect_succ (t : ℕ) (f : S → ℝ) (s : S) :
    C.expect (t + 1) f s = ∑ k, C.pred s k * C.expect t f (C.update s k) := by
  simp only [expect, Function.iterate_succ_apply']
  rfl

/-- The same Markov property read the other way: `t + 1` tokens are `t` tokens of the one-step
expectation. -/
theorem expect_succ' (t : ℕ) (f : S → ℝ) : C.expect (t + 1) f = C.expect t (C.step f) :=
  Function.iterate_succ_apply _ _ _

/-- Expectation is additive. -/
theorem expect_add (t : ℕ) (f g : S → ℝ) (s : S) :
    C.expect t (fun s => f s + g s) s = C.expect t f s + C.expect t g s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [expect_succ, ih, mul_add, sum_add_distrib]

/-- Expectation commutes with multiplication by a constant. -/
theorem expect_const_mul (t : ℕ) (c : ℝ) (f : S → ℝ) (s : S) :
    C.expect t (fun s => c * f s) s = c * C.expect t f s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [expect_succ, ih, mul_sum]
    exact sum_congr rfl fun k _ => by ring

/-- Expectation commutes with subtraction. -/
theorem expect_sub (t : ℕ) (f g : S → ℝ) (s : S) :
    C.expect t (fun s => f s - g s) s = C.expect t f s - C.expect t g s := by
  have h := C.expect_add t (fun s => f s - g s) g s
  simp only [sub_add_cancel] at h
  linarith

/-- One step of a finite sum of observables is the sum of the steps. -/
theorem step_sum {ι : Type*} [Fintype ι] (f : ι → S → ℝ) (s : S) :
    C.step (fun s => ∑ i, f i s) s = ∑ i, C.step (f i) s := by
  simp only [step, mul_sum]
  exact sum_comm

/-! ### Valid states -/

/-- A set `V` of **valid states**: on it the predictive is a law, and a token of positive
probability never leads out of it. -/
structure IsValid (V : S → Prop) : Prop where
  /-- The predictive is nonnegative on valid states. -/
  pred_nonneg : ∀ s, V s → ∀ k, 0 ≤ C.pred s k
  /-- The predictive adds up to `1` on valid states. -/
  pred_sum : ∀ s, V s → ∑ k, C.pred s k = 1
  /-- A token of positive probability leads from a valid state to a valid state. -/
  update_mem : ∀ s, V s → ∀ k, C.pred s k ≠ 0 → V (C.update s k)

variable {C} {V : S → Prop}

/-- One step is monotone at a valid state: it only compares the observables after tokens of
positive probability. -/
theorem IsValid.step_mono (hC : C.IsValid V) {f g : S → ℝ} {s : S} (hs : V s)
    (hfg : ∀ k, C.pred s k ≠ 0 → f (C.update s k) ≤ g (C.update s k)) :
    C.step f s ≤ C.step g s := by
  refine sum_le_sum fun k _ => ?_
  by_cases hk : C.pred s k = 0
  · simp [hk]
  · exact mul_le_mul_of_nonneg_left (hfg k hk) (hC.pred_nonneg s hs k)

/-- **Expectation is monotone on valid states.** -/
theorem IsValid.expect_mono (hC : C.IsValid V) (t : ℕ) {f g : S → ℝ}
    (hfg : ∀ s, V s → f s ≤ g s) {s : S} (hs : V s) : C.expect t f s ≤ C.expect t g s := by
  induction t generalizing s with
  | zero => exact hfg s hs
  | succ t ih =>
    rw [expect_succ, expect_succ]
    exact hC.step_mono hs fun k hk => ih (hC.update_mem s hs k hk)

/-- Two observables that agree on valid states have the same expectation from a valid state. -/
theorem IsValid.expect_congr (hC : C.IsValid V) (t : ℕ) {f g : S → ℝ}
    (hfg : ∀ s, V s → f s = g s) {s : S} (hs : V s) : C.expect t f s = C.expect t g s :=
  le_antisymm (hC.expect_mono t (fun s h => (hfg s h).le) hs)
    (hC.expect_mono t (fun s h => (hfg s h).ge) hs)

/-- **A martingale keeps its expectation.** If one step leaves the expected value of `f` equal to
its value at every valid state, then `t` steps do too: `E[f(s_t)] = f(s_0)`. -/
theorem IsValid.expect_eq_of_martingale (hC : C.IsValid V) (t : ℕ) {f : S → ℝ}
    (hf : ∀ s, V s → C.step f s = f s) {s : S} (hs : V s) : C.expect t f s = f s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [expect_succ, ← hf s hs]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : C.pred s k = 0
    · simp [hk]
    · rw [ih (hC.update_mem s hs k hk)]

/-- **Constants are martingales**: the expected value of a constant is that constant. -/
theorem IsValid.expect_const (hC : C.IsValid V) (t : ℕ) (c : ℝ) {s : S} (hs : V s) :
    C.expect t (fun _ => c) s = c :=
  hC.expect_eq_of_martingale t (fun s hs => by simp [step, ← sum_mul, hC.pred_sum s hs]) hs

/-- **Geometric decay.** If one step shrinks a nonnegative observable `g` by the factor `ρ ≥ 0` at
every valid state, then `t` steps shrink it by `ρ^t`. -/
theorem IsValid.expect_le_of_contract (hC : C.IsValid V) {g : S → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hg : ∀ s, V s → C.step g s ≤ ρ * g s) (t : ℕ) {s : S} (hs : V s) :
    C.expect t g s ≤ ρ ^ t * g s := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    calc C.expect (t + 1) g s = ∑ k, C.pred s k * C.expect t g (C.update s k) := expect_succ ..
      _ ≤ ∑ k, C.pred s k * (ρ ^ t * g (C.update s k)) := by
          refine sum_le_sum fun k _ => ?_
          by_cases hk : C.pred s k = 0
          · simp [hk]
          · exact mul_le_mul_of_nonneg_left (ih (hC.update_mem s hs k hk))
              (hC.pred_nonneg s hs k)
      _ = ρ ^ t * C.step g s := by
          simp only [step, mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ ≤ ρ ^ t * (ρ * g s) := mul_le_mul_of_nonneg_left (hg s hs) (pow_nonneg hρ t)
      _ = ρ ^ (t + 1) * g s := by ring

/-- **A loop that never moves keeps every observable surely.** If every token leads from `s` back
to `s` and the predictive at `s` adds up to `1`, then the state after `t` tokens is `s` with
probability `1`: `E[f(s_t)] = f(s)` for every observable `f`. -/
theorem expect_of_update_eq_self {s : S} (hupd : ∀ k, C.update s k = s)
    (hsum : ∑ k, C.pred s k = 1) (t : ℕ) (f : S → ℝ) : C.expect t f s = f s := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [expect_succ, hupd, ih, ← sum_mul, hsum, one_mul]

end SelfChain

end LeanInterp.SeeingDoing
