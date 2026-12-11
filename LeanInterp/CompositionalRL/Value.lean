import LeanInterp.CompositionalRL.Category
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Basic

/-!
# Optimal values on the paper's MDPs

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, proof of Theorem 25. The paper writes the
Bellman optimality equation
`v*(s) = max_{a ∈ A_s} ∑_{s'} T(a)(s') (R(a) + γ v*(s'))`
for an MDP whose actions may vary with the state. We read it as a predicate on a candidate value
function, so that no maximum over a possibly empty or infinite set has to exist.

The **look-ahead value** of an action `a` against a value function `v` is
`R(a) + γ E_{T(a)}[v]`. A function `v` is **optimal** at a state `s` when no action available at
`s` has a look-ahead value above `v(s)`, and some action reaches `v(s)`. A **policy** picks one
action at each state. It is **greedy** for `v` when it picks an action that reaches `v(s)`.

Main declarations:

* `CMDP.qVal`: the look-ahead value of an action.
* `CMDP.BellmanAt`, `CMDP.IsOptimalValue`, `CMDP.IsOptimalOff`: optimality at a state, at all
  states, and at all states outside a set.
* `CMDP.qVal_map`: along a morphism, look-ahead values are preserved.
* `CMDP.IsPolicy`, `CMDP.Solved`: a policy, and a value with a greedy policy.
* `CMDP.isOptimalValue_unique`: on finitely many states the optimal value is unique.
* `CMDP.IsValueOf`, `CMDP.value_unique`, `CMDP.value_le_optimal`: the value of a policy is
  unique and lies below the optimal value.
-/

open CategoryTheory

universe u

namespace LeanInterp.CompositionalRL

namespace CMDP

variable (M : CMDP.{u}) (γ : ℝ)

/-- **The look-ahead value** of the action `a` against the value function `v`:
`R(a) + γ ∑_{s'} T(a)(s') v(s')`. -/
noncomputable def qVal (v : M.S → ℝ) (a : M.A) : ℝ :=
  M.reward a + γ * (M.trans a).expect v

/-- **Bellman optimality at a state `s`.** No action available at `s` looks ahead to more than
`v(s)`, and some action available at `s` looks ahead to exactly `v(s)`. This is
`v(s) = max_{a ∈ A_s} (R(a) + γ E_{T(a)}[v])` with the maximum made explicit. -/
def BellmanAt (v : M.S → ℝ) (s : M.S) : Prop :=
  (∀ a, M.state a = s → M.qVal γ v a ≤ v s) ∧ ∃ a, M.state a = s ∧ M.qVal γ v a = v s

/-- **`v` is an optimal value function** of `M` for the discount `γ`: Bellman optimality holds at
every state. -/
def IsOptimalValue (v : M.S → ℝ) : Prop := ∀ s, M.BellmanAt γ v s

/-- **`v` is optimal outside `U`**: Bellman optimality holds at every state not in `U`. The
states in `U` are exit states, where `v` is a given boundary value. -/
def IsOptimalOff (U : Set M.S) (v : M.S → ℝ) : Prop := ∀ s, s ∉ U → M.BellmanAt γ v s

/-- A **policy**: one action at each state, available at that state. -/
def IsPolicy (σ : M.S → M.A) : Prop := ∀ s, M.state (σ s) = s

/-- **`v` is optimal and `σ` is a policy that is greedy for it.** Then `v` is the value of
`σ` (see `value_of_solved`), so `σ` is an optimal policy. -/
def Solved (v : M.S → ℝ) (σ : M.S → M.A) : Prop :=
  M.IsOptimalValue γ v ∧ M.IsPolicy σ ∧ ∀ s, M.qVal γ v (σ s) = v s

variable {M γ}

/-- **Look-ahead values are preserved along a morphism.** The look-ahead value of `g a` in `N`
against `v` equals the look-ahead value of `a` in `M` against `v ∘ f`. -/
theorem qVal_map {N : CMDP.{u}} (m : M ⟶ N) (v : N.S → ℝ) (a : M.A) :
    N.qVal γ v (m.onAction a) = M.qVal γ (v ∘ m.onState) a := by
  unfold qVal
  rw [m.reward_comm, m.trans_comm, FinDist.expect_map]

/-- An optimal value function is optimal outside every set. -/
theorem IsOptimalValue.off (h : M.IsOptimalValue γ v) (U : Set M.S) : M.IsOptimalOff γ U v :=
  fun s _ => h s

/-- The value of a greedy policy: `v(s) = R(σ s) + γ E[v]` at every state. -/
theorem Solved.eq_qVal {v : M.S → ℝ} {σ : M.S → M.A} (h : M.Solved γ v σ) (s : M.S) :
    v s = M.qVal γ v (σ s) :=
  (h.2.2 s).symm

/-- **`w` is the value of the policy `σ`**: `w(s) = R(σ s) + γ E_{T(σ s)}[w]` for every `s`.
This is the policy-evaluation equation. -/
def IsValueOf (σ : M.S → M.A) (w : M.S → ℝ) : Prop := ∀ s, w s = M.qVal γ w (σ s)

/-- A solved pair says that `v` is the value of its greedy policy. -/
theorem value_of_solved {v : M.S → ℝ} {σ : M.S → M.A} (h : M.Solved γ v σ) :
    M.IsValueOf (γ := γ) σ v :=
  h.eq_qVal

/-! ### Uniqueness on finitely many states -/

section Finite

variable [Finite M.S]

/-- A real function on a finite nonempty type has a maximum. -/
theorem exists_max_real {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ x₀, ∀ x, f x ≤ f x₀ := by
  have := Fintype.ofFinite α
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨x, fun y => hx y (Finset.mem_univ y)⟩

omit [Finite M.S] in
/-- One step of look-ahead moves two guesses at most `γ` times as far apart as they were. -/
theorem qVal_sub_le (hγ : 0 ≤ γ) {v w : M.S → ℝ} {B : ℝ} (h : ∀ s, v s - w s ≤ B) (a : M.A) :
    M.qVal γ v a - M.qVal γ w a ≤ γ * B := by
  have hE : (M.trans a).expect (fun s => v s - w s) ≤ B := by
    simpa [FinDist.expect_const] using (M.trans a).expect_mono (w := fun _ => B) h
  rw [FinDist.expect_sub] at hE
  unfold qVal
  nlinarith

/-- **The optimal value is unique** (discount below one, finitely many states). -/
theorem isOptimalValue_unique (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v w : M.S → ℝ}
    (hv : M.IsOptimalValue γ v) (hw : M.IsOptimalValue γ w) : v = w := by
  have side : ∀ {v w : M.S → ℝ}, M.IsOptimalValue γ v → M.IsOptimalValue γ w →
      ∀ B, (∀ s, v s - w s ≤ B) → ∀ s, v s - w s ≤ γ * B := by
    intro v w hv hw B hB s
    obtain ⟨a, ha, hqa⟩ := (hv s).2
    have := (hw s).1 a ha
    have := qVal_sub_le hγ₀ hB a
    linarith
  have key : ∀ {v w : M.S → ℝ}, M.IsOptimalValue γ v → M.IsOptimalValue γ w →
      ∀ s, v s - w s ≤ 0 := by
    intro v w hv hw
    by_cases hne : Nonempty M.S
    · have := hne
      obtain ⟨s₀, hs₀⟩ := exists_max_real (fun s => v s - w s)
      intro s
      have h1 := side hv hw (v s₀ - w s₀) hs₀ s₀
      have h2 := hs₀ s
      nlinarith
    · exact fun s => (hne ⟨s⟩).elim
  funext s
  exact le_antisymm (by linarith [key hv hw s]) (by linarith [key hw hv s])

/-- **The value of a policy is unique** (discount below one, finitely many states). -/
theorem value_unique (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {σ : M.S → M.A} {w w' : M.S → ℝ}
    (hw : M.IsValueOf (γ := γ) σ w) (hw' : M.IsValueOf (γ := γ) σ w') : w = w' := by
  have key : ∀ {w w' : M.S → ℝ}, M.IsValueOf (γ := γ) σ w → M.IsValueOf (γ := γ) σ w' →
      ∀ s, w s - w' s ≤ 0 := by
    intro w w' hw hw'
    by_cases hne : Nonempty M.S
    · have := hne
      obtain ⟨s₀, hs₀⟩ := exists_max_real (fun s => w s - w' s)
      intro s
      have step : ∀ s, w s - w' s ≤ γ * (w s₀ - w' s₀) := fun s => by
        have := qVal_sub_le (M := M) hγ₀ hs₀ (σ s)
        rw [hw s, hw' s]
        exact this
      have h1 := step s₀
      have h2 := hs₀ s
      nlinarith
    · exact fun s => (hne ⟨s⟩).elim
  funext s
  exact le_antisymm (by linarith [key hw hw' s]) (by linarith [key hw' hw s])

/-- **A policy never beats the optimal value.** If `w` is the value of `σ` and `v` is optimal,
then `w ≤ v`. -/
theorem value_le_optimal (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {σ : M.S → M.A} {w v : M.S → ℝ}
    (hw : M.IsValueOf (γ := γ) σ w) (hv : M.IsOptimalValue γ v) (hσ : M.IsPolicy σ) :
    ∀ s, w s ≤ v s := by
  by_cases hne : Nonempty M.S
  · have := hne
    obtain ⟨s₀, hs₀⟩ := exists_max_real (fun s => w s - v s)
    have step : ∀ s, w s - v s ≤ γ * (w s₀ - v s₀) := fun s => by
      have h1 := qVal_sub_le (M := M) hγ₀ hs₀ (σ s)
      have h2 := (hv s).1 (σ s) (hσ s)
      rw [hw s]
      linarith
    intro s
    have h1 := step s₀
    have h2 := hs₀ s
    nlinarith
  · exact fun s => (hne ⟨s⟩).elim

end Finite

end CMDP

end LeanInterp.CompositionalRL
