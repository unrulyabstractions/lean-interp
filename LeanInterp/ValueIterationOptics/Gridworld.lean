import LeanInterp.ValueIterationOptics.Deterministic

/-!
# The gridworld of Example 5

Hedges and Rodríguez Sakamoto, *Value Iteration is Optic Composition* (arXiv 2206.04547),
Section 2.4 and Example 5 with Figure 1. The agent walks on a `4 × 4` grid with the four moves
`←, →, ↑, ↓`. A move that would leave the grid leaves the agent where it is. The reward is `1`
in the top-left corner and `0` elsewhere. The value function starts as the immediate reward,
`V(0, 0) = 1`. The policy moves up everywhere.

The paper says that one value-improvement step `π ; λ ; V` "would leave the policy unchanged while
updating `V` to `π # λ # V`, which differs with `V` only at `(0, 1) ↦ β`". We compute the step
with the lens of Section 4.1 and find a second cell that changes.

**Plain intuition.** In the corner, moving up bumps into the wall, so the agent stays in the
corner and collects the reward again. The backup is `U + β V = 1 + β · 1`. The paper's figure
keeps the corner at `1`. That reading treats the corner as a terminal state whose value is
frozen at `1`, which the text does not say.

Coordinates are `(column, row)`, with `(0, 0)` at the top left and `↑` decreasing the row. This
matches the paper's claims at `(0, 1)` (below the corner) and `(1, 0)` (right of it).

Main declarations:

* `Dir`, `gridMove`, `cornerReward`: the gridworld of Example 5.
* `gridworld_value_improvement`: the exact result of one value-improvement step for every `β`.
* `gridworld_corner_changes`: the corner value changes from `1` to `1 + β`, so the step differs
  from `V` at two cells, not one.
-/

namespace LeanInterp.ValueIterationOptics

/-- **The four moves of Example 5.** -/
inductive Dir
  /-- Move one column to the left. -/
  | left
  /-- Move one column to the right. -/
  | right
  /-- Move one row up. -/
  | up
  /-- Move one row down. -/
  | down
  deriving DecidableEq

/-- The grid cell `(i, j)` for a natural number clipped into `0 … 3`. -/
def clip (n : ℕ) : Fin 4 := ⟨min n 3, by omega⟩

/-- **The deterministic transition of the gridworld.** A move off the grid leaves the agent in
place. A cell is `(column, row)`. -/
def gridMove : Fin 4 × Fin 4 → Dir → Fin 4 × Fin 4
  | (i, j), .left => (clip (i.val - 1), j)
  | (i, j), .right => (clip (i.val + 1), j)
  | (i, j), .up => (i, clip (j.val - 1))
  | (i, j), .down => (i, clip (j.val + 1))

/-- **The reward of Example 5**: `1` for every action taken in the top-left corner. -/
def cornerReward (x : Fin 4 × Fin 4) (_ : Dir) : ℝ := if x = (0, 0) then 1 else 0

/-- **The initial value function**: the immediate reward, `V(0, 0) = 1` and `0` elsewhere. -/
def cornerValue (x : Fin 4 × Fin 4) : ℝ := if x = (0, 0) then 1 else 0

/-- **One value-improvement step of Example 5, computed.** With the policy that always moves up,
one step of `π ; λ` closed by the initial value gives `1 + β` in the corner, `β` in the cell below
the corner, and `0` elsewhere. -/
theorem gridworld_value_improvement (β : ℝ) (x : Fin 4 × Fin 4) :
    ((policyLens fun _ => Dir.up).comp (transitionLens gridMove cornerReward β)).costate
        cornerValue x
      = if x = (0, 0) then 1 + β else if x = (0, 1) then β else 0 := by
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j <;>
    simp [Lens.costate, Lens.comp, policyLens, transitionLens, gridMove, cornerReward, cornerValue,
      clip, Fin.ext_iff]

/-- **The step changes the corner too.** For `β > 0` the corner value moves from `1` to `1 + β`.
So the step differs from the initial value at two cells, `(0, 0)` and `(0, 1)`, while Example 5
names only `(0, 1)`. -/
theorem gridworld_corner_changes {β : ℝ} (hβ : 0 < β) :
    ((policyLens fun _ => Dir.up).comp (transitionLens gridMove cornerReward β)).costate
        cornerValue (0, 0) ≠ cornerValue (0, 0) := by
  rw [gridworld_value_improvement]
  simp [cornerValue]
  linarith

end LeanInterp.ValueIterationOptics
