import LeanInterp.CompositionalRL.GlueOptimal
import LeanInterp.CompositionalRL.PushoutProps
import LeanInterp.CompositionalRL.Subprocess
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Theorem 25 on a concrete two-step task

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, Theorem 25 and Section 3.2.

A task has two subtasks glued along a shared state `g`.

* `exM` is the first subtask. At the start state `x` the agent can `stay` and earn reward `1`
  every step, or `go` to the shared state `g` for reward `0`. At `g` it can only stay, for `0`.
* `exM'` is the second subtask. It starts at the shared state, now called `g'`. The agent can
  stay for `0` or `advance` to a new state `h` for reward `10`. At `h` it can only stay, for `0`.
* The shared part is the one-point MDP `pt 0`. It sits in `exM` as the state `g` with its
  staying action, and in `exM'` as the state `g'` with its staying action. In `exM` it is a full
  subprocess, as Theorem 25 asks of a forward-moving zig-zag.

We take the discount `1/2`. The standalone optimal value of `exM` at `x` is `2`, reached by
`stay`. In the composite the optimal value at `x` is `5`, reached by `go`.

Main declarations:

* `exampleSolved`: **the sanity instance of Theorem 25.** The assembled policy is optimal in the
  glued MDP, with the exit value taken from the continuation.
* `exM_standalone`: the standalone optimal policy of `exM` is `stay`.
* `composite_not_standalone`: **no optimal policy of the glued MDP follows the standalone optimal
  policy of the first subtask.** So Theorem 25 holds with exit values taken from the
  continuation, and fails if each component is optimised on its own.
-/

open CategoryTheory

namespace LeanInterp.CompositionalRL

namespace Examples

/-- The first subtask. States `x = 0`, `g = 1`. Actions `stay = 0`, `go = 1`, `stayG = 2`. -/
@[reducible] noncomputable def exM : CMDP.{0} where
  S := Fin 2
  A := Fin 3
  state := (![0, 0, 1] : Fin 3 → Fin 2)
  trans := (![FinDist.point 0, FinDist.point 1, FinDist.point 1] : Fin 3 → FinDist (Fin 2))
  reward := (![1, 0, 0] : Fin 3 → ℝ)

/-- The second subtask. States `g' = 0`, `h = 1`. Actions `stay = 0`, `advance = 1`,
`stayH = 2`. -/
@[reducible] noncomputable def exM' : CMDP.{0} where
  S := Fin 2
  A := Fin 3
  state := (![0, 0, 1] : Fin 3 → Fin 2)
  trans := (![FinDist.point 0, FinDist.point 1, FinDist.point 1] : Fin 3 → FinDist (Fin 2))
  reward := (![0, 10, 0] : Fin 3 → ℝ)

/-- The shared state of the first subtask, with its staying action. -/
noncomputable def incl₁ : CMDP.pt.{0} 0 ⟶ exM where
  onState _ := 1
  onAction _ := 2
  state_comm _ := rfl
  trans_comm _ := by
    change FinDist.point 1 = FinDist.map _ (FinDist.point PUnit.unit)
    rw [FinDist.map_point]
  reward_comm _ := rfl

/-- The shared state of the second subtask, with its staying action. -/
noncomputable def incl₂ : CMDP.pt.{0} 0 ⟶ exM' where
  onState _ := 0
  onAction _ := 0
  state_comm _ := rfl
  trans_comm _ := by
    change FinDist.point 0 = FinDist.map _ (FinDist.point PUnit.unit)
    rw [FinDist.map_point]
  reward_comm _ := rfl

/-- The shared state is a full subprocess of the first subtask. -/
theorem incl₁_isFull : CMDP.IsFull incl₁ := by
  refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩, ?_⟩
  ext a
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨PUnit.unit, rfl⟩
  · rintro ⟨_, h⟩
    refine ⟨PUnit.unit, ?_⟩
    fin_cases a <;> simp_all [exM, incl₁]

/-- The shared state is a subprocess of the second subtask. -/
theorem incl₂_isSubprocess : CMDP.IsSubprocess incl₂ :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The discount used throughout. -/
noncomputable def γ₀ : ℝ := 1 / 2

/-- The optimal value of the second subtask. -/
def v' : Fin 2 → ℝ := ![10, 0]

/-- The value of the first subtask that matches the continuation at the exit state. -/
def w : Fin 2 → ℝ := ![5, 10]

/-- The standalone optimal value of the first subtask. -/
def v₀ : Fin 2 → ℝ := ![2, 0]

/-- `v'` is the optimal value of the second subtask. -/
theorem exM'_optimal : exM'.IsOptimalValue γ₀ v' := by
  intro s
  fin_cases s
  · refine ⟨fun a ha => ?_, 1, rfl, ?_⟩
    · fin_cases a <;> simp_all [CMDP.qVal, exM', v', γ₀, FinDist.expect_point]
      norm_num
    · simp [CMDP.qVal, exM', v', γ₀, FinDist.expect_point]
  · refine ⟨fun a ha => ?_, 2, rfl, ?_⟩
    · fin_cases a <;> simp_all [CMDP.qVal, exM', v', γ₀, FinDist.expect_point]
    · simp [CMDP.qVal, exM', v', γ₀, FinDist.expect_point]

/-- `w` is optimal on the first subtask away from the exit state. -/
theorem exM_offOptimal :
    exM.IsOptimalOff γ₀ (Set.range incl₁.onState) w := by
  rintro s hs
  fin_cases s
  · refine ⟨fun a ha => ?_, 1, rfl, ?_⟩
    · fin_cases a <;> simp_all [CMDP.qVal, exM, w, γ₀, FinDist.expect_point]
      all_goals norm_num
    · simp [CMDP.qVal, exM, w, γ₀, FinDist.expect_point]
      norm_num
  · exact absurd ⟨PUnit.unit, rfl⟩ hs

/-- The standalone optimal value of the first subtask is `v₀`. -/
theorem exM_standalone : exM.IsOptimalValue γ₀ v₀ := by
  intro s
  fin_cases s
  · refine ⟨fun a ha => ?_, 0, rfl, ?_⟩
    · fin_cases a <;> simp_all [CMDP.qVal, exM, v₀, γ₀, FinDist.expect_point]
      norm_num
    · simp [CMDP.qVal, exM, v₀, γ₀, FinDist.expect_point]
      norm_num
  · refine ⟨fun a ha => ?_, 2, rfl, ?_⟩
    · fin_cases a <;> simp_all [CMDP.qVal, exM, v₀, γ₀, FinDist.expect_point]
    · simp [CMDP.qVal, exM, v₀, γ₀, FinDist.expect_point]

/-- The two values agree on the shared state. -/
theorem glue_agree : ∀ l, w (incl₁.onState l) = v' (incl₂.onState l) := fun _ => rfl

/-- The greedy policy of the first subtask, built from `w`. -/
def σ : Fin 2 → Fin 3 := ![1, 2]

/-- The greedy policy of the second subtask. -/
def σ' : Fin 2 → Fin 3 := ![1, 2]

/-- `σ` is a policy of the first subtask. -/
theorem σ_policy : exM.IsPolicy σ := fun s => by fin_cases s <;> rfl

/-- `σ'` is a policy of the second subtask. -/
theorem σ'_policy : exM'.IsPolicy σ' := fun s => by fin_cases s <;> rfl

/-- `σ'` is greedy for `v'`. -/
theorem σ'_greedy : ∀ s', exM'.qVal γ₀ v' (σ' s') = v' s' := fun s' => by
  fin_cases s' <;> simp [CMDP.qVal, exM', σ', v', γ₀, FinDist.expect_point]

/-- `σ` is greedy for `w` away from the exit state. -/
theorem σ_greedy : ∀ s, s ∉ Set.range incl₁.onState → exM.qVal γ₀ w (σ s) = w s := by
  intro s hs
  fin_cases s
  · simp [CMDP.qVal, exM, σ, w, γ₀, FinDist.expect_point]
    norm_num
  · exact absurd ⟨PUnit.unit, rfl⟩ hs

/-- **Theorem 25, sanity instance.** On this two-step task the hypotheses of the theorem hold
and the assembled policy is optimal in the glued MDP, with value `w` on the first subtask and
`v'` on the second. -/
theorem exampleSolved :
    ∃ σC, (CMDP.glue incl₁ incl₂).Solved γ₀ (CMDP.descV w v' glue_agree) σC := by
  obtain ⟨σC, hpol, hr, hl⟩ := CMDP.exists_gluedPolicy incl₁_isFull incl₂_isSubprocess
    (σ := σ) (σ' := σ') σ_policy σ'_policy
  exact ⟨σC, CMDP.glue_solved incl₁_isFull incl₂_isSubprocess glue_agree exM'_optimal
    exM_offOptimal σ'_greedy σ_greedy hpol hr hl⟩

/-- The glued MDP has finitely many states. -/
instance : Finite (CMDP.glue incl₁ incl₂).S :=
  inferInstanceAs (Finite (SetPushout.Po incl₁.onState incl₂.onState))

/-- **Optimising each subtask alone is wrong.** The standalone optimal policy of the first
subtask stays at `x` (`exM_standalone`: the action `stay` reaches the optimal value `2`).
No optimal policy of the glued MDP takes this action at `x`: the glued value at `x` is `5`,
and `stay` looks ahead to only `1 + 5/2`. -/
theorem composite_not_standalone {v : (CMDP.glue incl₁ incl₂).S → ℝ}
    {σC : (CMDP.glue incl₁ incl₂).S → (CMDP.glue incl₁ incl₂).A}
    (h : (CMDP.glue incl₁ incl₂).Solved γ₀ v σC) :
    σC ((CMDP.glueInl incl₁ incl₂).onState 0) ≠ (CMDP.glueInl incl₁ incl₂).onAction 0 := by
  obtain ⟨σ₁, hσ₁⟩ := exampleSolved
  have hγ₀ : (0 : ℝ) ≤ γ₀ := by norm_num [γ₀]
  have hγ₁ : γ₀ < 1 := by norm_num [γ₀]
  have hv := CMDP.isOptimalValue_unique hγ₀ hγ₁ h.1 hσ₁.1
  intro hc
  have h5 : v ((CMDP.glueInl incl₁ incl₂).onState 0) = 5 := by
    rw [hv]
    rfl
  have key := h.2.2 ((CMDP.glueInl incl₁ incl₂).onState 0)
  rw [hc, CMDP.qVal_map] at key
  have e : exM.qVal γ₀ (v ∘ (CMDP.glueInl incl₁ incl₂).onState) 0
      = 1 + γ₀ * v ((CMDP.glueInl incl₁ incl₂).onState 0) := by
    simp [CMDP.qVal, exM, FinDist.expect_point]
  rw [e, h5] at key
  norm_num [γ₀] at key

end Examples

end LeanInterp.CompositionalRL
