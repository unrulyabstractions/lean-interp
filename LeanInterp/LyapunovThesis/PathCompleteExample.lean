import LeanInterp.LyapunovThesis.Stability
import LeanInterp.LyapunovThesis.Observer

/-!
# A path-complete Lyapunov function for two matrices

A concrete case of Chapter 9 with two matrices on `ℝ²`.

* Label `0` swaps the two coordinates and scales by `3/4`: `A₀ = [[0, 3/4], [3/4, 0]]`.
* Label `1` halves both coordinates: `A₁ = [[1/2, 0], [0, 1/2]]`.

The graph has two nodes. Node `0` carries `V₀ x = |x₀| + 2 |x₁|` and node `1` carries
`V₁ x = 2 |x₀| + |x₁|`. The label-`0` edges join the two nodes (`0 → 1` and `1 → 0`) and the
label-`1` edges are self-loops. No single `Vₐ` is a common Lyapunov function, because the swap
moves weight between the two coordinates. The pair is a PCLF, and the minimum of the two is a
common Lyapunov function.

Main declarations: `exampleRespects`, `exampleMin_le`, `example_not_common`,
`example_norm_run_le`.
-/

namespace LyapunovThesis

open Matrix

/-- The two matrices: swap-and-scale by `3/4` (label `0`), and halving (label `1`). -/
noncomputable def exampleMatrix : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![0, 3 / 4; 3 / 4, 0], !![1 / 2, 0; 0, 1 / 2]]

/-- The switched system: label `i` applies the matrix `exampleMatrix i`. -/
noncomputable def exampleDynamics (i : Fin 2) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (exampleMatrix i).mulVec x

/-- The graph: label-`0` edges between the two nodes, label-`1` self-loops. -/
def exampleGraph : LGraph (Fin 2) (Fin 2) where
  edge a i b := (i = 0 ∧ b ≠ a) ∨ (i = 1 ∧ b = a)

/-- The candidate function at node `0` is `|x₀| + 2 |x₁|`; at node `1` it is `2 |x₀| + |x₁|`. -/
noncomputable def exampleV (a : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if a = 0 then |x 0| + 2 * |x 1| else 2 * |x 0| + |x 1|

/-- Label `0` swaps the coordinates and scales by `3/4`. -/
theorem exampleDynamics_zero (x : Fin 2 → ℝ) :
    exampleDynamics 0 x = ![3 / 4 * x 1, 3 / 4 * x 0] := by
  ext j
  fin_cases j <;> simp [exampleDynamics, exampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Label `1` halves both coordinates. -/
theorem exampleDynamics_one (x : Fin 2 → ℝ) :
    exampleDynamics 1 x = ![1 / 2 * x 0, 1 / 2 * x 1] := by
  ext j
  fin_cases j <;> simp [exampleDynamics, exampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The graph is complete: node `0` and node `1` each have both labels going out. -/
theorem exampleGraph_complete : Complete exampleGraph := by
  intro a i
  fin_cases a <;> fin_cases i
  · exact ⟨1, Or.inl ⟨rfl, by decide⟩⟩
  · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
  · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩

/-- Hence the graph is path-complete. -/
theorem exampleGraph_pathComplete : PathComplete exampleGraph :=
  exampleGraph_complete.pathComplete

/-- **The two functions respect every edge with contraction factor `3/4`.** -/
theorem exampleRespectsRate :
    RespectsEdgesRate (3 / 4) exampleGraph exampleDynamics exampleV := by
  rintro a i b (⟨rfl, hba⟩ | ⟨rfl, rfl⟩) x
  · fin_cases a <;> fin_cases b <;> simp_all [exampleV, exampleDynamics_zero, abs_mul] <;> linarith
  · fin_cases b <;> simp [exampleV, exampleDynamics_one, abs_mul] <;>
      linarith [abs_nonneg (x 0), abs_nonneg (x 1)]

/-- The two functions respect every edge (factor `1`). -/
theorem exampleRespects : RespectsEdges exampleGraph exampleDynamics exampleV := by
  intro a i b hedge x
  have h := exampleRespectsRate a i b hedge x
  have hnn : 0 ≤ exampleV a x := by
    unfold exampleV; split_ifs <;> positivity
  linarith

/-- **The minimum is a common Lyapunov function** (Theorem 9.0.1, first bullet, on this graph). -/
theorem exampleMin_le (i : Fin 2) (x : Fin 2 → ℝ) :
    minFamily exampleV (exampleDynamics i x) ≤ minFamily exampleV x :=
  exampleRespects.minFamily_le exampleGraph_complete i x

/-- **The sanity check that the theorem is not vacuous**: neither node function alone is a common
Lyapunov function. Along label `0` from `(1, 0)`, node `0`'s value grows from `1` to `3/2`. -/
theorem example_not_common : ¬ ∀ x, exampleV 0 (exampleDynamics 0 x) ≤ exampleV 0 x := by
  intro h
  have := h ![1, 0]
  simp [exampleV, exampleDynamics_zero] at this
  norm_num at this

/-- The same for node `1`: along label `0` from `(0, 1)`. -/
theorem example_not_common' : ¬ ∀ x, exampleV 1 (exampleDynamics 0 x) ≤ exampleV 1 x := by
  intro h
  have := h ![0, 1]
  simp [exampleV, exampleDynamics_zero] at this
  norm_num at this

/-- Adding the edge `0 —0→ 0` to the graph would break the Lyapunov condition. -/
theorem example_extra_edge_fails : ¬ RespectsEdges
    ⟨fun a i b => exampleGraph.edge a i b ∨ (a = 0 ∧ i = 0 ∧ b = 0)⟩
    exampleDynamics exampleV := by
  intro h
  exact example_not_common fun x => h 0 0 0 (Or.inr ⟨rfl, rfl, rfl⟩) x

/-- The node functions are squeezed between the sup norm and three times the sup norm. -/
theorem exampleV_bounds (a : Fin 2) (x : Fin 2 → ℝ) :
    1 * ‖x‖ ≤ exampleV a x ∧ exampleV a x ≤ 3 * ‖x‖ := by
  have h0 : |x 0| ≤ ‖x‖ := by simpa using norm_le_pi_norm x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa using norm_le_pi_norm x 1
  have hlow : ‖x‖ ≤ |x 0| + |x 1| := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    fin_cases j <;> simp
  unfold exampleV
  split_ifs <;> constructor <;> linarith [abs_nonneg (x 0), abs_nonneg (x 1)]

/-- **A PCLF certifies exponential stability of the switched system.** Under every finite
switching word, a trajectory satisfies `‖xₙ‖ ≤ 3 (3/4)ⁿ ‖x₀‖`. -/
theorem example_norm_run_le (w : List (Fin 2)) (x : Fin 2 → ℝ) :
    ‖run exampleDynamics w x‖ ≤ 3 / 1 * (3 / 4) ^ w.length * ‖x‖ :=
  exampleRespectsRate.norm_run_le (by norm_num) one_pos
    (fun a x => (exampleV_bounds a x).1) (fun a x => (exampleV_bounds a x).2)
    exampleGraph_pathComplete w x

end LyapunovThesis
