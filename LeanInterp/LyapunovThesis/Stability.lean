import LeanInterp.LyapunovThesis.PathComplete

/-!
# A path-complete Lyapunov function certifies stability

Mattenet, Chapter 9, Theorem 9.0.1 (after Philippe et al., 2019) and the stability reading of a
PCLF.

* A PCLF on a **complete** graph gives a common Lyapunov function, the pointwise minimum of the
  node functions. On a **co-complete** graph the pointwise maximum does the same job.
* A PCLF on a **path-complete** graph bounds every trajectory of the switched system, whatever
  the switching signal. If the edges also shrink by a factor `ρ < 1`, every trajectory decays
  like `ρ ^ n`.

The third part of Theorem 9.0.1, the observer graph, is in `Observer.lean`.

Main declarations: `RespectsEdges.minFamily_le`, `RespectsEdges.maxFamily_le`,
`RespectsEdges.norm_run_le`, `RespectsEdgesRate.norm_run_le`.
-/

namespace LyapunovThesis

variable {L : Type*} {N : Type*} {X : Type*}

/-- The pointwise minimum of the node functions, `x ↦ min_a V a x`. -/
noncomputable def minFamily [Fintype N] [Nonempty N] (V : N → X → ℝ) (x : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun a => V a x

/-- The pointwise maximum of the node functions, `x ↦ max_a V a x`. -/
noncomputable def maxFamily [Fintype N] [Nonempty N] (V : N → X → ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a => V a x

/-- **Theorem 9.0.1, first bullet.** On a complete graph, the pointwise minimum of a PCLF never
increases along a step of any label: it is a common Lyapunov function. -/
theorem RespectsEdges.minFamily_le [Fintype N] [Nonempty N] {G : LGraph L N} {f : L → X → X}
    {V : N → X → ℝ} (hV : RespectsEdges G f V) (hG : Complete G) (i : L) (x : X) :
    minFamily V (f i x) ≤ minFamily V x := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := N)) fun a => V a x
  obtain ⟨b, hb⟩ := hG a i
  have step : minFamily V (f i x) ≤ V b (f i x) := Finset.inf'_le _ (Finset.mem_univ b)
  exact step.trans ((hV a i b hb x).trans ha.ge)

/-- **Theorem 9.0.1, second bullet.** On a co-complete graph, the pointwise maximum of a PCLF
never increases along a step of any label. -/
theorem RespectsEdges.maxFamily_le [Fintype N] [Nonempty N] {G : LGraph L N} {f : L → X → X}
    {V : N → X → ℝ} (hV : RespectsEdges G f V) (hG : CoComplete G) (i : L) (x : X) :
    maxFamily V (f i x) ≤ maxFamily V x := by
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := N)) fun a => V a (f i x)
  obtain ⟨a, ha⟩ := hG b i
  have step : V a x ≤ maxFamily V x := Finset.le_sup' (fun a => V a x) (Finset.mem_univ a)
  exact (le_of_eq hb).trans ((hV a i b ha x).trans step)

section Stability

variable [Norm X] {G : LGraph L N} {f : L → X → X} {V : N → X → ℝ}

/-- **A PCLF certifies uniform stability.** Suppose every node function is squeezed by the norm,
`c ‖x‖ ≤ V a x ≤ C ‖x‖` with `c > 0`, and `V` respects every edge of a path-complete graph. Then
every trajectory of the switched system, under every finite switching word, stays within the
factor `C / c` of its start: `‖run f w x‖ ≤ (C / c) ‖x‖`. -/
theorem RespectsEdges.norm_run_le {c C : ℝ} (hc : 0 < c) (hlow : ∀ a x, c * ‖x‖ ≤ V a x)
    (hup : ∀ a x, V a x ≤ C * ‖x‖) (hV : RespectsEdges G f V) (hG : PathComplete G)
    (w : List L) (x : X) : ‖run f w x‖ ≤ C / c * ‖x‖ := by
  obtain ⟨a, b, hp⟩ := hG w
  have h : c * ‖run f w x‖ ≤ C * ‖x‖ :=
    (hlow b _).trans ((hV.path_le hp x).trans (hup a x))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- The Lyapunov condition with a contraction factor `ρ`: `V b (f i x) ≤ ρ * V a x` on every
edge `a —i→ b`. With `ρ = 1` this is `RespectsEdges`. -/
def RespectsEdgesRate (ρ : ℝ) (G : LGraph L N) (f : L → X → X) (V : N → X → ℝ) : Prop :=
  ∀ a i b, G.edge a i b → ∀ x, V b (f i x) ≤ ρ * V a x

omit [Norm X] in
/-- Along a path of length `n` a function that contracts by `ρ ≥ 0` on every edge contracts by
`ρ ^ n`. -/
theorem RespectsEdgesRate.path_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hV : RespectsEdgesRate ρ G f V)
    {a c : N} {w : List L} (hp : G.Path a w c) (x : X) :
    V c (run f w x) ≤ ρ ^ w.length * V a x := by
  induction hp generalizing x with
  | nil a => simp [run]
  | @cons a' b' c' i' w' hedge _ ih =>
    calc V c' (run f w' (f i' x)) ≤ ρ ^ w'.length * V b' (f i' x) := ih _
      _ ≤ ρ ^ w'.length * (ρ * V a' x) :=
        mul_le_mul_of_nonneg_left (hV _ _ _ hedge x) (pow_nonneg hρ _)
      _ = ρ ^ (i' :: w').length * V a' x := by rw [List.length_cons, pow_succ]; ring

/-- **A contracting PCLF certifies exponential decay.** Under the squeeze bounds of
`RespectsEdges.norm_run_le` and a contraction factor `ρ ≥ 0` on every edge of a path-complete
graph, `‖run f w x‖ ≤ (C / c) ρ ^ |w| ‖x‖`. With `ρ < 1` every trajectory tends to `0`
uniformly in the switching signal. -/
theorem RespectsEdgesRate.norm_run_le {ρ c C : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c)
    (hlow : ∀ a x, c * ‖x‖ ≤ V a x) (hup : ∀ a x, V a x ≤ C * ‖x‖)
    (hV : RespectsEdgesRate ρ G f V) (hG : PathComplete G) (w : List L) (x : X) :
    ‖run f w x‖ ≤ C / c * ρ ^ w.length * ‖x‖ := by
  obtain ⟨a, b, hp⟩ := hG w
  have h : c * ‖run f w x‖ ≤ ρ ^ w.length * (C * ‖x‖) :=
    (hlow b _).trans ((hV.path_le hρ hp x).trans
      (mul_le_mul_of_nonneg_left (hup a x) (pow_nonneg hρ _)))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

end Stability

end LyapunovThesis
