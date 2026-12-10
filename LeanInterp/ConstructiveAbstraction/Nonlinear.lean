import LeanInterp.ConstructiveAbstraction.WellDefined
import LeanInterp.ConstructiveAbstraction.Analysis.GlobalODE

/-!
# The nonlinear case: implementations from an ODE (Section 6 and Appendix C.5)

For a nonlinear model the macro noise has no closed form, but Theorem 4 (proved in
`WellDefined.lean`) still makes every macro intervention well-defined once Equation (4) holds.
What is missing is a way to *find* an implementation of a macro shift `x̄ ↦ x̄ + T ī`. The paper
builds one by following an ODE. The micro solution `s(n, t)` moves with a velocity `V` chosen so
that the macro gap `p(s) - p(f(s, n))` grows at rate `ī` (Equation 7) and the macro noise
`q(s, n)` stays put (Equation 8). At time `T` the shift intervention is read off as
`I(u) = s(n, T) - u` at `u = f(s(n, T), n)`.

This file proves the mathematical content of that construction.

* `macroGap_eq_of_shift` is Equation (6): a shift implementation forces the macro gap
  `p(s) - p(f(s, n))` to equal the macro shift.
* `alignment_along_flow` is the calculus core of Theorem 5. Along any solution of the ODE with
  feasible velocities (`H V = c`), the macro gap equals `t ī` and the macro noise is constant.
* `terminalIntervention` and `theorem5_construction` are the algebraic core of Theorem 5. Under
  Assumption 5 the formula `I_T(g_T(n)) = s_T(n) - g_T(n)` defines a function. It attains the
  macro shift on `U_T`, `s_T` solves the intervened model, and under Assumption 6 it is the only
  solution whose mechanism output lies in `U_T`.
* `theorem6_bound` is Theorem 6: the error bound for a numerically approximated implementation.

`Theorem5.lean` proves that the ODE has a unique solution on `[0, T]` and chains these pieces into
Theorem 5 and the correctness of Algorithm 1.
-/

namespace ConstructiveAbstraction

namespace Nonlinear

open Set

/-! ## Equation (6) -/

section Gap

variable {X N Xbar : Type*} [AddCommGroup X] [AddCommGroup Xbar]

/-- **Equation (6).** Let `I` be an additive micro intervention `u ↦ u + I(u)` that shifts the macro
state by `c` (`p(u + I u) = p(u) + c`, criterion 1 of Definition 3 for a macro shift), and let `s`
solve the intervened equation `s = f(s, n) + I(f(s, n))` (Equation 5). Then the **macro gap**
`p(s) - p(f(s, n))` equals `c`. -/
theorem macroGap_eq_of_shift {p : X → Xbar} {f : X → N → X} {I : X → X} {c : Xbar}
    (hI : ∀ u, p (u + I u) = p u + c) {n : N} {s : X} (hs : s = f s n + I (f s n)) :
    p s - p (f s n) = c := by
  rw [sub_eq_iff_eq_add', ← hI, ← hs]

end Gap

/-! ## Theorem 5, the flow -/

section Flow

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The calculus core of Theorem 5.** Fix a noise value `n`. Write `g = f(·, n)` for the micro
mechanism and `r = q(·, n)` for the macro noise, with derivatives `Dp`, `Dg`, `Dr`. Suppose the
velocity field `V` is feasible (`H V = c` in Algorithm 1):

* (Equation 7) `(Dp(x) - Dp(g x) ∘ Dg(x)) (V x) = ī`, the macro gap grows at rate `ī`;
* (Equation 8) `Dr(x) (V x) = 0`, the macro noise does not move.

Let `s` solve `∂ₜ s = V(s)` on `[0, T]`, starting at a solution of the structural equation
(`s 0 = g (s 0)`). Then for every `t ∈ [0, T]` the macro gap is `p(s t) - p(g(s t)) = t ī` and the
macro noise is `r(s t) = r(s 0)`.

The paper asks `f`, `p`, `q` to be twice continuously differentiable; here differentiability is
enough, because the ODE solution is given. -/
theorem alignment_along_flow {p : E → F} {g : E → E} {r : E → G} {Dp : E → E →L[ℝ] F}
    {Dg : E → E →L[ℝ] E} {Dr : E → E →L[ℝ] G} (hp : ∀ x, HasFDerivAt p (Dp x) x)
    (hg : ∀ x, HasFDerivAt g (Dg x) x) (hr : ∀ x, HasFDerivAt r (Dr x) x) {V : E → E}
    {ibar : F} (hgap : ∀ x, Dp x (V x) - Dp (g x) (Dg x (V x)) = ibar)
    (hnoise : ∀ x, Dr x (V x) = 0) {T : ℝ} {s : ℝ → E}
    (hs : ∀ t ∈ Icc 0 T, HasDerivWithinAt s (V (s t)) (Icc 0 T) t) (h0 : s 0 = g (s 0)) :
    ∀ t ∈ Icc 0 T, p (s t) - p (g (s t)) = t • ibar ∧ r (s t) = r (s 0) := by
  -- Derivatives of the macro gap and of the macro noise along the flow, within `[0, T]`.
  have hgapDeriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t ↦ p (s t) - p (g (s t))) ibar (Icc 0 T) t := by
    intro t ht
    have h1 := (hp (s t)).comp_hasDerivWithinAt t (hs t ht)
    have h2 := ((hp (g (s t))).comp (s t) (hg (s t))).comp_hasDerivWithinAt t (hs t ht)
    have := h1.sub h2
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at this
    rwa [hgap] at this
  have hnoiseDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t ↦ r (s t)) 0 (Icc 0 T) t := by
    intro t ht
    have := (hr (s t)).comp_hasDerivWithinAt t (hs t ht)
    rwa [hnoise] at this
  have hline : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t : ℝ ↦ t • ibar) ibar (Icc 0 T) t :=
    fun t _ ↦ by
      have := (hasDerivWithinAt_id t (Icc 0 T)).smul_const ibar
      rwa [one_smul] at this
  intro t ht
  refine ⟨?_, ?_⟩
  · exact eq_of_has_deriv_right_eq (hasDerivWithinAt_Ici_of_Icc hgapDeriv)
      (hasDerivWithinAt_Ici_of_Icc hline) (continuousOn_of_hasDerivWithinAt_Icc hgapDeriv)
      (continuousOn_of_hasDerivWithinAt_Icc hline) (by simp [← h0]) t ht
  · exact constant_of_has_deriv_right_zero (continuousOn_of_hasDerivWithinAt_Icc hnoiseDeriv)
      (hasDerivWithinAt_Ici_of_Icc hnoiseDeriv) t ht

end Flow

/-! ## Theorem 5, the construction -/

section Construction

variable {X N Xbar Nbar : Type*} [AddCommGroup X] [AddCommGroup Xbar]

/-- **Assumption 5 (consistency of intervention values).** Two noise values whose terminal
mechanism outputs agree have the same terminal state: `f(s_T(n), n) = f(s_T(n'), n')` implies
`s_T(n) = s_T(n')`. It makes `I_T(f(s_T(n), n)) = s_T(n) - f(s_T(n), n)` a function. -/
def ConsistentInterventionValues (f : X → N → X) (sT : N → X) : Prop :=
  ∀ n n', f (sT n) n = f (sT n') n' → sT n = sT n'

/-- **Assumption 6 (injectivity of the mechanism in the noise).** For each state `x`, the map
`n ↦ f(x, n)` is injective. -/
def InjectiveInNoise (f : X → N → X) : Prop := ∀ x n n', f x n = f x n' → n = n'

/-- The set `U_T = g_T(N)` of terminal mechanism outputs `g_T(n) = f(s_T(n), n)`. -/
def terminalOutputs (f : X → N → X) (sT : N → X) : Set X := range fun n ↦ f (sT n) n

open Classical in
/-- The **terminal intervention** `I_T` of Theorem 5. At a terminal mechanism output
`u = f(s_T(n), n)` it is `s_T(n) - u`; elsewhere it is zero (the paper leaves it undefined there).
Assumption 5 makes the value independent of the chosen `n` (`terminalIntervention_apply`). -/
noncomputable def terminalIntervention (f : X → N → X) (sT : N → X) (u : X) : X :=
  if h : ∃ n, f (sT n) n = u then sT h.choose - u else 0

variable {f : X → N → X} {sT : N → X}

/-- Under Assumption 5, `I_T(f(s_T(n), n)) = s_T(n) - f(s_T(n), n)` for every `n`. -/
theorem terminalIntervention_apply (h5 : ConsistentInterventionValues f sT) (n : N) :
    terminalIntervention f sT (f (sT n) n) = sT n - f (sT n) n := by
  have h : ∃ m, f (sT m) m = f (sT n) n := ⟨n, rfl⟩
  rw [terminalIntervention, dite_eq_left h, h5 _ _ h.choose_spec]

/-- **Theorem 5, the construction.** Let `s_T` be the terminal state map, with macro gap
`p(s_T(n)) - p(f(s_T(n), n)) = c` for every `n` (what `alignment_along_flow` gives at `t = T`, with
`c = T ī`). Under Assumption 5 the terminal intervention `I_T` satisfies:

1. (alignment) `p(u + I_T(u)) = p(u) + c` for every `u ∈ U_T`;
2. (solution) `s_T(n) = f(s_T(n), n) + I_T(f(s_T(n), n))` for every `n`;
3. (uniqueness, under Assumption 6) every `x'` with `f(x', n) ∈ U_T` and
   `x' = f(x', n) + I_T(f(x', n))` equals `s_T(n)`.

So `s_T` is the solution map of the micro model intervened with `u ↦ u + I_T(u)`, among states
whose mechanism output lies in `U_T`. This is the domain on which the paper's proof works.
The macro target holds only on `U_T`, not on all of `X` as Definition 3 asks; the paper says so
("If implementations are required on the entire mechanism-output domain, additionally require
that `U_T` equals that domain"). -/
theorem theorem5_construction {p : X → Xbar} {c : Xbar} (h5 : ConsistentInterventionValues f sT)
    (hgap : ∀ n, p (sT n) - p (f (sT n) n) = c) :
    (∀ u ∈ terminalOutputs f sT, p (u + terminalIntervention f sT u) = p u + c) ∧
      (∀ n, sT n = f (sT n) n + terminalIntervention f sT (f (sT n) n)) ∧
      (InjectiveInNoise f → ∀ n x', f x' n ∈ terminalOutputs f sT →
        x' = f x' n + terminalIntervention f sT (f x' n) → x' = sT n) := by
  refine ⟨?_, fun n ↦ ?_, fun h6 n x' hx' hsol ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [terminalIntervention_apply h5, add_sub_cancel, ← hgap n]
    abel
  · rw [terminalIntervention_apply h5, add_sub_cancel]
  · obtain ⟨n', hn'⟩ := hx'
    -- `x'` is the terminal state of `n'`.
    have hx'eq : x' = sT n' := by
      rw [hsol, ← hn', terminalIntervention_apply h5, add_sub_cancel]
    -- So `f(x', n) = f(x', n')`, and Assumption 6 gives `n = n'`.
    have hnn : n = n' := h6 x' n n' (by rw [← hn', hx'eq])
    rw [hx'eq, hnn]

end Construction

/-! ## Theorem 6 -/

section Approximation

variable {X N : Type*} [NormedAddCommGroup X] [NormedAddCommGroup N]

/-- **Theorem 6 (approximation accuracy).** Let `ŝ_T` approximate the terminal state map `s_T`
within `εₛ` on a set `K` of noise values. Assume that on `K` the mechanism is `L_f`-Lipschitz in the
state, `s_T` is `Lₛ`-Lipschitz, and `g_T(n) = f(s_T(n), n)` has a `κ`-Lipschitz inverse
(`‖n - n'‖ ≤ κ ‖g_T(n) - g_T(n')‖`). Let `u = g_T(n)` with `n ∈ K`, and let a numerical inverse
solver return `n̂ ∈ K` with `‖ĝ_T(n̂) - u‖ ≤ ε_inv`, where `ĝ_T(n) = f(ŝ_T(n), n)`. Then the
approximate intervention `Î_T(u) = ŝ_T(n̂) - u` is within
`(1 + Lₛ κ L_f) εₛ + Lₛ κ ε_inv` of `I_T(u) = s_T(n) - u`. The Lipschitz constants are taken
nonnegative, as the paper implicitly does.

The Euler-scheme `O(h)` corollary of Theorem 6 is a numerical-analysis statement and is not
formalized. -/
theorem theorem6_bound {f : X → N → X} {sT sHat : N → X} {K : Set N} {εs εinv Lf Ls κ : ℝ}
    (hLf : 0 ≤ Lf) (hLs : 0 ≤ Ls) (hκ : 0 ≤ κ) (happrox : ∀ n ∈ K, ‖sHat n - sT n‖ ≤ εs)
    (hf : ∀ n ∈ K, ∀ x x', ‖f x n - f x' n‖ ≤ Lf * ‖x - x'‖)
    (hs : ∀ n ∈ K, ∀ n' ∈ K, ‖sT n - sT n'‖ ≤ Ls * ‖n - n'‖)
    (hinv : ∀ n ∈ K, ∀ n' ∈ K, ‖n - n'‖ ≤ κ * ‖f (sT n) n - f (sT n') n'‖)
    {n nHat : N} (hn : n ∈ K) (hnHat : nHat ∈ K) {u : X} (hu : u = f (sT n) n)
    (hsolver : ‖f (sHat nHat) nHat - u‖ ≤ εinv) :
    ‖(sHat nHat - u) - (sT n - u)‖ ≤ (1 + Ls * κ * Lf) * εs + Ls * κ * εinv := by
  -- The forward error of the approximate mechanism output: `‖ĝ_T(n̂) - g_T(n̂)‖ ≤ L_f εₛ`.
  have hforward : ‖f (sT nHat) nHat - f (sHat nHat) nHat‖ ≤ Lf * εs := by
    calc ‖f (sT nHat) nHat - f (sHat nHat) nHat‖
        ≤ Lf * ‖sT nHat - sHat nHat‖ := hf nHat hnHat _ _
      _ ≤ Lf * εs := by
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (happrox nHat hnHat) hLf
  -- The inverse step: `‖n̂ - n‖ ≤ κ (L_f εₛ + ε_inv)`.
  have hnoise : ‖nHat - n‖ ≤ κ * (Lf * εs + εinv) := by
    calc ‖nHat - n‖ ≤ κ * ‖f (sT nHat) nHat - f (sT n) n‖ := hinv nHat hnHat n hn
      _ ≤ κ * (Lf * εs + εinv) := by
        apply mul_le_mul_of_nonneg_left _ hκ
        rw [← hu]
        calc ‖f (sT nHat) nHat - u‖
            = ‖(f (sT nHat) nHat - f (sHat nHat) nHat) + (f (sHat nHat) nHat - u)‖ := by
              congr 1; abel
          _ ≤ ‖f (sT nHat) nHat - f (sHat nHat) nHat‖ + ‖f (sHat nHat) nHat - u‖ :=
              norm_add_le _ _
          _ ≤ Lf * εs + εinv := add_le_add hforward hsolver
  -- Put the two errors together.
  calc ‖(sHat nHat - u) - (sT n - u)‖ = ‖(sHat nHat - sT nHat) + (sT nHat - sT n)‖ := by
        congr 1; abel
    _ ≤ ‖sHat nHat - sT nHat‖ + ‖sT nHat - sT n‖ := norm_add_le _ _
    _ ≤ εs + Ls * (κ * (Lf * εs + εinv)) :=
        add_le_add (happrox nHat hnHat)
          ((hs nHat hnHat n hn).trans (mul_le_mul_of_nonneg_left hnoise hLs))
    _ = (1 + Ls * κ * Lf) * εs + Ls * κ * εinv := by ring

end Approximation

end Nonlinear

end ConstructiveAbstraction
