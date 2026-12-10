import LeanInterp.ConstructiveAbstraction.Nonlinear
import LeanInterp.ConstructiveAbstraction.Analysis.PseudoInverse

/-!
# Theorem 5 in full: the ODE exists, and Algorithm 1 is correct (Appendices A and C.5)

Fix a noise value `n`, and write `g = f(·, n)` for the micro mechanism and `r = q(·, n)` for the
macro noise. The **macro gap** of a state `x` is `p(x) - p(g(x))`: how far the macro state sits
from what the macro mechanism would produce. `Dφ(x)` denotes the derivative (Fréchet derivative,
`fderiv`) of a map `φ` at `x`.

`Nonlinear.lean` proves what happens along a solution of the ODE `∂ₜ s = V(s)`: the macro gap grows
at rate `ī` and the macro noise stays put. This file proves that the solution exists, is unique,
and lasts until time `T`, which is the analytic part of Theorem 5. It then chains everything into
Algorithm 1 and proves that the algorithm does what the paper says it does.

The ODE is driven by the minimum-norm velocity `V(x) = H(x)† c` of Algorithm 1, where
`H(x) = (Dp(x) - Dp(g x) ∘ Dg(x), Dr(x))` stacks the two linear conditions of Equations (7) and (8)
and `c = (ī, 0)`. Its existence takes two facts from the `Analysis` folder.

* Under constant rank, `V` is as smooth as `H` (`contDiff_of_isMinNormSolution`). Since `p`, `g` and
  `r` are twice differentiable, `H` is once differentiable, so `V` is `C¹` and hence locally
  Lipschitz.
* A locally Lipschitz field with linear growth has a unique solution on every `[0, T]`
  (`exists_hasDerivWithinAt_Icc_of_linearGrowth`, `eqOn_Icc_of_locallyLipschitz`).

## Main declarations

* `alignmentMatrix`: the matrix `H(x)` of Algorithm 1 at a fixed noise value.
* `Theorem5ODEExistence`, `theorem5_ode_existence`: the ODE claim of Theorem 5 and its proof.
* `velocity`, `trajectory`, `terminalState`, `structuralAlignmentIntegration`: the three steps of
  Algorithm 1, with exact integration.
* `structuralAlignmentIntegration_correct`: the algorithm's guarantee, which is Theorem 5.
-/

namespace ConstructiveAbstraction

namespace Nonlinear

open ContinuousLinearMap Module Set

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## The matrix `H` of Algorithm 1 -/

/-- The **alignment matrix** `H(x) = (Dp(x) - Dp(g x) ∘ Dg(x), Dr(x))` of Algorithm 1, at a fixed
noise value: `g = f(·, n)` is the micro mechanism and `r = q(·, n)` the macro noise. A velocity `v`
with `H(x) v = (ī, 0)` moves the macro gap at rate `ī` (Equation 7) and leaves the macro noise
unchanged (Equation 8). -/
noncomputable def alignmentMatrix (p : E → F) (g : E → E) (r : E → G) (x : E) : E →L[ℝ] F × G :=
  (fderiv ℝ p x - (fderiv ℝ p (g x)).comp (fderiv ℝ g x)).prod (fderiv ℝ r x)

/-- If `p`, `g` and `r` are twice continuously differentiable, the alignment matrix is once
continuously differentiable in the state. -/
theorem contDiff_alignmentMatrix {p : E → F} {g : E → E} {r : E → G} (hp : ContDiff ℝ 2 p)
    (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r) : ContDiff ℝ 1 (alignmentMatrix p g r) := by
  have hDp : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (by norm_num)
  have hDg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hDr : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by norm_num)
  have hDpg : ContDiff ℝ 1 fun x ↦ fderiv ℝ p (g x) := hDp.comp (hg.of_le (by norm_num))
  have hgap : ContDiff ℝ 1 fun x ↦ fderiv ℝ p x - (fderiv ℝ p (g x)).comp (fderiv ℝ g x) :=
    hDp.sub (hDpg.clm_comp hDg)
  exact (prodL ℝ).contDiff.comp (hgap.prodMk hDr)

/-- The two components of `H(x) v = (ī, 0)`: the macro gap moves at rate `ī` and the macro noise
does not move. These are the hypotheses of `alignment_along_flow`. -/
theorem alignmentMatrix_apply_eq {p : E → F} {g : E → E} {r : E → G} {x v : E} {ibar : F}
    (h : alignmentMatrix p g r x v = (ibar, 0)) :
    fderiv ℝ p x v - fderiv ℝ p (g x) (fderiv ℝ g x v) = ibar ∧ fderiv ℝ r x v = 0 := by
  simpa only [alignmentMatrix, ContinuousLinearMap.prod_apply, sub_apply, comp_apply,
    Prod.mk.injEq] using h

/-- A twice continuously differentiable map has its `fderiv` as derivative everywhere. Once
continuously differentiable would suffice; we state the case that Theorem 5 uses. -/
theorem hasFDerivAt_of_contDiff_two {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : E → Y} (hφ : ContDiff ℝ 2 φ) (x : E) : HasFDerivAt φ (fderiv ℝ φ x) x :=
  ((hφ.differentiable (by norm_num)) x).hasFDerivAt

/-! ## Theorem 5, the ODE -/

section Existence

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- **Theorem 5, the existence claim.** Fix a noise value. Let `g = f(·, n)`, `p` and `r = q(·, n)`
be twice continuously differentiable, let `H(x)` (`alignmentMatrix`) have constant rank, and let
`V(x)` be the minimum-norm velocity `H(x)† c` with `c = (ī, 0)`. This implies that `c` lies in
the range of `H(x)` (feasibility). Let `V` grow at most linearly. Then for every initial state
`x₀` and every `T > 0` the problem `∂ₜ s = V(s)`, `s(0) = x₀`, has a unique solution on `[0, T]`.

The growth constants `a, b` are taken for the fixed noise value. The paper asks them to be uniform
over compact sets of noise values, which implies this.

The spaces `E`, `F` and `G` are finite-dimensional, as in the paper (`ℝ^k`, `ℝ^k̄` and
`N̄ = ℝ^k̄`). This is needed: `Module.finrank` is `0` on an infinite-dimensional range,
so without it the constant-rank hypothesis says nothing. The statement is proved by
`theorem5_ode_existence`. -/
def Theorem5ODEExistence : Prop :=
  ∀ (p : E → F) (g : E → E) (r : E → G) (ibar : F) (V : E → E) (a b T : ℝ) (x₀ : E),
    ContDiff ℝ 2 p → ContDiff ℝ 2 g → ContDiff ℝ 2 r →
    (∀ x y, finrank ℝ (LinearMap.range (alignmentMatrix p g r x : E →ₗ[ℝ] F × G)) =
      finrank ℝ (LinearMap.range (alignmentMatrix p g r y : E →ₗ[ℝ] F × G))) →
    (∀ x, IsMinNormSolution (alignmentMatrix p g r x) (ibar, 0) (V x)) →
    (∀ x, ‖V x‖ ≤ a + b * ‖x‖) → 0 < T →
    ∃ s : ℝ → E, s 0 = x₀ ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt s (V (s t)) (Icc 0 T) t) ∧
      ∀ s' : ℝ → E, s' 0 = x₀ → (∀ t ∈ Icc 0 T, HasDerivWithinAt s' (V (s' t)) (Icc 0 T) t) →
        EqOn s s' (Icc 0 T)

/-- Under the hypotheses of Theorem 5, the minimum-norm velocity is `C¹`, hence locally
Lipschitz. This is the step "the constant-rank assumption implies that `H†` is continuously
differentiable; consequently `V = H† c` is locally Lipschitz" of the paper's proof. -/
theorem locallyLipschitz_velocity {p : E → F} {g : E → E} {r : E → G} {ibar : F} {V : E → E}
    (hp : ContDiff ℝ 2 p) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hrank : ∀ x y, finrank ℝ (LinearMap.range (alignmentMatrix p g r x : E →ₗ[ℝ] F × G)) =
      finrank ℝ (LinearMap.range (alignmentMatrix p g r y : E →ₗ[ℝ] F × G)))
    (hV : ∀ x, IsMinNormSolution (alignmentMatrix p g r x) (ibar, 0) (V x)) :
    LocallyLipschitz V :=
  (contDiff_of_isMinNormSolution (contDiff_alignmentMatrix hp hg hr) contDiff_const hrank
    hV).locallyLipschitz

/-- **Theorem 5, the existence claim, proved.** -/
theorem theorem5_ode_existence : Theorem5ODEExistence (E := E) (F := F) (G := G) := by
  intro p g r ibar V a b T x₀ hp hg hr hrank hV hgrowth hT
  have hlip := locallyLipschitz_velocity hp hg hr hrank hV
  -- A negative `b` only strengthens the growth bound, so we may use `max b 0`.
  have hgrowth' : ∀ x, ‖V x‖ ≤ a + max b 0 * ‖x‖ := fun x ↦
    (hgrowth x).trans (by gcongr; exact le_max_left b 0)
  obtain ⟨s, hs0, hs⟩ :=
    exists_hasDerivWithinAt_Icc_of_linearGrowth hlip (le_max_right b 0) hgrowth' x₀ hT.le
  refine ⟨s, hs0, hs, fun s' hs'0 hs' ↦ ?_⟩
  exact eqOn_Icc_of_locallyLipschitz hlip hs hs' (hs0.trans hs'0.symm)

end Existence

/-! ## Algorithm 1 -/

section Algorithm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {N : Type*}

open Classical in
/-- **Step 1 of Algorithm 1**: the minimum-norm feasible velocity `V(x, n) = H(x, n)† c`, with
`c = (ī, 0)` and `H` the `alignmentMatrix` of `p`, `f(·, n)` and `q(·, n)`. When no velocity is
feasible, the step fails and we return `0`. -/
noncomputable def velocity (f : E → N → E) (q : E → N → G) (p : E → F) (ibar : F) (x : E)
    (n : N) : E :=
  if h : ∃ v, IsMinNormSolution (alignmentMatrix p (f · n) (q · n) x) (ibar, 0) v then h.choose
  else 0

open Classical in
/-- **Step 2 of Algorithm 1**, with exact integration: the solution of `∂ₜ s = V(s, n)` with
`s(0) = s₀(n)` on `[0, T]`. If there is none, we return the constant path at `s₀(n)`. The paper
integrates numerically. `eulerIterates` and `euler_error_le` bound the error of the explicit Euler
scheme for a general field; no theorem here connects them to `trajectory`. -/
noncomputable def trajectory (f : E → N → E) (q : E → N → G) (p : E → F) (s0 : N → E) (ibar : F)
    (T : ℝ) (n : N) : ℝ → E :=
  if h : ∃ s : ℝ → E, s 0 = s0 n ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt s (velocity f q p ibar (s t) n) (Icc 0 T) t then h.choose
  else fun _ ↦ s0 n

/-- The terminal solution map `s_T(n) = s(n, T)` of Theorem 5. -/
noncomputable def terminalState (f : E → N → E) (q : E → N → G) (p : E → F) (s0 : N → E)
    (ibar : F) (T : ℝ) (n : N) : E :=
  trajectory f q p s0 ibar T n T

/-- **Algorithm 1 (Structural Alignment Integration)**, with exact integration. It returns the
intervention `I_T` with `I_T(f(s_T(n), n)) = s_T(n) - f(s_T(n), n)` (Step 3). Off the set `U_T` of
terminal mechanism outputs it returns `0`, where the paper leaves it undefined. -/
noncomputable def structuralAlignmentIntegration (f : E → N → E) (q : E → N → G) (p : E → F)
    (s0 : N → E) (ibar : F) (T : ℝ) : E → E :=
  terminalIntervention f (terminalState f q p s0 ibar T)

/-- The **hypotheses of Theorem 5**, for a micro mechanism `f`, a macro noise `q`, an aggregation
map `p`, initial solutions `s₀` and a macro-shift direction `ī`.

They are weaker than the paper's in three ways, so the theorems below are at least as strong.
* The noise values form an arbitrary type `N`. The paper asks `N ⊆ ℝ^d` to be open.
* `f` and `q` are twice continuously differentiable in the state for each noise value, and `s₀` has
  no regularity. The paper asks `f` and `q` to be twice continuously differentiable jointly, and
  `s₀` to be continuously differentiable.
* The growth constants may depend on the noise value. The paper asks them to be uniform over each
  compact set of noise values, which gives ours on the compact set `{n}`. -/
structure Theorem5Hypotheses (f : E → N → E) (q : E → N → G) (p : E → F) (s0 : N → E)
    (ibar : F) : Prop where
  /-- The aggregation map is twice continuously differentiable. -/
  smooth_p : ContDiff ℝ 2 p
  /-- For each noise value, the mechanism is twice continuously differentiable in the state. -/
  smooth_f : ∀ n, ContDiff ℝ 2 (f · n)
  /-- For each noise value, the macro noise is twice continuously differentiable in the state. -/
  smooth_q : ∀ n, ContDiff ℝ 2 (q · n)
  /-- Regularity: for each noise value, the matrix `H(x, n)` has the same rank at every state. -/
  constant_rank : ∀ n x y,
    finrank ℝ (LinearMap.range (alignmentMatrix p (f · n) (q · n) x : E →ₗ[ℝ] F × G)) =
      finrank ℝ (LinearMap.range (alignmentMatrix p (f · n) (q · n) y : E →ₗ[ℝ] F × G))
  /-- Feasibility: `c = (ī, 0)` lies in the range of `H(x, n)`. -/
  feasible : ∀ n x, ((ibar, 0) : F × G) ∈ range (alignmentMatrix p (f · n) (q · n) x)
  /-- Controlled growth: for each noise value, `‖V(x, n)‖ ≤ a + b ‖x‖`. -/
  growth : ∀ n, ∃ a b : ℝ, ∀ x, ‖velocity f q p ibar x n‖ ≤ a + b * ‖x‖
  /-- The initial states solve the structural equation: `s₀(n) = f(s₀(n), n)`. -/
  initial : ∀ n, s0 n = f (s0 n) n

variable {f : E → N → E} {q : E → N → G} {p : E → F} {s0 : N → E} {ibar : F} {T : ℝ}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Under feasibility, Step 1 returns the minimum-norm solution of `H(x, n) v = (ī, 0)`. -/
theorem isMinNormSolution_velocity {n : N} {x : E}
    (hfeas : ((ibar, 0) : F × G) ∈ range (alignmentMatrix p (f · n) (q · n) x)) :
    IsMinNormSolution (alignmentMatrix p (f · n) (q · n) x) (ibar, 0)
      (velocity f q p ibar x n) := by
  have h := exists_isMinNormSolution hfeas
  rw [velocity, dite_eq_left h]
  exact h.choose_spec

/-- **Theorem 5, the initial-value problem.** Under the hypotheses of Theorem 5, for every noise
value the trajectory of Step 2 solves `∂ₜ s = V(s, n)`, `s(0) = s₀(n)` on `[0, T]`, and every
other solution agrees with it there. -/
theorem theorem5_ivp (hyp : Theorem5Hypotheses f q p s0 ibar) (hT : 0 < T) (n : N) :
    trajectory f q p s0 ibar T n 0 = s0 n ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (trajectory f q p s0 ibar T n)
        (velocity f q p ibar (trajectory f q p s0 ibar T n t) n) (Icc 0 T) t) ∧
      ∀ s' : ℝ → E, s' 0 = s0 n →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt s' (velocity f q p ibar (s' t) n) (Icc 0 T) t) →
        EqOn (trajectory f q p s0 ibar T n) s' (Icc 0 T) := by
  obtain ⟨a, b, hgrowth⟩ := hyp.growth n
  obtain ⟨s, hs0, hs, huniq⟩ := theorem5_ode_existence p (f · n) (q · n) ibar
    (velocity f q p ibar · n) a b T (s0 n) hyp.smooth_p (hyp.smooth_f n) (hyp.smooth_q n)
    (hyp.constant_rank n) (fun x ↦ isMinNormSolution_velocity (hyp.feasible n x)) hgrowth hT
  have hex : ∃ s : ℝ → E, s 0 = s0 n ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt s (velocity f q p ibar (s t) n) (Icc 0 T) t :=
    ⟨s, hs0, hs⟩
  rw [trajectory, dite_eq_left hex]
  obtain ⟨hc0, hcs⟩ := hex.choose_spec
  refine ⟨hc0, hcs, fun s' hs'0 hs' ↦ ?_⟩
  -- Both the chosen trajectory and `s'` agree with the solution `s`.
  exact ((huniq _ hc0 hcs).symm).trans (huniq s' hs'0 hs')

/-- **Theorem 5, alignment and noise preservation.** Along the trajectory, the macro gap is
`p(s(n, t)) - p(f(s(n, t), n)) = t ī` and the macro noise is `q(s(n, t), n) = q(s₀(n), n)`. -/
theorem theorem5_alignment (hyp : Theorem5Hypotheses f q p s0 ibar) (hT : 0 < T) (n : N) :
    ∀ t ∈ Icc 0 T,
      p (trajectory f q p s0 ibar T n t) - p (f (trajectory f q p s0 ibar T n t) n) = t • ibar ∧
        q (trajectory f q p s0 ibar T n t) n = q (s0 n) n := by
  obtain ⟨h0, hs, -⟩ := theorem5_ivp hyp hT n
  -- Step 1's velocity solves `H v = (ī, 0)`; these are its two components.
  have hHV := fun x ↦ alignmentMatrix_apply_eq (isMinNormSolution_velocity (hyp.feasible n x)).1
  -- `alignment_along_flow` needs the initial structural equation at the start of the trajectory,
  -- `s(0) = f(s(0), n)`, which is `s₀(n) = f(s₀(n), n)` since `s(0) = s₀(n)`.
  have hflow := alignment_along_flow (g := (f · n)) (r := (q · n))
    (V := (velocity f q p ibar · n)) (hasFDerivAt_of_contDiff_two hyp.smooth_p)
    (hasFDerivAt_of_contDiff_two (hyp.smooth_f n)) (hasFDerivAt_of_contDiff_two (hyp.smooth_q n))
    (fun x ↦ (hHV x).1) (fun x ↦ (hHV x).2) hs
    (by rw [h0]; exact hyp.initial n)
  -- Its conclusion is stated with `q(s(0), n)`; rewrite back to `q(s₀(n), n)`.
  intro t ht
  rw [← h0]
  exact hflow t ht

/-- **Algorithm 1 is correct (Theorem 5).** Under the hypotheses of Theorem 5, let `s_T` be the
terminal state map and `I_T` the intervention that Algorithm 1 returns. Then:

1. (noise preservation) `q(s_T(n), n) = q(s₀(n), n)`;
2. (macro gap) `p(s_T(n)) - p(f(s_T(n), n)) = T ī`;
3. under Assumption 5 (`ConsistentInterventionValues`), `I_T` attains the macro shift `T ī` on the
   set `U_T` of terminal mechanism outputs (`terminalOutputs`), and `s_T` solves the intervened
   model. Under Assumption 6 (`InjectiveInNoise`), `s_T(n)` is the only solution whose mechanism
   output lies in `U_T`.

This is the guarantee in the "Ensure" line of Algorithm 1: an intervention attaining the macro
mechanism shift `T ī` while preserving `q`. -/
theorem structuralAlignmentIntegration_correct (hyp : Theorem5Hypotheses f q p s0 ibar)
    (hT : 0 < T) :
    let sT := terminalState f q p s0 ibar T
    let I := structuralAlignmentIntegration f q p s0 ibar T
    (∀ n, q (sT n) n = q (s0 n) n) ∧
      (∀ n, p (sT n) - p (f (sT n) n) = T • ibar) ∧
      (ConsistentInterventionValues f sT →
        (∀ u ∈ terminalOutputs f sT, p (u + I u) = p u + T • ibar) ∧
        (∀ n, sT n = f (sT n) n + I (f (sT n) n)) ∧
        (InjectiveInNoise f → ∀ n x', f x' n ∈ terminalOutputs f sT → x' = f x' n + I (f x' n) →
          x' = sT n)) := by
  intro sT I
  have hTmem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hterm := fun n ↦ theorem5_alignment hyp hT n T hTmem
  exact ⟨fun n ↦ (hterm n).2, fun n ↦ (hterm n).1,
    fun h5 ↦ theorem5_construction h5 fun n ↦ (hterm n).1⟩

end Algorithm

/-! ## Sanity check: the hypotheses of Theorem 5 hold in an example -/

namespace Theorem5Example

/-- The micro state space `ℝ³` of the example. -/
abbrev State := EuclideanSpace ℝ (Fin 3)

/-- The aggregation map `p(y) = y₀ + y₁`. -/
noncomputable def aggregate : State →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1

/-- The macro noise `q(y, n) = y₀ - y₁`, the part of `(y₀, y₁)` that `p` forgets. -/
noncomputable def macroNoise : State →L[ℝ] ℝ := EuclideanSpace.proj 0 - EuclideanSpace.proj 1

/-- The micro mechanism `f(x, n) = n`: each state is set by its noise. -/
def mechanism (_x n : State) : State := n

/-- The macro noise as a function of state and noise. -/
noncomputable def macroNoiseMap (x _n : State) : ℝ := macroNoise x

/-- The feasible velocity `(1/2, 1/2, 0)`. It raises `y₀ + y₁` at rate 1 and keeps `y₀ - y₁`. -/
noncomputable def feasibleVelocity : State :=
  (1 / 2 : ℝ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

/-- In the example the alignment matrix is `(p, q)` at every state. The mechanism ignores the state,
so its derivative is zero. The third coordinate lies in the kernel, so a feasible velocity is not
unique and the minimum-norm choice matters. -/
theorem alignmentMatrix_eq (n x : State) :
    alignmentMatrix aggregate (mechanism · n) (macroNoiseMap · n) x =
      aggregate.prod macroNoise := by
  change alignmentMatrix aggregate (fun _ ↦ n) (fun y ↦ macroNoise y) x = _
  simp only [alignmentMatrix, aggregate.fderiv, fderiv_fun_const, Pi.zero_apply, comp_zero,
    sub_zero, macroNoise.fderiv]

/-- The velocity `(1/2, 1/2, 0)` solves `H(x) v = (1, 0)` at every state. -/
theorem alignmentMatrix_feasibleVelocity (n x : State) :
    alignmentMatrix aggregate (mechanism · n) (macroNoiseMap · n) x feasibleVelocity =
      ((1 : ℝ), (0 : ℝ)) := by
  rw [alignmentMatrix_eq, ContinuousLinearMap.prod_apply]
  simp only [aggregate, macroNoise, feasibleVelocity, Fin.isValue, one_div, smul_add, add_apply,
    sub_apply, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul,
    mul_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, add_zero,
    one_ne_zero, zero_add, sub_self, Prod.mk.injEq, and_true]
  norm_num

/-- **Sanity check.** The hypotheses of Theorem 5 hold for the example with macro shift `ī = 1`
and initial solutions `s₀(n) = n`, and so do Assumptions 5 and 6. The macro shift is non-zero,
and the alignment matrix is `(p, q)` at every state (`alignmentMatrix_eq`). The mechanism ignores
the state, so the term `Dp(g x) ∘ Dg(x)` vanishes. `hypotheses_hold_halfMechanism` covers a
mechanism where it does not. -/
theorem hypotheses_hold :
    Theorem5Hypotheses mechanism macroNoiseMap aggregate id 1 ∧
      ConsistentInterventionValues mechanism
        (terminalState mechanism macroNoiseMap aggregate id 1 1) ∧
      InjectiveInNoise mechanism := by
  have hfeas : ∀ n x, ((1 : ℝ), (0 : ℝ)) ∈
      range (alignmentMatrix aggregate (mechanism · n) (macroNoiseMap · n) x) := fun n x ↦
    ⟨feasibleVelocity, alignmentMatrix_feasibleVelocity n x⟩
  have hgrowth : ∀ n x,
      ‖velocity mechanism macroNoiseMap aggregate 1 x n‖ ≤ ‖feasibleVelocity‖ + 0 * ‖x‖ :=
    fun n x ↦ by
      -- The minimum-norm velocity is no longer than the feasible velocity `(1/2, 1/2, 0)`.
      rw [zero_mul, add_zero]
      exact (isMinNormSolution_velocity (hfeas n x)).2 feasibleVelocity
        (alignmentMatrix_feasibleVelocity n x)
  have hyp : Theorem5Hypotheses mechanism macroNoiseMap aggregate id 1 :=
    { smooth_p := aggregate.contDiff,
      smooth_f := fun _ ↦ contDiff_const,
      smooth_q := fun _ ↦ macroNoise.contDiff,
      constant_rank := fun n x y ↦ by rw [alignmentMatrix_eq, alignmentMatrix_eq],
      feasible := hfeas,
      growth := fun n ↦ ⟨‖feasibleVelocity‖, 0, hgrowth n⟩,
      initial := fun _ ↦ rfl }
  -- Assumption 5: `f(s_T(n), n) = n`, so equal mechanism outputs force equal noise values.
  refine ⟨hyp, fun n n' h ↦ ?_, fun _ _ _ h ↦ h⟩
  change n = n' at h
  rw [h]

/-! ### A mechanism that depends on the state

In `hypotheses_hold` the mechanism ignores the state, so the term `Dp(g x) ∘ Dg(x)` of the
alignment matrix vanishes. Here `f(x, n) = x / 2 + n`, so `Dg = I / 2` and the matrix is
`(p / 2, q)`. -/

/-- The micro mechanism `f(x, n) = x / 2 + n`. -/
noncomputable def halfMechanism (x n : State) : State := (1 / 2 : ℝ) • x + n

/-- The derivative of the mechanism is `I / 2` at every state. -/
theorem fderiv_halfMechanism (n x : State) :
    fderiv ℝ (halfMechanism · n) x = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ State :=
  (((hasFDerivAt_id x).const_smul (1 / 2 : ℝ)).add_const n).fderiv

/-- With the mechanism `x / 2 + n`, the alignment matrix is `(p / 2, q)` at every state. -/
theorem alignmentMatrix_halfMechanism (n x : State) :
    alignmentMatrix aggregate (halfMechanism · n) (macroNoiseMap · n) x =
      ((1 / 2 : ℝ) • aggregate).prod macroNoise := by
  change alignmentMatrix aggregate (halfMechanism · n) (fun y ↦ macroNoise y) x = _
  rw [alignmentMatrix, fderiv_halfMechanism, aggregate.fderiv, aggregate.fderiv, macroNoise.fderiv,
    comp_smul, comp_id]
  congr 1
  ext v
  simp only [sub_apply, smul_apply, smul_eq_mul]
  ring

/-- The velocity `(1, 1, 0)`. It raises `y₀ + y₁` at rate 2 and keeps `y₀ - y₁`. -/
noncomputable def unitVelocity : State := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

/-- The velocity `(1, 1, 0)` solves `H(x) v = (1, 0)` at every state, for `H = (p / 2, q)`. -/
theorem alignmentMatrix_halfMechanism_unitVelocity (n x : State) :
    alignmentMatrix aggregate (halfMechanism · n) (macroNoiseMap · n) x unitVelocity =
      ((1 : ℝ), (0 : ℝ)) := by
  rw [alignmentMatrix_halfMechanism, ContinuousLinearMap.prod_apply]
  simp only [aggregate, macroNoise, unitVelocity, Fin.isValue, smul_apply, add_apply, sub_apply,
    PiLp.proj_apply, PiLp.add_apply, PiLp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
    PiLp.single_eq_of_ne, one_ne_zero, add_zero, zero_add, sub_self, smul_eq_mul, Prod.mk.injEq,
    and_true]
  norm_num

/-- **Sanity check, state-dependent mechanism.** The hypotheses of Theorem 5 hold for the
mechanism `f(x, n) = x / 2 + n`, with macro shift `ī = 1` and initial solutions `s₀(n) = 2 n`.
Here the derivative of the mechanism is `I / 2` (`fderiv_halfMechanism`), so every term of the
alignment matrix is non-zero. -/
theorem hypotheses_hold_halfMechanism :
    Theorem5Hypotheses halfMechanism macroNoiseMap aggregate (fun n ↦ (2 : ℝ) • n) 1 := by
  have hfeas : ∀ n x, ((1 : ℝ), (0 : ℝ)) ∈
      range (alignmentMatrix aggregate (halfMechanism · n) (macroNoiseMap · n) x) := fun n x ↦
    ⟨unitVelocity, alignmentMatrix_halfMechanism_unitVelocity n x⟩
  have hmech : ContDiff ℝ 2 fun x : State ↦ (1 / 2 : ℝ) • x :=
    (contDiff_const_smul (1 / 2 : ℝ))
  exact
    { smooth_p := aggregate.contDiff,
      smooth_f := fun n ↦ hmech.add contDiff_const,
      smooth_q := fun _ ↦ macroNoise.contDiff,
      constant_rank := fun n x y ↦ by
        rw [alignmentMatrix_halfMechanism, alignmentMatrix_halfMechanism],
      feasible := hfeas,
      -- The minimum-norm velocity is no longer than the feasible velocity `(1, 1, 0)`.
      growth := fun n ↦ ⟨‖unitVelocity‖, 0, fun x ↦ by
        rw [zero_mul, add_zero]
        exact (isMinNormSolution_velocity (hfeas n x)).2 unitVelocity
          (alignmentMatrix_halfMechanism_unitVelocity n x)⟩,
      initial := fun n ↦ by
        simp only [halfMechanism, smul_smul]
        module }

end Theorem5Example

/-! ## Old names

These declarations moved to the `Analysis` folder and the `ConstructiveAbstraction` namespace, and
were generalized there. The aliases keep the old names working. -/

@[deprecated ConstructiveAbstraction.IsMinNormSolution (since := "2026-12-10")]
alias IsMinNormSolution := ConstructiveAbstraction.IsMinNormSolution

@[deprecated ConstructiveAbstraction.hasDerivWithinAt_Ici_of_Icc (since := "2026-12-10")]
alias hasDerivWithinAt_Ici_of_Icc := ConstructiveAbstraction.hasDerivWithinAt_Ici_of_Icc

@[deprecated ConstructiveAbstraction.continuousOn_of_hasDerivWithinAt_Icc (since := "2026-12-10")]
alias continuousOn_of_hasDerivWithinAt_Icc :=
  ConstructiveAbstraction.continuousOn_of_hasDerivWithinAt_Icc

end Nonlinear

end ConstructiveAbstraction
