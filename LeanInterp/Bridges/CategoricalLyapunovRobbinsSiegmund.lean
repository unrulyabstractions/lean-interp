import LeanInterp.Bridges.ExternalRLTheory
import LeanInterp.CategoricalLyapunov.DiscreteExample

/-!
# Bridge: discrete Lyapunov functions and Robbins-Siegmund

Ames, Moeller and Tabuada, *Categorical Lyapunov Theory I* (arXiv 2502.15276), Section 4.2, and
Zhang's Robbins-Siegmund theorem in `External/RLTheory/Convergence.lean`.

A **Lyapunov function** `V` for a map `F` does not increase along `F`: `V (F y) ≤ V y`. A
**nonnegative supermartingale** is its stochastic analogue: a random sequence `g n ≥ 0` whose
expected next value, given the past, is at most the current one, `E[g (n+1) | ℱ n] ≤ g n`. This
file makes the analogy precise in both directions.

The port's theorem `ae_tendsto_zero_of_almost_supermartingale` asks for more than a
supermartingale. Let `f n ≥ 0` be adapted and integrable, and let the steps `T n > 0` satisfy
`∑ T n = ∞` and `∑ (T n)² < ∞`. If `E[f (n+1) | ℱ n] ≤ (1 - T n) f n + C (T n)²` almost surely
for some `C ≥ 0`, then `f n → 0` almost surely. This is the contraction form used in stochastic
approximation. The port does not contain the summable-perturbation form
`E[f (n+1) | ℱ n] ≤ (1 + a n) f n + b n - c n`.

What the file proves.

* A plain Lyapunov function does not meet the port's hypotheses in general. On `ℝ` the identity
  map with `V = |·|` is Lyapunov at `0`, yet `V` is constant `1` along the orbit of `1`. No steps
  and no constant can give the port's drift there, since the port would force `1 → 0`.
* What does hold for every Lyapunov function is the zero-step supermartingale form. The values
  `V (Fⁿ y)` form a nonnegative supermartingale on a one-point probability space, and so they
  converge. The proof goes through the general statement below.
* For a nonnegative supermartingale on any probability space, the paths converge almost surely.
  This is the stochastic Lyapunov theorem. It follows from the port's `L¹` lemma and Mathlib's
  martingale convergence theorem.
* A strict contraction `V (F y) ≤ λ V y` with `λ < 1` does meet the port's hypotheses, with steps
  `(1 - λ) / (n + 1)` and `C = 0`. Then `V (Fⁿ y) → 0`, and with the Lyapunov squeeze also
  `Fⁿ y → x*`.
* The plane example `F (x, y) = (0, 2x)` is not a strict contraction for its `V`, but each of its
  orbits meets the port's hypotheses with harmonic steps and `C = V p`.

Main declarations:

* `orbitValue`: the sequence `n ↦ V (Fⁿ y)`.
* `ae_exists_tendsto_of_nonneg_supermartingale`: nonnegative supermartingales converge a.s.
* `StochasticLyapunov`, `StochasticLyapunovConvergence`, `stochasticLyapunovConvergence_holds`:
  the stochastic Lyapunov condition, the convergence claim, and its proof.
* `orbitValue_supermartingale`, `orbitValue_converges`: the deterministic bridge.
* `tendsto_zero_of_drift`: the port's theorem for a deterministic sequence.
* `orbitValue_tendsto_zero_of_contracting`, `tendsto_orbit_of_contracting_lyapunov`: the port
  applied to a strict contraction.
* `identity_lyapunov`, `identity_no_drift`: a Lyapunov function outside the port's hypotheses.
* `example_drift`, `example_orbitValue_tendsto_zero`, `example_orbitValue_values`,
  `example_not_contracting`: the plane example.
* `halving_sanity`, `coin_sanity`: non-degenerate instances of the hypotheses.
-/

namespace LeanInterp.Bridges.CategoricalLyapunovRobbinsSiegmund

open MeasureTheory Filter Finset NNReal
open scoped Topology ProbabilityTheory
open LeanInterp.CategoricalLyapunov.TypeSetting

/-! ## Nonnegative supermartingales converge -/

section Stochastic

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}

/-- The positive part of `-g n` integrates to `0` when `g n ≥ 0` almost surely. This is the bound
on positive parts that the port's `L¹` lemma asks for. -/
theorem integral_posPart_neg_eq_zero {g : ℕ → Ω → ℝ} (hnonneg : ∀ n, 0 ≤ᵐ[μ] g n) (n : ℕ) :
    μ[((-g) n)⁺] = 0 := by
  have hzero : ((-g) n)⁺ =ᵐ[μ] 0 := by
    filter_upwards [hnonneg n] with ω hω
    simp only [Pi.posPart_apply, Pi.neg_apply, Pi.zero_apply, posPart_eq_zero, neg_nonpos]
    exact hω
  rw [integral_congr_ae hzero]
  simp only [Pi.zero_apply, integral_zero]

/-- **A nonnegative supermartingale converges almost surely.** Let `g n ≥ 0` be a supermartingale:
adapted, integrable, and `E[g j | ℱ i] ≤ g i` for `i ≤ j`. Then for almost every outcome `ω` the
path `n ↦ g n ω` has a limit. The proof negates `g` into a submartingale, bounds it in `L¹` with
the port's `uniform_bdd_l1_of_uniform_bdd_above`, and applies Mathlib's martingale convergence
theorem. -/
theorem ae_exists_tendsto_of_nonneg_supermartingale [IsProbabilityMeasure μ] {g : ℕ → Ω → ℝ}
    (hg : Supermartingale g ℱ μ) (hnonneg : ∀ n, 0 ≤ᵐ[μ] g n) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => g n ω) atTop (𝓝 c) := by
  have hsub : Submartingale (-g) ℱ μ := hg.neg
  have hpos : ∃ R : ℝ, ∀ n, μ[((-g) n)⁺] ≤ R :=
    ⟨0, fun n => (integral_posPart_neg_eq_zero hnonneg n).le⟩
  obtain ⟨R, hR⟩ := External.RLTheory.uniform_bdd_l1_of_uniform_bdd_above hsub hpos
  have hconv := hsub.exists_ae_tendsto_of_bdd (lt_of_le_of_lt (iSup_le hR) ENNReal.coe_lt_top)
  filter_upwards [hconv] with ω ⟨c, hc⟩
  exact ⟨-c, by simpa using hc.neg⟩

/-- **The stochastic Lyapunov condition.** A random state `X n` and a nonnegative function `V`
of the state, with `V (X n)` adapted and integrable, and with
`E[V (X (n+1)) | ℱ n] ≤ V (X n)` almost surely. This is `V (F y) ≤ V y` with the next state drawn
at random and the inequality holding on average. -/
def StochasticLyapunov {E : Type*} (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (X : ℕ → Ω → E)
    (V : E → ℝ≥0) : Prop :=
  StronglyAdapted ℱ (fun n ω => (V (X n ω) : ℝ)) ∧
    (∀ n, Integrable (fun ω => (V (X n ω) : ℝ)) μ) ∧
    ∀ n, μ[fun ω => (V (X (n + 1) ω) : ℝ) | ℱ n] ≤ᵐ[μ] fun ω => (V (X n ω) : ℝ)

/-- **The stochastic analogue of "Lyapunov functions converge along orbits".** On every
probability space with values in `E`: whenever `X` and `V` meet the stochastic Lyapunov
condition, `V (X n ω)` has a limit for almost every outcome `ω`. It is proved below in
`stochasticLyapunovConvergence_holds`. -/
def StochasticLyapunovConvergence (Ω : Type*) [m : MeasurableSpace Ω] (E : Type*) : Prop :=
  ∀ (μ : Measure Ω), IsProbabilityMeasure μ → ∀ (ℱ : Filtration ℕ m) (X : ℕ → Ω → E)
    (V : E → ℝ≥0), StochasticLyapunov μ ℱ X V →
      ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => (V (X n ω) : ℝ)) atTop (𝓝 c)

/-- A process meeting the stochastic Lyapunov condition gives a supermartingale `V (X n)`. -/
theorem StochasticLyapunov.supermartingale [IsProbabilityMeasure μ] {E : Type*}
    {X : ℕ → Ω → E} {V : E → ℝ≥0} (h : StochasticLyapunov μ ℱ X V) :
    Supermartingale (fun n ω => (V (X n ω) : ℝ)) ℱ μ :=
  supermartingale_nat h.1 h.2.1 h.2.2

/-- **The stochastic Lyapunov theorem holds.** A nonnegative function of a random state whose
conditional expectation does not increase converges along almost every path. This is the
supermartingale convergence theorem with nonnegativity coming from `V : E → ℝ≥0`. -/
theorem stochasticLyapunovConvergence_holds (Ω : Type*) [MeasurableSpace Ω] (E : Type*) :
    StochasticLyapunovConvergence Ω E := by
  intro μ _ ℱ X V h
  exact ae_exists_tendsto_of_nonneg_supermartingale h.supermartingale
    (fun n => ae_of_all _ fun ω => (V (X n ω)).property)

end Stochastic

/-! ## Deterministic sequences on a one-point space -/

/-- The trivial filtration on the one-point space `Unit`: nothing is learned over time. -/
def trivialFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  Filtration.const ℕ ⊥ bot_le

/-- A deterministic sequence `a` as a random process on the one-point space `Unit`. -/
def deterministicProcess (a : ℕ → ℝ) : ℕ → Unit → ℝ := fun n _ => a n

/-- The conditional expectation of a deterministic process is its next value. -/
theorem condExp_deterministicProcess (a : ℕ → ℝ) (n : ℕ) :
    (Measure.dirac ())[deterministicProcess a (n + 1) | trivialFiltration n] =
      fun _ => a (n + 1) :=
  condExp_const (trivialFiltration.le n) (a (n + 1))

/-- **A non-increasing sequence is a supermartingale** on the one-point space with the Dirac
measure and the trivial filtration. The conditional expectation inequality is `a (n+1) ≤ a n`. -/
theorem deterministic_supermartingale {a : ℕ → ℝ} (ha : ∀ n, a (n + 1) ≤ a n) :
    Supermartingale (deterministicProcess a) trivialFiltration (Measure.dirac ()) := by
  refine supermartingale_nat (fun _ => stronglyMeasurable_const) (fun _ => integrable_const _)
    fun n => ?_
  rw [condExp_deterministicProcess]
  exact Eventually.of_forall fun _ => ha n

/-- **The port's Robbins-Siegmund theorem for a deterministic sequence.** Let `a n ≥ 0`, let `T`
be Robbins-Monro steps, and let `a (n+1) ≤ (1 - T n) a n + C (T n)²` for some `C ≥ 0`. Then
`a n → 0`. The proof applies `ae_tendsto_zero_of_almost_supermartingale` to `a` as a process on
the one-point space. -/
theorem tendsto_zero_of_drift {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {T : ℕ → ℝ} (hT : RobbinsMonro T)
    (hdrift : ∃ C ≥ 0, ∀ n, a (n + 1) ≤ (1 - T n) * a n + C * T n ^ 2) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨C, hC, hstep⟩ := hdrift
  have hcond : ∀ n, (Measure.dirac ())[deterministicProcess a (n + 1) | trivialFiltration n]
      ≤ᵐ[Measure.dirac ()] fun ω => (1 - T n) * deterministicProcess a n ω + C * T n ^ 2 := by
    intro n
    rw [condExp_deterministicProcess]
    exact Eventually.of_forall fun _ => hstep n
  have hrs := External.RLTheory.ae_tendsto_zero_of_almost_supermartingale
    (μ := Measure.dirac ()) (ℱ := trivialFiltration) (f := deterministicProcess a)
    (fun _ => measurable_const) (fun _ => measurable_const) (fun _ => integrable_const _)
    (fun n => ae_of_all _ fun _ => ha n) hT.pos hT.sum hT.sqsum ⟨C, hC, hcond⟩
  obtain ⟨_, hω⟩ := hrs.exists
  exact hω

/-- **Scaled harmonic steps `r / (n + 1)` are Robbins-Monro** for every `r > 0`. -/
theorem scaledHarmonic_robbinsMonro {r : ℝ} (hr : 0 < r) :
    RobbinsMonro fun n : ℕ => r / ((n : ℝ) + 1) where
  pos n := by positivity
  sum := by
    refine (harmonic_robbinsMonro.sum.const_mul_atTop hr).congr fun n => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_one_div]
  sqsum := (harmonic_robbinsMonro.sqsum.mul_left (r ^ 2)).congr fun n => by ring

/-! ## Lyapunov functions along orbits -/

section Orbits

variable {E : Type}

/-- The value of `V` along the orbit of `y`: the sequence `n ↦ V (Fⁿ y)`, as real numbers. -/
noncomputable def orbitValue (F : E → E) (V : E → ℝ≥0) (y : E) (n : ℕ) : ℝ := V (F^[n] y)

/-- One step of the orbit: `V (Fⁿ⁺¹ y) = V (F (Fⁿ y))`. -/
theorem orbitValue_succ (F : E → E) (V : E → ℝ≥0) (y : E) (n : ℕ) :
    orbitValue F V y (n + 1) = V (F (F^[n] y)) := by
  rw [orbitValue, Function.iterate_succ_apply']

/-- If `V` does not increase along `F`, its values along every orbit do not increase. -/
theorem orbitValue_succ_le {F : E → E} {V : E → ℝ≥0} (hdec : ∀ y, V (F y) ≤ V y) (y : E)
    (n : ℕ) : orbitValue F V y (n + 1) ≤ orbitValue F V y n := by
  rw [orbitValue_succ, orbitValue]
  exact_mod_cast hdec _

/-- **The deterministic bridge.** For a Lyapunov function `V` of `F` (Paper I, Section 4.2), the
values `V (Fⁿ y)` along any orbit form a nonnegative supermartingale on the one-point probability
space with the trivial filtration. The conditional expectation inequality is `V (F z) ≤ V z`. -/
theorem orbitValue_supermartingale [MetricSpace E] {F : E → E} {x : E} {V : E → ℝ≥0}
    (h : DiscreteLyapunov F x V) (y : E) :
    Supermartingale (deterministicProcess (orbitValue F V y)) trivialFiltration
      (Measure.dirac ()) := by
  obtain ⟨_, _, _, _, hdec⟩ := h
  exact deterministic_supermartingale (orbitValue_succ_le hdec y)

/-- **A Lyapunov function converges along every orbit.** The limit need not be `0`: see
`identity_no_drift`. The proof is the supermartingale convergence theorem
`ae_exists_tendsto_of_nonneg_supermartingale` applied to `orbitValue_supermartingale`. -/
theorem orbitValue_converges [MetricSpace E] {F : E → E} {x : E} {V : E → ℝ≥0}
    (h : DiscreteLyapunov F x V) (y : E) : ∃ c, Tendsto (orbitValue F V y) atTop (𝓝 c) := by
  have hconv := ae_exists_tendsto_of_nonneg_supermartingale (orbitValue_supermartingale h y)
    (fun n => ae_of_all _ fun _ => (V (F^[n] y)).property)
  obtain ⟨_, c, hc⟩ := hconv.exists
  exact ⟨c, hc⟩

/-- **A strictly contracting `V` meets the port's hypotheses and goes to `0`.** If
`V (F z) ≤ λ V z` for all `z`, with `λ < 1`, then the steps `(1 - λ) / (n + 1)` and `C = 0` give
the port's drift `V (Fⁿ⁺¹ y) ≤ (1 - T n) V (Fⁿ y)`, so `V (Fⁿ y) → 0`. -/
theorem orbitValue_tendsto_zero_of_contracting {F : E → E} {V : E → ℝ≥0} {lam : ℝ≥0}
    (hlam : lam < 1) (hdec : ∀ z, V (F z) ≤ lam * V z) (y : E) :
    Tendsto (orbitValue F V y) atTop (𝓝 0) := by
  have hlam' : (lam : ℝ) < 1 := by exact_mod_cast hlam
  refine tendsto_zero_of_drift (fun n => (V (F^[n] y)).property)
    (scaledHarmonic_robbinsMonro (sub_pos.2 hlam')) ⟨0, le_rfl, fun n => ?_⟩
  have hstep : orbitValue F V y (n + 1) ≤ lam * orbitValue F V y n := by
    rw [orbitValue_succ, orbitValue]
    exact_mod_cast hdec _
  have hT : (1 - (lam : ℝ)) / ((n : ℝ) + 1) ≤ 1 - lam :=
    div_le_self (by linarith) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hV : 0 ≤ orbitValue F V y n := (V (F^[n] y)).property
  rw [zero_mul, add_zero]
  nlinarith

/-- **Asymptotic stability from a strictly contracting Lyapunov function.** If `V` is a Lyapunov
function at `x*` (so `lo (dist z x*) ≤ V z`) and `V (F z) ≤ λ V z` with `λ < 1`, then every orbit
converges to `x*`. The distance is at most `lo⁻¹ (V (Fⁿ y))`, which goes to `lo⁻¹ 0 = 0`. -/
theorem tendsto_orbit_of_contracting_lyapunov [MetricSpace E] {F : E → E} {x : E}
    {V : E → ℝ≥0} {lam : ℝ≥0} (h : DiscreteLyapunov F x V) (hlam : lam < 1)
    (hdec : ∀ z, V (F z) ≤ lam * V z) (y : E) : Tendsto (fun n => F^[n] y) atTop (𝓝 x) := by
  obtain ⟨lo, _, hlo, _, _⟩ := h
  have hV : Tendsto (fun n => V (F^[n] y)) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    exact orbitValue_tendsto_zero_of_contracting hlam hdec y
  have hbound : Tendsto (fun n => lo.symm (V (F^[n] y))) atTop (𝓝 0) := by
    have hcont := (lo.symm.continuous.tendsto 0).comp hV
    rwa [show lo.symm 0 = 0 from lo.symm.map_bot] at hcont
  have hdist : Tendsto (fun n => nnDist (F^[n] y) x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ => zero_le) fun n => ?_
    rw [← lo.le_iff_le, lo.apply_symm_apply]
    exact hlo _
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [coe_nnDist, NNReal.coe_zero] using NNReal.tendsto_coe.2 hdist

end Orbits

/-! ## Examples -/

/-- On `ℝ`, the distance to `0` is `|y|`. -/
theorem nnDist_zero_real (y : ℝ) : nnDist y 0 = Real.nnabs y :=
  NNReal.eq (by simp)

/-- **The identity map has the Lyapunov function `|·|` at `0`.** The squeeze uses `id` on both
sides, and `V (id y) = V y`. -/
theorem identity_lyapunov : DiscreteLyapunov (id : ℝ → ℝ) 0 Real.nnabs :=
  ⟨OrderIso.refl _, OrderIso.refl _, fun y => (nnDist_zero_real y).le,
    fun y => (nnDist_zero_real y).ge, fun _ => le_rfl⟩

/-- Along the orbit of `1` under the identity, `|·|` is constant `1`. -/
theorem identity_orbitValue (n : ℕ) : orbitValue (id : ℝ → ℝ) Real.nnabs 1 n = 1 := by
  simp [orbitValue]

/-- **A Lyapunov function outside the port's hypotheses.** Along the orbit of `1` under the
identity, `V = |·|` admits no Robbins-Monro steps `T` and no `C ≥ 0` with
`V (Fⁿ⁺¹ 1) ≤ (1 - T n) V (Fⁿ 1) + C (T n)²`. Otherwise the port would give `1 → 0`. So the
port's theorem does not cover all Lyapunov functions; `orbitValue_converges` does. -/
theorem identity_no_drift : ¬ ∃ T : ℕ → ℝ, RobbinsMonro T ∧ ∃ C ≥ 0, ∀ n,
    orbitValue (id : ℝ → ℝ) Real.nnabs 1 (n + 1) ≤
      (1 - T n) * orbitValue id Real.nnabs 1 n + C * T n ^ 2 := by
  rintro ⟨T, hT, hdrift⟩
  have hzero := tendsto_zero_of_drift (fun n => (Real.nnabs (id^[n] 1)).property) hT hdrift
  have hone : Tendsto (orbitValue (id : ℝ → ℝ) Real.nnabs 1) atTop (𝓝 1) := by
    rw [show orbitValue (id : ℝ → ℝ) Real.nnabs 1 = fun _ => 1 from funext identity_orbitValue]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hone hzero)

/-- **Sanity: a strict contraction.** On `ℝ`, `F y = y / 2` with `V = |·|` is a Lyapunov function
at `0` with `V (F y) ≤ (1/2) V y`. So the port applies, `V` goes to `0` along every orbit, and
every orbit converges to `0`. Along the orbit of `1` the value moves from `1` to `1/2`. -/
theorem halving_sanity :
    DiscreteLyapunov (fun y : ℝ => y / 2) 0 Real.nnabs ∧
      (∀ z : ℝ, Real.nnabs (z / 2) ≤ (1 / 2 : ℝ≥0) * Real.nnabs z) ∧
      orbitValue (fun y : ℝ => y / 2) Real.nnabs 1 0 = 1 ∧
      orbitValue (fun y : ℝ => y / 2) Real.nnabs 1 1 = 1 / 2 ∧
      Tendsto (orbitValue (fun y : ℝ => y / 2) Real.nnabs 1) atTop (𝓝 0) ∧
      Tendsto (fun n => (fun y : ℝ => y / 2)^[n] 1) atTop (𝓝 0) := by
  have hhalf : ∀ z : ℝ, Real.nnabs (z / 2) = (1 / 2 : ℝ≥0) * Real.nnabs z := fun z =>
    NNReal.eq (by simp; ring)
  have hlyap : DiscreteLyapunov (fun y : ℝ => y / 2) 0 Real.nnabs :=
    ⟨OrderIso.refl _, OrderIso.refl _, fun y => (nnDist_zero_real y).le,
      fun y => (nnDist_zero_real y).ge, fun z => by
        rw [hhalf]
        exact mul_le_of_le_one_left zero_le (by norm_num)⟩
  have hlam : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hdec : ∀ z : ℝ, Real.nnabs (z / 2) ≤ (1 / 2 : ℝ≥0) * Real.nnabs z := fun z => (hhalf z).le
  refine ⟨hlyap, hdec, by simp [orbitValue], by norm_num [orbitValue],
    orbitValue_tendsto_zero_of_contracting hlam hdec 1,
    tendsto_orbit_of_contracting_lyapunov hlyap hlam hdec 1⟩

/-- Two steps of the plane map reach the origin: `F (F p) = 0`, so `Fⁿ⁺² p = 0`. -/
theorem exampleMap_iterate_add_two (p : ℝ × ℝ) (n : ℕ) : exampleMap^[n + 2] p = 0 := by
  have hfix : exampleMap 0 = 0 := by simp [exampleMap]
  have htwo : exampleMap^[2] p = 0 := by simp [exampleMap]
  rw [Function.iterate_add_apply, htwo, Function.iterate_fixed hfix]

/-- `exampleV` vanishes at the origin. -/
theorem exampleV_zero : exampleV 0 = 0 := by simp [exampleV]

/-- **The plane example meets the port's hypotheses orbit by orbit.** For `F (x, y) = (0, 2x)` and
`V = max |y| (2|x|)`, the values along the orbit of `p` satisfy the port's drift with harmonic
steps `1 / (n + 1)` and `C = V p`. At `n = 0` the drift reads `V (F p) ≤ C`; from `n = 1` on the
left side is `0`. -/
theorem example_drift (p : ℝ × ℝ) : ∃ C ≥ 0, ∀ n,
    orbitValue exampleMap exampleV p (n + 1) ≤
      (1 - 1 / ((n : ℝ) + 1)) * orbitValue exampleMap exampleV p n +
        C * (1 / ((n : ℝ) + 1)) ^ 2 := by
  obtain ⟨_, _, _, _, hdec⟩ := example_lyapunov
  refine ⟨exampleV p, (exampleV p).property, fun n => ?_⟩
  cases n with
  | zero =>
    have h0 := orbitValue_succ_le hdec p 0
    simp only [orbitValue, Function.iterate_zero_apply, Nat.cast_zero, zero_add, div_one,
      sub_self, zero_mul, one_pow, mul_one] at h0 ⊢
    exact h0
  | succ m =>
    have hzero : orbitValue exampleMap exampleV p (m + 1 + 1) = 0 := by
      rw [orbitValue, exampleMap_iterate_add_two, exampleV_zero, NNReal.coe_zero]
    have hT : 1 / ((((m + 1 : ℕ)) : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by push_cast; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
        (by positivity)
    have hV : 0 ≤ orbitValue exampleMap exampleV p (m + 1) := (exampleV _).property
    have hC : (0 : ℝ) ≤ exampleV p := (exampleV p).property
    rw [hzero]
    have hfirst : 0 ≤ (1 - 1 / ((((m + 1 : ℕ)) : ℝ) + 1)) *
        orbitValue exampleMap exampleV p (m + 1) := mul_nonneg (sub_nonneg.2 hT) hV
    have hsecond : 0 ≤ (exampleV p : ℝ) * (1 / ((((m + 1 : ℕ)) : ℝ) + 1)) ^ 2 :=
      mul_nonneg hC (sq_nonneg _)
    linarith

/-- **The port's conclusion for the plane example:** `V (Fⁿ p) → 0` for every `p`. -/
theorem example_orbitValue_tendsto_zero (p : ℝ × ℝ) :
    Tendsto (orbitValue exampleMap exampleV p) atTop (𝓝 0) :=
  tendsto_zero_of_drift (fun _ => (exampleV _).property) harmonic_robbinsMonro (example_drift p)

/-- **The plane example is non-degenerate.** From `p = (1, 0)` the values of `V` along the orbit
are `2, 2, 0`, so they are not constant. -/
theorem example_orbitValue_values :
    orbitValue exampleMap exampleV (1, 0) 0 = 2 ∧ orbitValue exampleMap exampleV (1, 0) 1 = 2 ∧
      orbitValue exampleMap exampleV (1, 0) 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [orbitValue, exampleV]
  · simp [orbitValue, exampleV, exampleMap]
  · rw [orbitValue, show (2 : ℕ) = 0 + 2 from rfl, exampleMap_iterate_add_two, exampleV_zero,
      NNReal.coe_zero]

/-- **The plane example is not a strict contraction.** No `λ < 1` gives `V (F p) ≤ λ V p` for all
`p`, since `V (F (1, 0)) = V (1, 0) = 2`. So `orbitValue_tendsto_zero_of_contracting` does not
apply, and `example_drift` uses a constant `C` that depends on the orbit. -/
theorem example_not_contracting :
    ¬ ∃ lam : ℝ≥0, lam < 1 ∧ ∀ p, exampleV (exampleMap p) ≤ lam * exampleV p := by
  rintro ⟨lam, hlam, hdec⟩
  have h1 := hdec (1, 0)
  have hF : exampleV (exampleMap (1, 0)) = 2 := by simp [exampleV, exampleMap]
  have hV : exampleV (1, 0) = 2 := by simp [exampleV]
  rw [hF, hV] at h1
  have h2 : (2 : ℝ≥0) * 1 ≤ 2 * lam := by rw [mul_one, mul_comm]; exact h1
  exact absurd (le_of_mul_le_mul_left h2 (by norm_num)) (not_le.2 hlam)

/-- A fair coin: the probability measure on `Bool` with mass `1/2` on each outcome. -/
noncomputable def coinMeasure : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

/-- The fair coin is a probability measure: its masses `1/2` and `1/2` add up to `1`. -/
instance coinMeasure_isProbability : IsProbabilityMeasure coinMeasure :=
  ⟨by simp [coinMeasure, ENNReal.inv_two_add_inv_two]⟩

/-- The filtration on `Bool` that reveals the coin from time `0` on. -/
def revealedFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  Filtration.const ℕ _ le_rfl

/-- A random state on the coin space. On heads it is `1 / (n + 1)`, on tails it stays at `2`. -/
noncomputable def coinProcess (n : ℕ) (ω : Bool) : ℝ := if ω then 1 / ((n : ℝ) + 1) else 2

/-- Each outcome of the fair coin has positive probability. -/
theorem coinMeasure_singleton_ne_zero (b : Bool) : coinMeasure {b} ≠ 0 := by
  cases b <;> simp [coinMeasure]

/-- `|coinProcess|` does not increase in time on either outcome. -/
theorem coinProcess_abs_succ_le (n : ℕ) (ω : Bool) :
    (Real.nnabs (coinProcess (n + 1) ω) : ℝ) ≤ Real.nnabs (coinProcess n ω) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  cases ω with
  | false => simp [coinProcess]
  | true =>
    simp only [coinProcess, ite_true, Real.coe_nnabs]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    push_cast
    exact one_div_le_one_div_of_le hn (by linarith)

/-- **Sanity: a random instance of the stochastic Lyapunov condition.** On a fair coin with the
outcome revealed at time `0`, the state `coinProcess` and `V = |·|` meet `StochasticLyapunov`.
Both outcomes have positive probability, the two paths differ, and the heads path is not
constant. So the hypotheses are not vacuous, and the conclusion of
`stochasticLyapunovConvergence_holds` applies. The filtration reveals everything at time `0`, so
the conditional expectation here is the state itself; a process with fresh randomness at every
step is not given. -/
theorem coin_sanity :
    StochasticLyapunov coinMeasure revealedFiltration coinProcess Real.nnabs ∧
      coinMeasure {true} ≠ 0 ∧ coinMeasure {false} ≠ 0 ∧
      coinProcess 0 true ≠ coinProcess 1 true ∧ coinProcess 1 true ≠ coinProcess 1 false ∧
      ∀ᵐ ω ∂coinMeasure, ∃ c,
        Tendsto (fun n => (Real.nnabs (coinProcess n ω) : ℝ)) atTop (𝓝 c) := by
  have hsm : ∀ n, StronglyMeasurable[revealedFiltration n]
      (fun ω => (Real.nnabs (coinProcess n ω) : ℝ)) :=
    fun n => by
      have h : StronglyMeasurable fun ω => (Real.nnabs (coinProcess n ω) : ℝ) :=
        (measurable_of_countable _).stronglyMeasurable
      exact h
  have hint : ∀ n, Integrable (fun ω => (Real.nnabs (coinProcess n ω) : ℝ)) coinMeasure :=
    fun n => Integrable.of_finite
  have hcond : ∀ n, coinMeasure[fun ω => (Real.nnabs (coinProcess (n + 1) ω) : ℝ) |
      revealedFiltration n] ≤ᵐ[coinMeasure] fun ω => (Real.nnabs (coinProcess n ω) : ℝ) := by
    intro n
    rw [condExp_of_stronglyMeasurable (revealedFiltration.le n) (hsm (n + 1)) (hint (n + 1))]
    exact Eventually.of_forall fun ω => coinProcess_abs_succ_le n ω
  have hlyap : StochasticLyapunov coinMeasure revealedFiltration coinProcess Real.nnabs :=
    ⟨hsm, hint, hcond⟩
  refine ⟨hlyap, coinMeasure_singleton_ne_zero true, coinMeasure_singleton_ne_zero false,
    by norm_num [coinProcess], by norm_num [coinProcess],
    stochasticLyapunovConvergence_holds Bool ℝ coinMeasure inferInstance _ _ _ hlyap⟩

end LeanInterp.Bridges.CategoricalLyapunovRobbinsSiegmund
