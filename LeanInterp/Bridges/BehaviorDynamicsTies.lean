import LeanInterp.BehaviorDynamics.XenoTies
import LeanInterp.Bridges.BehaviorDynamicsLyapunov
import LeanInterp.Bridges.CategoricalLyapunovMDP
import LeanInterp.Bridges.HomogenizationOvershootLimit

/-!
# Bridge: Theorem 4 when several responses tie for the maximum reward

Xenoreproduction retrains a model on its own samples, reweighted by a reward `r`. One round is
the tilt `q ↦ q · exp(t r) / Z` (`BehaviorDynamics/Xeno.lean`, Theorem 4 of the
behavior-dynamics program). Let `m` be the maximum reward, `S = {y | r y = m}` the argmax set and
`V(q) = 1 - q(S)` the mass off `S`. For a unique maximizer the equilibrium is a point mass, and
`Bridges/BehaviorDynamicsLyapunov.lean` proves it stable. Here `S` may have several elements.
The equilibria then form the set `E_S` of distributions that put no mass outside `S`.

We work on `Simplex Y`, the probability vectors on `Y` with the `ℓ¹` metric. A point `q` of it
has the vector `q.val.ofLp : Y → ℝ`. A start has **full support** when `∀ y, 0 < q₀ y`.

* `tendsto_xeno`, `tendsto_l1_xeno`, `tendsto_iterate_tiltMap`: **the limit.** For a start `q₀`
  with full support and `t > 0`, the iterates converge to `q₀` conditioned on `S`
  (`argmaxCond`), pointwise and in `ℓ¹`. The limit depends on `q₀`: inside `S` the iteration
  keeps the proportions of `q₀` (`xeno_argmax_conditional`).
* `tilt_argmaxCond`: the limit is a fixed point of the tilt.
* `argmaxFace`, `infDist_argmaxFace`: the set `E_S` in the simplex, and the `ℓ¹` distance to it,
  which is `2 V(q)`.
* `tiltMap_eq_self_of_mem`, `infDist_iterate_le`, `argmaxFace_eps_delta_stable`,
  `tendsto_infDist_argmaxFace_iff`: **the set `E_S` is stable and attracting.** It is made of
  fixed points. The distance to it never grows, so it is `ε`-`δ` stable with `δ = ε`. The
  distance tends to `0` exactly for the starts that put mass on `S`.
* `contractsToward_of_mem`, `discreteLyapunov_of_mem`, `discreteStable_of_mem`,
  `isStable_of_mem`: **each point of `E_S` is stable** in the sense of Ames, Moeller and Tabuada
  (arXiv 2502.15276, `CategoricalLyapunov/Discrete.lean`). The tilt map never moves a start
  farther from a point of `E_S`, so the distance to the point is a Lyapunov function.
* `not_attractive_of_mem`: **no point of `E_S` is asymptotically stable when `S` has at least
  two elements.** Every neighbourhood of a point of `E_S` holds another point of `E_S`, and that
  point is a fixed point.
* `xeno_ties_sanity`, `xeno_ties_counterexample`: rewards `(1, 1, 0)`. From `(1/2, 1/4, 1/4)` the
  iterates tend to `(2/3, 1/3, 0)`. Starts `(1/2, 1/2 - s, s)` close to `(1/2, 1/2, 0)` tend to
  limits other than `(1/2, 1/2, 0)`.

We state set stability in the `ε`-`δ` form on metric neighbourhoods of `E_S`. Wang's functorial
dynamics (`FunctorialDynamics/Lyapunov.lean`) defines stability through neighbourhood filters of
an invariant subsystem. `Bridges/FunctorialDynamicsLyapunov.lean` builds that filter for a point.
We do not build it for the set `E_S`.
-/

namespace LeanInterp.Bridges

open Finset Real Filter Topology NNReal LeanInterp LeanInterp.BehaviorDynamics
  LeanInterp.CategoricalLyapunov.TypeSetting

/-! ### The limit of the iteration -/

section Limit

variable {Y : Type*} [Fintype Y] {r : Y → ℝ} {m t : ℝ} {q₀ : Y → ℝ}

/-- **The iterates converge to the start conditioned on the maximizers.** Let `q₀` have full
support, `t > 0`, and `m` the maximum reward. Then `q_n(y) → q₀(y) / q₀(S)` for `y ∈ S` and
`q_n(y) → 0` off `S`. The `n`-th round is one tilt at strength `n t` (`xeno_eq_tilt`), and the
tilt concentrates on `S` as the strength grows (`tendsto_tilt_atTop`). -/
theorem tendsto_xeno (hpos : ∀ y, 0 < q₀ y) (h : IsProbabilityVector q₀) (ht : 0 < t)
    (hm : ∀ y, r y ≤ m) (hA : ∃ y, r y = m) (y : Y) :
    Tendsto (fun n => xeno r t q₀ n y) atTop (𝓝 (argmaxCond q₀ r m y)) := by
  have hlim := (tendsto_tilt_atTop hpos hm hA y).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const ht)
  refine hlim.congr fun n => ?_
  simp only [Function.comp_apply, xeno_eq_tilt h]

/-- **The convergence holds in `ℓ¹`.** -/
theorem tendsto_l1_xeno (hpos : ∀ y, 0 < q₀ y) (h : IsProbabilityVector q₀) (ht : 0 < t)
    (hm : ∀ y, r y ≤ m) (hA : ∃ y, r y = m) :
    Tendsto (fun n => l1 (xeno r t q₀ n) (argmaxCond q₀ r m)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ y, |xeno r t q₀ n y - argmaxCond q₀ r m y|) atTop
      (𝓝 (∑ y, |argmaxCond q₀ r m y - argmaxCond q₀ r m y|)) :=
    tendsto_finsetSum _ fun y _ => ((tendsto_xeno hpos h ht hm hA y).sub tendsto_const_nhds).abs
  simpa only [l1, sub_self, abs_zero, sum_const_zero] using hsum

/-- The limit is a probability vector. -/
theorem argmaxCond_isProbabilityVector (hpos : ∀ y, 0 < q₀ y) (hA : ∃ y, r y = m) :
    IsProbabilityVector (argmaxCond q₀ r m) :=
  ⟨argmaxCond_nonneg hpos hA, sum_argmaxCond hpos hA⟩

/-- The limit lies on the face `E_S`. -/
theorem argmaxCond_supportedOnArgmax : SupportedOnArgmax r m (argmaxCond q₀ r m) :=
  fun _ hy => argmaxCond_eq_zero hy

/-- **The limit is a fixed point of the tilt**, at every strength. -/
theorem tilt_argmaxCond (hpos : ∀ y, 0 < q₀ y) (hA : ∃ y, r y = m) (t : ℝ) :
    tilt (argmaxCond q₀ r m) r t = argmaxCond q₀ r m :=
  tilt_eq_self_of_supportedOnArgmax (argmaxCond_isProbabilityVector hpos hA)
    argmaxCond_supportedOnArgmax t

end Limit

/-! ### The face `E_S` in the simplex -/

section Face

variable {Y : Type} [Fintype Y] {r : Y → ℝ} {m t : ℝ}

/-- A probability vector as a point of the simplex. -/
def toSimplex {p : Y → ℝ} (hp : IsProbabilityVector p) : Simplex Y :=
  ⟨WithLp.toLp 1 p, by simpa only [WithLp.ofLp_toLp] using hp⟩

/-- **The face `E_S`**: the distributions supported on the level set `S = {y | r y = m}`. -/
def argmaxFace (r : Y → ℝ) (m : ℝ) : Set (Simplex Y) :=
  {q | SupportedOnArgmax r m q.val.ofLp}

/-- The distance of the simplex is the `ℓ¹` distance of the vectors. -/
theorem dist_simplex (q p : Simplex Y) : dist q p = l1 q.val.ofLp p.val.ofLp := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  simp only [l1, Real.dist_eq]

/-- `n` applications of the tilt map are the `n`-th round of xenoreproduction. -/
theorem iterate_tiltMap (q : Simplex Y) (n : ℕ) :
    ((tiltMap r t)^[n] q).val.ofLp = xeno r t q.val.ofLp n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change Bridges.tilt ((tiltMap r t)^[n] q).val.ofLp r t = _
    rw [ih]
    rfl

/-- **`E_S` is made of fixed points.** -/
theorem tiltMap_eq_self_of_mem {q : Simplex Y} (hq : q ∈ argmaxFace r m) :
    tiltMap r t q = q :=
  Subtype.ext (WithLp.ofLp_injective 1
    (tilt_eq_self_of_supportedOnArgmax q.property hq t))

/-- **`E_S` is invariant** under the tilt map. -/
theorem tiltMap_mapsTo_argmaxFace : Set.MapsTo (tiltMap r t) (argmaxFace r m) (argmaxFace r m) :=
  fun _ hq => (tiltMap_eq_self_of_mem hq).symm ▸ hq

/-- **`V` vanishes exactly on `E_S`.** -/
theorem lyapunov_eq_zero_iff_mem (q : Simplex Y) :
    lyapunov r m q.val.ofLp = 0 ↔ q ∈ argmaxFace r m :=
  lyapunov_eq_zero_iff q.property

/-- The point mass on a response of `S` lies on `E_S`, so `E_S` is nonempty. -/
theorem pointMass_mem_argmaxFace [DecidableEq Y] {a : Y} (ha : r a = m) :
    pointMass a ∈ argmaxFace r m :=
  fun y hy => by
    have hya : y ≠ a := fun e => hy (e ▸ ha)
    simp only [pointMass, WithLp.ofLp_toLp, hya, ite_false]

/-- **The `ℓ¹` distance to `E_S` is `2 V(q)`.** -/
theorem infDist_argmaxFace (hA : ∃ a, r a = m) (q : Simplex Y) :
    Metric.infDist q (argmaxFace r m) = 2 * lyapunov r m q.val.ofLp := by
  classical
  obtain ⟨a, ha⟩ := hA
  have hmem : toSimplex (argmaxProjection_isProbabilityVector (a := a) q.property)
      ∈ argmaxFace r m := argmaxProjection_supported ha _
  refine le_antisymm ?_ ((Metric.le_infDist ⟨_, hmem⟩).2 fun p hp => ?_)
  · refine (Metric.infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
    rw [dist_simplex]
    exact l1_witness_eq ha q.property
  · rw [dist_simplex]
    exact two_lyapunov_le_l1 r m q.property p.property hp

end Face

/-! ### Stability and attraction of the set `E_S` -/

section SetStability

variable {Y : Type} [Fintype Y] {r : Y → ℝ} {m t : ℝ}

/-- **The distance to `E_S` never grows** (`t ≥ 0`, `m` the maximum reward, `S` nonempty). -/
theorem infDist_iterate_le (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) (hA : ∃ a, r a = m)
    (q : Simplex Y) (n : ℕ) :
    Metric.infDist ((tiltMap r t)^[n] q) (argmaxFace r m) ≤ Metric.infDist q (argmaxFace r m) := by
  rw [infDist_argmaxFace hA, infDist_argmaxFace hA, iterate_tiltMap]
  have := lyapunov_xeno_antitone q.property ht hm (Nat.zero_le n)
  change lyapunov r m (xeno r t q.val.ofLp n) ≤ lyapunov r m q.val.ofLp at this
  linarith

/-- **`E_S` is `ε`-`δ` stable** (`t ≥ 0`), with `δ = ε`. A start within `ε` of `E_S` stays within
`ε` of it for every number of rounds. -/
theorem argmaxFace_eps_delta_stable (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) (hA : ∃ a, r a = m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (q : Simplex Y) (n : ℕ), Metric.infDist q (argmaxFace r m) < δ →
      Metric.infDist ((tiltMap r t)^[n] q) (argmaxFace r m) < ε :=
  ⟨ε, hε, fun q n hq => (infDist_iterate_le ht hm hA q n).trans_lt hq⟩

/-- **`E_S` attracts exactly the starts with mass on `S`** (`t > 0`). The distance from `q_n` to
`E_S` tends to `0` if and only if `q₀(S) > 0`. -/
theorem tendsto_infDist_argmaxFace_iff (ht : 0 < t) (hm : ∀ y, r y ≤ m) (hA : ∃ a, r a = m)
    (q : Simplex Y) :
    Tendsto (fun n => Metric.infDist ((tiltMap r t)^[n] q) (argmaxFace r m)) atTop (𝓝 0) ↔
      0 < BehaviorDynamics.argmaxMass r m q.val.ofLp := by
  rw [← tendsto_lyapunov_xeno_iff q.property ht hm]
  simp only [infDist_argmaxFace hA, iterate_tiltMap]
  constructor
  · intro h2
    simpa only [← mul_assoc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel₀,
      one_mul, mul_zero] using h2.const_mul (2⁻¹ : ℝ)
  · intro h1
    simpa only [mul_zero] using h1.const_mul (2 : ℝ)

/-- **The simplex limit.** For a start with full support and `t > 0`, the iterates of the tilt
map converge in the simplex to the start conditioned on `S`, a point of `E_S`. -/
theorem tendsto_iterate_tiltMap (ht : 0 < t) (hm : ∀ y, r y ≤ m) (hA : ∃ a, r a = m)
    (q : Simplex Y) (hpos : ∀ y, 0 < q.val.ofLp y) :
    Tendsto (fun n => (tiltMap r t)^[n] q) atTop
        (𝓝 (toSimplex (argmaxCond_isProbabilityVector hpos hA))) ∧
      toSimplex (argmaxCond_isProbabilityVector hpos hA) ∈ argmaxFace r m := by
  refine ⟨tendsto_iff_dist_tendsto_zero.2 ?_, argmaxCond_supportedOnArgmax⟩
  simp only [dist_simplex, iterate_tiltMap]
  exact tendsto_l1_xeno hpos q.property ht hm hA

end SetStability

/-! ### Each point of `E_S` is stable, none is asymptotically stable -/

section PointStability

variable {Y : Type} [Fintype Y] {r : Y → ℝ} {m t : ℝ} {p : Simplex Y}

/-- **The distance to a point of `E_S` never grows** (`t ≥ 0`). -/
theorem dist_iterate_le_of_mem (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) (hp : p ∈ argmaxFace r m)
    (q : Simplex Y) (n : ℕ) : dist ((tiltMap r t)^[n] q) p ≤ dist q p := by
  rw [dist_simplex, dist_simplex, iterate_tiltMap]
  exact l1_xeno_le q.property ht hm hp n

/-- **One round never moves `q` farther from a point `p` of `E_S`.** This is
`CategoricalLyapunovMDP.ContractsToward` with factor `1`. -/
theorem contractsToward_of_mem (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) (hp : p ∈ argmaxFace r m) :
    CategoricalLyapunovMDP.ContractsToward (tiltMap r t) p 1 := fun q => by
  rw [one_mul, ← NNReal.coe_le_coe, coe_nnDist, coe_nnDist]
  exact dist_iterate_le_of_mem ht hm hp q 1

/-- **Each point of `E_S` has a Lyapunov function** in the pointwise sense of Ames, Moeller and
Tabuada (`DiscreteLyapunov`): the distance to the point itself. The lower and upper bounds that
the definition requires are both the identity. -/
theorem discreteLyapunov_of_mem (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) (hp : p ∈ argmaxFace r m) :
    DiscreteLyapunov (tiltMap r t) p (CategoricalLyapunovMDP.distanceLyapunov p) :=
  (contractsToward_of_mem ht hm hp).discreteLyapunov le_rfl

/-- **Each point of `E_S` is stable** in the pointwise sense (`DiscreteStable`): it is a fixed
point, and the distance of every later round to it is bounded by an order isomorphism of the
starting distance. -/
theorem discreteStable_of_mem (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) (hp : p ∈ argmaxFace r m) :
    DiscreteStable (tiltMap r t) p :=
  (contractsToward_of_mem ht hm hp).discreteStable le_rfl

/-- **Each point of `E_S` is stable categorically**: a stable equilibrium of the flow `n ↦ Fⁿ`
of the tilt map, in the metric setting of Ames, Moeller and Tabuada. This is the categorical
form of `discreteStable_of_mem`; `discrete_isStable_iff` proves the two forms agree. -/
theorem isStable_of_mem (ht : 0 ≤ t) (hm : ∀ y, r y ≤ m) (hp : p ∈ argmaxFace r m) :
    (metricSetting ℕ (Simplex Y)).IsStable (discreteFlow (tiltMap r t)) (pt p) :=
  (contractsToward_of_mem ht hm hp).isStable le_rfl

/-- A probability vector cannot put mass `1` on two distinct responses. -/
theorem ne_one_or_ne_one {q : Y → ℝ} (hq : IsProbabilityVector q) {a b : Y} (hab : a ≠ b) :
    q a ≠ 1 ∨ q b ≠ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hpair : ∑ y ∈ {a, b}, q y ≤ ∑ y, q y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hq.1 y
  rw [sum_pair hab, hcon.1, hcon.2, hq.2] at hpair
  norm_num at hpair

/-- The mixture `(1 - s) p + s δ_c` of a vector `p` with the point mass on `c`. -/
noncomputable def mixPointMass [DecidableEq Y] (p : Y → ℝ) (s : ℝ) (c : Y) : Y → ℝ :=
  fun y => (1 - s) * p y + s * if y = c then 1 else 0

omit [Fintype Y] in
/-- The mixture moves `p` off itself at `c` when `p c ≠ 1` and `s ≠ 0`. -/
theorem mixPointMass_ne [DecidableEq Y] {p : Y → ℝ} {s : ℝ} {c : Y} (hs : s ≠ 0) (hc : p c ≠ 1) :
    mixPointMass p s c ≠ p := fun e => by
  have := congrFun e c
  simp only [mixPointMass, ite_true, mul_one] at this
  exact hc (by
    have h2 : s * (1 - p c) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hs
    · linarith)

section Mixture

variable [DecidableEq Y] {q : Y → ℝ} {s : ℝ} {c : Y}

/-- The mixture of a probability vector with a point mass, with weight `s ∈ [0, 1]`, is a
probability vector. -/
theorem mixPointMass_isProbabilityVector (hq : IsProbabilityVector q) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : IsProbabilityVector (mixPointMass q s c) := by
  refine ⟨fun y => add_nonneg (mul_nonneg (by linarith) (hq.1 y))
    (mul_nonneg hs0 (by split_ifs <;> norm_num)), ?_⟩
  simp only [mixPointMass, sum_add_distrib, ← mul_sum, hq.2, sum_ite_eq', mem_univ, ite_true]
  ring

omit [Fintype Y] in
/-- Mixing a vector on `E_S` with the point mass on a response `c ∈ S` stays on `E_S`. -/
theorem mixPointMass_supported (hq : SupportedOnArgmax r m q) (hc : r c = m) :
    SupportedOnArgmax r m (mixPointMass q s c) := fun y hy => by
  have hyc : y ≠ c := fun e => hy (e ▸ hc)
  simp only [mixPointMass, hq y hy, hyc, ite_false]
  ring

/-- The mixture with weight `s ≥ 0` lies within `ℓ¹` distance `2 s` of a probability vector:
it moves the mass `s` away and puts it back at `c`. -/
theorem l1_mixPointMass_le (hq : IsProbabilityVector q) (hs0 : 0 ≤ s) :
    l1 (mixPointMass q s c) q ≤ 2 * s := by
  have hterm : ∀ y, |mixPointMass q s c y - q y| ≤ s * ((if y = c then 1 else 0) + q y) :=
    fun y => by
      have e : mixPointMass q s c y - q y = s * ((if y = c then 1 else 0) - q y) := by
        simp only [mixPointMass]; ring
      rw [e, abs_mul, abs_of_nonneg hs0]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (le_of_eq ?_)) hs0
      rw [abs_of_nonneg (by split_ifs <;> norm_num), abs_of_nonneg (hq.1 y)]
  have hsum := sum_le_sum fun y (_ : y ∈ univ) => hterm y
  rw [← mul_sum, sum_add_distrib, sum_ite_eq', hq.2] at hsum
  simp only [mem_univ, ite_true] at hsum
  rw [l1]
  linarith

end Mixture

/-- **Every point of `E_S` has other points of `E_S` arbitrarily close** when `S` holds two
distinct responses `a` and `b`. We mix `p` with the point mass on a response `c ∈ S` where
`p c ≠ 1`. The weight `s = min (δ/4) (1/2)` keeps the mixture a distribution and within `δ/2` of
`p`. -/
theorem exists_mem_near (hp : p ∈ argmaxFace r m) {a b : Y} (hab : a ≠ b) (ha : r a = m)
    (hb : r b = m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q ∈ argmaxFace r m, dist q p < δ ∧ q ≠ p := by
  classical
  have hpv := p.property
  obtain ⟨c, hcS, hc⟩ : ∃ c, r c = m ∧ p.val.ofLp c ≠ 1 := by
    rcases ne_one_or_ne_one hpv hab with h | h
    exacts [⟨a, ha, h⟩, ⟨b, hb, h⟩]
  set s := min (δ / 4) (1 / 2)
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s ≤ 1 / 2 := min_le_right _ _
  have hsδ : s ≤ δ / 4 := min_le_left _ _
  have hv := mixPointMass_isProbabilityVector (c := c) hpv hs0.le (by linarith)
  have hdist := l1_mixPointMass_le (c := c) hpv hs0.le
  refine ⟨toSimplex hv, mixPointMass_supported hp hcS, ?_,
    fun e => mixPointMass_ne hs0.ne' hc (congrArg (fun q : Simplex Y => q.val.ofLp) e)⟩
  rw [dist_simplex]
  change l1 (mixPointMass p.val.ofLp s c) p.val.ofLp < δ
  linarith

/-- **No point of `E_S` is asymptotically stable when two responses tie** (`|S| ≥ 2`). A point is
asymptotically stable when it is stable and some neighbourhood of it sends every start to it.
No neighbourhood of `p ∈ E_S` does: a nearby point of `E_S` other than `p` is a fixed point, so
its iterates stay away from `p`. Together with `discreteStable_of_mem`, each point of `E_S` is
stable but not asymptotically stable. The statement holds for every strength `t`. -/
theorem not_attractive_of_mem (hp : p ∈ argmaxFace r m) {a b : Y} (hab : a ≠ b)
    (ha : r a = m) (hb : r b = m) :
    ¬ ∃ δ > 0, ∀ q : Simplex Y, dist q p < δ →
      Tendsto (fun n => (tiltMap r t)^[n] q) atTop (𝓝 p) := by
  rintro ⟨δ, hδ, hconv⟩
  obtain ⟨q, hq, hqp, hne⟩ := exists_mem_near hp hab ha hb hδ
  have hfix : (fun n => (tiltMap r t)^[n] q) = fun _ => q :=
    funext fun n => Function.iterate_fixed (tiltMap_eq_self_of_mem hq) n
  have hlim := hconv q hqp
  rw [hfix] at hlim
  exact hne (tendsto_nhds_unique tendsto_const_nhds hlim)

end PointStability

/-! ### Sanity instances -/

section Sanity

/-- **Tied rewards** `(1, 1, 0)`: the first two responses tie for the maximum reward `1`. -/
noncomputable def tiedReward : Fin 3 → ℝ := ![1, 1, 0]

/-- The maximum of `tiedReward` is `1`. -/
theorem tiedReward_le (y : Fin 3) : tiedReward y ≤ 1 := by
  fin_cases y <;> norm_num [tiedReward]

/-- The argmax set of `tiedReward` holds the two distinct responses `0` and `1`. -/
theorem tiedReward_ties : tiedReward 0 = 1 ∧ tiedReward 1 = 1 ∧ (0 : Fin 3) ≠ 1 := by
  norm_num [tiedReward]

/-- Conditioning on the argmax set of `tiedReward` keeps the first two masses, in proportion.
When `q 0 + q 1 = 0` both sides are `0`, since Lean sets `x / 0 = 0`. -/
theorem argmaxCond_tiedReward (q : Fin 3 → ℝ) :
    argmaxCond q tiedReward 1 = ![q 0 / (q 0 + q 1), q 1 / (q 0 + q 1), 0] := by
  have hmass : Bridges.argmaxMass q tiedReward 1 = q 0 + q 1 := by
    simp [Bridges.argmaxMass, tiedReward, Fin.sum_univ_three]
  funext y
  simp only [argmaxCond, hmass]
  fin_cases y <;> simp [tiedReward]

/-- **Sanity check for the limit with ties.** Rewards `(1, 1, 0)` and the start
`q₀ = (1/2, 1/4, 1/4)` meet every hypothesis of `tendsto_xeno`: `q₀` is a probability vector with
full support, the maximum is `1`, and two responses attain it. For every `t > 0` the iterates
tend to `(2/3, 1/3, 0)`, the start conditioned on the two maximizers. -/
theorem xeno_ties_sanity :
    let q₀ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    IsProbabilityVector q₀ ∧ (∀ y, 0 < q₀ y) ∧
      argmaxCond q₀ tiedReward 1 = ![2 / 3, 1 / 3, 0] ∧
      ∀ t > 0, ∀ y, Tendsto (fun n => xeno tiedReward t q₀ n y) atTop
        (𝓝 ((![2 / 3, 1 / 3, 0] : Fin 3 → ℝ) y)) := by
  intro q₀
  have hq : IsProbabilityVector q₀ :=
    ⟨fun y => by fin_cases y <;> norm_num [q₀], by norm_num [q₀, Fin.sum_univ_three]⟩
  have hpos : ∀ y, 0 < q₀ y := fun y => by fin_cases y <;> norm_num [q₀]
  have hlim : argmaxCond q₀ tiedReward 1 = ![2 / 3, 1 / 3, 0] := by
    rw [argmaxCond_tiedReward]
    funext y
    fin_cases y <;> norm_num [q₀]
  refine ⟨hq, hpos, hlim, fun t ht y => ?_⟩
  rw [← hlim]
  exact tendsto_xeno hpos hq ht tiedReward_le ⟨0, tiedReward_ties.1⟩ y

/-- **Nearby starts converge elsewhere** (the concrete case of `not_attractive_of_mem`). With
rewards `(1, 1, 0)`, the point `p = (1/2, 1/2, 0)` lies on the face `E_S`. For `0 < s < 1/2` the
start `q₀ = (1/2, 1/2 - s, s)` has full support and lies at `ℓ¹` distance `2 s` from `p`. The
first coordinate of its iterates tends to `1 / (2 (1 - s))`, which is not `1/2`. So however close
`q₀` is to `p`, its iterates do not tend to `p`. -/
theorem xeno_ties_counterexample {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (ht : 0 < t) :
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    let q₀ : Fin 3 → ℝ := ![1 / 2, 1 / 2 - s, s]
    IsProbabilityVector p ∧ SupportedOnArgmax tiedReward 1 p ∧ IsProbabilityVector q₀ ∧
      (∀ y, 0 < q₀ y) ∧ l1 q₀ p = 2 * s ∧
      Tendsto (fun n => xeno tiedReward t q₀ n 0) atTop (𝓝 (1 / (2 * (1 - s)))) ∧
      1 / (2 * (1 - s)) ≠ p 0 := by
  intro p q₀
  have hp : IsProbabilityVector p :=
    ⟨fun y => by fin_cases y <;> norm_num [p], by norm_num [p, Fin.sum_univ_three]⟩
  have hpS : SupportedOnArgmax tiedReward 1 p := fun y hy => by
    fin_cases y <;> simp_all [p, tiedReward]
  have hq : IsProbabilityVector q₀ :=
    ⟨fun y => by fin_cases y <;> simp [q₀] <;> linarith,
      by simp [q₀, Fin.sum_univ_three]; ring⟩
  have hpos : ∀ y, 0 < q₀ y := fun y => by fin_cases y <;> simp [q₀] <;> linarith
  have hl1 : l1 q₀ p = 2 * s := by
    simp only [l1, Fin.sum_univ_three, q₀, p]
    norm_num
    rw [abs_of_pos hs0]
    ring
  have hlim := tendsto_xeno hpos hq ht tiedReward_le ⟨0, tiedReward_ties.1⟩ 0
  have hval : argmaxCond q₀ tiedReward 1 0 = 1 / (2 * (1 - s)) := by
    rw [argmaxCond_tiedReward]
    simp only [q₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 : ℝ) / 2 + (1 / 2 - s) = 1 - s by ring, div_div]
  rw [hval] at hlim
  refine ⟨hp, hpS, hq, hpos, hl1, hlim, fun e => ?_⟩
  have h1 : (1 : ℝ) - s ≠ 0 := by linarith
  simp only [p, Matrix.cons_val_zero] at e
  field_simp at e
  linarith

end Sanity

end LeanInterp.Bridges
