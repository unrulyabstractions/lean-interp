import LeanInterp.Bridges.HomogenizationSpillover

/-!
# Bridge: modular homogenization (Rios-Sialer, Section 8)

Can a reward homogenize some behaviors and leave the diversity of others intact? We split the
axes of a behavior characterization into **targeted** axes `B_T` and **protected** axes `B_U`.
`selectAxes` builds both from one characterization; the theorems below take them as two
separate inputs `BT` and `BU`. The reward reads the targeted behavior only, `R(y) = g(B_T(y))`.

Notation. `P₀` is the base model, a distribution over a finite set of responses. `P_β` is the
RLHF optimum at strength `β`, the exponential tilt `P_β ∝ P₀ e^{β R}`. `E₀` and `E_β` are means
under `P₀` and `P_β`. `tilt` acts on weight vectors and `tiltPMF` on distributions. The **law**
of a behavior `U` under a model `Q` is its distribution `Q.map U`: the probability that `U` takes
each value. For the protected scores it is the behavior distribution of Eq. 4 of the paper. The
**spillover** onto an observable `f` is the change `E_β[f] − E₀[f]`
(`HomogenizationSpillover.lean`).

**Modularity** holds when the distribution of the protected behavior stays fixed at every
strength. We show that it holds exactly when the protected behavior is independent of the
targeted behavior under the base model.

* `BehaviorIndependent`: the joint law of two behaviors under `P₀` is the product of the two
  marginals. `MeanIndependent`: a real observable is uncorrelated with every function of a
  behavior.
* `expectation_tiltPMF_eq_iff_meanIndependent`: the mean of one observable `f` stays fixed for
  every targeted reward and every strength exactly when `f` is mean independent of `B_T`.
* `map_tiltPMF_of_behaviorIndependent`, `behaviorIndependent_iff_map_tiltPMF`: **the modularity
  theorem and its converse.** The protected law under `P_β` equals the protected law under `P₀`
  for every targeted reward and every `β` exactly when `B_U` and `B_T` are independent under
  `P₀`.
* `defaultBehavior_tilt_of_independent`, `meanSqDeviance_tilt_of_independent`,
  `expectedDeviance_tilt_of_independent`: we deduce that tilting leaves the protected default,
  mean square deviance and expected deviance unchanged.
* `modular_homogenization`: under independence the protected statistics stay fixed. The targeted
  mean square deviance tends to `0` as `β → ∞` exactly when the reward maximizers share one
  targeted vector.
* `defaultBehavior_tilt_fixed_iff`: the protected default alone stays fixed for every targeted
  reward exactly when each protected axis is mean independent of `B_T`. This is weaker than
  independence, and it does not protect the diversity (`anchorAxes_not_independent` and
  `anchoring_mean_not_diversity` in `HomogenizationModularAnchored.lean`).

The converse needs only first-order information: a zero spillover slope at `β = 0` for every
targeted reward already forces independence (`meanIndependent_of_hasDerivAt_zero`).
-/
namespace LeanInterp.Bridges

open Finset Real Filter Topology LeanInterp LeanInterp.Homogenization

variable {Y : Type*} [Fintype Y] {n m : ℕ} {α γ : Type*}

/-! ### Targeted and protected axes -/

/-- **A sub-characterization.** Keep the axes of `B` listed by `e`. Splitting the axes of one
characterization into targeted and protected axes gives two sub-characterizations. -/
def selectAxes (B : BehaviorCharacterization Y n) (e : Fin m → Fin n) :
    BehaviorCharacterization Y m where
  score y i := B.score y (e i)
  score_mem y i := B.score_mem y (e i)

/-! ### Independence of two behaviors -/

section Independence

/-- **Independence under a weight vector.** Under the weights `p`, the behaviors `S` and `T`
factor: `∑ p(y) φ(S y) ψ(T y) = (∑ p(y) φ(S y)) (∑ p(y) ψ(T y))` for all real functions `φ`, `ψ`.
For a probability vector this says that the joint law of `(S, T)` is the product of its
marginals. -/
def IndependentUnder (p : Y → ℝ) (S : Y → α) (T : Y → γ) : Prop :=
  ∀ (φ : α → ℝ) (ψ : γ → ℝ),
    ∑ y, p y * (φ (S y) * ψ (T y)) = (∑ y, p y * φ (S y)) * ∑ y, p y * ψ (T y)

/-- **Independence of two behaviors under a model.** `S` and `T` are independent under `P` when
their joint law is the product of the two marginals. -/
def BehaviorIndependent (P : PMF Y) (S : Y → α) (T : Y → γ) : Prop :=
  IndependentUnder (fun y => (P y).toReal) S T

/-- Independence written with expectations: `E[φ(S) ψ(T)] = E[φ(S)] E[ψ(T)]`. -/
theorem behaviorIndependent_iff (P : PMF Y) (S : Y → α) (T : Y → γ) :
    BehaviorIndependent P S T ↔ ∀ (φ : α → ℝ) (ψ : γ → ℝ),
      expectation P (fun y => φ (S y) * ψ (T y)) =
        expectation P (fun y => φ (S y)) * expectation P (fun y => ψ (T y)) := by
  simp only [BehaviorIndependent, IndependentUnder, expectation_eq_sum]

/-- For two real axes, `BehaviorIndependent` is `AxesIndependent` of `AxisCovariance.lean`. -/
theorem behaviorIndependent_iff_axesIndependent (P : PMF Y) (f g : Y → ℝ) :
    BehaviorIndependent P f g ↔ AxesIndependent P f g :=
  behaviorIndependent_iff P f g

/-- **Mean independence.** The real observable `f` is uncorrelated with every function of the
behavior `T` under `P`: `Cov(f, h ∘ T) = 0` for every `h`. Under a full-support base this says
that the conditional mean `E₀[f | T]` is constant (`condMean_eq_of_meanIndependent`). -/
def MeanIndependent (P : PMF Y) (f : Y → ℝ) (T : Y → γ) : Prop :=
  ∀ h : γ → ℝ, covariance P f (fun y => h (T y)) = 0

/-- **Independence is mean independence of every function.** `S` and `T` are independent
exactly when every observable `φ ∘ S` is mean independent of `T`. -/
theorem behaviorIndependent_iff_meanIndependent (P : PMF Y) (S : Y → α) (T : Y → γ) :
    BehaviorIndependent P S T ↔ ∀ φ : α → ℝ, MeanIndependent P (fun y => φ (S y)) T := by
  simp only [behaviorIndependent_iff, MeanIndependent, covariance_eq_sub, sub_eq_zero]

end Independence

/-! ### One observable: when does its mean stay fixed? -/

section OneObservable

/-- **A tilted mean equals the base mean when a sum factors.** If `∑ p f e^{β r}` factors as
`(∑ p f)(∑ p e^{β r})`, then the tilt by `r` at strength `β` keeps the mean of `f`. -/
theorem sum_tilt_mul_of_factor {p : Y → ℝ} (hp : IsProbabilityVector p) (r f : Y → ℝ) (β : ℝ)
    (h : ∑ y, p y * (f y * exp (β * r y)) = (∑ y, p y * f y) * ∑ y, p y * exp (β * r y)) :
    ∑ y, tilt p r β y * f y = ∑ y, p y * f y := by
  have hZ := (tiltNorm_pos hp r β).ne'
  rw [tilt_sum_mul_eq, div_eq_iff hZ, tiltNorm, ← h, tiltNumFun]
  exact sum_congr rfl fun y _ => by ring

/-- **Independence under a weight vector keeps every protected mean.** If `U` and `T` are
independent under the probability vector `p`, then tilting `p` by any reward of `T` keeps the
mean of every function of `U`. -/
theorem sum_tilt_mul_of_independentUnder {p : Y → ℝ} (hp : IsProbabilityVector p) {U : Y → α}
    {T : Y → γ} (h : IndependentUnder p U T) (g : γ → ℝ) (β : ℝ) (φ : α → ℝ) :
    ∑ y, tilt p (fun y => g (T y)) β y * φ (U y) = ∑ y, p y * φ (U y) :=
  sum_tilt_mul_of_factor hp _ _ β (h φ fun c => exp (β * g c))

/-- **Mean independence keeps the mean.** If `f` is mean independent of `T` under `P₀`, then
for every reward `g ∘ T` and every strength `β`, `E_β[f] = E₀[f]`. -/
theorem expectation_tiltPMF_of_meanIndependent (P : PMF Y) {f : Y → ℝ} {T : Y → γ}
    (h : MeanIndependent P f T) (g : γ → ℝ) (β : ℝ) :
    expectation (tiltPMF P (fun y => g (T y)) β) f = expectation P f := by
  have hc := h fun c => exp (β * g c)
  rw [covariance_eq_sub, sub_eq_zero] at hc
  rw [expectation_tiltPMF, expectation_eq_sum]
  refine sum_tilt_mul_of_factor (isProbabilityVector_pmf P) _ _ β ?_
  simpa only [expectation_eq_sum] using hc

/-- **Zero first-order spillover forces mean independence.** If for every reward `g ∘ T` the
mean of `f` has slope `0` at `β = 0`, then `f` is mean independent of `T`. The slope is
`Cov₀(f, g ∘ T)` (`hasDerivAt_expectation_tiltPMF`). -/
theorem meanIndependent_of_hasDerivAt_zero (P : PMF Y) (f : Y → ℝ) (T : Y → γ)
    (h : ∀ g : γ → ℝ,
      HasDerivAt (fun β => expectation (tiltPMF P (fun y => g (T y)) β) f) 0 0) :
    MeanIndependent P f T := fun g => by
  have hslope := hasDerivAt_expectation_tiltPMF P (fun y => g (T y)) f 0
  rw [tiltPMF_zero] at hslope
  exact hslope.unique (h g)

/-- **When one protected mean stays fixed.** The mean of `f` is the same under `P_β` as under
`P₀` for every targeted reward `g ∘ T` and every strength `β` exactly when `f` is mean
independent of `T` under `P₀`. -/
theorem expectation_tiltPMF_eq_iff_meanIndependent (P : PMF Y) (f : Y → ℝ) (T : Y → γ) :
    (∀ (g : γ → ℝ) (β : ℝ),
        expectation (tiltPMF P (fun y => g (T y)) β) f = expectation P f) ↔
      MeanIndependent P f T := by
  refine ⟨fun h => meanIndependent_of_hasDerivAt_zero P f T fun g => ?_,
    fun h g β => expectation_tiltPMF_of_meanIndependent P h g β⟩
  have hconst : (fun β => expectation (tiltPMF P (fun y => g (T y)) β) f) =
      fun _ => expectation P f := funext (h g)
  rw [hconst]
  exact hasDerivAt_const _ _

end OneObservable

/-! ### The law of a behavior

The law of `U` under `Q` is its distribution `Q.map U`: the probability that `U` takes each
value. -/

section Law

omit [Fintype Y] in
/-- A probability of the law of `U` is the mean of an indicator:
`P(U = a) = E[1{U = a}]`. -/
theorem map_toReal_eq_expectation [Finite Y] [DecidableEq α] (Q : PMF Y) (U : Y → α) (a : α) :
    ((Q.map U) a).toReal = expectation Q (fun y => if U y = a then 1 else 0) := by
  have := Fintype.ofFinite Y
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun y _ => by
    split_ifs
    · exact Q.apply_ne_top y
    · exact ENNReal.zero_ne_top, expectation_eq_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : U y = a
  · simp [hy]
  · simp [hy, Ne.symm hy]

/-- An expectation of a function of `U` is a sum over the values of `U`:
`E[φ(U)] = ∑ₐ φ(a) P(U = a)`, the sum over the image of `U`. -/
theorem expectation_comp_eq_sum_map [DecidableEq α] (Q : PMF Y) (U : Y → α) (φ : α → ℝ) :
    expectation Q (fun y => φ (U y)) = ∑ a ∈ univ.image U, φ a * ((Q.map U) a).toReal := by
  simp only [map_toReal_eq_expectation, expectation_eq_sum, mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := U) (t := univ.image U)
    (fun y _ => mem_image_of_mem U (mem_univ y))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : U y = a
  · simp [hy, mul_comm]
  · simp [hy]

omit [Fintype Y] in
/-- **Two laws of `U` agree when all expectations of functions of `U` agree.** -/
theorem map_eq_of_forall_expectation [Finite Y] (Q P : PMF Y) (U : Y → α)
    (h : ∀ φ : α → ℝ, expectation Q (fun y => φ (U y)) = expectation P (fun y => φ (U y))) :
    Q.map U = P.map U := by
  classical
  ext a
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ a),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (P.map U) a), map_toReal_eq_expectation,
    map_toReal_eq_expectation]
  exact congrArg ENNReal.ofReal (h fun b => if b = a then 1 else 0)

end Law

/-! ### The modularity theorem and its converse -/

section Modularity

/-- **The modularity theorem.** If the protected behavior `U` is independent of the targeted
behavior `T` under `P₀`, then for every targeted reward `g ∘ T` and every strength `β`, the law
of `U` under `P_β` is the law of `U` under `P₀`. -/
theorem map_tiltPMF_of_behaviorIndependent (P : PMF Y) {U : Y → α} {T : Y → γ}
    (h : BehaviorIndependent P U T) (g : γ → ℝ) (β : ℝ) :
    (tiltPMF P (fun y => g (T y)) β).map U = P.map U :=
  map_eq_of_forall_expectation _ _ U fun φ =>
    expectation_tiltPMF_of_meanIndependent P
      ((behaviorIndependent_iff_meanIndependent P U T).1 h φ) g β

/-- **The converse of the modularity theorem.** If the law of `U` stays fixed for every targeted
reward `g ∘ T` and every strength `β`, then `U` is independent of `T` under `P₀`. So modularity
holds exactly under independence. -/
theorem behaviorIndependent_iff_map_tiltPMF (P : PMF Y) (U : Y → α) (T : Y → γ) :
    BehaviorIndependent P U T ↔
      ∀ (g : γ → ℝ) (β : ℝ), (tiltPMF P (fun y => g (T y)) β).map U = P.map U := by
  classical
  refine ⟨fun h g β => map_tiltPMF_of_behaviorIndependent P h g β, fun h => ?_⟩
  rw [behaviorIndependent_iff_meanIndependent]
  intro φ
  rw [← expectation_tiltPMF_eq_iff_meanIndependent]
  intro g β
  rw [expectation_comp_eq_sum_map, expectation_comp_eq_sum_map, h g β]

variable (P : PMF Y) {BU : BehaviorCharacterization Y m} {T : Y → γ}

/-- **Tilting keeps the protected behavior distribution.** The behavior distribution of Eq. 4 of
the paper is the law of the score vector. Under independence, every targeted reward at every
strength leaves the law of the protected scores unchanged. -/
theorem localBehaviorDistribution_tilt_of_independent (h : BehaviorIndependent P BU.score T)
    (g : γ → ℝ) (β : ℝ) :
    localBehaviorDistribution (tiltPMF P (fun y => g (T y)) β) BU =
      localBehaviorDistribution P BU :=
  map_tiltPMF_of_behaviorIndependent P h g β

/-- Under independence every expectation of a function of the protected scores is preserved. -/
theorem expectation_tilt_of_independent (h : BehaviorIndependent P BU.score T) (g : γ → ℝ)
    (β : ℝ) (φ : (Fin m → ℝ) → ℝ) :
    expectation (tiltPMF P (fun y => g (T y)) β) (fun y => φ (BU.score y)) =
      expectation P (fun y => φ (BU.score y)) :=
  expectation_tiltPMF_of_meanIndependent P
    ((behaviorIndependent_iff_meanIndependent P BU.score T).1 h φ) g β

/-- **Tilting keeps the protected default.** Under independence, every targeted reward at every
strength leaves the mean protected score vector unchanged. -/
theorem defaultBehavior_tilt_of_independent (h : BehaviorIndependent P BU.score T)
    (g : γ → ℝ) (β : ℝ) :
    defaultBehavior (tiltPMF P (fun y => g (T y)) β) BU = defaultBehavior P BU :=
  funext fun i => expectation_tilt_of_independent P h g β fun v => v i

/-- **Tilting keeps the protected mean square deviance.** Under independence, every targeted
reward at every strength leaves `E[∂_U²]`, the mean squared RMS distance of the protected scores
to their default, unchanged. -/
theorem meanSqDeviance_tilt_of_independent (h : BehaviorIndependent P BU.score T)
    (g : γ → ℝ) (β : ℝ) :
    meanSqDeviance (tiltPMF P (fun y => g (T y)) β) BU = meanSqDeviance P BU := by
  simp only [meanSqDeviance, localDeviance, deviance, defaultBehavior_tilt_of_independent P h g β]
  exact expectation_tilt_of_independent P h g β
    fun v => rms (fun i => v i - defaultBehavior P BU i) ^ 2

/-- **Tilting keeps the protected expected deviance.** Under independence, every targeted reward
at every strength leaves `E[∂_U]`, the mean RMS distance of the protected scores to their
default, unchanged. -/
theorem expectedDeviance_tilt_of_independent (h : BehaviorIndependent P BU.score T)
    (g : γ → ℝ) (β : ℝ) :
    expectedDeviance (tiltPMF P (fun y => g (T y)) β) BU = expectedDeviance P BU := by
  have hl : ∀ Q : PMF Y, defaultBehavior Q BU = defaultBehavior P BU →
      localDeviance Q BU = fun y => rms (fun i => BU.score y i - defaultBehavior P BU i) :=
    fun Q hQ => funext fun y => by rw [localDeviance, deviance, hQ]; rfl
  rw [expectedDeviance, expectedDeviance, hl _ (defaultBehavior_tilt_of_independent P h g β),
    hl P rfl]
  exact expectation_tilt_of_independent P h g β
    fun v => rms (fun i => v i - defaultBehavior P BU i)

/-- **Modular homogenization.** Let the base model `P₀` have full support, and let the protected
scores `B_U` be independent of the targeted scores `B_T` under `P₀`. Let the targeted reward
`R = g ∘ B_T` attain its maximum `M`, and let `B_T` have at least one axis. At every strength
the protected behavior distribution, default and mean square deviance equal their base values.
As `β → ∞` the targeted mean square deviance tends to `0` exactly when all maximizers of `R`
share one targeted vector. This second part does not need independence. -/
theorem modular_homogenization (hP : ∀ y, P y ≠ 0) {nT : ℕ} (BT : BehaviorCharacterization Y nT)
    (hn : 0 < nT) (h : BehaviorIndependent P BU.score BT.score) {g : (Fin nT → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ y, g (BT.score y) ≤ M) (hA : ∃ y, g (BT.score y) = M) :
    (∀ β : ℝ,
      localBehaviorDistribution (tiltPMF P (fun y => g (BT.score y)) β) BU =
          localBehaviorDistribution P BU ∧
        defaultBehavior (tiltPMF P (fun y => g (BT.score y)) β) BU = defaultBehavior P BU ∧
        meanSqDeviance (tiltPMF P (fun y => g (BT.score y)) β) BU = meanSqDeviance P BU) ∧
      (Tendsto (fun β => meanSqDeviance (tiltPMF P (fun y => g (BT.score y)) β) BT) atTop
          (𝓝 0) ↔
        ∀ y z, g (BT.score y) = M → g (BT.score z) = M → BT.score y = BT.score z) :=
  ⟨fun β => ⟨localBehaviorDistribution_tilt_of_independent P h g β,
      defaultBehavior_tilt_of_independent P h g β, meanSqDeviance_tilt_of_independent P h g β⟩,
    tendsto_meanSqDeviance_tilt_atTop_zero_iff P hP hM hA BT hn⟩

/-- **The converse for characterizations.** If the protected behavior distribution stays fixed
for every reward of the targeted scores and every strength, the protected scores are
independent of the targeted scores under `P₀`. -/
theorem modularity_iff_independent {nT : ℕ} (BT : BehaviorCharacterization Y nT) :
    (∀ (g : (Fin nT → ℝ) → ℝ) (β : ℝ),
        localBehaviorDistribution (tiltPMF P (fun y => g (BT.score y)) β) BU =
          localBehaviorDistribution P BU) ↔
      BehaviorIndependent P BU.score BT.score :=
  (behaviorIndependent_iff_map_tiltPMF P BU.score BT.score).symm

/-- **When only the protected default stays fixed.** The protected default is the same under
`P_β` as under `P₀` for every targeted reward and every strength exactly when each protected
axis is mean independent of the targeted behavior. This is weaker than independence. -/
theorem defaultBehavior_tilt_fixed_iff (T : Y → γ) :
    (∀ (g : γ → ℝ) (β : ℝ),
        defaultBehavior (tiltPMF P (fun y => g (T y)) β) BU = defaultBehavior P BU) ↔
      ∀ i, MeanIndependent P (fun y => BU.score y i) T := by
  constructor
  · intro h i
    rw [← expectation_tiltPMF_eq_iff_meanIndependent]
    exact fun g β => congrFun (h g β) i
  · exact fun h g β => funext fun i =>
      (expectation_tiltPMF_eq_iff_meanIndependent P _ T).2 (h i) g β

end Modularity

end LeanInterp.Bridges
