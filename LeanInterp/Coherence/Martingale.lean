import Mathlib.Probability.Martingale.OptionalStopping
import LeanInterp.BehaviorDynamics.Supermartingale
import LeanInterp.Coherence.Basic

/-!
# Our conditional expectation and martingales against Mathlib's

The behavior-dynamics program (`LeanInterp/BehaviorDynamics/`) builds conditional expectation
and martingales on a finite set of texts without measure theory. At time `t` we know the prefix
of length `t`. Mathlib builds the same objects on measure spaces: a filtration is an increasing
family of σ-algebras, `μ[f | m]` is the conditional expectation, and `Martingale`,
`Supermartingale` are defined almost everywhere. This file proves where the two agree, and gives
a counterexample where they do not.

* `PrefixFiltration.sigma`: the σ-algebra of time `t`, the events decided by the prefix of length
  `t`. A function is measurable for it exactly when it is `Known` at time `t`
  (`known_iff_measurable`).
* `PrefixFiltration.toFiltration`: these σ-algebras form a Mathlib `Filtration`.
* `condExp_ae_eq`: our `condExp` is a **version** of Mathlib's `μ[f | sigma t]`, that is, it is
  equal to it almost everywhere. With full support the two are equal as functions
  (`condExp_eq_of_pos`).
* `isMartingale_iff_martingale`: our `IsMartingale` is exactly Mathlib's `Martingale`. No
  support hypothesis is needed, because both definitions ignore outcomes of mass zero.
* `IsSupermartingale.supermartingale`: ours implies Mathlib's. The converse holds with full
  support (`isSupermartingale_of_supermartingale`). Without full support it fails
  (`supermartingale_not_isSupermartingale`): ours is a pointwise condition, and it also
  constrains outcomes of mass zero.
-/

namespace LeanInterp.BehaviorDynamics.PrefixFiltration

open MeasureTheory

variable {Ω S : Type*}

/-- **The σ-algebra of time `t`**: the events decided by the prefix of length `t`. Its events are
the sets `{y | pre t y ∈ B}` for any set `B` of prefixes. -/
abbrev sigma (F : PrefixFiltration Ω S) (t : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (F.pre t) ⊤

variable {F : PrefixFiltration Ω S}

/-- **Known means measurable.** A real function is `Known` at time `t` exactly when it is
measurable for the σ-algebra of time `t`. -/
theorem known_iff_measurable {t : ℕ} {f : Ω → ℝ} :
    F.Known t f ↔ Measurable[F.sigma t] f := by
  constructor
  · intro hf B _
    refine ⟨F.pre t '' (f ⁻¹' B), MeasurableSpace.measurableSet_top, ?_⟩
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      change f y ∈ B
      rw [← hf z y hzy]
      exact hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  · intro hf y z hyz
    obtain ⟨s, -, hs⟩ := hf (measurableSet_singleton (f y))
    have hy : y ∈ F.pre t ⁻¹' s := by rw [hs]; rfl
    have hz : z ∈ F.pre t ⁻¹' s := by
      change F.pre t z ∈ s
      rw [← hyz]
      exact hy
    rw [hs] at hz
    exact hz.symm

/-- The σ-algebras grow with time: an event decided at time `s` is decided at every later time. -/
theorem sigma_mono {s t : ℕ} (hst : s ≤ t) : F.sigma s ≤ F.sigma t := by
  rintro _ ⟨B, -, rfl⟩
  refine ⟨F.pre t '' (F.pre s ⁻¹' B), MeasurableSpace.measurableSet_top, ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, hzy⟩
    change F.pre s y ∈ B
    rw [← F.coarser_of_le hst hzy]
    exact hz
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- A function known at time `t` is strongly measurable for the filtration at time `t`. -/
theorem Known.stronglyMeasurable {t : ℕ} {f : Ω → ℝ} (hf : F.Known t f) :
    StronglyMeasurable[F.sigma t] f :=
  (known_iff_measurable.1 hf).stronglyMeasurable

/-- The indicator of an event decided at time `t` is known at time `t`. -/
theorem known_indicator_of_measurableSet {t : ℕ} {s : Set Ω} (hs : MeasurableSet[F.sigma t] s) :
    F.Known t (s.indicator fun _ => (1 : ℝ)) :=
  known_iff_measurable.2 (measurable_const.indicator hs)

variable [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]

/-- **A prefix filtration as a Mathlib filtration.** On a finite set with measurable points,
every event is measurable, so each `sigma t` sits inside the ambient σ-algebra. -/
def toFiltration (F : PrefixFiltration Ω S) :
    Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq := F.sigma
  mono' _ _ hst := sigma_mono hst
  le' _ s _ := Set.toFinite s |>.measurableSet

/-- The filtration at time `t` is `sigma t`. -/
@[simp] theorem toFiltration_apply (t : ℕ) : F.toFiltration t = F.sigma t := rfl

/-- `sigma t` is a sub-σ-algebra of the ambient one. -/
theorem sigma_le (t : ℕ) : F.sigma t ≤ (inferInstance : MeasurableSpace Ω) :=
  F.toFiltration.le t

end LeanInterp.BehaviorDynamics.PrefixFiltration

namespace LeanInterp.Coherence

open MeasureTheory Finset BehaviorDynamics PrefixFiltration

variable {Ω S : Type*}

variable [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The integral of `f` over an event is the weighted sum of `f` times the event's indicator. -/
theorem setIntegral_eq_sum (Q : PMF Ω) (s : Set Ω) (f : Ω → ℝ) :
    ∫ y in s, f y ∂Q.toMeasure = ∑ y, weights Q y * f y * s.indicator (fun _ => (1 : ℝ)) y := by
  rw [← integral_indicator (Set.toFinite s).measurableSet, integral_eq_sum_weights]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]

variable {F : PrefixFiltration Ω S}

/-- **Our conditional expectation is a version of Mathlib's.** For any distribution `Q` on the
texts, `F.condExp` with the weights of `Q` agrees `Q`-almost everywhere with Mathlib's
`μ[f | sigma t]`. -/
theorem condExp_ae_eq (Q : PMF Ω) (f : Ω → ℝ) (t : ℕ) :
    F.condExp (weights Q) f t =ᵐ[Q.toMeasure] Q.toMeasure[f | F.sigma t] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (sigma_le t) (integrable_of_fintype Q f)
    (fun s _ _ => (integrable_of_fintype Q _).integrableOn) (fun s hs _ => ?_)
    (Known.stronglyMeasurable (F.condExp_known _ f t)).aestronglyMeasurable
  rw [setIntegral_eq_sum, setIntegral_eq_sum,
    F.condExp_mul (weights_nonneg Q) f (known_indicator_of_measurableSet hs)]

/-- **With full support, our conditional expectation is Mathlib's.** When every text has
positive probability, the two are equal at every text. -/
theorem condExp_eq_of_pos (Q : PMF Ω) (hQ : ∀ y, Q y ≠ 0) (f : Ω → ℝ) (t : ℕ) :
    Q.toMeasure[f | F.sigma t] = F.condExp (weights Q) f t :=
  (eq_of_ae_eq_of_pos Q hQ (condExp_ae_eq Q f t)).symm

/-- **Our martingales are Mathlib martingales.** -/
theorem IsMartingale.martingale {Q : PMF Ω} {M : ℕ → Ω → ℝ}
    (hM : IsMartingale F (weights Q) M) : Martingale M F.toFiltration Q.toMeasure := by
  refine martingale_of_setIntegral_eq_succ (fun t => (hM.adapted t).stronglyMeasurable)
    (fun t => integrable_of_fintype Q _) fun t s hs => ?_
  have orth := hM.step t _ (known_indicator_of_measurableSet hs)
  rw [setIntegral_eq_sum, setIntegral_eq_sum]
  have split : ∀ y, weights Q y * (M (t + 1) y - M t y) * s.indicator (fun _ => (1 : ℝ)) y =
      weights Q y * M (t + 1) y * s.indicator (fun _ => (1 : ℝ)) y -
        weights Q y * M t y * s.indicator (fun _ => (1 : ℝ)) y := fun y => by ring
  rw [sum_congr rfl fun y _ => split y, sum_sub_distrib, sub_eq_zero] at orth
  exact orth.symm

/-- **Mathlib martingales are our martingales.** Against a function `g` known at time `t`, the
step `M (t+1) - M t` integrates to zero, because `E[g M_{t+1}] = E[g E[M_{t+1} | t]] = E[g M_t]`. -/
theorem Martingale.isMartingale {Q : PMF Ω} {M : ℕ → Ω → ℝ}
    (hM : Martingale M F.toFiltration Q.toMeasure) : IsMartingale F (weights Q) M where
  adapted t := known_iff_measurable.2 (hM.1 t).measurable
  step t g hg := by
    have hgm : StronglyMeasurable[F.sigma t] g := hg.stronglyMeasurable
    have pull := condExp_mul_of_stronglyMeasurable_left (μ := Q.toMeasure) hgm
      (integrable_of_fintype Q (g * M (t + 1))) (integrable_of_fintype Q (M (t + 1)))
    have tower : ∫ y, (g * M (t + 1)) y ∂Q.toMeasure = ∫ y, (g * M t) y ∂Q.toMeasure := by
      rw [← integral_condExp (sigma_le t), integral_congr_ae pull]
      refine integral_congr_ae ?_
      filter_upwards [hM.2 t (t + 1) (Nat.le_succ t)] with y hy
      simp only [Pi.mul_apply, toFiltration_apply] at hy ⊢
      rw [hy]
    rw [integral_eq_sum_weights, integral_eq_sum_weights] at tower
    have split : ∀ y, weights Q y * (M (t + 1) y - M t y) * g y =
        weights Q y * (g * M (t + 1)) y - weights Q y * (g * M t) y := fun y => by
      simp only [Pi.mul_apply]
      ring
    rw [sum_congr rfl fun y _ => split y, sum_sub_distrib, tower, sub_self]

/-- **Our martingales are exactly Mathlib's martingales**, for the filtration of prefixes and
the measure of `Q`. -/
theorem isMartingale_iff_martingale (Q : PMF Ω) (M : ℕ → Ω → ℝ) :
    IsMartingale F (weights Q) M ↔ Martingale M F.toFiltration Q.toMeasure :=
  ⟨IsMartingale.martingale, Martingale.isMartingale⟩

/-- **Our supermartingales are Mathlib supermartingales.** -/
theorem IsSupermartingale.supermartingale {Q : PMF Ω} {X : ℕ → Ω → ℝ}
    (hX : IsSupermartingale F (weights Q) X) : Supermartingale X F.toFiltration Q.toMeasure := by
  refine supermartingale_of_setIntegral_succ_le (fun t => (hX.adapted t).stronglyMeasurable)
    (fun t => integrable_of_fintype Q _) fun t s hs => ?_
  rw [setIntegral_eq_sum, setIntegral_eq_sum]
  exact hX.sum_mul_le (weights_nonneg Q) (known_indicator_of_measurableSet hs)
    fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y

/-- **With full support, Mathlib supermartingales are ours.** Mathlib's condition holds almost
everywhere. Full support turns it into our pointwise condition. -/
theorem isSupermartingale_of_supermartingale {Q : PMF Ω} (hQ : ∀ y, Q y ≠ 0)
    {X : ℕ → Ω → ℝ} (hX : Supermartingale X F.toFiltration Q.toMeasure) :
    IsSupermartingale F (weights Q) X where
  adapted t := known_iff_measurable.2 (hX.1 t).measurable
  condExp_le t y := by
    have hle : Q.toMeasure[X (t + 1) | F.sigma t] ≤ᵐ[Q.toMeasure] X t :=
      hX.2.1 t (t + 1) (Nat.le_succ t)
    rw [← condExp_eq_of_pos Q hQ]
    by_contra hbad
    have hnull : Q.toMeasure {z | ¬ (Q.toMeasure[X (t + 1) | F.sigma t] z ≤ X t z)} = 0 :=
      ae_iff.1 hle
    have hy : Q.toMeasure {y} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hbad) hnull
    rw [PMF.toMeasure_apply_singleton Q y (measurableSet_singleton y)] at hy
    exact hQ y hy

/-- **Doob's maximal inequality from Mathlib, for our martingales.** A nonnegative martingale in
our sense satisfies Mathlib's `maximal_ineq`: `ε · P(max_{k ≤ n} M_k ≥ ε)` is at most the integral
of `M_n` over that event. The repository proves its own finite form, `maximal_inequality`. -/
theorem IsMartingale.maximal_ineq_mathlib {Q : PMF Ω} {M : ℕ → Ω → ℝ}
    (hM : IsMartingale F (weights Q) M) (hM0 : 0 ≤ M) {ε : NNReal} (n : ℕ) :
    ε * Q.toMeasure {y | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => M k y} ≤
      ENNReal.ofReal (∫ y in {y | (ε : ℝ) ≤
        (range (n + 1)).sup' nonempty_range_add_one fun k => M k y}, M n y ∂Q.toMeasure) :=
  maximal_ineq (Coherence.IsMartingale.martingale hM).submartingale hM0 n

/-! ### Full support is needed for the converse -/

/-- The filtration on two texts that reveals the whole text at once. Each text is its own cell. -/
def revealAll : BehaviorDynamics.PrefixFiltration (Fin 2) (Fin 2) where
  pre _ y := y
  coarser _ _ _ h := h

/-- **A Mathlib supermartingale that is not ours.** Put all mass on text `0`. Take the process
that, at every time, is `-1` on text `1` and `0` on text `0`. It is a Mathlib martingale, so a
Mathlib supermartingale.
Our condition fails at the text of mass zero: there our conditional expectation is `0` by the
convention `x / 0 = 0`, which exceeds `X = -1`. -/
theorem supermartingale_not_isSupermartingale :
    ∃ (Q : PMF (Fin 2)) (X : ℕ → Fin 2 → ℝ),
      Supermartingale X revealAll.toFiltration Q.toMeasure ∧
        ¬ IsSupermartingale revealAll (weights Q) X := by
  refine ⟨PMF.pure 0, fun _ y => if y = 1 then -1 else 0, ?_, fun h => ?_⟩
  · exact (martingale_const_fun revealAll.toFiltration _ (Known.stronglyMeasurable
      fun y z (hyz : y = z) => by rw [hyz]) (integrable_of_fintype _ _)).supermartingale
  · have hle := h.condExp_le 0 1
    have hcell : revealAll.cell 0 1 = {1} := by
      ext z
      rw [BehaviorDynamics.PrefixFiltration.mem_cell, mem_singleton]
      rfl
    simp only [BehaviorDynamics.PrefixFiltration.condExp, hcell, sum_singleton, weights,
      PMF.pure_apply, one_ne_zero, ↓reduceIte, ENNReal.toReal_zero, div_zero] at hle
    norm_num at hle

/-! ### Sanity check: the bridges apply to the behavior-dynamics martingale -/

/-- **The default-behavior process is a Mathlib martingale.** The default-behavior process of a
behavior `b` is `t ↦ E[b | prefix of length t]`, our `condExp (weights Q) b t`. For any
distribution `Q` it is a Mathlib martingale. This is the repository's `isMartingale_condExp` sent
through the bridge. -/
theorem condExp_martingale (Q : PMF Ω) (b : Ω → ℝ) :
    Martingale (F.condExp (weights Q) b) F.toFiltration Q.toMeasure :=
  Coherence.IsMartingale.martingale (F.isMartingale_condExp (weights_nonneg Q) b)

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- The hypotheses of `IsMartingale.maximal_ineq_mathlib` hold for the default-behavior process
of any nonnegative behavior `b` under any distribution `Q`. The inequality therefore applies to
every such process, including non-constant ones. -/
theorem maximal_ineq_mathlib_hypotheses (Q : PMF Ω) {b : Ω → ℝ} (hb : ∀ y, 0 ≤ b y) :
    IsMartingale F (weights Q) (F.condExp (weights Q) b) ∧ 0 ≤ F.condExp (weights Q) b :=
  ⟨F.isMartingale_condExp (weights_nonneg Q) b, fun _ _ => div_nonneg
    (sum_nonneg fun z _ => mul_nonneg (weights_nonneg Q z) (hb z))
    (sum_nonneg fun z _ => weights_nonneg Q z)⟩

/-- A filtration on four texts that reveals nothing at time `0` and, from time `1` on, reveals
only which pair the text lies in: `{0, 1}` or `{2, 3}`. Its cells at time `1` have two texts, so
conditional expectation there genuinely averages. -/
def revealPair : BehaviorDynamics.PrefixFiltration (Fin 4) ℕ where
  pre t y := if t = 0 then 0 else y.val / 2
  coarser t y z h := by
    by_cases ht : t = 0
    · simp only [ht, ↓reduceIte]
    · simpa only [ht, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] using h

/-- The full-support hypothesis of `condExp_eq_of_pos` holds in a non-degenerate case. The
witness is the uniform distribution on four texts with the filtration `revealPair`, whose cells at
time `1` have two texts each. -/
theorem condExp_eq_of_pos_nondegenerate :
    ∃ Q : PMF (Fin 4), (∀ y, Q y ≠ 0) ∧ revealPair.cell 1 0 = {0, 1} ∧
      ∀ (f : Fin 4 → ℝ) (t : ℕ),
        Q.toMeasure[f | revealPair.sigma t] = revealPair.condExp (weights Q) f t := by
  set U := (uniformVector_isProbabilityVector (A := Fin 4)).toPMF
  have hpos : ∀ y : Fin 4, U y ≠ 0 := fun y h => by
    have hy := (uniformVector_isProbabilityVector (A := Fin 4)).toPMF_toReal y
    rw [h, ENNReal.toReal_zero] at hy
    exact (uniformVector_pos y).ne hy
  have hcell : revealPair.cell 1 0 = {0, 1} := by
    ext z
    rw [BehaviorDynamics.PrefixFiltration.mem_cell]
    fin_cases z <;> simp [revealPair]
  exact ⟨U, hpos, hcell, condExp_eq_of_pos U hpos⟩

end LeanInterp.Coherence
