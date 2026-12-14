import LeanInterp.RLvsSFT.Limit
import LeanInterp.QueerSpectral.Surround.Waking
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Operator-induced norms: fixed sets, attracting limits, relativity, and vacuity

For an archive or update operator family `T` indexed by a dataset distribution `p`, each data law
`p` induces a map `T p` acting on distributions `q`. This file formalizes the operator-based
foundation for norms: instead of defining a norm from a dataset alone (for instance as its
statistical mean), we define the induced norm of `p` **relative to a named update operator `T`**
as the fixed set or attracting limit of `T p`. We reserve the narrower phrase "correction" or
"straightening" for operators that suppress deviation or concentrate mass (such as `modeTilt` or
`declaredTilt`), not neutral smoothers or empirical copies.

## Main results

1. **Existence under named hypotheses, and failure without regularity.**
   * `existsUnique_attractingNorm_of_contracting`: a `ContractingWith` operator on a nonempty
     complete metric space has a unique globally attracting fixed point (Banach).
   * `fixedSet_eq_range_of_idempotent`, `fixedSet_nonempty_of_idempotent`: an idempotent
     operator on a nonempty space has a nonempty fixed set equal to its range, reached in one step.
   * `exists_fixedNorm_of_monotone`: a monotone operator on a complete lattice has a nonempty fixed
     set (Knaster-Tarski).
   * `doeblinOp_existsUnique_attractingNorm`: a lazy Markov update operator
     `q ↦ (1 - α) (K p *ᵥ q) + α (ν p)` with `0 < α ≤ 1` and column-stochastic `K p` has a unique
     globally attracting probability law, approached geometrically at rate `(1 - α)^n` in `ℓ¹`.
   * `exists_empty_fixedNorm`: without a regularity hypothesis, an update operator mapping
     probability vectors to probability vectors on `Fin 2` can have an empty fixed set.

2. **Fixed sets vs. attracting limits.**
   * `dirac_mem_fixedNorm_tiltOp`: for an exponential tilt `T p q = tilt q (r p) β`, **every**
     vertex `dirac y` is a fixed point, including the maximally penalized outlier.
   * `tiltOp_isFullSupportAttractingNorm_dirac`: for `β > 0` and a unique maximizer `y*` of `r p`,
     iterates from every full-support distribution converge to `dirac y*` alone.
   * `fixedNorm_ne_attractingNorm_tiltOp`: separates the fixed set from the attracting norm.
   * `swapOp_unique_fixed_not_attracting`: even a continuous, affine, bijective operator on the
     simplex with a unique fixed point need not attract full-support starts.

3. **Operator-relativity and asymmetry on one finite dataset.**
   * `same_data_four_distinct_norms`: on the single dataset `sampleData = (1/2, 3/10, 1/5)` on
     `Fin 3`, four named operators (`copyPull`, `modeTilt`, `uniformPull`, `declaredTilt 2`)
     induce four pairwise distinct unique full-support attracting norms: `sampleData`, `dirac 0`,
     the uniform law, and `dirac 2` (the smallest-mass state).

4. **Self-consistency, vacuity, and non-vacuity under a named operator.**
   * `exists_contractive_selfConsistent_set_eq`: **strong vacuity theorem.** For **any** nonempty
     set `A` of probability vectors, there exists an idempotent `0`-contractive operator family `T`
     whose exact self-consistent set (and attracting self-consistent set) is `A`. In particular,
     every probability vector is uniquely attracting and self-consistent for some `0`-contractive
     operator (`every_probVec_attractingSelfConsistent`). This parallels the vacuity of
     `Bridges.TiltUnified.IsSelfConsistentTilt`: self-consistency has content only after the
     operator class is named and restricted.
   * `isSelfConsistent_modeTilt_iff`: for the named plurality-tilt operator `modeTilt β` (`β ≠ 0`),
     a probability vector `p` is self-consistent iff it is constant on its support.
   * `isAttractingSelfConsistent_modeTilt_iff`: for `β > 0`, `p` is attracting self-consistent
     under `modeTilt β` iff `p` is a point mass `dirac k`.
   * `modeTilt_three_way_separation`: on `Fin 3`, `sampleData` is not self-consistent, uniform is
     self-consistent but not attracting, and `dirac 0` is attracting self-consistent.

## Limits of the reading

1. **Fixed finite ontology (`[Fintype Y]`).** Every operator acts on a fixed finite state space `Y`.
   Category formation, boundary redrawing, and exclusion from the state space are outside this
   formalism.
2. **Neutral vs. coercive updates.** The operator type `(Y → ℝ) → (Y → ℝ) → (Y → ℝ)` covers
   empirical copying (`copyPull`), uniform smoothing (`uniformPull`), and straightening tilts
   (`modeTilt`, `declaredTilt`) alike. Calling an update a "norm" does not by itself mark it as
   coercive or benign.
3. **Single-point attractor bias.** `IsFullSupportAttractingNorm` forces convergence to one unique
   point `q*`, excluding plural, bistable, periodic, and tied-mode regimes
   (`tiedData_no_attractingNorm`). `IsFullSupportAttractingSet` relaxes this to pointwise-fixed
   attracting sets `S ⊆ fixedNorm T p` (accommodating tied-mode faces, though excluding periodic
   orbits and remaining upward closed inside `fixedNorm`). `IsClosedMinimalAttractingSet`
   strengthens set-valued attraction to closed, setwise-invariant (`T p '' S = S`), minimal
   attracting sets (`tiedData_closedMinimalAttractingSet_face`).
4. **Frozen-`p` vs. coupled dynamics.** `IsAttractingSelfConsistent T p` iterates `q ↦ T p q` with
   `p` held fixed (follower convergence), not the coupled closed loop `p_{n+1} = T p_n p_n`.
   `OperatorNormDynamics.lean` separates frozen-`p` attraction from coupled attractivity and
   Lyapunov stability in both directions.
5. **No label-blind distinction of "good" vs. "bad" shifts.** Relabeling-invariant predicates on
   `Δ(Y)` cannot distinguish permuted distributions (`perm_invariant_cannot_separate`, an
   elementary remark), and permutation-equivariant operators transport attracting norms under
   state relabeling (`equivariant_attractingNorm_perm`). Naming the operator and the state labels
   determines what counts as the norm; the formalism cannot decide which operator is legitimate or
   who has power to impose it.
-/

namespace LeanInterp.QueerSpectral

open Finset Real Filter Topology LeanInterp LeanInterp.RLForLLM LeanInterp.Bridges
  LeanInterp.RLvsSFT LeanInterp.QueerSpectral.Surround

/-! ### Basic definitions -/

section Basic

variable {Y : Type*} [Fintype Y]

/-- The **point mass** (Dirac probability vector) concentrated at `y₀`. -/
def dirac [DecidableEq Y] (y₀ : Y) : Y → ℝ := fun y => if y = y₀ then 1 else 0

/-- Every point mass is a probability vector. -/
theorem dirac_isProbabilityVector [DecidableEq Y] (y₀ : Y) : IsProbabilityVector (dirac y₀) := by
  refine ⟨fun y => by unfold dirac; split_ifs <;> norm_num, ?_⟩
  simp [dirac]

omit [Fintype Y] in
/-- Two point masses agree iff they sit at the same state. -/
theorem dirac_inj [DecidableEq Y] {a b : Y} (h : dirac a = dirac b) : a = b := by
  have hval := congr_fun h a
  simp only [dirac, ↓reduceIte] at hval
  by_contra hab
  simp [hab] at hval

/-- The **uniform probability vector** on `Fin n`. -/
noncomputable def uniformVec (n : ℕ) : Fin n → ℝ := fun _ => (1 : ℝ) / n

/-- The uniform vector on `Fin n` (`0 < n`) is a probability vector. -/
theorem uniformVec_isProbabilityVector {n : ℕ} (hn : 0 < n) :
    IsProbabilityVector (uniformVec n) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg n), ?_⟩
  simp [uniformVec, hnR]

/-- The uniform vector on `Fin n` (`0 < n`) has full support. -/
theorem uniformVec_pos {n : ℕ} (hn : 0 < n) (y : Fin n) : 0 < uniformVec n y :=
  div_pos one_pos (Nat.cast_pos.mpr hn)

/-- The **fixed set** of an update operator `T` at data distribution `p`: all probability
vectors left unchanged by `T p`. -/
def fixedNorm (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p : Y → ℝ) : Set (Y → ℝ) :=
  {q | IsProbabilityVector q ∧ T p q = q}

/-- An operator `F : (Y → ℝ) → (Y → ℝ)` **preserves the probability simplex** when it maps every
probability vector to a probability vector. -/
def PreservesSimplex (F : (Y → ℝ) → (Y → ℝ)) : Prop :=
  ∀ q, IsProbabilityVector q → IsProbabilityVector (F q)

/-- `qStar` is a **full-support attracting norm** of `T` at data `p` when `qStar` is a fixed
probability vector of `T p` and iterating `T p` from every full-support probability vector
converges to `qStar`. This is a single-point attractor condition (excluding plural or tied-mode
faces; see `IsFullSupportAttractingSet`). -/
def IsFullSupportAttractingNorm (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p qStar : Y → ℝ) : Prop :=
  IsProbabilityVector qStar ∧ T p qStar = qStar ∧
    ∀ q₀, IsProbabilityVector q₀ → (∀ y, 0 < q₀ y) →
      Tendsto (fun n => (T p)^[n] q₀) atTop (𝓝 qStar)

/-- `qStar` is a **globally attracting norm** of `T` at data `p` when `qStar` is a fixed
probability vector of `T p` and iterating `T p` from every probability vector converges to
`qStar`. -/
def IsGlobalAttractingNorm (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p qStar : Y → ℝ) : Prop :=
  IsProbabilityVector qStar ∧ T p qStar = qStar ∧
    ∀ q₀, IsProbabilityVector q₀ → Tendsto (fun n => (T p)^[n] q₀) atTop (𝓝 qStar)

/-- Simplex-preserving strengthening of `IsFullSupportAttractingNorm`: bundles `PreservesSimplex`
so intermediate iterates cannot leave the probability simplex. -/
def IsSimplexFullSupportAttractingNorm (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p qStar : Y → ℝ) : Prop :=
  PreservesSimplex (T p) ∧ IsFullSupportAttractingNorm T p qStar

/-- Simplex-preserving strengthening of `IsGlobalAttractingNorm`. -/
def IsSimplexGlobalAttractingNorm (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p qStar : Y → ℝ) : Prop :=
  PreservesSimplex (T p) ∧ IsGlobalAttractingNorm T p qStar

/-- A nonempty subset `S ⊆ fixedNorm T p` is a **full-support attracting set** of `T` at data `p`
when every full-support probability vector approaches `S` in distance under iterates of `T p`.
Unlike `IsFullSupportAttractingNorm`, this accommodates pointwise-fixed tied-mode faces, though it
excludes nontrivial periodic cycles and is upward closed inside `fixedNorm T p` (see
`IsClosedMinimalAttractingSet` for a closed, setwise-invariant, minimal refinement). -/
def IsFullSupportAttractingSet (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p : Y → ℝ)
    (S : Set (Y → ℝ)) : Prop :=
  S.Nonempty ∧ S ⊆ fixedNorm T p ∧
    ∀ q₀, IsProbabilityVector q₀ → (∀ y, 0 < q₀ y) →
      Tendsto (fun n => Metric.infDist ((T p)^[n] q₀) S) atTop (𝓝 0)

/-- A subset `S ⊆ Δ(Y)` is a **closed minimal full-support attracting set** of `T` at data `p`
when `S` is nonempty, closed, contained in the probability simplex, setwise invariant
(`T p '' S = S`, accommodating periodic orbits as well as fixed faces), attracts every full-support
probability vector, and contains no proper nonempty closed subset with the same attraction
property. Unlike `IsFullSupportAttractingSet`, this rules out adding superfluous isolated fixed
points such as erased vertices. -/
def IsClosedMinimalAttractingSet (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p : Y → ℝ)
    (S : Set (Y → ℝ)) : Prop :=
  S.Nonempty ∧ IsClosed S ∧ S ⊆ {q | IsProbabilityVector q} ∧ T p '' S = S ∧
    (∀ q₀, IsProbabilityVector q₀ → (∀ y, 0 < q₀ y) →
      Tendsto (fun n => Metric.infDist ((T p)^[n] q₀) S) atTop (𝓝 0)) ∧
    ∀ S' : Set (Y → ℝ), S'.Nonempty → S' ⊂ S → IsClosed S' →
      ¬ (∀ q₀, IsProbabilityVector q₀ → (∀ y, 0 < q₀ y) →
        Tendsto (fun n => Metric.infDist ((T p)^[n] q₀) S') atTop (𝓝 0))

/-- Every globally attracting norm is a full-support attracting norm. -/
theorem IsGlobalAttractingNorm.toFullSupport {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {p qStar : Y → ℝ}
    (h : IsGlobalAttractingNorm T p qStar) : IsFullSupportAttractingNorm T p qStar :=
  ⟨h.1, h.2.1, fun q₀ hq₀ _ => h.2.2 q₀ hq₀⟩

/-- Every full-support attracting norm lies in the fixed set. -/
theorem IsFullSupportAttractingNorm.mem_fixedNorm {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)}
    {p qStar : Y → ℝ} (h : IsFullSupportAttractingNorm T p qStar) : qStar ∈ fixedNorm T p :=
  ⟨h.1, h.2.1⟩

/-- Every globally attracting norm is the unique element of the fixed set. -/
theorem IsGlobalAttractingNorm.fixedNorm_eq_singleton {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)}
    {p qStar : Y → ℝ} (h : IsGlobalAttractingNorm T p qStar) : fixedNorm T p = {qStar} := by
  ext q
  simp only [Set.mem_singleton_iff]
  constructor
  · intro ⟨hq, hfix⟩
    have hconst : (fun n => (T p)^[n] q) = fun _ => q := by
      funext n
      exact Function.IsFixedPt.iterate hfix n
    have h1 : Tendsto (fun n => (T p)^[n] q) atTop (𝓝 q) := by
      rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 (h.2.2 q hq)
  · rintro rfl
    exact ⟨h.1, h.2.1⟩

/-- A full-support attracting norm is unique on any nonempty finite state space. -/
theorem eq_of_isFullSupportAttractingNorm [Nonempty Y] {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)}
    {p q₁ q₂ : Y → ℝ} (h₁ : IsFullSupportAttractingNorm T p q₁)
    (h₂ : IsFullSupportAttractingNorm T p q₂) : q₁ = q₂ := by
  have hcard : 0 < Fintype.card Y := Fintype.card_pos
  have hcardR : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr hcard
  let u : Y → ℝ := fun _ => (1 : ℝ) / Fintype.card Y
  have hu : IsProbabilityVector u := by
    refine ⟨fun _ => div_nonneg zero_le_one hcardR.le, ?_⟩
    simp [u, hcardR.ne']
  have hupos : ∀ y, 0 < u y := fun _ => div_pos one_pos hcardR
  exact tendsto_nhds_unique (h₁.2.2 u hu hupos) (h₂.2.2 u hu hupos)

/-- A dataset distribution `p` is **self-consistent** under `T` when `T p` fixes `p`. -/
def IsSelfConsistent (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p : Y → ℝ) : Prop :=
  IsProbabilityVector p ∧ T p p = p

/-- A dataset distribution `p` is **frozen-data attracting self-consistent** under `T` when `p`
is its own full-support attracting norm under the frozen-`p` map `q ↦ T p q`. This tests follower
convergence with `p` held fixed, not stability of the coupled recursion `p_{n+1} = T p_n p_n`
(`OperatorNormDynamics.lean`). -/
def IsAttractingSelfConsistent (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) (p : Y → ℝ) : Prop :=
  IsFullSupportAttractingNorm T p p

/-- The probability simplex `{q : Y → ℝ | IsProbabilityVector q}` is closed in `Y → ℝ`. -/
theorem isClosed_isProbabilityVector : IsClosed {q : Y → ℝ | IsProbabilityVector q} := by
  have h1 : IsClosed {q : Y → ℝ | ∀ y, 0 ≤ q y} := by
    have : {q : Y → ℝ | ∀ y, 0 ≤ q y} = ⋂ y, {q : Y → ℝ | 0 ≤ q y} := by ext q; simp
    rw [this]
    exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)
  have h2 : IsClosed {q : Y → ℝ | ∑ y, q y = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

/-- **Simplex-specialized Banach existence.** If `T p` preserves the probability simplex on a
nonempty finite type `Y` and is `ContractingWith K` on the ambient space `Y → ℝ`, then `T p` has a
unique simplex-preserving globally attracting norm `qStar ∈ Δ(Y)`. -/
theorem existsUnique_simplexGlobalAttractingNorm_of_contracting [Nonempty Y] {K : NNReal}
    {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {p : Y → ℝ}
    (hsimp : PreservesSimplex (T p)) (hT : ContractingWith K (T p)) :
    ∃! qStar : Y → ℝ, IsSimplexGlobalAttractingNorm T p qStar := by
  let qStar := hT.fixedPoint (T p)
  have hcardR : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  let u : Y → ℝ := fun _ => 1 / Fintype.card Y
  have hu : IsProbabilityVector u :=
    ⟨fun _ => div_nonneg zero_le_one hcardR.le, by simp [u, hcardR.ne']⟩
  have hiter_prob : ∀ n : ℕ, IsProbabilityVector ((T p)^[n] u) := fun n => by
    induction n with
    | zero => exact hu
    | succ k ih => rw [Function.iterate_succ_apply']; exact hsimp _ ih
  have hqStar_prob : IsProbabilityVector qStar :=
    isClosed_isProbabilityVector.mem_of_tendsto (hT.tendsto_iterate_fixedPoint u)
      (Eventually.of_forall hiter_prob)
  refine ⟨qStar, ⟨hsimp, hqStar_prob, hT.fixedPoint_isFixedPt,
    fun q₀ _ => hT.tendsto_iterate_fixedPoint q₀⟩, fun q ⟨_, _, hqfix, _⟩ => ?_⟩
  exact hT.fixedPoint_unique hqfix

/-- Every singleton attracting norm gives a singleton attracting set. -/
theorem IsFullSupportAttractingNorm.toAttractingSet {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)}
    {p qStar : Y → ℝ} (h : IsFullSupportAttractingNorm T p qStar) :
    IsFullSupportAttractingSet T p {qStar} := by
  refine ⟨Set.singleton_nonempty qStar, Set.singleton_subset_iff.mpr h.mem_fixedNorm,
    fun q₀ hq₀ hpos => ?_⟩
  have hdist : ∀ n, Metric.infDist ((T p)^[n] q₀) {qStar} = dist ((T p)^[n] q₀) qStar :=
    fun n => Metric.infDist_singleton
  have hlim : Tendsto (fun n => dist ((T p)^[n] q₀) qStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (h.2.2 q₀ hq₀ hpos)
  exact hlim.congr fun n => (hdist n).symm

/-- Every attracting self-consistent distribution is self-consistent. -/
theorem IsAttractingSelfConsistent.toSelfConsistent {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {p : Y → ℝ}
    (h : IsAttractingSelfConsistent T p) : IsSelfConsistent T p :=
  ⟨h.1, h.2.1⟩

end Basic

/-! ### 1. Existence under named hypotheses, and failure without regularity -/

section Existence

/-- **Banach existence for contractive update operators.** On a nonempty complete metric space,
a `ContractingWith K` operator `T p` has a unique fixed point `q*`, and iterates from every start
converge to `q*`. -/
theorem existsUnique_attractingNorm_of_contracting {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {K : NNReal} {T : X → X → X} {p : X} (hT : ContractingWith K (T p)) :
    ∃! qStar : X, T p qStar = qStar ∧ ∀ q₀ : X, Tendsto (fun n => (T p)^[n] q₀) atTop (𝓝 qStar) :=
  by
  let qStar := hT.fixedPoint (T p)
  refine ⟨qStar, ⟨hT.fixedPoint_isFixedPt, fun q₀ => ?_⟩, ?_⟩
  · exact hT.tendsto_iterate_fixedPoint q₀
  · intro q ⟨hqfix, _⟩
    exact hT.fixedPoint_unique hqfix

/-- **Idempotent update operators.** If `T p` is idempotent, its fixed points are exactly its
range, and every orbit lands in the fixed set after one step. -/
theorem fixedSet_eq_range_of_idempotent {X : Type*} {T : X → X → X} {p : X}
    (hidem : ∀ q, T p (T p q) = T p q) :
    {q | T p q = q} = Set.range (T p) := by
  ext q
  constructor
  · intro hq; exact ⟨q, hq⟩
  · rintro ⟨x, rfl⟩; exact hidem x

/-- An idempotent operator on a nonempty state space has a nonempty fixed set. -/
theorem fixedSet_nonempty_of_idempotent {X : Type*} [Nonempty X] {T : X → X → X} {p : X}
    (hidem : ∀ q, T p (T p q) = T p q) :
    ({q | T p q = q} : Set X).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨T p x₀, hidem x₀⟩

/-- **Knaster-Tarski existence for monotone closure/prohibition operators.** On a complete lattice
(such as `Set Y` of prohibition sets, not the probability simplex `Δ(Y)`), every monotone operator
`T p` has a nonempty fixed set (witnessed by its least fixed point). -/
theorem exists_fixedNorm_of_monotone {L : Type*} [CompleteLattice L] (T : L → L →o L) (p : L) :
    ∃ qStar : L, T p qStar = qStar :=
  ⟨OrderHom.lfp (T p), OrderHom.map_lfp (T p)⟩

/-- **The `ℓ¹` distance** between two real vectors on a finite set `Y`. -/
def l1Dist {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ := ∑ y, |p y - q y|

/-- The `ℓ¹` distance is nonnegative. -/
theorem l1Dist_nonneg {Y : Type*} [Fintype Y] (p q : Y → ℝ) : 0 ≤ l1Dist p q :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Each coordinate gap is bounded by the `ℓ¹` distance. -/
theorem abs_sub_le_l1Dist {Y : Type*} [Fintype Y] (p q : Y → ℝ) (y : Y) :
    |p y - q y| ≤ l1Dist p q :=
  single_le_sum (f := fun z => |p z - q z|) (fun _ _ => abs_nonneg _) (mem_univ y)

/-- Two probability vectors have `ℓ¹` distance at most `2`. -/
theorem l1Dist_le_two {Y : Type*} [Fintype Y] {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) : l1Dist p q ≤ 2 := by
  calc l1Dist p q = ∑ y, |p y - q y| := rfl
    _ ≤ ∑ y, (p y + q y) := sum_le_sum fun y _ => by
        calc |p y - q y| ≤ |p y| + |q y| := abs_sub (p y) (q y)
          _ = p y + q y := by rw [abs_of_nonneg (hp.1 y), abs_of_nonneg (hq.1 y)]
    _ = (∑ y, p y) + ∑ y, q y := sum_add_distrib
    _ = 2 := by rw [hp.2, hq.2]; norm_num

/-- A **column-stochastic matrix** `K`: nonnegative entries with every column summing to `1`. -/
def IsColStochastic {Y : Type*} [Fintype Y] (K : Y → Y → ℝ) : Prop :=
  (∀ i j, 0 ≤ K i j) ∧ (∀ j, ∑ i, K i j = 1)

/-- Matrix-vector pushforward `(K *ᵥ q) i = ∑ j, K i j * q j`. -/
def applyKernel {Y : Type*} [Fintype Y] (K : Y → Y → ℝ) (q : Y → ℝ) (i : Y) : ℝ :=
  ∑ j, K i j * q j

/-- A column-stochastic kernel preserves probability vectors. -/
theorem applyKernel_isProbabilityVector {Y : Type*} [Fintype Y] {K : Y → Y → ℝ}
    (hK : IsColStochastic K) {q : Y → ℝ} (hq : IsProbabilityVector q) :
    IsProbabilityVector (applyKernel K q) := by
  refine ⟨fun i => sum_nonneg fun j _ => mul_nonneg (hK.1 i j) (hq.1 j), ?_⟩
  unfold applyKernel
  rw [sum_comm]
  calc ∑ j, ∑ i, K i j * q j
      = ∑ j, (∑ i, K i j) * q j := sum_congr rfl fun j _ => (sum_mul ..).symm
    _ = ∑ j, q j := sum_congr rfl fun j _ => by rw [hK.2 j, one_mul]
    _ = 1 := hq.2

/-- A column-stochastic kernel is non-expansive in `ℓ¹`. -/
theorem l1Dist_applyKernel_le {Y : Type*} [Fintype Y] {K : Y → Y → ℝ} (hK : IsColStochastic K)
    (q₁ q₂ : Y → ℝ) : l1Dist (applyKernel K q₁) (applyKernel K q₂) ≤ l1Dist q₁ q₂ := by
  unfold l1Dist applyKernel
  calc ∑ i, |∑ j, K i j * q₁ j - ∑ j, K i j * q₂ j|
      = ∑ i, |∑ j, K i j * (q₁ j - q₂ j)| := sum_congr rfl fun i _ => by
        rw [← sum_sub_distrib]
        congr 1; exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i, ∑ j, |K i j * (q₁ j - q₂ j)| := sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, K i j * |q₁ j - q₂ j| := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [abs_mul, abs_of_nonneg (hK.1 i j)]
    _ = ∑ j, ∑ i, K i j * |q₁ j - q₂ j| := sum_comm
    _ = ∑ j, (∑ i, K i j) * |q₁ j - q₂ j| := sum_congr rfl fun j _ => (sum_mul ..).symm
    _ = ∑ j, |q₁ j - q₂ j| := sum_congr rfl fun j _ => by rw [hK.2 j, one_mul]

/-- A **Doeblin / lazy Markov update operator**: mixes a data-indexed column-stochastic kernel
`K p` with a data-indexed target law `ν p` at weight `α`. -/
def doeblinOp {Y : Type*} [Fintype Y] (K : (Y → ℝ) → Y → Y → ℝ) (ν : (Y → ℝ) → Y → ℝ)
    (α : ℝ) (p q : Y → ℝ) (i : Y) : ℝ :=
  (1 - α) * applyKernel (K p) q i + α * ν p i

/-- A Doeblin update operator preserves probability vectors for `α ∈ [0, 1]`. -/
theorem doeblinOp_isProbabilityVector {Y : Type*} [Fintype Y] {K : (Y → ℝ) → Y → Y → ℝ}
    {ν : (Y → ℝ) → Y → ℝ} {α : ℝ} {p q : Y → ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : IsColStochastic (K p)) (hν : IsProbabilityVector (ν p)) (hq : IsProbabilityVector q) :
    IsProbabilityVector (doeblinOp K ν α p q) := by
  have hKq := applyKernel_isProbabilityVector hK hq
  refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (hKq.1 i)) (mul_nonneg hα0 (hν.1 i)), ?_⟩
  unfold doeblinOp
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hKq.2, hν.2]
  ring

/-- A Doeblin update operator contracts `ℓ¹` distance by `1 - α`. -/
theorem l1Dist_doeblinOp_le {Y : Type*} [Fintype Y] {K : (Y → ℝ) → Y → Y → ℝ}
    {ν : (Y → ℝ) → Y → ℝ} {α : ℝ} {p : Y → ℝ} (hα1 : α ≤ 1) (hK : IsColStochastic (K p))
    (q₁ q₂ : Y → ℝ) :
    l1Dist (doeblinOp K ν α p q₁) (doeblinOp K ν α p q₂) ≤ (1 - α) * l1Dist q₁ q₂ := by
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  calc l1Dist (doeblinOp K ν α p q₁) (doeblinOp K ν α p q₂)
      = ∑ i, |(1 - α) * (applyKernel (K p) q₁ i - applyKernel (K p) q₂ i)| := by
        unfold l1Dist doeblinOp
        exact sum_congr rfl fun i _ => by ring_nf
    _ = (1 - α) * l1Dist (applyKernel (K p) q₁) (applyKernel (K p) q₂) := by
        unfold l1Dist
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg h1]
    _ ≤ (1 - α) * l1Dist q₁ q₂ := mul_le_mul_of_nonneg_left (l1Dist_applyKernel_le hK q₁ q₂) h1

/-- Iterating a Doeblin update operator `n` times contracts `ℓ¹` distance by `(1 - α)^n`. -/
theorem l1Dist_doeblinOp_iterate_le {Y : Type*} [Fintype Y] {K : (Y → ℝ) → Y → Y → ℝ}
    {ν : (Y → ℝ) → Y → ℝ} {α : ℝ} {p : Y → ℝ} (hα1 : α ≤ 1) (hK : IsColStochastic (K p))
    (q₁ q₂ : Y → ℝ) (n : ℕ) :
    l1Dist ((doeblinOp K ν α p)^[n] q₁) ((doeblinOp K ν α p)^[n] q₂) ≤
      (1 - α) ^ n * l1Dist q₁ q₂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc l1Dist (doeblinOp K ν α p ((doeblinOp K ν α p)^[n] q₁))
            (doeblinOp K ν α p ((doeblinOp K ν α p)^[n] q₂))
        ≤ (1 - α) * l1Dist ((doeblinOp K ν α p)^[n] q₁) ((doeblinOp K ν α p)^[n] q₂) :=
          l1Dist_doeblinOp_le hα1 hK _ _
      _ ≤ (1 - α) * ((1 - α) ^ n * l1Dist q₁ q₂) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα1)
      _ = (1 - α) * (1 - α) ^ n * l1Dist q₁ q₂ := by ring

/-- **Existence and global attraction for Doeblin update operators.** Every column-stochastic
kernel mixed with a target law `ν p` at weight `0 < α ≤ 1` induces a unique globally attracting
probability law on the simplex. -/
theorem doeblinOp_existsUnique_attractingNorm {Y : Type*} [Fintype Y] {K : (Y → ℝ) → Y → Y → ℝ}
    {ν : (Y → ℝ) → Y → ℝ} {α : ℝ} {p : Y → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hK : IsColStochastic (K p)) (hν : IsProbabilityVector (ν p)) :
    ∃! qStar : Y → ℝ, IsGlobalAttractingNorm (doeblinOp K ν α) p qStar := by
  let T := doeblinOp K ν α p
  have hpres : ∀ n q, IsProbabilityVector q → IsProbabilityVector (T^[n] q) := by
    intro n
    induction n with
    | zero => intro q hq; simpa using hq
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply']
      exact doeblinOp_isProbabilityVector hα0.le hα1 hK hν (ih q hq)
  have hr0 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hr1 : 1 - α < 1 := by linarith
  -- The orbit starting at `ν p` is Cauchy in `Pi` because consecutive `ℓ¹` steps decay like
  -- `2 * (1 - α)^n`.
  have hcauchy : CauchySeq (fun n => T^[n] (ν p)) := by
    refine cauchySeq_of_le_geometric (1 - α) 2 hr1 fun n => ?_
    rw [dist_pi_le_iff (mul_nonneg (by norm_num) (pow_nonneg hr0 n))]
    intro y
    rw [Real.dist_eq]
    have hstep : T^[n + 1] (ν p) = T^[n] (T (ν p)) := Function.iterate_succ_apply T n (ν p)
    calc |T^[n] (ν p) y - T^[n + 1] (ν p) y|
        ≤ l1Dist (T^[n] (ν p)) (T^[n + 1] (ν p)) := abs_sub_le_l1Dist _ _ y
      _ = l1Dist (T^[n] (ν p)) (T^[n] (T (ν p))) := by rw [hstep]
      _ ≤ (1 - α) ^ n * l1Dist (ν p) (T (ν p)) := l1Dist_doeblinOp_iterate_le hα1 hK _ _ n
      _ ≤ (1 - α) ^ n * 2 := mul_le_mul_of_nonneg_left
          (l1Dist_le_two hν (doeblinOp_isProbabilityVector hα0.le hα1 hK hν hν)) (pow_nonneg hr0 n)
      _ = 2 * (1 - α) ^ n := by ring
  obtain ⟨qStar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont : Continuous T := by
    refine continuous_pi fun i => ?_
    unfold T doeblinOp applyKernel
    fun_prop
  have hqStar_prob : IsProbabilityVector qStar := by
    refine ⟨fun i => ge_of_tendsto (tendsto_pi_nhds.mp hlim i)
      (Eventually.of_forall fun n => (hpres n (ν p) hν).1 i), ?_⟩
    have hsum : Tendsto (fun n => ∑ i, T^[n] (ν p) i) atTop (𝓝 (∑ i, qStar i)) :=
      tendsto_finsetSum univ fun i _ => tendsto_pi_nhds.mp hlim i
    have hsum1 : (fun n => ∑ i, T^[n] (ν p) i) = fun _ => (1 : ℝ) := by
      funext n; exact (hpres n (ν p) hν).2
    rw [hsum1] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds
  have hfix : T qStar = qStar := by
    have h1 : Tendsto (fun n => T (T^[n] (ν p))) atTop (𝓝 (T qStar)) :=
      (hcont.tendsto qStar).comp hlim
    have h2 : Tendsto (fun n => T (T^[n] (ν p))) atTop (𝓝 qStar) := by
      have : (fun n => T (T^[n] (ν p))) = fun n => T^[n + 1] (ν p) := by
        funext n; exact (Function.iterate_succ_apply' T n (ν p)).symm
      rw [this]
      exact hlim.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  have hglob : IsGlobalAttractingNorm (doeblinOp K ν α) p qStar := by
    refine ⟨hqStar_prob, hfix, fun q₀ hq₀ => ?_⟩
    rw [tendsto_pi_nhds]
    intro y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n => (1 - α) ^ n * 2) (fun n => norm_nonneg _) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs]
      have hfixn : T^[n] qStar = qStar := Function.IsFixedPt.iterate hfix n
      calc |T^[n] q₀ y - qStar y|
          = |T^[n] q₀ y - T^[n] qStar y| := by rw [hfixn]
        _ ≤ l1Dist (T^[n] q₀) (T^[n] qStar) := abs_sub_le_l1Dist _ _ y
        _ ≤ (1 - α) ^ n * l1Dist q₀ qStar := l1Dist_doeblinOp_iterate_le hα1 hK q₀ qStar n
        _ ≤ (1 - α) ^ n * 2 :=
            mul_le_mul_of_nonneg_left (l1Dist_le_two hq₀ hqStar_prob) (pow_nonneg hr0 n)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (2 : ℝ)
  refine ⟨qStar, hglob, fun q' hq' => ?_⟩
  exact tendsto_nhds_unique (hq'.2.2 (ν p) hν) (hglob.2.2 (ν p) hν)

/-- **Damped pull toward a data-indexed target `Φ p`**: `(1 - α) q + α Φ p`. This is the
identity-kernel case of `doeblinOp`. -/
def dampedPull {Y : Type*} (α : ℝ) (Φ : (Y → ℝ) → Y → ℝ) (p q : Y → ℝ) (y : Y) : ℝ :=
  (1 - α) * q y + α * Φ p y

/-- A damped pull with `0 < α ≤ 1` has `Φ p` as its unique globally attracting norm. -/
theorem dampedPull_isGlobalAttractingNorm {Y : Type*} [Fintype Y] {α : ℝ} {Φ : (Y → ℝ) → Y → ℝ}
    {p : Y → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hΦ : IsProbabilityVector (Φ p)) :
    IsGlobalAttractingNorm (dampedPull α Φ) p (Φ p) := by
  have hfix : dampedPull α Φ p (Φ p) = Φ p := by
    funext y; unfold dampedPull; ring
  have hiter : ∀ n q y, (dampedPull α Φ p)^[n] q y =
      Φ p y + (1 - α) ^ n * (q y - Φ p y) := by
    intro n
    induction n with
    | zero => intro q y; simp
    | succ n ih =>
      intro q y
      rw [Function.iterate_succ_apply', dampedPull, ih, pow_succ']
      ring
  refine ⟨hΦ, hfix, fun q₀ _ => ?_⟩
  rw [tendsto_pi_nhds]
  intro y
  have hpow : Tendsto (fun n => (1 - α) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hα1) (by linarith)
  have hlim : Tendsto (fun n => Φ p y + (1 - α) ^ n * (q₀ y - Φ p y)) atTop (𝓝 (Φ p y)) := by
    simpa using tendsto_const_nhds.add (hpow.mul_const (q₀ y - Φ p y))
  exact hlim.congr fun n => (hiter n q₀ y).symm

/-- **Failure without regularity.** A discontinuous update operator on `Fin 2` sending every
distribution with `q 0 ≥ 1/2` to `dirac 1` and every other distribution to `dirac 0` maps
probability vectors to probability vectors and has an **empty fixed set**. -/
noncomputable def flipThresholdOp (_p q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if (1 / 2 : ℝ) ≤ q 0 then dirac 1 else dirac 0

/-- `flipThresholdOp` maps every input to a probability vector and has no fixed points. -/
theorem exists_empty_fixedNorm (p : Fin 2 → ℝ) :
    (∀ q, IsProbabilityVector (flipThresholdOp p q)) ∧ fixedNorm flipThresholdOp p = ∅ := by
  refine ⟨fun q => ?_, ?_⟩
  · unfold flipThresholdOp
    split_ifs
    · exact dirac_isProbabilityVector 1
    · exact dirac_isProbabilityVector 0
  · ext q
    simp only [fixedNorm, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hfix⟩
    have h0 := congr_fun hfix 0
    unfold flipThresholdOp at h0
    split_ifs at h0 with hle
    · simp only [dirac] at h0
      norm_num at h0
      linarith
    · simp only [dirac, ↓reduceIte] at h0
      linarith

end Existence

/-! ### 2. Fixed sets vs. attracting limits -/

section FixedVsAttracting

variable {Y : Type*} [Fintype Y]

/-- **The exponential tilt update operator** `T p q = tilt q (r p) β`, tilting `q` by the
data-indexed reward `r p` at strength `β`. -/
noncomputable def tiltOp (r : (Y → ℝ) → Y → ℝ) (β : ℝ) (p q : Y → ℝ) : Y → ℝ :=
  tilt q (r p) β

/-- Iterating `tiltOp r β p` `n` times is a single tilt of strength `n * β`. -/
theorem iterate_tiltOp (r : (Y → ℝ) → Y → ℝ) (β : ℝ) (p : Y → ℝ) {q : Y → ℝ}
    (hq : IsProbabilityVector q) (n : ℕ) :
    (tiltOp r β p)^[n] q = tilt q (r p) ((n : ℝ) * β) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul]
    exact (tilt_zero q (r p) hq).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold tiltOp
    rw [tilt_tilt_add hq (r p) (r p) ((n : ℝ) * β) β]
    funext y
    rw [tilt_eq, tilt_eq, one_mul]
    have harg : ∀ z, ((n : ℝ) * β) * r p z + β * r p z = ((n + 1 : ℕ) : ℝ) * β * r p z := by
      intro z; push_cast; ring
    have hZ : tiltNorm q (fun z => (n : ℝ) * β * r p z + β * r p z) 1 =
        tiltNorm q (r p) (((n + 1 : ℕ) : ℝ) * β) := by
      unfold tiltNorm
      exact sum_congr rfl fun z _ => by dsimp only; rw [one_mul, harg z]
    rw [harg y, hZ]

/-- **Every vertex is fixed by an exponential tilt**, including the maximally penalized outlier. -/
theorem dirac_mem_fixedNorm_tiltOp [DecidableEq Y] (r : (Y → ℝ) → Y → ℝ) (β : ℝ) (p : Y → ℝ)
    (y₀ : Y) : dirac y₀ ∈ fixedNorm (tiltOp r β) p := by
  refine ⟨dirac_isProbabilityVector y₀, ?_⟩
  funext y
  unfold tiltOp
  rw [tilt_eq]
  have hZ : tiltNorm (dirac y₀) (r p) β = exp (β * r p y₀) := by
    unfold tiltNorm dirac
    simp
  rw [hZ]
  unfold dirac
  split_ifs with h
  · rw [h, one_mul, div_self (exp_pos _).ne']
  · simp

/-- **Unique-maximizer exponential tilts attract all full-support distributions to `dirac y*`.** -/
theorem tiltOp_isFullSupportAttractingNorm_dirac [DecidableEq Y] {r : (Y → ℝ) → Y → ℝ} {β : ℝ}
    {p : Y → ℝ} {yStar : Y} (hβ : 0 < β) (hmax : ∀ y, y ≠ yStar → r p y < r p yStar) :
    IsFullSupportAttractingNorm (tiltOp r β) p (dirac yStar) := by
  refine ⟨dirac_isProbabilityVector yStar, (dirac_mem_fixedNorm_tiltOp r β p yStar).2, ?_⟩
  intro q₀ hq₀ hpos
  rw [tendsto_pi_nhds]
  intro y
  have hM : ∀ z, q₀ z ≠ 0 → r p z ≤ r p yStar := fun z _ => by
    by_cases h : z = yStar
    · rw [h]
    · exact (hmax z h).le
  have hA : ∃ z, q₀ z ≠ 0 ∧ r p z = r p yStar := ⟨yStar, (hpos yStar).ne', rfl⟩
  have hlim_t : Tendsto (fun t => tilt q₀ (r p) t y) atTop
      (𝓝 (argmaxCond q₀ (r p) (r p yStar) y)) :=
    tendsto_tilt_support_argmax hq₀ hM hA y
  have hscale : Tendsto (fun n : ℕ => (n : ℝ) * β) atTop atTop :=
    Tendsto.atTop_mul_const hβ tendsto_natCast_atTop_atTop
  have hlim_n : Tendsto (fun n : ℕ => tilt q₀ (r p) ((n : ℝ) * β) y) atTop
      (𝓝 (argmaxCond q₀ (r p) (r p yStar) y)) :=
    hlim_t.comp hscale
  have hcond : argmaxCond q₀ (r p) (r p yStar) y = dirac yStar y := by
    unfold argmaxCond argmaxMass dirac
    have hmass : (∑ z, if r p z = r p yStar then q₀ z else 0) = q₀ yStar := by
      rw [sum_eq_single yStar]
      · simp
      · intro z _ hz; simp [(hmax z hz).ne]
      · intro h; exact absurd (mem_univ yStar) h
    rw [hmass]
    split_ifs with h1 h2 h3
    · subst h2; exact div_self (hpos y).ne'
    · exact absurd h1 (hmax y h2).ne
    · subst h3; exact absurd rfl h1
    · exact zero_div _
  rw [hcond] at hlim_n
  exact hlim_n.congr fun n => (congr_fun (iterate_tiltOp r β p hq₀ n) y).symm

/-- `tiltOp r β p` preserves the probability simplex for every data law `p` and strength `β`. -/
theorem tiltOp_preservesSimplex (r : (Y → ℝ) → Y → ℝ) (β : ℝ) (p : Y → ℝ) :
    PreservesSimplex (tiltOp r β p) :=
  fun _ hq => tilt_isProbabilityVector hq (r p) β

/-- Simplex-preserving refinement of `tiltOp_isFullSupportAttractingNorm_dirac`, instantiating
`IsSimplexFullSupportAttractingNorm`. -/
theorem tiltOp_isSimplexFullSupportAttractingNorm_dirac [DecidableEq Y] {r : (Y → ℝ) → Y → ℝ}
    {β : ℝ} {p : Y → ℝ} {yStar : Y} (hβ : 0 < β) (hmax : ∀ y, y ≠ yStar → r p y < r p yStar) :
    IsSimplexFullSupportAttractingNorm (tiltOp r β) p (dirac yStar) :=
  ⟨tiltOp_preservesSimplex r β p, tiltOp_isFullSupportAttractingNorm_dirac hβ hmax⟩

/-- **Separation of fixed sets from attracting norms.** On `Fin 2` with reward `![1, 0]` and
strength `1`, the penalized vertex `dirac 1` belongs to `fixedNorm`, yet the unique full-support
attracting norm is `dirac 0`, not `dirac 1`. -/
theorem fixedNorm_ne_attractingNorm_tiltOp (p : Fin 2 → ℝ) :
    let T := tiltOp (fun _ : Fin 2 → ℝ => ![(1 : ℝ), 0]) 1
    dirac (1 : Fin 2) ∈ fixedNorm T p ∧
      IsFullSupportAttractingNorm T p (dirac 0) ∧
      ¬ IsFullSupportAttractingNorm T p (dirac 1) := by
  dsimp only
  have hatt : IsFullSupportAttractingNorm (tiltOp (fun _ => ![(1 : ℝ), 0]) 1) p (dirac 0) := by
    refine tiltOp_isFullSupportAttractingNorm_dirac one_pos fun y hy => ?_
    fin_cases y
    · exact absurd rfl hy
    · norm_num
  refine ⟨dirac_mem_fixedNorm_tiltOp _ 1 p 1, hatt, fun h1 => ?_⟩
  have heq := eq_of_isFullSupportAttractingNorm hatt h1
  have h01 : (0 : Fin 2) = 1 := dirac_inj heq
  exact absurd h01 (by decide)

/-- **The swap operator on `Fin 2`**: exchanges the two coordinates. Continuous, affine, and
bijective on the probability simplex. -/
def swapOp (_p q : Fin 2 → ℝ) : Fin 2 → ℝ := ![q 1, q 0]

/-- **A unique fixed point need not attract.** `swapOp` has the uniform distribution `(1/2, 1/2)`
as its unique fixed point on the simplex, yet iterates from the full-support start `(3/4, 1/4)`
alternate forever and never converge to it. -/
theorem swapOp_unique_fixed_not_attracting (p : Fin 2 → ℝ) :
    fixedNorm swapOp p = {uniformVec 2} ∧
      ¬ IsFullSupportAttractingNorm swapOp p (uniformVec 2) := by
  have hunif : IsProbabilityVector (uniformVec 2) := uniformVec_isProbabilityVector (by norm_num)
  constructor
  · ext q
    simp only [fixedNorm, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq, hfix⟩
      have h0 := congr_fun hfix 0
      simp only [swapOp, Matrix.cons_val_zero] at h0
      have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
      funext i
      fin_cases i <;> simp [uniformVec] <;> linarith
    · rintro rfl
      refine ⟨hunif, ?_⟩
      funext i; fin_cases i <;> simp [swapOp, uniformVec]
  · intro hatt
    let q₀ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    have hq₀ : IsProbabilityVector q₀ := by
      refine ⟨fun i => by fin_cases i <;> norm_num [q₀], ?_⟩
      simp [Fin.sum_univ_two, q₀]; norm_num
    have hpos : ∀ i, 0 < q₀ i := fun i => by fin_cases i <;> norm_num [q₀]
    have heven : ∀ k, (swapOp p)^[2 * k] q₀ = q₀ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        funext i; fin_cases i <;> simp [swapOp, q₀]
    have hsub : Tendsto (fun k => (swapOp p)^[2 * k] q₀ 0) atTop (𝓝 (uniformVec 2 0)) :=
      (tendsto_pi_nhds.mp (hatt.2.2 q₀ hq₀ hpos) 0).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2) |> fun _ =>
          Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
    have hconst : (fun k => (swapOp p)^[2 * k] q₀ 0) = fun _ => (3 / 4 : ℝ) := by
      funext k; rw [heven k]; simp [q₀]
    rw [hconst] at hsub
    have heq := tendsto_nhds_unique hsub tendsto_const_nhds
    simp [uniformVec] at heq
    norm_num at heq

end FixedVsAttracting

/-! ### 3. Operator-relativity and asymmetry on one finite dataset -/

section OperatorRelativity

/-- **Empirical copy pull**: `(1 - α) q + α p`, pulling toward the dataset `p` itself. -/
def copyPull {Y : Type*} (α : ℝ) : (Y → ℝ) → (Y → ℝ) → (Y → ℝ) :=
  dampedPull α id

/-- **Plurality / mode-straightening tilt**: tilts `q` using the dataset's own frequencies `p` as
reward, at strength `β`. -/
noncomputable def modeTilt {Y : Type*} [Fintype Y] (β : ℝ) : (Y → ℝ) → (Y → ℝ) → (Y → ℝ) :=
  tiltOp id β

/-- **Uniformization pull**: `(1 - α) q + α uniformVec n`, pulling toward the flat law. -/
noncomputable def uniformPull (n : ℕ) (α : ℝ) : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) :=
  dampedPull α (fun _ => uniformVec n)

/-- **External standard tilt**: tilts `q` toward a declared target state `yStar` regardless of
the dataset's frequencies. -/
noncomputable def declaredTilt {Y : Type*} [Fintype Y] [DecidableEq Y] (yStar : Y) (β : ℝ) :
    (Y → ℝ) → (Y → ℝ) → (Y → ℝ) :=
  tiltOp (fun _ => dirac yStar) β

/-- Concrete full-support dataset on `Fin 3`: `(1/2, 3/10, 1/5)`, strictly ordered with plurality
at state `0` and smallest mass at state `2`. -/
noncomputable def sampleData : Fin 3 → ℝ := ![1 / 2, 3 / 10, 1 / 5]

/-- `sampleData` is a probability vector. -/
theorem sampleData_isProbabilityVector : IsProbabilityVector sampleData := by
  refine ⟨fun i => by fin_cases i <;> norm_num [sampleData], ?_⟩
  simp [Fin.sum_univ_three, sampleData]; norm_num

/-- `sampleData` has full support. -/
theorem sampleData_pos (i : Fin 3) : 0 < sampleData i := by
  fin_cases i <;> norm_num [sampleData]

/-- **Operator-relativity and asymmetry on one finite dataset.** Applied to the exact same
dataset `sampleData = (1/2, 3/10, 1/5)`, four named update operators induce four unique
full-support attracting norms (`sampleData`, `dirac 0`, `uniformVec 3`, and `dirac 2`), all
pairwise distinct, including `dirac 2`, which sits on the smallest-mass state (`1/5 < 1/2`). -/
theorem same_data_four_distinct_norms :
    IsFullSupportAttractingNorm (copyPull (1 / 2)) sampleData sampleData ∧
    IsFullSupportAttractingNorm (modeTilt 1) sampleData (dirac 0) ∧
    IsFullSupportAttractingNorm (uniformPull 3 (1 / 2)) sampleData (uniformVec 3) ∧
    IsFullSupportAttractingNorm (declaredTilt 2 1) sampleData (dirac 2) ∧
    sampleData ≠ dirac 0 ∧ sampleData ≠ uniformVec 3 ∧ sampleData ≠ dirac 2 ∧
    dirac (0 : Fin 3) ≠ uniformVec 3 ∧ dirac (0 : Fin 3) ≠ dirac 2 ∧
    uniformVec 3 ≠ dirac (2 : Fin 3) ∧
    sampleData 2 < sampleData 0 := by
  have h1 : IsFullSupportAttractingNorm (copyPull (1 / 2)) sampleData sampleData :=
    (dampedPull_isGlobalAttractingNorm (by norm_num) (by norm_num)
      sampleData_isProbabilityVector).toFullSupport
  have h2 : IsFullSupportAttractingNorm (modeTilt 1) sampleData (dirac 0) := by
    refine tiltOp_isFullSupportAttractingNorm_dirac one_pos fun y hy => ?_
    fin_cases y
    · exact absurd rfl hy
    · norm_num [sampleData]
    · norm_num [sampleData]
  have h3 : IsFullSupportAttractingNorm (uniformPull 3 (1 / 2)) sampleData (uniformVec 3) :=
    (dampedPull_isGlobalAttractingNorm (by norm_num) (by norm_num)
      (uniformVec_isProbabilityVector (by norm_num))).toFullSupport
  have h4 : IsFullSupportAttractingNorm (declaredTilt 2 1) sampleData (dirac 2) := by
    refine tiltOp_isFullSupportAttractingNorm_dirac one_pos fun y hy => ?_
    fin_cases y
    · norm_num [dirac]
    · norm_num [dirac]
    · exact absurd rfl hy
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num [sampleData]⟩
  · intro h; have := congr_fun h 0; norm_num [sampleData, dirac] at this
  · intro h; have := congr_fun h 0; norm_num [sampleData, uniformVec] at this
  · intro h; have := congr_fun h 0; norm_num [sampleData, dirac] at this
  · intro h; have := congr_fun h 0; norm_num [dirac, uniformVec] at this
  · intro h; exact absurd (dirac_inj h) (by decide)
  · intro h; have := congr_fun h 0; norm_num [uniformVec, dirac] at this

/-- **Anti-plurality / rarity-amplifying tilt**: tilts `q` using `-p` as reward at strength `β`,
concentrating mass on the rarest states of `p`. Unlike `declaredTilt`, it depends genuinely on `p`
and is permutation-equivariant. -/
noncomputable def antiModeTilt {Y : Type*} [Fintype Y] (β : ℝ) :
    (Y → ℝ) → (Y → ℝ) → (Y → ℝ) :=
  tiltOp (fun p y => -p y) β

/-- One step of `modeTilt 1` applied to `sampleData` itself: used as the fourth distinct
data-dependent attracting norm in `same_data_four_data_dependent_norms`. -/
noncomputable def sampleModeTilt : Fin 3 → ℝ := modeTilt 1 sampleData sampleData

private theorem sampleModeTilt_pos (i : Fin 3) : 0 < sampleModeTilt i := by
  change 0 < tilt sampleData sampleData 1 i
  rw [tilt_eq]
  exact div_pos (mul_pos (sampleData_pos i) (exp_pos _))
    (tiltNorm_pos sampleData_isProbabilityVector sampleData 1)

private theorem sampleData_ne_sampleModeTilt : sampleData ≠ sampleModeTilt := by
  intro h
  have h0 : sampleData 0 = tilt sampleData sampleData 1 0 := congr_fun h 0
  have h2 : sampleData 2 = tilt sampleData sampleData 1 2 := congr_fun h 2
  rw [tilt_eq] at h0 h2
  have hZ : 0 < tiltNorm sampleData sampleData 1 :=
    tiltNorm_pos sampleData_isProbabilityVector sampleData 1
  have hZ0 : sampleData 0 * tiltNorm sampleData sampleData 1 =
      sampleData 0 * exp (1 * sampleData 0) := by
    have := (eq_div_iff hZ.ne').mp h0; linarith
  have hZ2 : sampleData 2 * tiltNorm sampleData sampleData 1 =
      sampleData 2 * exp (1 * sampleData 2) := by
    have := (eq_div_iff hZ.ne').mp h2; linarith
  have hE0 : tiltNorm sampleData sampleData 1 = exp (1 * sampleData 0) :=
    mul_left_cancel₀ (sampleData_pos 0).ne' hZ0
  have hE2 : tiltNorm sampleData sampleData 1 = exp (1 * sampleData 2) :=
    mul_left_cancel₀ (sampleData_pos 2).ne' hZ2
  have heq := exp_injective (hE0.symm.trans hE2)
  norm_num [sampleData] at heq

/-- **Operator-relativity with four genuinely `p`-dependent, permutation-equivariant operators.**
On `sampleData = (1/2, 3/10, 1/5)`, four `S₃`-equivariant operators (`copyPull (1/2)`,
`modeTilt 1`, `antiModeTilt 1`, and `dampedPull (1 / 2) (fun p => modeTilt 1 p p)`) all read `p`
without hard-coding any state label, yet induce four pairwise distinct unique full-support
attracting norms: `sampleData`, `dirac 0`, `dirac 2`, and `sampleModeTilt`. -/
theorem same_data_four_data_dependent_norms :
    IsFullSupportAttractingNorm (copyPull (1 / 2)) sampleData sampleData ∧
    IsFullSupportAttractingNorm (modeTilt 1) sampleData (dirac 0) ∧
    IsFullSupportAttractingNorm (antiModeTilt 1) sampleData (dirac 2) ∧
    IsFullSupportAttractingNorm (dampedPull (1 / 2) (fun p => modeTilt 1 p p))
      sampleData sampleModeTilt ∧
    sampleData ≠ dirac 0 ∧ sampleData ≠ dirac 2 ∧ sampleData ≠ sampleModeTilt ∧
    dirac (0 : Fin 3) ≠ dirac 2 ∧ dirac (0 : Fin 3) ≠ sampleModeTilt ∧
    dirac (2 : Fin 3) ≠ sampleModeTilt := by
  have hqTilt_prob : IsProbabilityVector (modeTilt 1 sampleData sampleData) :=
    tilt_isProbabilityVector sampleData_isProbabilityVector sampleData 1
  have h1 : IsFullSupportAttractingNorm (copyPull (1 / 2)) sampleData sampleData :=
    (dampedPull_isGlobalAttractingNorm (by norm_num) (by norm_num)
      sampleData_isProbabilityVector).toFullSupport
  have h2 : IsFullSupportAttractingNorm (modeTilt 1) sampleData (dirac 0) := by
    refine tiltOp_isFullSupportAttractingNorm_dirac one_pos fun y hy => ?_
    fin_cases y
    · exact absurd rfl hy
    · norm_num [sampleData]
    · norm_num [sampleData]
  have h3 : IsFullSupportAttractingNorm (antiModeTilt 1) sampleData (dirac 2) := by
    refine tiltOp_isFullSupportAttractingNorm_dirac one_pos fun y hy => ?_
    fin_cases y
    · norm_num [sampleData]
    · norm_num [sampleData]
    · exact absurd rfl hy
  have h4 : IsFullSupportAttractingNorm (dampedPull (1 / 2) (fun p => modeTilt 1 p p))
      sampleData sampleModeTilt :=
    (dampedPull_isGlobalAttractingNorm (Φ := fun p => modeTilt 1 p p) (p := sampleData)
      (by norm_num) (by norm_num) hqTilt_prob).toFullSupport
  refine ⟨h1, h2, h3, h4, ?_, ?_, sampleData_ne_sampleModeTilt, ?_, ?_, ?_⟩
  · intro h; have := congr_fun h 0; norm_num [sampleData, dirac] at this
  · intro h; have := congr_fun h 0; norm_num [sampleData, dirac] at this
  · intro h; exact absurd (dirac_inj h) (by decide)
  · intro h; have h1' := sampleModeTilt_pos 1; rw [← h] at h1'; norm_num [dirac] at h1'
  · intro h; have h0' := sampleModeTilt_pos 0; rw [← h] at h0'; norm_num [dirac] at h0'

/-- **Elementary relabeling-invariance remark.** If a predicate `J` on distributions is invariant
under state permutations, it assigns the same verdict to `p ∘ σ` and `p`. This is an immediate
tautology; for a concrete operator-level statement on `LeanInterp` operators, see
`equivariant_attractingNorm_perm` and `four_data_dependent_ops_equivariant_and_dependent`. -/
theorem perm_invariant_cannot_separate {Y : Type*} (J : (Y → ℝ) → Prop)
    (hinv : ∀ (σ : Equiv.Perm Y) (p : Y → ℝ), J (p ∘ σ) ↔ J p)
    (p : Y → ℝ) (σ : Equiv.Perm Y) : J (p ∘ σ) ↔ J p :=
  hinv σ p

/-- An operator family `T` is **permutation-equivariant** when state relabelings commute with
updating: `T (p ∘ σ) (q ∘ σ) = (T p q) ∘ σ`. -/
def IsPermEquivariant {Y : Type*} (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) : Prop :=
  ∀ (σ : Equiv.Perm Y) (p q : Y → ℝ), T (p ∘ σ) (q ∘ σ) = (T p q) ∘ σ

/-- An operator family `T` **genuinely depends on the dataset** when two probability vectors induce
different updates on some probability vector `q`. -/
def DependsOnData {Y : Type*} [Fintype Y] (T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)) : Prop :=
  ∃ p₁ p₂ q : Y → ℝ, IsProbabilityVector p₁ ∧ IsProbabilityVector p₂ ∧
    IsProbabilityVector q ∧ T p₁ q ≠ T p₂ q

private theorem isProbabilityVector_comp_perm {Y : Type*} [Fintype Y] {q : Y → ℝ}
    (hq : IsProbabilityVector q) (σ : Equiv.Perm Y) : IsProbabilityVector (q ∘ σ) :=
  ⟨fun y => hq.1 (σ y), by rw [Function.comp_def, Equiv.sum_comp σ q, hq.2]⟩

private theorem iterate_comp_perm {Y : Type*} {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)}
    (heq : IsPermEquivariant T) (σ : Equiv.Perm Y) (p q : Y → ℝ) (n : ℕ) :
    (T (p ∘ σ))^[n] (q ∘ σ) = ((T p)^[n] q) ∘ σ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, heq σ p]

private theorem equivariant_attractingNorm_perm_of {Y : Type*} [Fintype Y]
    {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} (heq : IsPermEquivariant T)
    (σ : Equiv.Perm Y) {p qStar : Y → ℝ} (h : IsFullSupportAttractingNorm T p qStar) :
    IsFullSupportAttractingNorm T (p ∘ σ) (qStar ∘ σ) := by
  refine ⟨isProbabilityVector_comp_perm h.1 σ, by rw [heq σ p qStar, h.2.1], ?_⟩
  intro q₀ hq₀ hpos
  let q₀' : Y → ℝ := q₀ ∘ σ.symm
  have hq₀' : IsProbabilityVector q₀' := isProbabilityVector_comp_perm hq₀ σ.symm
  have hpos' : ∀ y, 0 < q₀' y := fun y => hpos (σ.symm y)
  have hcomp : q₀' ∘ σ = q₀ := by funext y; simp [q₀']
  rw [tendsto_pi_nhds]
  intro y
  have hlim := tendsto_pi_nhds.mp (h.2.2 q₀' hq₀' hpos') (σ y)
  refine hlim.congr fun n => ?_
  have hiter := congr_fun (iterate_comp_perm heq σ p q₀' n) y
  simpa only [hcomp, Function.comp_apply] using hiter.symm

/-- **Permutation-equivariant operators transport attracting norms under relabeling.** If `T` is
permutation-equivariant, then `qStar` is a full-support attracting norm of `T` at `p` iff
`qStar ∘ σ` is a full-support attracting norm of `T` at `p ∘ σ`. -/
theorem equivariant_attractingNorm_perm {Y : Type*} [Fintype Y]
    {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} (heq : IsPermEquivariant T)
    (σ : Equiv.Perm Y) (p qStar : Y → ℝ) :
    IsFullSupportAttractingNorm T (p ∘ σ) (qStar ∘ σ) ↔
      IsFullSupportAttractingNorm T p qStar := by
  constructor
  · intro h
    have h' := equivariant_attractingNorm_perm_of heq σ.symm h
    have hp : (p ∘ σ) ∘ σ.symm = p := by funext y; simp
    have hq : (qStar ∘ σ) ∘ σ.symm = qStar := by funext y; simp
    rwa [hp, hq] at h'
  · exact equivariant_attractingNorm_perm_of heq σ

private theorem tilt_comp_perm {Y : Type*} [Fintype Y] (σ : Equiv.Perm Y)
    (q r : Y → ℝ) (β : ℝ) : tilt (q ∘ σ) (r ∘ σ) β = (tilt q r β) ∘ σ := by
  have hZ : tiltNorm (q ∘ σ) (r ∘ σ) β = tiltNorm q r β := by
    unfold tiltNorm
    exact Equiv.sum_comp σ (fun y => q y * exp (β * r y))
  funext y
  simp [tilt_eq, hZ]

/-- **Equivariance and genuine data-dependence of all four operators in
`same_data_four_data_dependent_norms`.** Each of `copyPull (1/2)`, `modeTilt 1`, `antiModeTilt 1`,
and `dampedPull (1/2) (fun p => modeTilt 1 p p)` is `S₃`-equivariant (`IsPermEquivariant`) and
genuinely depends on the dataset `p` (`DependsOnData`). -/
theorem four_data_dependent_ops_equivariant_and_dependent :
    (IsPermEquivariant (copyPull (Y := Fin 3) (1 / 2)) ∧
      DependsOnData (copyPull (Y := Fin 3) (1 / 2))) ∧
    (IsPermEquivariant (modeTilt (Y := Fin 3) 1) ∧
      DependsOnData (modeTilt (Y := Fin 3) 1)) ∧
    (IsPermEquivariant (antiModeTilt (Y := Fin 3) 1) ∧
      DependsOnData (antiModeTilt (Y := Fin 3) 1)) ∧
    (IsPermEquivariant (dampedPull (Y := Fin 3) (1 / 2) (fun p => modeTilt 1 p p)) ∧
      DependsOnData (dampedPull (Y := Fin 3) (1 / 2) (fun p => modeTilt 1 p p))) := by
  have hunif : IsProbabilityVector (uniformVec 3) := uniformVec_isProbabilityVector (by norm_num)
  have heq_copy : IsPermEquivariant (copyPull (Y := Fin 3) (1 / 2)) := by
    intro σ p q; funext y; rfl
  have heq_mode : IsPermEquivariant (modeTilt (Y := Fin 3) 1) := by
    intro σ p q; exact tilt_comp_perm σ q p 1
  have heq_anti : IsPermEquivariant (antiModeTilt (Y := Fin 3) 1) := by
    intro σ p q; exact tilt_comp_perm σ q (fun y => -p y) 1
  have heq_damp : IsPermEquivariant
      (dampedPull (Y := Fin 3) (1 / 2) (fun p => modeTilt 1 p p)) := by
    intro σ p q
    funext y
    have hm := congr_fun (heq_mode σ p p) y
    simp only [dampedPull, Function.comp_apply] at hm ⊢
    rw [hm]
  have hdep_copy : DependsOnData (copyPull (Y := Fin 3) (1 / 2)) := by
    refine ⟨sampleData, uniformVec 3, uniformVec 3, sampleData_isProbabilityVector, hunif, hunif,
      fun h => ?_⟩
    have h0 := congr_fun h 0
    norm_num [copyPull, dampedPull, sampleData, uniformVec] at h0
  have hdep_mode : DependsOnData (modeTilt (Y := Fin 3) 1) := by
    refine ⟨sampleData, uniformVec 3, uniformVec 3, sampleData_isProbabilityVector, hunif, hunif,
      fun h => ?_⟩
    have h0 := congr_fun h 0
    have h2 := congr_fun h 2
    simp only [modeTilt, tiltOp, id_eq, tilt_eq] at h0 h2
    have hZu : tiltNorm (uniformVec 3) (uniformVec 3) 1 = exp (1 / 3) := by
      simp [tiltNorm, uniformVec]
    rw [hZu] at h0 h2
    have hZpos : 0 < tiltNorm (uniformVec 3) sampleData 1 :=
      tiltNorm_pos hunif sampleData 1
    have hval0 : uniformVec 3 0 * exp (1 * sampleData 0) /
        tiltNorm (uniformVec 3) sampleData 1 = 1 / 3 := by
      have : uniformVec 3 0 * exp (1 * uniformVec 3 0) / exp (1 / 3) = 1 / 3 := by
        simp [uniformVec, mul_div_cancel_right₀ _ (exp_pos _).ne']
      linarith
    have hval2 : uniformVec 3 2 * exp (1 * sampleData 2) /
        tiltNorm (uniformVec 3) sampleData 1 = 1 / 3 := by
      have : uniformVec 3 2 * exp (1 * uniformVec 3 2) / exp (1 / 3) = 1 / 3 := by
        simp [uniformVec, mul_div_cancel_right₀ _ (exp_pos _).ne']
      linarith
    have he0 : exp (1 * sampleData 0) = tiltNorm (uniformVec 3) sampleData 1 := by
      have h1 := (div_eq_iff hZpos.ne').mp hval0
      simp only [uniformVec] at h1; linarith
    have he2 : exp (1 * sampleData 2) = tiltNorm (uniformVec 3) sampleData 1 := by
      have h1 := (div_eq_iff hZpos.ne').mp hval2
      simp only [uniformVec] at h1; linarith
    have heq := exp_injective (he0.trans he2.symm)
    norm_num [sampleData] at heq
  have hdep_anti : DependsOnData (antiModeTilt (Y := Fin 3) 1) := by
    refine ⟨sampleData, uniformVec 3, uniformVec 3, sampleData_isProbabilityVector, hunif, hunif,
      fun h => ?_⟩
    have h0 := congr_fun h 0
    have h2 := congr_fun h 2
    simp only [antiModeTilt, tiltOp, tilt_eq] at h0 h2
    have hZu : tiltNorm (uniformVec 3) (fun y => -uniformVec 3 y) 1 = exp (-(1 / 3)) := by
      simp [tiltNorm, uniformVec]
    rw [hZu] at h0 h2
    have hZpos : 0 < tiltNorm (uniformVec 3) (fun y => -sampleData y) 1 :=
      tiltNorm_pos hunif (fun y => -sampleData y) 1
    have hval0 : uniformVec 3 0 * exp (1 * -sampleData 0) /
        tiltNorm (uniformVec 3) (fun y => -sampleData y) 1 = 1 / 3 := by
      have : uniformVec 3 0 * exp (1 * -uniformVec 3 0) / exp (-(1 / 3)) = 1 / 3 := by
        simp [uniformVec, mul_div_cancel_right₀ _ (exp_pos _).ne']
      linarith
    have hval2 : uniformVec 3 2 * exp (1 * -sampleData 2) /
        tiltNorm (uniformVec 3) (fun y => -sampleData y) 1 = 1 / 3 := by
      have : uniformVec 3 2 * exp (1 * -uniformVec 3 2) / exp (-(1 / 3)) = 1 / 3 := by
        simp [uniformVec, mul_div_cancel_right₀ _ (exp_pos _).ne']
      linarith
    have he0 : exp (1 * -sampleData 0) = tiltNorm (uniformVec 3) (fun y => -sampleData y) 1 := by
      have h1 := (div_eq_iff hZpos.ne').mp hval0
      simp only [uniformVec] at h1; linarith
    have he2 : exp (1 * -sampleData 2) = tiltNorm (uniformVec 3) (fun y => -sampleData y) 1 := by
      have h1 := (div_eq_iff hZpos.ne').mp hval2
      simp only [uniformVec] at h1; linarith
    have heq := exp_injective (he0.trans he2.symm)
    norm_num [sampleData] at heq
  have hdep_damp : DependsOnData
      (dampedPull (Y := Fin 3) (1 / 2) (fun p => modeTilt 1 p p)) := by
    refine ⟨sampleData, uniformVec 3, uniformVec 3, sampleData_isProbabilityVector, hunif, hunif,
      fun h => ?_⟩
    have h0 := congr_fun h 0
    have h2 := congr_fun h 2
    have hmu : modeTilt 1 (uniformVec 3) (uniformVec 3) = uniformVec 3 := by
      funext y
      have hZu : tiltNorm (uniformVec 3) (uniformVec 3) 1 = exp (1 / 3) := by
        simp [tiltNorm, uniformVec]
      simp [modeTilt, tiltOp, tilt_eq, hZu, uniformVec, mul_div_cancel_right₀ _ (exp_pos _).ne']
    simp only [dampedPull, hmu] at h0 h2
    have hm0 : modeTilt 1 sampleData sampleData 0 = 1 / 3 := by
      simp only [uniformVec] at h0; linarith
    have hm2 : modeTilt 1 sampleData sampleData 2 = 1 / 3 := by
      simp only [uniformVec] at h2; linarith
    have hgt : modeTilt 1 sampleData sampleData 2 < modeTilt 1 sampleData sampleData 0 := by
      simp only [modeTilt, tiltOp, id_eq, tilt_eq]
      have hZpos : 0 < tiltNorm sampleData sampleData 1 :=
        tiltNorm_pos sampleData_isProbabilityVector sampleData 1
      refine div_lt_div_of_pos_right ?_ hZpos
      have hexp : exp (1 * sampleData 2) < exp (1 * sampleData 0) :=
        exp_lt_exp.mpr (by norm_num [sampleData])
      have h02 : sampleData 2 < sampleData 0 := by norm_num [sampleData]
      nlinarith [sampleData_pos 2, exp_pos (1 * sampleData 2)]
    linarith
  exact ⟨⟨heq_copy, hdep_copy⟩, ⟨heq_mode, hdep_mode⟩, ⟨heq_anti, hdep_anti⟩,
    ⟨heq_damp, hdep_damp⟩⟩

/-- **Tied-mode dataset on `Fin 3`**: `(2/5, 2/5, 1/5)`, where two modes tie for the maximum above
a minority state `2`. -/
noncomputable def tiedData : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]

/-- `tiedData` is a probability vector. -/
theorem tiedData_isProbabilityVector : IsProbabilityVector tiedData := by
  refine ⟨fun i => by fin_cases i <;> norm_num [tiedData], ?_⟩
  simp [Fin.sum_univ_three, tiedData]; norm_num

/-- **Single-point attractor bias on tied modes**: `modeTilt 1` on `tiedData = (2/5, 2/5, 1/5)`
has **no** single-point `IsFullSupportAttractingNorm`, because full-support starts preserve their
initial ratio between states `0` and `1`. -/
theorem tiedData_no_attractingNorm (qStar : Fin 3 → ℝ) :
    ¬ IsFullSupportAttractingNorm (modeTilt 1) tiedData qStar := by
  intro hatt
  let q₁ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let q₂ : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
  have hq₁ : IsProbabilityVector q₁ :=
    ⟨fun i => by fin_cases i <;> norm_num [q₁], by simp [Fin.sum_univ_three, q₁]; norm_num⟩
  have hq₂ : IsProbabilityVector q₂ :=
    ⟨fun i => by fin_cases i <;> norm_num [q₂], by simp [Fin.sum_univ_three, q₂]; norm_num⟩
  have hpos₁ : ∀ i, 0 < q₁ i := fun i => by fin_cases i <;> norm_num [q₁]
  have hpos₂ : ∀ i, 0 < q₂ i := fun i => by fin_cases i <;> norm_num [q₂]
  have hr₁ : ∀ n : ℕ, (modeTilt 1 tiedData)^[n] q₁ 0 = 2 * (modeTilt 1 tiedData)^[n] q₁ 1 :=
    fun n => by
      change (tiltOp id 1 tiedData)^[n] q₁ 0 = 2 * (tiltOp id 1 tiedData)^[n] q₁ 1
      rw [iterate_tiltOp id 1 tiedData hq₁ n, tilt_eq, tilt_eq]
      simp [tiedData, q₁]; ring
  have hr₂ : ∀ n : ℕ, (modeTilt 1 tiedData)^[n] q₂ 1 = 2 * (modeTilt 1 tiedData)^[n] q₂ 0 :=
    fun n => by
      change (tiltOp id 1 tiedData)^[n] q₂ 1 = 2 * (tiltOp id 1 tiedData)^[n] q₂ 0
      rw [iterate_tiltOp id 1 tiedData hq₂ n, tilt_eq, tilt_eq]
      simp [tiedData, q₂]; ring
  have hlim₁ := hatt.2.2 q₁ hq₁ hpos₁
  have hlim₂ := hatt.2.2 q₂ hq₂ hpos₂
  have heq1 : qStar 0 = 2 * qStar 1 :=
    tendsto_nhds_unique ((tendsto_pi_nhds.mp hlim₁ 0).congr hr₁)
      ((tendsto_pi_nhds.mp hlim₁ 1).const_mul 2)
  have heq2 : qStar 1 = 2 * qStar 0 :=
    tendsto_nhds_unique ((tendsto_pi_nhds.mp hlim₂ 1).congr hr₂)
      ((tendsto_pi_nhds.mp hlim₂ 0).const_mul 2)
  have hrel2 : ∀ n : ℕ, (modeTilt 1 tiedData)^[n] q₁ 2 =
      (1 / 2 : ℝ) * (modeTilt 1 tiedData)^[n] q₁ 0 * exp (-((n : ℝ) / 5)) := fun n => by
    change (tiltOp id 1 tiedData)^[n] q₁ 2 =
      (1 / 2 : ℝ) * (tiltOp id 1 tiedData)^[n] q₁ 0 * exp (-((n : ℝ) / 5))
    rw [iterate_tiltOp id 1 tiedData hq₁ n, tilt_eq, tilt_eq]
    simp only [id_eq, tiedData, q₁, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_one]
    have hexp : exp ((n : ℝ) * (1 / 5)) = exp ((n : ℝ) * (2 / 5)) * exp (-((n : ℝ) / 5)) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp]; ring
  have hexp0 : Tendsto (fun n : ℕ => exp (-((n : ℝ) / 5))) atTop (𝓝 0) := by
    have hbot : Tendsto (fun n : ℕ => -((n : ℝ) / 5)) atTop atBot := by
      have hfn : (fun n : ℕ => -((n : ℝ) / 5)) = fun n : ℕ => (n : ℝ) * (-1 / 5) :=
        funext fun n => by ring
      rw [hfn]
      exact Tendsto.atTop_mul_const_of_neg (by norm_num) tendsto_natCast_atTop_atTop
    exact tendsto_exp_atBot.comp hbot
  have hq2_zero : qStar 2 = 0 := by
    have h1 := (tendsto_pi_nhds.mp hlim₁ 2).congr hrel2
    have h2 := (((tendsto_pi_nhds.mp hlim₁ 0).const_mul (1 / 2 : ℝ)).mul hexp0)
    rw [mul_zero] at h2
    exact tendsto_nhds_unique h1 h2
  have hsum : qStar 0 + qStar 1 + qStar 2 = 1 := by simpa [Fin.sum_univ_three] using hatt.1.2
  linarith

/-- **Set-valued attraction rescues tied modes**: although `modeTilt 1` on `tiedData` has no
single-point attracting norm (`tiedData_no_attractingNorm`), the tied-mode face
`S = {q | IsProbabilityVector q ∧ q 2 = 0}` IS a full-support attracting set: every full-support
orbit erases state `2` and approaches `S` at exponential rate `e^{-n/5}`. -/
theorem tiedData_attractingSet_face :
    IsFullSupportAttractingSet (modeTilt 1) tiedData
      {q : Fin 3 → ℝ | IsProbabilityVector q ∧ q 2 = 0} := by
  let S : Set (Fin 3 → ℝ) := {q : Fin 3 → ℝ | IsProbabilityVector q ∧ q 2 = 0}
  refine ⟨⟨dirac 0, dirac_isProbabilityVector 0, by simp [dirac]⟩, ?_, ?_⟩
  · intro q ⟨hq, hq2⟩
    refine ⟨hq, ?_⟩
    funext i
    change tilt q tiedData 1 i = q i
    rw [tilt_eq]
    have hZ : tiltNorm q tiedData 1 = exp (2 / 5) := by
      have hsum : q 0 + q 1 = 1 := by
        have := hq.2; simp only [Fin.sum_univ_three] at this; linarith
      unfold tiltNorm
      simp only [Fin.sum_univ_three, tiedData, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hq2, zero_mul, add_zero, one_mul]
      calc
        q 0 * exp (2 / 5) + q 1 * exp (2 / 5) = (q 0 + q 1) * exp (2 / 5) := by ring
        _ = exp (2 / 5) := by rw [hsum, one_mul]
    rw [hZ]
    fin_cases i
    · simp only [tiedData, one_mul]
      exact mul_div_cancel_right₀ (q 0) (exp_pos _).ne'
    · simp only [tiedData, one_mul]
      exact mul_div_cancel_right₀ (q 1) (exp_pos _).ne'
    · simp [hq2]
  · intro q₀ hq₀ hpos
    have hq2_le : ∀ n : ℕ, (modeTilt 1 tiedData)^[n] q₀ 2 ≤ (q₀ 2 / q₀ 0) * exp (-((n : ℝ) / 5)) :=
      fun n => by
        change (tiltOp id 1 tiedData)^[n] q₀ 2 ≤ (q₀ 2 / q₀ 0) * exp (-((n : ℝ) / 5))
        rw [iterate_tiltOp id 1 tiedData hq₀ n, tilt_eq]
        have hterm0 : q₀ 0 * exp ((n : ℝ) * (2 / 5)) ≤ tiltNorm q₀ tiedData n := by
          have hmem : (0 : Fin 3) ∈ Finset.univ := Finset.mem_univ 0
          have hle := Finset.single_le_sum (f := fun y : Fin 3 => q₀ y * exp ((n : ℝ) * tiedData y))
            (fun y _ => mul_nonneg (hq₀.1 y) (exp_pos _).le) hmem
          simpa [tiltNorm, tiedData] using hle
        have hpos0 : 0 < q₀ 0 * exp ((n : ℝ) * (2 / 5)) := mul_pos (hpos 0) (exp_pos _)
        have hstep1 : q₀ 2 * exp ((n : ℝ) * (1 / 5)) / tiltNorm q₀ tiedData n ≤
            q₀ 2 * exp ((n : ℝ) * (1 / 5)) / (q₀ 0 * exp ((n : ℝ) * (2 / 5))) :=
          div_le_div_of_nonneg_left (mul_nonneg (hq₀.1 2) (exp_pos _).le) hpos0 hterm0
        have hstep2 : q₀ 2 * exp ((n : ℝ) * (1 / 5)) / (q₀ 0 * exp ((n : ℝ) * (2 / 5))) =
            (q₀ 2 / q₀ 0) * exp (-((n : ℝ) / 5)) := by
          have hexp : exp ((n : ℝ) * (1 / 5)) = exp ((n : ℝ) * (2 / 5)) * exp (-((n : ℝ) / 5)) := by
            rw [← exp_add]; congr 1; ring
          rw [hexp]
          have hne0 : q₀ 0 ≠ 0 := (hpos 0).ne'
          have hneE : exp ((n : ℝ) * (2 / 5)) ≠ 0 := (exp_pos _).ne'
          field_simp
        simpa [id_eq, tiedData] using hstep1.trans_eq hstep2
    have hinf_le : ∀ n : ℕ, Metric.infDist ((modeTilt 1 tiedData)^[n] q₀) S ≤
        (q₀ 2 / q₀ 0) * exp (-((n : ℝ) / 5)) := fun n => by
      have hqn_eq : (modeTilt 1 tiedData)^[n] q₀ = tilt q₀ tiedData n := by
        simpa [modeTilt] using iterate_tiltOp id 1 tiedData hq₀ n
      have hqn_prob : IsProbabilityVector ((modeTilt 1 tiedData)^[n] q₀) := by
        rw [hqn_eq]
        exact tilt_isProbabilityVector hq₀ tiedData n
      let qn : Fin 3 → ℝ := (modeTilt 1 tiedData)^[n] q₀
      let rn : Fin 3 → ℝ := ![qn 0 + qn 2, qn 1, 0]
      have hrn_mem : rn ∈ S := by
        refine ⟨⟨fun i => ?_, ?_⟩, by simp [rn]⟩
        · fin_cases i
          · exact add_nonneg (hqn_prob.1 0) (hqn_prob.1 2)
          · exact hqn_prob.1 1
          · exact le_rfl
        · have hsum := hqn_prob.2
          simp only [Fin.sum_univ_three] at hsum ⊢
          simp only [rn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
          linarith
      have hdist_le : dist qn rn ≤ qn 2 := by
        rw [dist_pi_le_iff (hqn_prob.1 2)]
        intro i
        rw [Real.dist_eq]
        fin_cases i
        · change |qn 0 - (qn 0 + qn 2)| ≤ qn 2
          have : qn 0 - (qn 0 + qn 2) = -qn 2 := by ring
          rw [this, abs_neg, abs_of_nonneg (hqn_prob.1 2)]
        · change |qn 1 - qn 1| ≤ qn 2
          rw [sub_self, abs_zero]
          exact hqn_prob.1 2
        · change |qn 2 - 0| ≤ qn 2
          rw [sub_zero, abs_of_nonneg (hqn_prob.1 2)]
      exact (Metric.infDist_le_dist_of_mem hrn_mem).trans (hdist_le.trans (hq2_le n))
    have hexp0 : Tendsto (fun n : ℕ => (q₀ 2 / q₀ 0) * exp (-((n : ℝ) / 5))) atTop (𝓝 0) := by
      have hbot : Tendsto (fun n : ℕ => -((n : ℝ) / 5)) atTop atBot := by
        have hfn : (fun n : ℕ => -((n : ℝ) / 5)) = fun n : ℕ => (n : ℝ) * (-1 / 5) :=
          funext fun n => by ring
        rw [hfn]
        exact Tendsto.atTop_mul_const_of_neg (by norm_num) tendsto_natCast_atTop_atTop
      simpa using (tendsto_exp_atBot.comp hbot).const_mul (q₀ 2 / q₀ 0)
    exact squeeze_zero (fun _ => Metric.infDist_nonneg) hinf_le hexp0

/-- **Closed minimal attracting set on tied modes**: the tied-mode face
`S = {q | IsProbabilityVector q ∧ q 2 = 0}` is a closed, setwise-invariant, **minimal** attracting
set of `modeTilt 1` at `tiedData`, whereas enlarging `S` by the erased vertex `dirac 2` fails
minimality even though `dirac 2 ∈ fixedNorm (modeTilt 1) tiedData`. -/
theorem tiedData_closedMinimalAttractingSet_face :
    IsClosedMinimalAttractingSet (modeTilt 1) tiedData
      {q : Fin 3 → ℝ | IsProbabilityVector q ∧ q 2 = 0} ∧
    ¬ IsClosedMinimalAttractingSet (modeTilt 1) tiedData
      ({q : Fin 3 → ℝ | IsProbabilityVector q ∧ q 2 = 0} ∪ {dirac 2}) := by
  let S : Set (Fin 3 → ℝ) := {q : Fin 3 → ℝ | IsProbabilityVector q ∧ q 2 = 0}
  obtain ⟨hne, hsub, hattr⟩ := tiedData_attractingSet_face
  have hclosed : IsClosed S :=
    isClosed_isProbabilityVector.inter (isClosed_eq (continuous_apply 2) continuous_const)
  have himg : modeTilt 1 tiedData '' S = S := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [(hsub hx).2]
      exact hx
    · intro hq
      exact ⟨q, hq, (hsub hq).2⟩
  have hlim_interior : ∀ a : ℝ, 0 < a → a < 1 →
      ∃ q₀ : Fin 3 → ℝ, IsProbabilityVector q₀ ∧ (∀ y, 0 < q₀ y) ∧
        Tendsto (fun n => (modeTilt 1 tiedData)^[n] q₀) atTop (𝓝 ![a, 1 - a, 0]) := by
    intro a ha0 ha1
    let q₀ : Fin 3 → ℝ := ![a / 2, (1 - a) / 2, 1 / 2]
    have hq₀ : IsProbabilityVector q₀ := by
      refine ⟨fun i => by fin_cases i <;> simp [q₀] <;> linarith, ?_⟩
      simp [Fin.sum_univ_three, q₀]; ring
    have hpos : ∀ y, 0 < q₀ y := fun i => by fin_cases i <;> simp [q₀] <;> linarith
    refine ⟨q₀, hq₀, hpos, ?_⟩
    have hexp0 : Tendsto (fun n : ℕ => exp (-((n : ℝ) / 5))) atTop (𝓝 0) := by
      have hbot : Tendsto (fun n : ℕ => -((n : ℝ) / 5)) atTop atBot := by
        have hfn : (fun n : ℕ => -((n : ℝ) / 5)) = fun n : ℕ => (n : ℝ) * (-1 / 5) :=
          funext fun n => by ring
        rw [hfn]
        exact Tendsto.atTop_mul_const_of_neg (by norm_num) tendsto_natCast_atTop_atTop
      exact tendsto_exp_atBot.comp hbot
    have hZ : ∀ n : ℕ, tiltNorm q₀ tiedData n =
        (1 / 2 : ℝ) * exp ((n : ℝ) * (2 / 5)) * (1 + exp (-((n : ℝ) / 5))) := fun n => by
      have hexp : exp ((n : ℝ) * (1 / 5)) = exp ((n : ℝ) * (2 / 5)) * exp (-((n : ℝ) / 5)) := by
        rw [← exp_add]; congr 1; ring
      unfold tiltNorm
      simp only [Fin.sum_univ_three, q₀, tiedData, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hexp]
      ring
    have hden_lim : Tendsto (fun n : ℕ => (1 : ℝ) + exp (-((n : ℝ) / 5))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hexp0
    rw [tendsto_pi_nhds]
    intro i
    have hiter : ∀ n : ℕ, (modeTilt 1 tiedData)^[n] q₀ i = tilt q₀ tiedData n i := fun n => by
      simpa [modeTilt] using congr_fun (iterate_tiltOp id 1 tiedData hq₀ n) i
    refine Tendsto.congr (fun n => (hiter n).symm) ?_
    fin_cases i
    · have hfn : ∀ n : ℕ, tilt q₀ tiedData n 0 = a / (1 + exp (-((n : ℝ) / 5))) := fun n => by
        rw [tilt_eq, hZ n]
        simp only [q₀, tiedData, Matrix.cons_val_zero]
        have hE : exp ((n : ℝ) * (2 / 5)) ≠ 0 := (exp_pos _).ne'
        have hD : 1 + exp (-((n : ℝ) / 5)) ≠ 0 := by linarith [exp_pos (-((n : ℝ) / 5))]
        field_simp
      have hlim : Tendsto (fun n : ℕ => a / (1 + exp (-((n : ℝ) / 5)))) atTop
          (𝓝 (![a, 1 - a, 0] (0 : Fin 3))) := by
        simpa [Pi.div_def] using
          (tendsto_const_nhds (x := a)).div hden_lim one_ne_zero
      exact hlim.congr fun n => (hfn n).symm
    · have hfn : ∀ n : ℕ, tilt q₀ tiedData n 1 =
          (1 - a) / (1 + exp (-((n : ℝ) / 5))) := fun n => by
        rw [tilt_eq, hZ n]
        simp only [q₀, tiedData, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hE : exp ((n : ℝ) * (2 / 5)) ≠ 0 := (exp_pos _).ne'
        have hD : 1 + exp (-((n : ℝ) / 5)) ≠ 0 := by linarith [exp_pos (-((n : ℝ) / 5))]
        field_simp
      have hlim : Tendsto (fun n : ℕ => (1 - a) / (1 + exp (-((n : ℝ) / 5)))) atTop
          (𝓝 (![a, 1 - a, 0] (1 : Fin 3))) := by
        simpa [Pi.div_def] using
          (tendsto_const_nhds (x := 1 - a)).div hden_lim one_ne_zero
      exact hlim.congr fun n => (hfn n).symm
    · have hfn : ∀ n : ℕ, tilt q₀ tiedData n 2 =
          exp (-((n : ℝ) / 5)) / (1 + exp (-((n : ℝ) / 5))) := fun n => by
        rw [tilt_eq, hZ n]
        simp only [q₀, tiedData, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        have hexp : exp ((n : ℝ) * (1 / 5)) = exp ((n : ℝ) * (2 / 5)) * exp (-((n : ℝ) / 5)) := by
          rw [← exp_add]; congr 1; ring
        rw [hexp]
        have hE : exp ((n : ℝ) * (2 / 5)) ≠ 0 := (exp_pos _).ne'
        have hD : 1 + exp (-((n : ℝ) / 5)) ≠ 0 := by linarith [exp_pos (-((n : ℝ) / 5))]
        field_simp
      have hlim : Tendsto (fun n : ℕ => exp (-((n : ℝ) / 5)) / (1 + exp (-((n : ℝ) / 5)))) atTop
          (𝓝 (![a, 1 - a, 0] (2 : Fin 3))) := by
        simpa [Pi.div_def] using hexp0.div hden_lim one_ne_zero
      exact hlim.congr fun n => (hfn n).symm
  have hmin : IsClosedMinimalAttractingSet (modeTilt 1) tiedData S := by
    refine ⟨hne, hclosed, fun _ h => h.1, himg, hattr, ?_⟩
    intro S' hS'ne hss hS'closed hS'attr
    obtain ⟨r, hrS, hrS'⟩ := Set.exists_of_ssubset hss
    have hopen : IsOpen S'ᶜ := hS'closed.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen r hrS'
    have hrsum : r 0 + r 1 = 1 := by
      have := hrS.1.2; simp only [Fin.sum_univ_three, hrS.2] at this; linarith
    have hr0_le : r 0 ≤ 1 := by linarith [hrS.1.1 1]
    let δ : ℝ := min (1 / 4) (ε / 2)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
    let a' : ℝ := if r 0 ≤ 1 / 2 then r 0 + δ else r 0 - δ
    have ha'0 : 0 < a' := by
      dsimp only [a']; split_ifs <;> linarith [hrS.1.1 0]
    have ha'1 : a' < 1 := by
      dsimp only [a']; split_ifs <;> linarith
    let r' : Fin 3 → ℝ := ![a', 1 - a', 0]
    have hdist : dist r' r < ε := by
      have hle : dist r' r ≤ δ := by
        rw [dist_pi_le_iff hδ0.le]
        intro i
        rw [Real.dist_eq]
        fin_cases i
        · change |a' - r 0| ≤ δ
          dsimp only [a']
          split_ifs <;> simp [abs_of_pos hδ0]
        · change |1 - a' - r 1| ≤ δ
          have : 1 - a' - r 1 = -(a' - r 0) := by linarith
          rw [this, abs_neg]
          dsimp only [a']
          split_ifs <;> simp [abs_of_pos hδ0]
        · change |(0 : ℝ) - r 2| ≤ δ
          rw [hrS.2, sub_self, abs_zero]
          exact hδ0.le
      exact lt_of_le_of_lt hle hδ_lt_ε
    have hr'not : r' ∉ S' := hball hdist
    have hinf_pos : 0 < Metric.infDist r' S' := by
      refine lt_of_le_of_ne Metric.infDist_nonneg ?_
      intro h0
      exact hr'not ((hS'closed.mem_iff_infDist_zero hS'ne).mpr h0.symm)
    obtain ⟨q₀, hq₀, hpos, hlim⟩ := hlim_interior a' ha'0 ha'1
    have hinf_lim : Tendsto (fun n => Metric.infDist ((modeTilt 1 tiedData)^[n] q₀) S')
        atTop (𝓝 (Metric.infDist r' S')) :=
      ((Metric.continuous_infDist_pt S').tendsto r').comp hlim
    have heq0 := tendsto_nhds_unique hinf_lim (hS'attr q₀ hq₀ hpos)
    linarith
  refine ⟨hmin, fun hbig => ?_⟩
  have hss : S ⊂ S ∪ {dirac 2} := by
    refine ⟨Set.subset_union_left, fun h => ?_⟩
    have hmem : dirac (2 : Fin 3) ∈ S := h (Set.mem_union_right _ rfl)
    have h2 := hmem.2
    norm_num [dirac] at h2
  exact hbig.2.2.2.2.2 S hne hss hclosed hattr

end OperatorRelativity

/-! ### 4. Self-consistency, vacuity, and non-vacuity under a named operator -/

section SelfConsistency

variable {Y : Type*} [Fintype Y]

/-- **Strong vacuity theorem.** Let `A` be **any** nonempty set of probability vectors. Then there
exists an update operator family `T` that is idempotent and `0`-contractive (constant in `q`,
globally attracting in one step) at every `p`, whose exact self-consistent set and attracting
self-consistent set both equal `A`. Without naming and restricting the operator class,
self-consistency imposes no constraint on which distributions persist. -/
theorem exists_contractive_selfConsistent_set_eq (A : Set (Y → ℝ))
    (hAprob : ∀ p ∈ A, IsProbabilityVector p) (hAne : A.Nonempty) :
    ∃ T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ),
      (∀ p q, IsProbabilityVector (T p q)) ∧
      (∀ p, ContractingWith 0 (T p)) ∧
      (∀ p q, T p (T p q) = T p q) ∧
      (∀ p, IsSelfConsistent T p ↔ p ∈ A) ∧
      (∀ p, IsAttractingSelfConsistent T p ↔ p ∈ A) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hAne
  let T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ) := fun p _ => if p ∈ A then p else p₀
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    dsimp only [T]
    split_ifs with hp
    · exact hAprob p hp
    · exact hAprob p₀ hp₀
  · intro p
    refine ⟨by norm_num, fun q₁ q₂ => ?_⟩
    simp [T]
  · intro p q
    simp [T]
  · intro p
    constructor
    · intro ⟨_, hfix⟩
      by_contra hp
      have hpeq : p₀ = p := by simpa [T, hp] using hfix
      exact hp (hpeq ▸ hp₀)
    · intro hp
      exact ⟨hAprob p hp, by simp [T, hp]⟩
  · intro p
    constructor
    · intro h
      have hsc := h.toSelfConsistent
      by_contra hp
      have hpeq : p₀ = p := by simpa [T, hp] using hsc.2
      exact hp (hpeq ▸ hp₀)
    · intro hp
      refine ⟨hAprob p hp, by simp [T, hp], fun q₀ _ _ => ?_⟩
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_
      cases n with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply']
        simp [T, hp]

/-- **Continuity obstruction**: if `T` is jointly continuous on `(Y → ℝ) × (Y → ℝ)`, then its
self-consistent set `{p | IsSelfConsistent T p}` is closed in `Y → ℝ`. -/
theorem isClosed_selfConsistent_of_continuous {T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)}
    (hcont : Continuous (Function.uncurry T)) :
    IsClosed {p : Y → ℝ | IsSelfConsistent T p} := by
  have hfix : IsClosed {p : Y → ℝ | T p p = p} :=
    isClosed_eq (hcont.comp (continuous_id.prodMk continuous_id)) continuous_id
  exact isClosed_isProbabilityVector.inter hfix

/-- **Continuous `1/2`-contractive vacuity theorem.** Even after imposing joint continuity in
`(p, q)`, simplex invariance, and strict `1/2`-contractivity in `q` (so `T` does not ignore `q`),
**every** nonempty **closed** subset `A ⊆ Δ(Y)` is still the exact self-consistent and frozen-data
attracting self-consistent set of a `dampedPull (1 / 2)` operator family `T`. Here
`isClosed_selfConsistent_of_continuous` proves closedness; nonemptiness for continuous
simplex-preserving maps on nonempty finite `Y` is Brouwer's fixed-point theorem (not formalized
here). Together, nonempty closed subsets of `Δ(Y)` are the sharp boundary of continuous operator
vacuity. -/
theorem exists_continuous_halfContractive_selfConsistent_set_eq (A : Set (Y → ℝ))
    (hAclosed : IsClosed A) (hAprob : ∀ p ∈ A, IsProbabilityVector p) (hAne : A.Nonempty) :
    ∃ T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ),
      Continuous (Function.uncurry T) ∧
      (∀ p, IsProbabilityVector p → PreservesSimplex (T p)) ∧
      (∀ p, ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) (T p)) ∧
      (∀ p, IsSelfConsistent T p ↔ p ∈ A) ∧
      (∀ p, IsAttractingSelfConsistent T p ↔ p ∈ A) := by
  obtain ⟨p₀, hp₀⟩ := hAne
  have hAne' : A.Nonempty := ⟨p₀, hp₀⟩
  let w : (Y → ℝ) → ℝ := fun p => min 1 (Metric.infDist p A)
  let Φ : (Y → ℝ) → Y → ℝ := fun p y => (1 - w p) * p y + w p * p₀ y
  let T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ) := dampedPull (1 / 2) Φ
  have hw_cont : Continuous w := continuous_const.min (Metric.continuous_infDist_pt A)
  have hw_nonneg : ∀ p, 0 ≤ w p := fun p => le_min zero_le_one Metric.infDist_nonneg
  have hw_le_one : ∀ p, w p ≤ 1 := fun p => min_le_left _ _
  have hw_zero_iff : ∀ p, w p = 0 ↔ p ∈ A := fun p => by
    simp only [w, min_eq_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h0, _⟩)
      · norm_num at h1
      · exact (hAclosed.mem_iff_infDist_zero hAne').mpr h0
    · intro hp
      right
      have h0 : Metric.infDist p A = 0 := (hAclosed.mem_iff_infDist_zero hAne').mp hp
      exact ⟨h0, by linarith⟩
  have hΦ_prob : ∀ p, IsProbabilityVector p → IsProbabilityVector (Φ p) := fun p hp => by
    have h0 := hw_nonneg p
    have h1 := hw_le_one p
    refine ⟨fun y => add_nonneg (mul_nonneg (by linarith) (hp.1 y))
        (mul_nonneg h0 ((hAprob p₀ hp₀).1 y)), ?_⟩
    simp only [Φ, sum_add_distrib, ← mul_sum, hp.2, (hAprob p₀ hp₀).2]
    ring
  have hΦ_fix_iff : ∀ p, Φ p = p ↔ p ∈ A := fun p => by
    constructor
    · intro h
      by_contra hpA
      have hwpos : 0 < w p := lt_of_le_of_ne (hw_nonneg p) (Ne.symm (mt (hw_zero_iff p).mp hpA))
      have hpeq : p = p₀ := by
        funext y
        have hy := congr_fun h y
        dsimp only [Φ] at hy
        have : w p * (p₀ y - p y) = 0 := by linarith
        have hsub : p₀ y - p y = 0 := (mul_eq_zero.mp this).resolve_left hwpos.ne'
        linarith
      exact hpA (hpeq ▸ hp₀)
    · intro hpA
      have hw0 : w p = 0 := (hw_zero_iff p).mpr hpA
      funext y
      simp [Φ, hw0]
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun y => ?_
    change Continuous fun pq : (Y → ℝ) × (Y → ℝ) =>
      (1 - (1 / 2 : ℝ)) * pq.2 y + (1 / 2 : ℝ) * ((1 - w pq.1) * pq.1 y + w pq.1 * p₀ y)
    have h1 : Continuous fun pq : (Y → ℝ) × (Y → ℝ) => pq.2 y :=
      (continuous_apply y).comp continuous_snd
    have h2 : Continuous fun pq : (Y → ℝ) × (Y → ℝ) => w pq.1 := hw_cont.comp continuous_fst
    have h3 : Continuous fun pq : (Y → ℝ) × (Y → ℝ) => pq.1 y :=
      (continuous_apply y).comp continuous_fst
    fun_prop
  · intro p hp q hq
    have hΦp := hΦ_prob p hp
    refine ⟨fun y => add_nonneg (mul_nonneg (by norm_num) (hq.1 y))
        (mul_nonneg (by norm_num) (hΦp.1 y)), ?_⟩
    simp only [T, dampedPull, sum_add_distrib, ← mul_sum, hq.2, hΦp.2]
    ring
  · intro p
    refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1),
      LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_⟩
    change dist (T p q₁) (T p q₂) ≤ (1 / 2 : ℝ) * dist q₁ q₂
    rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
    intro y
    rw [Real.dist_eq]
    change |((1 - (1 / 2 : ℝ)) * q₁ y + (1 / 2 : ℝ) * Φ p y) -
        ((1 - (1 / 2 : ℝ)) * q₂ y + (1 / 2 : ℝ) * Φ p y)| ≤ (1 / 2 : ℝ) * dist q₁ q₂
    have hsub : ((1 - (1 / 2 : ℝ)) * q₁ y + (1 / 2 : ℝ) * Φ p y) -
        ((1 - (1 / 2 : ℝ)) * q₂ y + (1 / 2 : ℝ) * Φ p y) = (1 / 2 : ℝ) * (q₁ y - q₂ y) := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcoord : |q₁ y - q₂ y| ≤ dist q₁ q₂ := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist q₁ q₂ y
    nlinarith
  · intro p
    constructor
    · intro ⟨_, hfix⟩
      have hΦeq : Φ p = p := by
        funext y
        have hy := congr_fun hfix y
        dsimp only [T, dampedPull] at hy
        linarith
      exact (hΦ_fix_iff p).mp hΦeq
    · intro hpA
      have hΦeq := (hΦ_fix_iff p).mpr hpA
      refine ⟨hAprob p hpA, ?_⟩
      funext y
      simp only [T, dampedPull, hΦeq]; ring
  · intro p
    constructor
    · intro hatt
      have hsc := hatt.toSelfConsistent
      have hΦeq : Φ p = p := by
        funext y
        have hy := congr_fun hsc.2 y
        dsimp only [T, dampedPull] at hy
        linarith
      exact (hΦ_fix_iff p).mp hΦeq
    · intro hpA
      have hΦeq := (hΦ_fix_iff p).mpr hpA
      have hΦp : IsProbabilityVector (Φ p) := by rw [hΦeq]; exact hAprob p hpA
      have hglob := dampedPull_isGlobalAttractingNorm (α := 1 / 2) (Φ := Φ) (p := p)
        (by norm_num) (by norm_num) hΦp
      rw [hΦeq] at hglob
      exact hglob.toFullSupport

/-- **Vacuity corollary.** Every probability vector `p` is uniquely globally attracting and
self-consistent for some idempotent `0`-contractive operator family `T`. -/
theorem every_probVec_attractingSelfConsistent {p : Y → ℝ} (hp : IsProbabilityVector p) :
    ∃ T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ),
      (∀ r, ContractingWith 0 (T r)) ∧
      (∀ r q, T r (T r q) = T r q) ∧
      IsGlobalAttractingNorm T p p ∧
      IsAttractingSelfConsistent T p := by
  let T : (Y → ℝ) → (Y → ℝ) → (Y → ℝ) := fun r _ => r
  have hglob : IsGlobalAttractingNorm T p p := by
    refine ⟨hp, rfl, fun q₀ _ => ?_⟩
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_
    cases n with
    | zero => omega
    | succ k => rw [Function.iterate_succ_apply']
  exact ⟨T, fun _ => ⟨by norm_num, fun _ _ => by simp [T]⟩, fun _ _ => rfl,
    hglob, hglob.toFullSupport⟩

/-- Sanity instance for the vacuity theorem: on `Fin 2`, `p = (3/4, 1/4)` is uniquely attracting
and self-consistent under the constant operator `fun r _ => r`. -/
theorem vacuity_sanity :
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun r _ => r
    IsProbabilityVector p ∧ IsAttractingSelfConsistent T p ∧ fixedNorm T p = {p} := by
  have hp : IsProbabilityVector (![(3 / 4 : ℝ), 1 / 4]) := by
    refine ⟨fun i => by fin_cases i <;> norm_num, ?_⟩
    simp [Fin.sum_univ_two]; norm_num
  have hglob : IsGlobalAttractingNorm (fun r _ => r) (![(3 / 4 : ℝ), 1 / 4]) (![3 / 4, 1 / 4]) :=
    by
    refine ⟨hp, rfl, fun q₀ _ => ?_⟩
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_
    cases n with
    | zero => omega
    | succ k => rw [Function.iterate_succ_apply']
  exact ⟨hp, hglob.toFullSupport, hglob.fixedNorm_eq_singleton⟩

/-- **Exact characterization of self-consistent distributions under `modeTilt`.**
For any nonzero strength `β ≠ 0`, a probability vector `p` is fixed by `modeTilt β p` iff `p` is
constant on its support (`∀ i j, p i ≠ 0 → p j ≠ 0 → p i = p j`). -/
theorem isSelfConsistent_modeTilt_iff {β : ℝ} (hβ : β ≠ 0) {p : Y → ℝ}
    (hp : IsProbabilityVector p) :
    IsSelfConsistent (modeTilt β) p ↔ ∀ i j, p i ≠ 0 → p j ≠ 0 → p i = p j := by
  constructor
  · intro ⟨_, hfix⟩ i j hi hj
    have hZ : 0 < tiltNorm p p β := tiltNorm_pos hp p β
    have hi_eq := congr_fun hfix i
    have hj_eq := congr_fun hfix j
    simp only [modeTilt, tiltOp, id_eq, tilt_eq] at hi_eq hj_eq
    have hexpi : exp (β * p i) = tiltNorm p p β := by
      have h1 : p i * exp (β * p i) = p i * tiltNorm p p β := by
        calc p i * exp (β * p i) = p i * exp (β * p i) / tiltNorm p p β * tiltNorm p p β :=
              (div_mul_cancel₀ _ hZ.ne').symm
          _ = p i * tiltNorm p p β := by rw [hi_eq]
      exact mul_left_cancel₀ hi h1
    have hexpj : exp (β * p j) = tiltNorm p p β := by
      have h1 : p j * exp (β * p j) = p j * tiltNorm p p β := by
        calc p j * exp (β * p j) = p j * exp (β * p j) / tiltNorm p p β * tiltNorm p p β :=
              (div_mul_cancel₀ _ hZ.ne').symm
          _ = p j * tiltNorm p p β := by rw [hj_eq]
      exact mul_left_cancel₀ hj h1
    have hmul : β * p i = β * p j := exp_injective (hexpi.trans hexpj.symm)
    exact mul_left_cancel₀ hβ hmul
  · intro hconst
    refine ⟨hp, ?_⟩
    have hexists : ∃ k, p k ≠ 0 := by
      by_contra h
      push Not at h
      have hsum : ∑ y, p y = 0 := sum_eq_zero fun y _ => h y
      linarith [hp.2]
    obtain ⟨k, hk⟩ := hexists
    have hZ : tiltNorm p p β = exp (β * p k) := by
      unfold tiltNorm
      calc ∑ y, p y * exp (β * p y)
          = ∑ y, p y * exp (β * p k) := sum_congr rfl fun y _ => by
            by_cases hy : p y = 0
            · simp [hy]
            · rw [hconst y k hy hk]
        _ = (∑ y, p y) * exp (β * p k) := (sum_mul ..).symm
        _ = exp (β * p k) := by rw [hp.2, one_mul]
    funext y
    simp only [modeTilt, tiltOp, id_eq, tilt_eq, hZ]
    by_cases hy : p y = 0
    · simp [hy]
    · rw [hconst y k hy hk, mul_div_cancel_right₀ _ (exp_pos _).ne']

/-- **Exact characterization of attracting self-consistent norms under plurality tilting.**
For `β > 0`, a probability vector `p` is attracting self-consistent under `modeTilt β` iff `p` is
a pure vertex `dirac k`. Uniform distributions on two or more states are fixed points of their own
plurality tilt, yet they fail to attract perturbed full-support distributions. -/
theorem isAttractingSelfConsistent_modeTilt_iff [DecidableEq Y] {β : ℝ} (hβ : 0 < β) {p : Y → ℝ}
    (hp : IsProbabilityVector p) :
    IsAttractingSelfConsistent (modeTilt β) p ↔ ∃ k : Y, p = dirac k := by
  constructor
  · intro hatt
    have hconst : ∀ i j, p i ≠ 0 → p j ≠ 0 → p i = p j :=
      (isSelfConsistent_modeTilt_iff hβ.ne' hp).mp hatt.toSelfConsistent
    have hexists : ∃ k, p k ≠ 0 := by
      by_contra h
      push Not at h
      have hsum : ∑ y, p y = 0 := sum_eq_zero fun y _ => h y
      linarith [hp.2]
    obtain ⟨k, hk⟩ := hexists
    -- No second state `j ≠ k` can carry positive mass: otherwise a full-support start with twice
    -- as much weight on `k` as on `j` keeps the ratio `2` at every step, contradicting `p k = p j`.
    have huniq : ∀ j, j ≠ k → p j = 0 := by
      intro j hjk
      by_contra hj
      have hpk_eq : p k = p j := hconst k j hk hj
      let w : Y → ℝ := fun y => if y = k then 2 else 1
      let W : ℝ := ∑ y, w y
      have hWpos : 0 < W := sum_pos (fun y _ => by
        dsimp only [w]; split_ifs <;> norm_num) ⟨k, mem_univ k⟩
      let q₀ : Y → ℝ := fun y => w y / W
      have hq₀ : IsProbabilityVector q₀ := by
        refine ⟨fun y => div_nonneg (by dsimp only [w]; split_ifs <;> norm_num) hWpos.le, ?_⟩
        simp only [q₀, ← sum_div]
        exact div_self hWpos.ne'
      have hq₀pos : ∀ y, 0 < q₀ y := fun y =>
        div_pos (by dsimp only [w]; split_ifs <;> norm_num) hWpos
      have hratio : ∀ n : ℕ, (modeTilt β p)^[n] q₀ k = 2 * (modeTilt β p)^[n] q₀ j := by
        intro n
        have hiter := iterate_tiltOp (Y := Y) id β p hq₀ n
        change (tiltOp id β p)^[n] q₀ k = 2 * (tiltOp id β p)^[n] q₀ j
        rw [hiter, tilt_eq, tilt_eq]
        dsimp only [id_eq]
        rw [hpk_eq]
        have hqk : q₀ k = 2 / W := by simp [q₀, w]
        have hqj : q₀ j = 1 / W := by simp [q₀, w, hjk]
        rw [hqk, hqj]
        ring
      have hlimk := tendsto_pi_nhds.mp (hatt.2.2 q₀ hq₀ hq₀pos) k
      have hlimj := (tendsto_pi_nhds.mp (hatt.2.2 q₀ hq₀ hq₀pos) j).const_mul (2 : ℝ)
      have hlimk' : Tendsto (fun n => 2 * (modeTilt β p)^[n] q₀ j) atTop (𝓝 (p k)) :=
        hlimk.congr fun n => hratio n
      have h2eq : p k = 2 * p j := tendsto_nhds_unique hlimk' hlimj
      have hpkpos : 0 < p k := lt_of_le_of_ne (hp.1 k) (Ne.symm hk)
      linarith
    refine ⟨k, ?_⟩
    funext y
    unfold dirac
    split_ifs with hy
    · rw [hy]
      have hsum := hp.2
      rw [sum_eq_single k (fun z _ hz => huniq z hz) (fun h => absurd (mem_univ k) h)] at hsum
      exact hsum
    · exact huniq y hy
  · rintro ⟨k, rfl⟩
    refine tiltOp_isFullSupportAttractingNorm_dirac hβ fun y hy => ?_
    simp [dirac, hy]

/-- **Three-way separation on `Fin 3` for the named operator `modeTilt 1`.**
1. `sampleData = (1/2, 3/10, 1/5)` is not self-consistent.
2. `uniformVec 3 = (1/3, 1/3, 1/3)` is self-consistent, yet not attracting self-consistent.
3. `dirac 0 = (1, 0, 0)` is attracting self-consistent. -/
theorem modeTilt_three_way_separation :
    ¬ IsSelfConsistent (modeTilt 1) sampleData ∧
    IsSelfConsistent (modeTilt 1) (uniformVec 3) ∧
    ¬ IsAttractingSelfConsistent (modeTilt 1) (uniformVec 3) ∧
    IsAttractingSelfConsistent (modeTilt 1) (dirac (0 : Fin 3)) := by
  have hunif : IsProbabilityVector (uniformVec 3) := uniformVec_isProbabilityVector (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hsc
    have hconst := (isSelfConsistent_modeTilt_iff one_ne_zero sampleData_isProbabilityVector).mp hsc
    have h01 := hconst 0 1 (by norm_num [sampleData]) (by norm_num [sampleData])
    norm_num [sampleData] at h01
  · exact (isSelfConsistent_modeTilt_iff one_ne_zero hunif).mpr fun _ _ _ _ => rfl
  · intro hatt
    obtain ⟨k, hk⟩ := (isAttractingSelfConsistent_modeTilt_iff one_pos hunif).mp hatt
    have hk_val := congr_fun hk k
    norm_num [uniformVec, dirac] at hk_val
  · exact (isAttractingSelfConsistent_modeTilt_iff one_pos
      (dirac_isProbabilityVector (0 : Fin 3))).mpr ⟨0, rfl⟩

/-- **Non-vacuity for a fixed-anchor smoother**: `dampedPull α (fun _ => ν)` (`0 < α ≤ 1`) has
`ν` as its unique self-consistent distribution, and `ν` is globally attracting. -/
theorem isSelfConsistent_fixedAnchor_iff {α : ℝ} {ν : Y → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hν : IsProbabilityVector ν) {p : Y → ℝ} :
    IsSelfConsistent (dampedPull α (fun _ => ν)) p ↔ p = ν := by
  constructor
  · intro ⟨_, hfix⟩
    funext y
    have hy := congr_fun hfix y
    unfold dampedPull at hy
    nlinarith
  · rintro rfl
    exact ⟨hν, (dampedPull_isGlobalAttractingNorm hα0 hα1 hν).2.1⟩

/-- Sanity instance for `doeblinOp_existsUnique_attractingNorm` and
`isSelfConsistent_fixedAnchor_iff`: on `Fin 2` with the identity kernel and anchor `(3/4, 1/4)`
at `α = 1/2`, the unique globally attracting norm is `(3/4, 1/4)` and `(1/2, 1/2)` is not
self-consistent. -/
theorem doeblinOp_sanity :
    let K : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun _ i j => if i = j then 1 else 0
    let ν : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ => ![3 / 4, 1 / 4]
    (∃! qStar, IsGlobalAttractingNorm (doeblinOp K ν (1 / 2)) (uniformVec 2) qStar) ∧
    IsSelfConsistent (dampedPull (1 / 2) ν) (![3 / 4, 1 / 4]) ∧
    ¬ IsSelfConsistent (dampedPull (1 / 2) ν) (uniformVec 2) := by
  have hν : IsProbabilityVector (![(3 / 4 : ℝ), 1 / 4]) := by
    refine ⟨fun i => by fin_cases i <;> norm_num, ?_⟩
    simp [Fin.sum_univ_two]; norm_num
  have hK : IsColStochastic (fun (i j : Fin 2) => if i = j then (1 : ℝ) else 0) :=
    ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun j => by simp⟩
  refine ⟨doeblinOp_existsUnique_attractingNorm (by norm_num) (by norm_num) hK hν,
    (isSelfConsistent_fixedAnchor_iff (by norm_num) (by norm_num) hν).mpr rfl, ?_⟩
  rw [isSelfConsistent_fixedAnchor_iff (by norm_num) (by norm_num) hν]
  intro h
  have h0 := congr_fun h 0
  norm_num [uniformVec] at h0

/-- **Non-identity `p`-dependent Markov kernel sanity for `doeblinOp_existsUnique_attractingNorm`**:
with column-stochastic `K p = ![![(1 + p 0) / 2, p 0 / 2], ![(1 - p 0) / 2, 1 - p 0 / 2]]`
(which depends genuinely on `p` and is not the identity at `uniformVec 2`) and anchor `p`,
`doeblinOp K id (1 / 2)` has a unique globally attracting probability law at `uniformVec 2`. -/
theorem doeblinOp_nontrivial_sanity :
    let K : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun p =>
      ![![(1 + p 0) / 2, p 0 / 2], ![(1 - p 0) / 2, 1 - p 0 / 2]]
    K (uniformVec 2) 0 1 ≠ 0 ∧
    (∃! qStar, IsGlobalAttractingNorm (doeblinOp K id (1 / 2)) (uniformVec 2) qStar) := by
  dsimp only
  have hK : IsColStochastic
      (![![(1 + uniformVec 2 0) / 2, uniformVec 2 0 / 2],
         ![(1 - uniformVec 2 0) / 2, 1 - uniformVec 2 0 / 2]] : Fin 2 → Fin 2 → ℝ) := by
    refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [uniformVec], fun j => ?_⟩
    fin_cases j
    · simp [Fin.sum_univ_two, uniformVec]; norm_num
    · simp [Fin.sum_univ_two, uniformVec]
  refine ⟨by norm_num [uniformVec],
    doeblinOp_existsUnique_attractingNorm (by norm_num) (by norm_num) hK
      (uniformVec_isProbabilityVector (by norm_num))⟩

/-- Sanity instances for `existsUnique_attractingNorm_of_contracting`,
`fixedSet_nonempty_of_idempotent`, and `exists_fixedNorm_of_monotone`: the contraction
`x ↦ x / 2 + 1` on `ℝ`, the idempotent projection `q ↦ max q 0` on `ℝ`, and the monotone closure
`s ↦ s ∪ {0}` on `Set (Fin 2)`. -/
theorem existence_hypotheses_sanity :
    (∃! qStar : ℝ, (fun _ q : ℝ => q / 2 + 1) 0 qStar = qStar ∧
      ∀ q₀ : ℝ, Tendsto (fun n => (fun q : ℝ => q / 2 + 1)^[n] q₀) atTop (𝓝 qStar)) ∧
    ({q : ℝ | (fun _ q : ℝ => max q 0) 0 q = q}).Nonempty ∧
    (∃ s : Set (Fin 2), s ∪ {0} = s) := by
  have hlip : LipschitzWith (⟨1 / 2, by norm_num⟩ : NNReal) (fun q : ℝ => q / 2 + 1) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq]
    have hsub : x / 2 + 1 - (y / 2 + 1) = (x - y) / 2 := by ring
    rw [hsub, abs_div, abs_two]
    change |x - y| / 2 ≤ (1 / 2 : ℝ) * |x - y|
    linarith
  have hK : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) (fun q : ℝ => q / 2 + 1) :=
    ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), hlip⟩
  refine ⟨existsUnique_attractingNorm_of_contracting (T := fun _ q => q / 2 + 1) (p := 0) hK,
    fixedSet_nonempty_of_idempotent (T := fun _ q => max q 0) (p := 0) (fun q => by simp),
    exists_fixedNorm_of_monotone (L := Set (Fin 2))
      (fun _ => ⟨fun s => s ∪ {(0 : Fin 2)}, fun _ _ h => Set.union_subset_union_left _ h⟩) ∅⟩

end SelfConsistency

end LeanInterp.QueerSpectral
