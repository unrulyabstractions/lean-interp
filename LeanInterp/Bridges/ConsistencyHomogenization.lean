import LeanInterp.HallucinationRates.BreadthSeparation
import LeanInterp.Homogenization.Binary
import LeanInterp.Bridges.BehaviorDynamics

/-!
# Is homogenization the price of never hallucinating?

Papers: Rios-Sialer, *Homogenization*, Appendix B.3.3 (consistency on the membership axis);
Kleinberg and Mullainathan, generation in the limit; Panigrahi, Wei and Zhang, *Hallucination
Rates in Language Generation*, Definition 2.3 (breadth) and Theorem 1.4.

**The question.** A generator is **consistent in the limit** on a target language `K` when, on
every enumeration of `K`, every string it names from some step on lies in `K`. Does
consistency force homogenization? We split the question into a membership claim and a breadth
claim, and we state each in the vocabulary of the Homogenization paper.

**The run's behavior distribution.** A generator in the sense of Kleinberg and Mullainathan is
deterministic. At one step it names one string with probability one (a point mass), and a point
mass has zero expected deviance on every axis (`expectedDeviance_pure`). So the per-step reading
is degenerate. We read the model of a run as the **empirical distribution of its outputs**. It
draws one of the steps `1, …, t + 1` uniformly and scores the string named at that step
(`runCharacterization`, `runDefault`, `runDeviance`). Time starts at `1`, so the index `t` of a
run stands for `t + 1` steps.

**Results.**

* (a) **Consistency drives the membership deviance to `0` (proved).** On the membership axis
  `B_K` the run's default behavior is one minus the error fraction (`runDefault_membership`).
  Its expected deviance is `2 err (1 - err)` (`runDeviance_membership`), at most twice the
  error fraction. Finite error drives the default to `1` and the deviance to `0`
  (`tendsto_runDeviance_membership_of_finiteError`). A rate `β` caps the deviance at `2 β` in the
  long run (`eventually_runDeviance_membership_le`). The converse fails: a generator that is
  always wrong also has zero deviance (`ConsistencyHomogenizationExamples.lean`).
* (b) **Consistency coexists with forced mode collapse, and every generator collapses
  (proved).** Let `O` be the set of strings the generator names at any step of the whole infinite
  run. We define the **coverage axis**: it scores each of the first `n + 1` strings of `K` by
  whether it lies in `O`. Its default behavior is the **coverage**, and a run **collapses** when
  the coverage tends to `0`. Under the uniform distribution on those
  strings its default behavior is the density ratio of Definition 2.3 (`coverage_eq_densityRatio`),
  and breadth is its `limsup` (`upperDensity_eq_limsup_coverage`). For the collection of
  Theorem 1.4 (all sets of naturals containing every power of two), every consistent generator
  has a run on which the membership deviance and the coverage both tend to `0`
  (`consistent_generator_collapses`). Yet every generator, however
  often it hallucinates, has a run with coverage tending to `0` (`every_generator_collapses`). We
  read this as follows: on this collection the loss of breadth is no price of consistency.
* (c) **Is breadth ever the price of consistency? (open).** `ConsistencyCostsBreadth` asks for a
  collection where some generator has positive breadth (at any hallucination rate) and some
  generator has finite error, but no generator has both. The order `rank` may be any map into
  `ℕ`, as in Definition 2.3. Theorem 1.4's collection is not a witness
  (`not_isBreadthPriceWitness_supersetsOfPowers`). `BreadthPrice.lean` narrows the question.

`ConsistencyHomogenizationExamples.lean` shows that breadth and the expected deviance on a
chosen content axis do not determine each other.

## Main declarations

* `uniformFin`, `runCharacterization`, `runDefault`, `runDeviance`: the run's empirical behavior.
* `membershipAxis`: the axis `B_K(x) = 1[x ∈ K]` of Appendix B.3.3, on the universe of strings.
* `tendsto_runDeviance_membership_of_finiteError`: result (a).
* `coverageCharacterization`, `coverage`, `coverageDeviance`: the breadth behavior.
* `consistent_generator_collapses`, `every_generator_collapses`: result (b).
* `IsBreadthPriceWitness`, `ConsistencyCostsBreadth`: result (c), stated and open.
-/

namespace LeanInterp.Bridges.ConsistencyHomogenization

open Filter Finset Topology LeanInterp LeanInterp.Homogenization LeanInterp.HallucinationRates

variable {U Y : Type*} {n : ℕ}

/-! ### A point mass has zero deviance -/

/-- **A deterministic response has zero expected deviance on every axis.** The default behavior
of a point mass is the score of its one response, so that response deviates by `0`. A generator
in the limit names one string per step, so its per-step distribution is homogeneous on every
axis, whatever it names. The response type may be infinite, such as the naturals. -/
theorem expectedDeviance_pure (B : BehaviorCharacterization Y n) (y : Y) :
    expectedDeviance (PMF.pure y) B = 0 := by
  have hexp : ∀ f : Y → ℝ, expectation (PMF.pure y) f = f y := by
    intro f
    unfold expectation
    rw [tsum_eq_single y fun b hb => by simp [PMF.pure_apply, hb]]
    simp
  have hdef : defaultBehavior (PMF.pure y) B = B.score y := funext fun i => hexp _
  rw [expectedDeviance, hexp, localDeviance, hdef, deviance]
  have horient : orientation B (B.score y) y = 0 := funext fun i => by simp [orientation]
  rw [horient, rms]
  simp

/-! ### The run's empirical behavior distribution -/

/-- The uniform distribution on `Fin (t + 1)`: each of `t + 1` items has weight `1 / (t + 1)`. -/
noncomputable def uniformFin (t : ℕ) : PMF (Fin (t + 1)) := uniformPMF univ univ_nonempty

/-- The expectation under `uniformFin t` is the average of the `t + 1` values. -/
theorem expectation_uniformFin (t : ℕ) (f : Fin (t + 1) → ℝ) :
    expectation (uniformFin t) f = (∑ i : Fin (t + 1), f i) / (t + 1) := by
  rw [uniformFin, expectation_uniformPMF, card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- **The behavior of a run.** Fix the stream `z` of strings a generator names, with `z s` named at
step `s`. Item `i` of `Fin (t + 1)` stands for step `i + 1`, since time starts at `1`. It scores
the string named at that step by the characterization `B` of strings. -/
def runCharacterization (B : BehaviorCharacterization U n) (z : ℕ → U) (t : ℕ) :
    BehaviorCharacterization (Fin (t + 1)) n where
  score i := B.score (z ((i : ℕ) + 1))
  score_mem i := B.score_mem (z ((i : ℕ) + 1))

/-- **The run's default behavior** after `t + 1` steps: the average score of the strings named at
steps `1, …, t + 1` (Eq. 6 for the empirical distribution of the run). -/
noncomputable def runDefault (B : BehaviorCharacterization U n) (z : ℕ → U) (t : ℕ) : Fin n → ℝ :=
  defaultBehavior (uniformFin t) (runCharacterization B z t)

/-- **The run's expected deviance** after `t + 1` steps (Eq. 13 for the empirical distribution of
the run). -/
noncomputable def runDeviance (B : BehaviorCharacterization U n) (z : ℕ → U) (t : ℕ) : ℝ :=
  expectedDeviance (uniformFin t) (runCharacterization B z t)

/-- The run's default behavior is the plain average `(∑_{s=1}^{t+1} B(z_s)) / (t + 1)`. -/
theorem runDefault_eq (B : BehaviorCharacterization U n) (z : ℕ → U) (t : ℕ) (j : Fin n) :
    runDefault B z t j = (∑ i ∈ range (t + 1), B.score (z (i + 1)) j) / (t + 1) := by
  rw [runDefault, defaultBehavior, expectation_uniformFin]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => B.score (z (i + 1)) j) (t + 1)

/-- A one-axis characterization whose scores are `0` or `1` stays binary along every run. -/
theorem runCharacterization_isBinary {B : BehaviorCharacterization U 1}
    (hB : ∀ x, B.score x 0 = 0 ∨ B.score x 0 = 1) (z : ℕ → U) (t : ℕ) :
    IsBinaryAxis (runCharacterization B z t) := fun _ => hB _

/-- **Gini-Simpson along a run.** On a binary axis the run's expected deviance is `2 μ (1 - μ)`,
where `μ` is the run's default behavior (Appendix B.3.1). A share `μ` of steps deviates by
`1 - μ` and the rest by `μ`. -/
theorem runDeviance_binary {B : BehaviorCharacterization U 1}
    (hB : ∀ x, B.score x 0 = 0 ∨ B.score x 0 = 1) (z : ℕ → U) (t : ℕ) :
    runDeviance B z t = 2 * runDefault B z t 0 * (1 - runDefault B z t 0) :=
  expectedDeviance_binary _ _ (runCharacterization_isBinary hB z t)

/-- On a binary axis the run's expected deviance is at most twice its default behavior. -/
theorem runDeviance_binary_le {B : BehaviorCharacterization U 1}
    (hB : ∀ x, B.score x 0 = 0 ∨ B.score x 0 = 1) (z : ℕ → U) (t : ℕ) :
    runDeviance B z t ≤ 2 * runDefault B z t 0 := by
  rw [runDeviance_binary hB]
  have h0 := (defaultBehavior_mem_Icc (uniformFin t) (runCharacterization B z t) 0).1
  change 0 ≤ runDefault B z t 0 at h0
  nlinarith

/-- **A vanishing default gives a vanishing deviance** on a binary axis. -/
theorem tendsto_runDeviance_of_runDefault {B : BehaviorCharacterization U 1}
    (hB : ∀ x, B.score x 0 = 0 ∨ B.score x 0 = 1) {z : ℕ → U}
    (h : Tendsto (fun t => runDefault B z t 0) atTop (𝓝 0)) :
    Tendsto (fun t => runDeviance B z t) atTop (𝓝 0) := by
  have h2 : Tendsto (fun t => 2 * runDefault B z t 0) atTop (𝓝 0) := by
    simpa using h.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun t => ?_)
    (fun t => runDeviance_binary_le hB z t)
  exact (expectation_nonneg' _ fun y => (localDeviance_mem_Icc _ _ y).1)

/-! ### Result (a): the membership axis -/

/-- **The membership axis** `B_K(x) = 1[x ∈ K]` (Appendix B.3.3), on the universe of strings.
Its score is `membershipBehavior` of the behavior-dynamics bridge. -/
noncomputable def membershipAxis (K : Set U) : BehaviorCharacterization U 1 where
  score x _ := membershipBehavior K x
  score_mem x _ := membershipBehavior_mem K x

/-- The membership axis is binary. -/
theorem membershipAxis_binary (K : Set U) (x : U) :
    (membershipAxis K).score x 0 = 0 ∨ (membershipAxis K).score x 0 = 1 :=
  membershipBehavior_cases K x

/-- **A step is correct exactly when its string lies in `K`.** The output is never a shown string
(Definition 2.1), so the second half of `Correct` is automatic. -/
theorem correct_iff_mem (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) :
    Correct K e G t ↔ G.outputAt e t ∈ K :=
  ⟨fun h => h.1, fun h => ⟨h, fun hs => G.out_notMem _ (mem_prefixList.2 hs)⟩⟩

/-- Reindexing: summing `f (i + 1)` over `i < t` is summing `f s` over steps `1 ≤ s ≤ t`. -/
theorem sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (t : ℕ) :
    ∑ i ∈ range t, f (i + 1) = ∑ s ∈ Icc 1 t, f s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, ← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ t + 1),
      sum_insert (by simp)]
    ring

/-- **Counting correct steps.** Among the steps `1, …, t`, the number whose string lies in `K` is
`t` minus the number of wrong steps. -/
theorem sum_membership_eq (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) :
    ∑ s ∈ Icc 1 t, membershipBehavior K (G.outputAt e s) = t - errorCount K e G t := by
  classical
  have hcard := card_filter_add_card_filter_not (s := Icc 1 t)
    (fun s => Correct K e G s)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hsum : ∑ s ∈ Icc 1 t, membershipBehavior K (G.outputAt e s) =
      ((Icc 1 t).filter fun s => Correct K e G s).card := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold membershipBehavior
    by_cases h : G.outputAt e s ∈ K
    · simp [h, (correct_iff_mem K e G s).2 h]
    · simp [h, mt (correct_iff_mem K e G s).1 h]
  have herr : errorCount K e G t = ((Icc 1 t).filter fun s => ¬ Correct K e G s).card := by
    unfold errorCount; congr
  have hreal : (((Icc 1 t).filter fun s => Correct K e G s).card : ℝ) +
      ((Icc 1 t).filter fun s => ¬ Correct K e G s).card = t := by exact_mod_cast hcard
  rw [hsum, herr]
  linarith

/-- **Appendix B.3.3 along a run: `⟨B_K⟩ = 1 - err`.** After `t + 1` steps the run's default
behavior on the membership axis is one minus the fraction of wrong steps. -/
theorem runDefault_membership (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) :
    runDefault (membershipAxis K) (G.outputAt e) t 0 = 1 - errorFraction K e G (t + 1) := by
  rw [runDefault_eq]
  change (∑ i ∈ range (t + 1), membershipBehavior K (G.outputAt e (i + 1))) / (t + 1) = _
  rw [sum_range_succ_eq_sum_Icc (fun s => membershipBehavior K (G.outputAt e s)),
    sum_membership_eq, errorFraction]
  have ht : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
  rw [ht]
  field_simp

/-- **The membership deviance of a run is `2 err (1 - err)`**, with `err` the error fraction. -/
theorem runDeviance_membership (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) :
    runDeviance (membershipAxis K) (G.outputAt e) t =
      2 * errorFraction K e G (t + 1) * (1 - errorFraction K e G (t + 1)) := by
  rw [runDeviance_binary (membershipAxis_binary K), runDefault_membership]
  ring

/-- **The membership deviance is at most twice the error fraction.** -/
theorem runDeviance_membership_le (K : Set U) (e : ℕ → U) (G : Generator U) (t : ℕ) :
    runDeviance (membershipAxis K) (G.outputAt e) t ≤ 2 * errorFraction K e G (t + 1) := by
  rw [runDeviance_membership]
  have h0 := errorFraction_nonneg K e G (t + 1)
  nlinarith

/-- A nonnegative sequence that is eventually below every `ε > 0` tends to `0`. -/
theorem tendsto_zero_of_eventually_le {f : ℕ → ℝ} (h0 : ∀ t, 0 ≤ f t)
    (h : ∀ ε > 0, ∀ᶠ t in atTop, f t ≤ ε) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => lt_of_lt_of_le ha (h0 t),
    fun a ha => ?_⟩
  filter_upwards [h (a / 2) (by linarith)] with t ht
  linarith

/-- **Rate `0` means the error fraction tends to `0`.** -/
theorem tendsto_errorFraction_of_limsup {K : Set U} {e : ℕ → U} {G : Generator U}
    (h : limsup (errorFraction K e G) atTop ≤ 0) :
    Tendsto (errorFraction K e G) atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_le (errorFraction_nonneg K e G) fun ε hε => ?_
  obtain ⟨T, hT⟩ := (limsup_errorFraction_le_iff K e G 0).1 h ε hε
  filter_upwards [eventually_ge_atTop (max T 1)] with t ht
  have htpos : (0 : ℝ) < t := by
    have : 1 ≤ t := le_trans (le_max_right _ _) ht
    exact_mod_cast this
  have h1 := hT t (le_trans (le_max_left _ _) ht)
  rw [errorFraction, div_le_iff₀ htpos]
  linarith

/-- **Result (a), rate form.** If the long-run error fraction on `(K, e)` is `0`, the run's
default behavior on the membership axis tends to `1` and its expected deviance tends to `0`. -/
theorem tendsto_runDeviance_membership {K : Set U} {e : ℕ → U} {G : Generator U}
    (h : limsup (errorFraction K e G) atTop ≤ 0) :
    Tendsto (fun t => runDefault (membershipAxis K) (G.outputAt e) t 0) atTop (𝓝 1) ∧
      Tendsto (fun t => runDeviance (membershipAxis K) (G.outputAt e) t) atTop (𝓝 0) := by
  have herr : Tendsto (fun t => errorFraction K e G (t + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_errorFraction_of_limsup h)
  constructor
  · simp_rw [runDefault_membership]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub herr
  · simp_rw [runDeviance_membership]
    simpa using (herr.const_mul 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub herr)

/-- **Result (a): consistency in the limit drives the membership deviance to `0`.** A generator with
finite error on `K` (Kleinberg and Mullainathan's consistency in the limit, Definition 2.2 of
Panigrahi, Wei and Zhang) has,
on every enumeration of `K`, a run whose default behavior on the membership axis tends to `1`
and whose expected deviance on that axis tends to `0`. This is the "in the limit" form of
`expectedDeviance_eq_zero_of_default_eq_one`, which says that a default of `1` on a binary axis
gives zero expected deviance. -/
theorem tendsto_runDeviance_membership_of_finiteError {K : Set U} {G : Generator U}
    (hG : G.FiniteError K) {e : ℕ → U} (he : IsEnumeration K e) :
    Tendsto (fun t => runDefault (membershipAxis K) (G.outputAt e) t 0) atTop (𝓝 1) ∧
      Tendsto (fun t => runDeviance (membershipAxis K) (G.outputAt e) t) atTop (𝓝 0) :=
  tendsto_runDeviance_membership
    (Generator.FiniteError.rateAtMost_zero (C := {K}) (fun _ hK => hK ▸ hG) K rfl e he)

/-- **Result (a), quantitative.** A generator that `β`-generates `C` (Definition 2.4) has, for
every target and every enumeration, membership deviance eventually below `2 β + ε`. -/
theorem eventually_runDeviance_membership_le {C : Set (Set U)} {G : Generator U} {β : ℝ}
    (hG : G.RateAtMost C β) {K : Set U} (hK : K ∈ C) {e : ℕ → U} (he : IsEnumeration K e)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, runDeviance (membershipAxis K) (G.outputAt e) t ≤ 2 * β + ε := by
  obtain ⟨T, hT⟩ := (rateAtMost_iff G C β).1 hG K hK e he (ε / 2) (by linarith)
  filter_upwards [eventually_ge_atTop T] with t ht
  have htpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have h1 : errorFraction K e G (t + 1) ≤ β + ε / 2 := by
    rw [errorFraction, div_le_iff₀ htpos]
    exact hT (t + 1) (by omega)
  linarith [runDeviance_membership_le K e G t]

/-- **Sanity check for result (a).** The hypothesis is met by a real generator: the generator of
Theorem 1.4 has finite error on the set of all naturals, which contains every power of two. -/
theorem finiteErrorGenerator_finiteError {K : Set ℕ} (hK : K ∈ supersetsOfPowers) :
    finiteErrorGenerator.FiniteError K :=
  fun e _ => ⟨0, fun t _ => finiteErrorGenerator_correct hK e t⟩

/-! ### Result (b): breadth as a behavior -/

open Classical in
/-- **The coverage axis of a run** (our definition). Fix an order `rank` on strings, the target
`K` and the set `O` of strings the generator ever names. Item `i` of `Fin (n + 1)` stands for the
`i`-th string of `K` in the order, and it scores `1` when the generator names that string. Under
the uniform distribution on the first `n + 1` strings of `K`, this axis asks how much of `K` the
generator covers. Its reference distribution is a distribution over `K`. The set `O` collects
the strings named over the whole infinite run, so coverage is a property of the run as a whole. -/
noncomputable def coverageCharacterization (rank : U → ℕ) (O K : Set U) (n : ℕ) :
    BehaviorCharacterization (Fin (n + 1)) 1 where
  score i _ := if Nat.nth (· ∈ rank '' K) i ∈ rank '' O then 1 else 0
  score_mem i _ := by split_ifs <;> simp

/-- **Coverage** after `n + 1` strings of `K`: the default behavior of the coverage axis. -/
noncomputable def coverage (rank : U → ℕ) (O K : Set U) (n : ℕ) : ℝ :=
  defaultBehavior (uniformFin n) (coverageCharacterization rank O K n) 0

/-- **Coverage deviance** after `n + 1` strings of `K`: the expected deviance of the coverage
axis. -/
noncomputable def coverageDeviance (rank : U → ℕ) (O K : Set U) (n : ℕ) : ℝ :=
  expectedDeviance (uniformFin n) (coverageCharacterization rank O K n)

/-- The coverage axis is binary. -/
theorem coverageCharacterization_isBinary (rank : U → ℕ) (O K : Set U) (n : ℕ) :
    IsBinaryAxis (coverageCharacterization rank O K n) := fun i => by
  simp only [coverageCharacterization]
  split_ifs <;> simp

/-- **Coverage is the density ratio of Definition 2.3.** The share of the first `n + 1` strings
of `K` that the generator names is the default behavior of the coverage axis. -/
theorem coverage_eq_densityRatio (rank : U → ℕ) (O K : Set U) (n : ℕ) :
    coverage rank O K n = densityRatio rank O K (n + 1) := by
  classical
  rw [coverage, defaultBehavior, expectation_uniformFin, densityRatio, densityCount]
  change (∑ i : Fin (n + 1),
      (if Nat.nth (· ∈ rank '' K) i ∈ rank '' O then (1 : ℝ) else 0)) / (n + 1) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun i => if Nat.nth (· ∈ rank '' K) i ∈ rank '' O then (1 : ℝ) else 0) (n + 1),
    sum_boole]
  push_cast
  congr 2

/-- **Breadth is the long-run coverage.** The upper density of Definition 2.3 is the `limsup` of
the coverage. -/
theorem upperDensity_eq_limsup_coverage (rank : U → ℕ) (O K : Set U) :
    upperDensity rank O K = limsup (coverage rank O K) atTop := by
  have h : coverage rank O K = fun n => densityRatio rank O K (n + 1) :=
    funext (coverage_eq_densityRatio rank O K)
  rw [h, upperDensity, limsup_nat_add]

/-- **Gini-Simpson for coverage.** The coverage deviance is `2 c (1 - c)` with `c` the coverage. -/
theorem coverageDeviance_eq (rank : U → ℕ) (O K : Set U) (n : ℕ) :
    coverageDeviance rank O K n = 2 * coverage rank O K n * (1 - coverage rank O K n) :=
  expectedDeviance_binary _ _ (coverageCharacterization_isBinary rank O K n)

/-- **Mode collapse homogenizes the coverage axis.** If the upper density of the named strings in
`K` is `0`, the coverage tends to `0` and so does the coverage deviance. -/
theorem tendsto_coverage_of_upperDensity {rank : U → ℕ} {O K : Set U}
    (h : upperDensity rank O K ≤ 0) :
    Tendsto (coverage rank O K) atTop (𝓝 0) ∧
      Tendsto (coverageDeviance rank O K) atTop (𝓝 0) := by
  have hnonneg : ∀ n, 0 ≤ coverage rank O K n := fun n => by
    rw [coverage_eq_densityRatio]; exact densityRatio_nonneg _ _ _ _
  have hcov : Tendsto (coverage rank O K) atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_le hnonneg fun ε hε => ?_
    have hlt : limsup (densityRatio rank O K) atTop < ε := lt_of_le_of_lt h hε
    have hev := eventually_lt_of_limsup_lt hlt (isBoundedUnder_densityRatio rank O K)
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hev] with n hn
    rw [coverage_eq_densityRatio]
    exact hn.le
  refine ⟨hcov, ?_⟩
  have h2 : Tendsto (fun n => 2 * coverage rank O K n) atTop (𝓝 0) := by
    simpa using hcov.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => ?_)
    (fun n => ?_)
  · rw [coverageDeviance_eq]
    have h1 : coverage rank O K n ≤ 1 := by
      rw [coverage_eq_densityRatio]; exact densityRatio_le_one _ _ _ _
    nlinarith [hnonneg n]
  · rw [coverageDeviance_eq]
    nlinarith [hnonneg n]

/-- **Every generator collapses on the collection of Theorem 1.4.** Against every generator, the
adversary of Theorem 1.4 builds a target in the collection, with an enumeration, on which the
coverage and the coverage deviance tend to `0`. No hypothesis on the error rate is needed: a
generator that hallucinates at every step collapses too. -/
theorem every_generator_collapses (G : Generator ℕ) :
    advLanguage G ∈ supersetsOfPowers ∧ IsEnumeration (advLanguage G) (advEnum G) ∧
      Tendsto (coverage id (outputSet G (advEnum G)) (advLanguage G)) atTop (𝓝 0) ∧
      Tendsto (coverageDeviance id (outputSet G (advEnum G)) (advLanguage G)) atTop (𝓝 0) :=
  ⟨advLanguage_mem G, advEnum_isEnumeration G,
    tendsto_coverage_of_upperDensity (upperDensity_adversary_le G)⟩

/-- **Result (b): a consistent generator has vanishing membership deviance and a collapsed run.**
Let `G` have finite error on every language of Theorem 1.4's collection. On the adversary's run,
the membership default tends to `1`, the membership deviance tends to `0`, and the coverage tends
to `0`: the generator names a vanishing share of the target, and almost every target string is
never named. `finiteErrorGenerator_finiteError` shows that the hypothesis is met. -/
theorem consistent_generator_collapses (G : Generator ℕ)
    (hG : ∀ K ∈ supersetsOfPowers, G.FiniteError K) :
    Tendsto (fun t => runDefault (membershipAxis (advLanguage G)) (G.outputAt (advEnum G)) t 0)
        atTop (𝓝 1) ∧
      Tendsto (fun t => runDeviance (membershipAxis (advLanguage G)) (G.outputAt (advEnum G)) t)
        atTop (𝓝 0) ∧
      Tendsto (coverage id (outputSet G (advEnum G)) (advLanguage G)) atTop (𝓝 0) := by
  obtain ⟨hmem, henum, hcov, -⟩ := every_generator_collapses G
  obtain ⟨h1, h2⟩ := tendsto_runDeviance_membership_of_finiteError (hG _ hmem) henum
  exact ⟨h1, h2, hcov⟩

/-! ### Result (c): is breadth the price of consistency? -/

/-- `C` **witnesses a breadth price** at level `α` for the order `rank`: some generator has finite
error on `C`, some generator generates `C` with upper density `α` (Definition 2.3), and no single
generator does both. On such a collection, breadth must be paid for with hallucinations. -/
def IsBreadthPriceWitness (C : Set (Set U)) (rank : U → ℕ) (α : ℝ) : Prop :=
  GeneratableFiniteError C ∧ (∃ G : Generator U, G.UpperDensityAtLeast C rank α) ∧
    ∀ G : Generator U, (∀ K ∈ C, G.FiniteError K) → ¬ G.UpperDensityAtLeast C rank α

/-- The same with lower density in place of upper density. -/
def IsLowerBreadthPriceWitness (C : Set (Set U)) (rank : U → ℕ) (α : ℝ) : Prop :=
  GeneratableFiniteError C ∧ (∃ G : Generator U, G.LowerDensityAtLeast C rank α) ∧
    ∀ G : Generator U, (∀ K ∈ C, G.FiniteError K) → ¬ G.LowerDensityAtLeast C rank α

/-- **Breadth is sometimes the price of consistency (open).** Some collection of sets of
naturals witnesses a breadth price at a positive level.

Status: **stated, open.** Theorem 1.4's collection is not a witness
(`not_isBreadthPriceWitness_supersetsOfPowers`): there no generator has breadth at all. A witness
needs a collection where hallucinations buy breadth. For the order `rank = id`, the natural
candidate, `ℕ` together with every set `A ∪ F` for `A` the powers of two and `F` finite, is not
a witness either (`BreadthPrice.candidate_not_witness` in `BreadthPrice.lean`). That file also
shows that for this order every witness has level at most `1/2`, is not identifiable in the
limit, and, given Kleinberg and Wei's Theorem 2.5, has level exactly `1/2` if it is countable. -/
def ConsistencyCostsBreadth : Prop :=
  ∃ (C : Set (Set ℕ)) (rank : ℕ → ℕ) (α : ℝ), 0 < α ∧ IsBreadthPriceWitness C rank α

/-- **Lower-density breadth is sometimes the price of consistency (open).** The analogue of
`ConsistencyCostsBreadth` for lower density, the notion closest to the breadth of Kalavasis,
Mehrotra and Velegkas, who ask the generator's support to cover the target eventually.

Status: **stated, open.** For the order `rank = id`, `BreadthPrice.lean` shows that every witness
has level at most `1/2` and is not identifiable in the limit, and that the candidate of
`ConsistencyCostsBreadth` fails. Given Kleinberg and Wei's Theorem 2.6, a countable witness needs
a level above `1/8`. -/
def ConsistencyCostsLowerBreadth : Prop :=
  ∃ (C : Set (Set ℕ)) (rank : ℕ → ℕ) (α : ℝ), 0 < α ∧ IsLowerBreadthPriceWitness C rank α

/-- **Theorem 1.4's collection is not a breadth-price witness.** Its first clause holds (finite
error is possible) but its second fails: no generator, however often it hallucinates, generates
the collection with positive upper density. -/
theorem not_isBreadthPriceWitness_supersetsOfPowers {α : ℝ} (hα : 0 < α) :
    GeneratableFiniteError supersetsOfPowers ∧
      ¬ IsBreadthPriceWitness supersetsOfPowers id α :=
  ⟨supersetsOfPowers_generatableFiniteError,
    fun h => not_generatable_with_upper_density hα h.2.1⟩

/-- **Nor is it a lower-density witness**, since lower density `α` implies upper density `α`. -/
theorem not_isLowerBreadthPriceWitness_supersetsOfPowers {α : ℝ} (hα : 0 < α) :
    ¬ IsLowerBreadthPriceWitness supersetsOfPowers id α := fun h => by
  obtain ⟨G, hG⟩ := h.2.1
  exact not_generatable_with_upper_density hα ⟨G, hG.upper⟩

end LeanInterp.Bridges.ConsistencyHomogenization
