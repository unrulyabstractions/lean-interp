import LeanInterp.Bridges.WanderingsGeiger
import LeanInterp.Wanderings.Interventional
import LeanInterp.ConstructiveAbstraction.Examples.Retail

/-!
# Bridge: Zhu et al.'s macro interventions as Wanderings study arms

Zhu, Garrido Mejia and Janzing ask when a macro intervention `ī` on an aggregate `X̄ = p(X)` has
a definite effect. Their answer adds a **macro noise** `q(x, n)` and asks an implementation `i`
of `ī` to keep it fixed (Definition 3). A macro model `M̄` is well-defined when it predicts the
macro effect of every implementation (Definition 5, criterion 2).

Wanderings (Section 6) measures how far an interpretation commutes with paired edits. This file
reads Zhu's setting as one such interpretation.

**The dictionary.** Cases are micro noise values `n`. The target state of `n` is the micro
solution with its noise, `(s(n), n)`. The state alignment is `(x, n) ↦ (p(x), q(x, n))`
(`zhuAlign`). An implementation `i` of `ī` is the arm whose target edit re-solves the micro model
under `i` and whose proxy edit re-solves the macro model under `ī` at the same macro noise
(`zhuArm`). We compare macro states and macro noise with the discrete metric (`fullMetric`), or
macro states alone (`macroMetric`).

**The results.**

* `zhuArm_residual_eq_zero_iff`: the defect of an arm is zero exactly when the macro model
  predicts the macro effect (criterion 2 of Definition 5) and the macro noise is preserved
  (criterion 2 of Definition 3). For an implementation only the first condition remains.
* `zhuArm_residual_eq_zero_of_factorization`: Theorem 4 closes the gap. Under Equation (4) and
  macro uniqueness every implementation arm has zero defect.
* `consistent_iff_faithful`: criterion 2 of Definition 5 is exactly `0`-interventional
  faithfulness of the study of all implementations, under the max statistic.
* `exists_residual_ne_zero_of_ill_defined`: an ill-defined macro intervention has an
  implementation arm with a nonzero gap, for every macro model.
* `Retail.trivialNoise_gap` and `Retail.canonicalNoise_closes`: in Zhu's retail example, the
  trivial macro noise leaves a gap that no macro model closes; the macro noise of Equation (3)
  closes it, and the study of its implementations is `0`-faithful (`Retail.raiseSales_faithful`).
-/

noncomputable section

namespace Bridges.WanderingsZhu

open CategoryTheory ConstructiveAbstraction Wanderings Bridges.WanderingsGeiger
open scoped ENNReal

variable {X N Xbar Nbar : Type*} [Nonempty X] [Nonempty Xbar]

/-! ### The interpretation and its arms -/

/-- **The state alignment** `(x, n) ↦ (p(x), q(x, n))`: aggregate the state and read the macro
noise. -/
def zhuAlign (p : X → Xbar) (q : X → N → Nbar) : X × N → Xbar × Nbar :=
  fun w => (p w.fst, q w.fst w.snd)

/-- **The micro explanation.** The case `n` reaches the micro solution with its noise,
`(s(n), n)`, and we observe the whole state. -/
def microRuns (M : SCM X N) : StatefulMechanism (Discrete N) (Codiscrete (X × N))
    (Codiscrete (X × N)) where
  state := Discrete.functor fun n => Codiscrete.mk (M.solution n, n)
  readout := 𝟭 _

/-- **The macro explanation.** The case `n` reaches the macro solution at the macro noise
`n̄ = q(s(n), n)`, with that noise. -/
def macroRuns (M : SCM X N) (q : X → N → Nbar) (Mbar : SCM Xbar Nbar) :
    StatefulMechanism (Discrete N) (Codiscrete (Xbar × Nbar)) (Codiscrete (Xbar × Nbar)) where
  state := Discrete.functor fun n =>
    Codiscrete.mk (Mbar.solution (q (M.solution n) n), q (M.solution n) n)
  readout := 𝟭 _

/-- **The interpretation of a micro model by a macro model.** Both transports are the state
alignment. Every gap is the unique arrow of a codiscrete category. -/
def zhuInterpretation (M : SCM X N) (p : X → Xbar) (q : X → N → Nbar) (Mbar : SCM Xbar Nbar) :
    StatefulInterpretation (microRuns M) (macroRuns M q Mbar) where
  stateTransport := Codiscrete.functorOfFun (zhuAlign p q)
  observationTransport := Codiscrete.functorOfFun (zhuAlign p q)
  stateGap := Codiscrete.natTrans
  readoutGap := Codiscrete.natTrans

/-- **The arm of a micro intervention** `i` paired with a macro intervention `ī`
(Equation 6.22). The target edit re-solves the micro model under `i` at the same noise. The proxy
edit re-solves the macro model under `ī` at the same macro noise. -/
def zhuArm (M : SCM X N) (p : X → Xbar) (q : X → N → Nbar) (Mbar : SCM Xbar Nbar)
    (ibar : Xbar → Xbar) (i : X → X) : StudyArm (zhuInterpretation M p q Mbar) where
  pairing :=
    { targetEdit := Codiscrete.functorOfFun fun w => ((M.intervene i).solution w.snd, w.snd)
      proxyEdit := Codiscrete.functorOfFun fun w =>
        ((Mbar.intervene ibar).solution w.snd, w.snd) }
  intervened :=
    { stateTransport := Codiscrete.functorOfFun (zhuAlign p q)
      observationTransport := Codiscrete.functorOfFun (zhuAlign p q)
      stateGap := Codiscrete.natTrans
      readoutGap := Codiscrete.natTrans }
  defect := Codiscrete.natTrans

/-- **The full metric**: macro state and macro noise, compared with the discrete metric. -/
def fullMetric : LawvereMetric (Codiscrete (Xbar × Nbar)) :=
  (discreteMetric (Xbar × Nbar)).comap Codiscrete.as

/-- **The macro metric**: macro states alone, compared with the discrete metric. -/
def macroMetric : LawvereMetric (Codiscrete (Xbar × Nbar)) :=
  (discreteMetric Xbar).comap fun w => w.as.fst

/-! ### The defect of an arm -/

variable {M : SCM X N} {p : X → Xbar} {q : X → N → Nbar} {Mbar : SCM Xbar Nbar}
  {ibar : Xbar → Xbar} {i : X → X}

/-- **The defect residual of an arm** (Equation 6.20). For each noise `n` it compares
"intervene in the micro model, then aggregate", `(p(s⁽ⁱ⁾(n)), q(s⁽ⁱ⁾(n), n))`, with "aggregate,
then intervene in the macro model", `(s̄⁽ⁱ̄⁾(n̄), n̄)` at `n̄ = q(s(n), n)`. -/
theorem zhuArm_residual (d : LawvereMetric (Codiscrete (Xbar × Nbar))) :
    (zhuArm M p q Mbar ibar i).residual d (𝟭 _) =
      ⨆ n : Discrete N, d.dist
        (Codiscrete.mk (p ((M.intervene i).solution n.as),
          q ((M.intervene i).solution n.as) n.as))
        (Codiscrete.mk ((Mbar.intervene ibar).solution (q (M.solution n.as) n.as),
          q (M.solution n.as) n.as)) := rfl

/-- **Zero defect is consistency plus noise preservation.** Under the full metric the arm of `i`
and `ī` has zero defect exactly when, for every noise `n`, the macro model predicts the macro
effect, `p(s⁽ⁱ⁾(n)) = s̄⁽ⁱ̄⁾(q(s(n), n))` (Definition 5, criterion 2), and `i` preserves the macro
noise, `q(s⁽ⁱ⁾(n), n) = q(s(n), n)` (Definition 3, criterion 2). -/
theorem zhuArm_residual_eq_zero_iff :
    (zhuArm M p q Mbar ibar i).residual fullMetric (𝟭 _) = 0 ↔
      ∀ n, p ((M.intervene i).solution n) =
          (Mbar.intervene ibar).solution (q (M.solution n) n) ∧
        q ((M.intervene i).solution n) n = q (M.solution n) n := by
  rw [zhuArm_residual, ENNReal.iSup_eq_zero]
  simp only [fullMetric, LawvereMetric.comap, discreteMetric_dist_eq_zero_iff, Prod.mk.injEq]
  exact ⟨fun h n => h ⟨n⟩, fun h n => h n.as⟩

/-- **Under the macro metric, zero defect is consistency alone.** -/
theorem zhuArm_macroResidual_eq_zero_iff :
    (zhuArm M p q Mbar ibar i).residual macroMetric (𝟭 _) = 0 ↔
      ∀ n, p ((M.intervene i).solution n) =
        (Mbar.intervene ibar).solution (q (M.solution n) n) := by
  rw [zhuArm_residual, ENNReal.iSup_eq_zero]
  simp only [macroMetric, LawvereMetric.comap, discreteMetric_dist_eq_zero_iff]
  exact ⟨fun h n => h ⟨n⟩, fun h n => h n.as⟩

/-- **For an implementation the two metrics agree on zero defect.** If `i` implements `ī`, the
arm has zero defect exactly when the macro model predicts the macro effect at every noise. -/
theorem zhuArm_residual_eq_zero_iff_of_implementation (hi : IsImplementation M p q ibar i) :
    (zhuArm M p q Mbar ibar i).residual fullMetric (𝟭 _) = 0 ↔
      ∀ n, p ((M.intervene i).solution n) =
        (Mbar.intervene ibar).solution (q (M.solution n) n) := by
  rw [zhuArm_residual_eq_zero_iff]
  exact ⟨fun h n => (h n).1, fun h n => ⟨h n, hi.noise_preservation n⟩⟩

/-- Zero defect under the full metric gives zero defect under the macro metric. -/
theorem zhuArm_macroResidual_eq_zero_of_residual_eq_zero
    (h : (zhuArm M p q Mbar ibar i).residual fullMetric (𝟭 _) = 0) :
    (zhuArm M p q Mbar ibar i).residual macroMetric (𝟭 _) = 0 :=
  zhuArm_macroResidual_eq_zero_iff.2 fun n => (zhuArm_residual_eq_zero_iff.1 h n).1

/-- **Theorem 4 closes the gap.** If the aggregated mechanism factors through the macro noise
(Equation 4), `i` implements `ī`, and the intervened macro equation has at most one solution at
every macro noise, then the arm of `i` and `ī` has zero defect. -/
theorem zhuArm_residual_eq_zero_of_factorization (hfac : MacroFactorization M p q Mbar)
    (hi : IsImplementation M p q ibar i) (hMbar : ∀ nbar, MacroUnique Mbar ibar nbar) :
    (zhuArm M p q Mbar ibar i).residual fullMetric (𝟭 _) = 0 :=
  (zhuArm_residual_eq_zero_iff_of_implementation hi).2 fun n =>
    macroEffect_eq_macroSolution hfac hi n (hMbar _)

/-! ### Studies of implementations -/

/-- The implementations of the macro interventions in a class `𝓘`: pairs `(ī, i)` with `ī ∈ 𝓘`
and `i` an implementation of `ī`. -/
def Implementations (M : SCM X N) (p : X → Xbar) (q : X → N → Nbar)
    (𝓘 : Set (Xbar → Xbar)) : Type _ :=
  {a : (Xbar → Xbar) × (X → X) // a.fst ∈ 𝓘 ∧ IsImplementation M p q a.fst a.snd}

/-- **The study of all implementations** of the macro interventions in `𝓘` (Equation 6.23). -/
def implementationStudy (M : SCM X N) (p : X → Xbar) (q : X → N → Nbar) (Mbar : SCM Xbar Nbar)
    (𝓘 : Set (Xbar → Xbar)) : Implementations M p q 𝓘 → StudyArm (zhuInterpretation M p q Mbar) :=
  fun a => zhuArm M p q Mbar a.val.fst a.val.snd

/-- **Definition 5, criterion 2, is zero interventional defect.** The macro model predicts the
macro effect of every implementation of every `ī ∈ 𝓘` exactly when the study of all
implementations is `0`-interventionally faithful under the max statistic (Equation 6.25). -/
theorem consistent_iff_faithful {𝓘 : Set (Xbar → Xbar)} :
    (∀ ibar ∈ 𝓘, ∀ i, IsImplementation M p q ibar i →
        ∀ n, p ((M.intervene i).solution n) =
          (Mbar.intervene ibar).solution (q (M.solution n) n)) ↔
      IsInterventionallyFaithful (implementationStudy M p q Mbar 𝓘) fullMetric (𝟭 _)
        maxStatistic 0 := by
  rw [isInterventionallyFaithful_max_iff]
  simp only [nonpos_iff_eq_zero]
  constructor
  · intro h a
    exact (zhuArm_residual_eq_zero_iff_of_implementation a.property.right).2
      (h _ a.property.left _ a.property.right)
  · intro h ibar hibar i hi
    exact (zhuArm_residual_eq_zero_iff_of_implementation hi).1 (h ⟨(ibar, i), hibar, hi⟩)

/-- **A well-defined macro causal model is `0`-interventionally faithful** on the study of all
implementations of its class `𝓘` (Definition 5 and Equation 6.25). -/
theorem faithful_of_isWellDefinedMacroModel {𝓘 : Set (Xbar → Xbar)}
    (h : IsWellDefinedMacroModel M p q Mbar 𝓘) :
    IsInterventionallyFaithful (implementationStudy M p q Mbar 𝓘) fullMetric (𝟭 _)
      maxStatistic 0 :=
  consistent_iff_faithful.1 h.consistent

/-- **An ill-defined macro intervention leaves a gap that no macro model closes.** If `ī` has an
implementation but is not well-defined (Definition 4), then for every macro model `M̄` some
implementation arm has nonzero defect, already under the macro metric. -/
theorem exists_residual_ne_zero_of_ill_defined (hex : ∃ i, IsImplementation M p q ibar i)
    (hill : ¬ IsWellDefinedIntervention M p q ibar) (Mbar : SCM Xbar Nbar) :
    ∃ i, IsImplementation M p q ibar i ∧
      (zhuArm M p q Mbar ibar i).residual macroMetric (𝟭 _) ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  refine hill ⟨hex, fun i i' hi hi' n => ?_⟩
  rw [zhuArm_macroResidual_eq_zero_iff.1 (hall i hi) n,
    zhuArm_macroResidual_eq_zero_iff.1 (hall i' hi') n]

/-! ### The retail example (Zhu et al., Section 4) -/

namespace Retail

open ConstructiveAbstraction.Examples.Retail Linear

/-- **Without a macro noise the gap stays open.** With the trivial macro noise, "raise category
sales by one" has implementations, and for every macro model `M̄` one of them has nonzero
defect. Zhu et al.'s ill-definedness (`naive_ill_defined`) is a nonzero Wanderings gap. -/
theorem trivialNoise_gap (Mbar : SCM Macro Macro) :
    ∃ i, IsImplementation (linearSCM microMap) aggregation trivialNoise raiseSales i ∧
      (zhuArm (linearSCM microMap) aggregation trivialNoise Mbar raiseSales i).residual
        macroMetric (𝟭 _) ≠ 0 :=
  exists_residual_ne_zero_of_ill_defined
    ⟨_, trivial_isImplementation (δ := ![1, 0, 0]) (by
      rw [aggregation_apply]; ext k; fin_cases k <;> simp)⟩
    naive_ill_defined Mbar

/-- **The macro noise of Equation (3) closes the gap.** With the canonical macro noise and the
macro model `Ȳ = β X̄ + n̄`, every implementation of "raise category sales by one" has zero defect.
The implementation "half a unit more of each product" exists (`half_half_isImplementation`), so
this is not vacuous. -/
theorem canonicalNoise_closes {i : Micro → Micro}
    (hi : IsImplementation (linearSCM microMap) aggregation
      (macroNoise microMap aggregation macroMap) raiseSales i) :
    (zhuArm (linearSCM microMap) aggregation (macroNoise microMap aggregation macroMap)
      (linearSCM macroMap) raiseSales i).residual fullMetric (𝟭 _) = 0 :=
  zhuArm_residual_eq_zero_of_factorization linear_factorization hi
    (macroUnique_shift macro_injective _)

/-- The gap closes on a real implementation: half a unit more of each product. -/
theorem halfHalf_closes :
    (zhuArm (linearSCM microMap) aggregation (macroNoise microMap aggregation macroMap)
      (linearSCM macroMap) raiseSales (shiftIntervention ![1 / 2, 1 / 2, 0])).residual
        fullMetric (𝟭 _) = 0 :=
  canonicalNoise_closes half_half_isImplementation

/-- **The retail study is `0`-faithful** (an instance of `consistent_iff_faithful`). With the
canonical macro noise, the study of all implementations of "raise category sales by one" is
`0`-interventionally faithful under the max statistic. -/
theorem raiseSales_faithful :
    IsInterventionallyFaithful
      (implementationStudy (linearSCM microMap) aggregation
        (macroNoise microMap aggregation macroMap) (linearSCM macroMap) {raiseSales})
      fullMetric (𝟭 _) maxStatistic 0 := by
  refine consistent_iff_faithful.1 fun ibar hibar i hi => ?_
  rw [Set.mem_singleton_iff] at hibar
  subst hibar
  exact (zhuArm_residual_eq_zero_iff_of_implementation hi).1 (canonicalNoise_closes hi)

end Retail

end Bridges.WanderingsZhu
