import LeanInterp.Bridges.WanderingsGeigerInterchange
import LeanInterp.Wanderings.Causal

/-!
# Bridge: approximate abstraction is interventional faithfulness under the mean statistic

Geiger et al. define a graded version of exact transformation (Section 2.4, Definition 41).
Draw a named intervention `i` from a distribution `P`. Solve `L` under `realize i` and `H` under
`target i`. Score the translated low-level solution against the high-level one with a similarity
`Sim`. The expected score (Equation 6) is the degree of approximation. With exact match as `Sim`
it grades Equation (3) (Section 2.4, after Equation 6); with output match it is IIA
(Definition 48).

Wanderings says (Section 6, after Equation 6.25) that its interventional faithfulness "has an
analogue in Causal Abstraction as Approximate Transformation". This file makes that precise.

**Wanderings terms.** The **target** is the system being explained, here the low-level model
`L`. The **proxy** is the explanation, here the high-level model `H`, reached through `τ`. A
**study arm** (Equation 6.22) pairs one edit of target states with one edit of proxy states. Its
**defect residual** `r_δ` (Equation 6.19) is the largest distance between "edit, then translate"
and "translate, then edit".

**The dictionary.** Each named intervention `i` is one study arm. Its target edit sends every
low-level state to the run `Solve(L_{realize i})`. Its proxy edit sends every translated state to
`Solve(H_{target i})` (`interventionStudy`). Then the defect residual of arm `i` is the distance
between the translated low-level run and the high-level run (`interventionStudy_residual`).

**The results.** Let the similarity be `1` minus a distance that is at most `1`, as exact match and
output match are (`exactMatch_eq_one_sub`, `outputMatch_eq_one_sub`).

* `approximationScore_eq_one_sub_expectation`: the score is `1` minus the expected defect residual.
* `approximationScore_uniform_eq`: under the uniform distribution on finitely many interventions,
  the score is `1` minus the mean statistic of the residuals (Equation 6.25 with `T = mean`).
* `isApproximateTransformation_iff_faithful_mean`: under the uniform distribution on finitely
  many interventions, and for `η ≤ 1`, an `η`-approximate abstraction is exactly a
  `(1 - η)`-interventionally faithful interpretation under the mean statistic.
* `approximationScore_ge_of_faithful_max`, `approximateTransformation_of_causallyFaithful`:
  under the max statistic, faithfulness gives a lower bound for every distribution. Causal
  faithfulness implies interventional faithfulness, so it gives the same bound.
* `Toy.max_differs`: the converse of the max bound fails. A score of `1/2` comes with a max
  residual above `1/2` (it is `1`, by `Toy.residuals_eq`).
* `Toy.approximate_of_mean`, `Toy.causallyFaithful_example`: the hypotheses of the equivalence
  and of the causal bound hold.
-/

noncomputable section

namespace Bridges.WanderingsGeiger

open CategoryTheory CausalAbstraction Wanderings MeasureTheory
open scoped ENNReal

universe u v u' v'

variable {VL : Type u} {ValL : VL → Type v} {VH : Type u'} {ValH : VH → Type v'}

/-! ### Similarities as one minus a distance -/

/-- **The exact metric** on translated high-level settings: the discrete metric. -/
def exactMetric : LawvereMetric (Codiscrete (Option (TotalSetting ValH))) :=
  (discreteMetric _).comap Codiscrete.as

/-- The exact metric never exceeds `1`. -/
theorem exactMetric_dist_le_one (a b : Codiscrete (Option (TotalSetting ValH))) :
    (exactMetric (ValH := ValH)).dist a b ≤ 1 :=
  discreteMetric_dist_le_one _ _

/-- The output metric never exceeds `1`. -/
theorem outputMetric_dist_le_one (outputs : Set VH)
    (a b : Codiscrete (Option (TotalSetting ValH))) :
    (outputMetric outputs).dist a b ≤ 1 :=
  discreteMetric_dist_le_one _ _

/-- **Exact match is one minus the exact distance** (Geiger et al., Section 2.4, after
Equation 6). -/
theorem exactMatch_eq_one_sub (a : Option (TotalSetting ValH)) (b : TotalSetting ValH) :
    exactMatch a b = 1 - ((exactMetric (ValH := ValH)).dist (Codiscrete.mk a)
      (Codiscrete.mk (some b))).toReal := by
  classical
  by_cases h : a = some b
  · simp [exactMatch, exactMetric, LawvereMetric.comap, h, (discreteMetric _).dist_self]
  · simp [exactMatch, exactMetric, LawvereMetric.comap, h, discreteMetric_dist_of_ne h]

/-- **Output match is one minus the output distance** (Geiger et al., Definition 48). -/
theorem outputMatch_eq_one_sub (outputs : Set VH) (a : Option (TotalSetting ValH))
    (b : TotalSetting ValH) :
    outputMatch outputs a b = 1 - ((outputMetric outputs).dist (Codiscrete.mk a)
      (Codiscrete.mk (some b))).toReal := by
  classical
  have matchZeroOrOne : outputMatch outputs a b = 0 ∨ outputMatch outputs a b = 1 := by
    unfold outputMatch
    split_ifs <;> simp
  have distZeroOrOne : (outputMetric outputs).dist (Codiscrete.mk a) (Codiscrete.mk (some b)) = 0 ∨
      (outputMetric outputs).dist (Codiscrete.mk a) (Codiscrete.mk (some b)) = 1 :=
    discreteMetric_dist_eq_zero_or_one _ _
  rcases distZeroOrOne with distZero | distOne
  · rw [(outputMetric_dist_eq_zero_iff outputs a b).1 distZero, distZero]
    simp
  · have noMatch : outputMatch outputs a b ≠ 1 := fun hm => by
      have := (outputMetric_dist_eq_zero_iff outputs a b).2 hm
      exact zero_ne_one (this.symm.trans distOne)
    rw [matchZeroOrOne.resolve_right noMatch, distOne]
    simp

/-! ### Expectations of bounded scores -/

/-- The probabilities of a distribution, as real numbers, are summable. -/
theorem pmf_summable_toReal {ι : Type*} (P : PMF ι) : Summable fun i => (P i).toReal :=
  ENNReal.summable_toReal (P.tsum_coe ▸ ENNReal.one_ne_top)

/-- The probabilities of a distribution, as real numbers, sum to `1`. -/
theorem pmf_tsum_toReal {ι : Type*} (P : PMF ι) : ∑' i, (P i).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]

/-- The expectation of `1 - f` is `1 - E f`, for `f` between `0` and `1`. -/
theorem expectation_one_sub {ι : Type*} (P : PMF ι) (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) : expectation P (fun i => 1 - f i) = 1 - expectation P f := by
  have summablePf : Summable fun i => (P i).toReal * f i :=
    (pmf_summable_toReal P).of_nonneg_of_le (fun i => mul_nonneg ENNReal.toReal_nonneg (h0 i))
      fun i => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 i)
  unfold expectation
  simp only [mul_one_sub]
  rw [(pmf_summable_toReal P).tsum_sub summablePf, pmf_tsum_toReal]

/-- The expectation of a nonnegative variable is at most any upper bound of it. -/
theorem expectation_le_of_le {ι : Type*} (P : PMF ι) (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) {M : ℝ}
    (hM : ∀ i, f i ≤ M) : expectation P f ≤ M := by
  have summableP := pmf_summable_toReal P
  have bound : ∀ i, (P i).toReal * f i ≤ (P i).toReal * M :=
    fun i => mul_le_mul_of_nonneg_left (hM i) ENNReal.toReal_nonneg
  calc expectation P f ≤ ∑' i, (P i).toReal * M :=
        Summable.tsum_le_tsum bound
          (summableP.mul_right M |>.of_nonneg_of_le
            (fun i => mul_nonneg ENNReal.toReal_nonneg (h0 i)) bound)
          (summableP.mul_right M)
    _ = M := by rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

/-! ### The study of named interventions -/

section Study

variable [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]

/-- **The study of named interventions.** Arm `i` edits every low-level state to the run
`Solve(L_{realize i})` and every translated state to `some (Solve(H_{target i}))`. The cases are
any nonempty family of base inputs; the edits do not read them, because `realize i` and
`target i` determine the runs. Each arm is one term of Geiger's Equation (6). -/
def interventionStudy (L : CausalModel ValL) (H : CausalModel ValH)
    (τ : TotalSetting ValL → Option (TotalSetting ValH)) {Case : Type*}
    (base : Case → PartialSetting ValL) {ι : Type*}
    (realize : ι → Interventional ValL) (target : ι → Interventional ValH) :
    ι → StudyArm (translation L τ base) :=
  fun i => editArm L τ base (fun _ => (L.intervene (realize i)).solve)
    fun _ => some (H.intervene (target i)).solve

variable {L : CausalModel ValL} {H : CausalModel ValH}
  {τ : TotalSetting ValL → Option (TotalSetting ValH)} {Case : Type*} [Nonempty Case]
  {base : Case → PartialSetting ValL} {ι : Type*}
  {realize : ι → Interventional ValL} {target : ι → Interventional ValH}

/-- **The defect residual of arm `i` is the distance of Equation (6).** It is the distance between
the translated low-level run `τ(Solve(L_{realize i}))` and the high-level run
`Solve(H_{target i})`. -/
theorem interventionStudy_residual (d : LawvereMetric (Codiscrete (Option (TotalSetting ValH))))
    (i : ι) :
    (interventionStudy L H τ base realize target i).residual d (𝟭 _) =
      d.dist (Codiscrete.mk (τ (L.intervene (realize i)).solve))
        (Codiscrete.mk (some (H.intervene (target i)).solve)) := by
  have someCase : Nonempty (Discrete Case) := ⟨⟨Classical.arbitrary Case⟩⟩
  rw [interventionStudy, editArm_residual]
  exact ciSup_const

/-- The residuals of the study, as one family indexed by the interventions. -/
def studyResiduals (L : CausalModel ValL) (H : CausalModel ValH)
    (τ : TotalSetting ValL → Option (TotalSetting ValH)) (base : Case → PartialSetting ValL)
    (realize : ι → Interventional ValL)
    (target : ι → Interventional ValH)
    (d : LawvereMetric (Codiscrete (Option (TotalSetting ValH)))) : ι → ℝ≥0∞ :=
  fun i => (interventionStudy L H τ base realize target i).residual d (𝟭 _)

variable {sim : Option (TotalSetting ValH) → TotalSetting ValH → ℝ}
  {d : LawvereMetric (Codiscrete (Option (TotalSetting ValH)))}

/-- Under a distance bounded by `1`, every residual of the study is at most `1`. -/
theorem studyResiduals_le_one (hd : ∀ a b, d.dist a b ≤ 1) (i : ι) :
    studyResiduals L H τ base realize target d i ≤ 1 := by
  rw [studyResiduals, interventionStudy_residual]
  exact hd _ _

/-- Under a distance bounded by `1`, every residual of the study is finite. -/
theorem studyResiduals_ne_top (hd : ∀ a b, d.dist a b ≤ 1) (i : ι) :
    studyResiduals L H τ base realize target d i ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (studyResiduals_le_one hd i)

/-- **Equation (6) is one minus the expected defect residual.** For a similarity that is `1` minus
a distance bounded by `1`, the score of Equation (6) under expected value is
`1 - E_P[r_δ(i)]`, where `r_δ(i)` is the defect residual of arm `i`. -/
theorem approximationScore_eq_one_sub_expectation (P : PMF ι)
    (hsim : ∀ a b, sim a b = 1 - (d.dist (Codiscrete.mk a) (Codiscrete.mk (some b))).toReal)
    (hd : ∀ a b, d.dist a b ≤ 1) :
    approximationScore expectation P sim τ L H realize target =
      1 - expectation P fun i => (studyResiduals L H τ base realize target d i).toReal := by
  have bounded : ∀ i, (studyResiduals L H τ base realize target d i).toReal ≤ 1 := fun i =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact studyResiduals_le_one (base := base) hd i)
  rw [← expectation_one_sub P _ (fun _ => ENNReal.toReal_nonneg) bounded, approximationScore]
  congr 1
  funext i
  rw [hsim, studyResiduals, interventionStudy_residual]

/-- **Equation (6) under the uniform distribution is one minus the mean statistic**
(Wanderings, Equation 6.25 with `T = mean`). On finitely many interventions drawn uniformly, the
score of Equation (6) is `1 - mean_i r_δ(i)`. -/
theorem approximationScore_uniform_eq [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hsim : ∀ a b, sim a b = 1 - (d.dist (Codiscrete.mk a) (Codiscrete.mk (some b))).toReal)
    (hd : ∀ a b, d.dist a b ≤ 1) :
    approximationScore expectation (uniformPMF Finset.univ Finset.univ_nonempty) sim τ L H
        realize target =
      1 - (meanStatistic (studyResiduals L H τ base realize target d)).toReal := by
  rw [approximationScore_eq_one_sub_expectation (base := base) _ hsim hd,
    expectation_uniformPMF, meanStatistic, ENNReal.toReal_div,
    ENNReal.toReal_sum fun i _ => studyResiduals_ne_top (base := base) hd i,
    ENNReal.toReal_natCast, Finset.card_univ]

/-- **Approximate abstraction is interventional faithfulness under the mean.** Let the similarity
be `1` minus a distance bounded by `1`. Draw finitely many interventions uniformly, and let
`η ≤ 1`. Then `H` is an `η`-approximate transformation of `L` (Definition 41) exactly when the
study of named interventions is `(1 - η)`-interventionally faithful under the mean statistic
(Equation 6.25). -/
theorem isApproximateTransformation_iff_faithful_mean [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hsim : ∀ a b, sim a b = 1 - (d.dist (Codiscrete.mk a) (Codiscrete.mk (some b))).toReal)
    (hd : ∀ a b, d.dist a b ≤ 1) {η : ℝ} (hη : η ≤ 1) :
    IsApproximateTransformation η expectation (uniformPMF Finset.univ Finset.univ_nonempty) sim τ
        L H realize target ↔
      IsInterventionallyFaithful (interventionStudy L H τ base realize target) d (𝟭 _) meanStatistic
        (ENNReal.ofReal (1 - η)) := by
  have meanFinite : meanStatistic (studyResiduals L H τ base realize target d) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun i _ => studyResiduals_ne_top (base := base) hd i)
      (by simp)
  have nonneg : 0 ≤ 1 - η := by linarith
  unfold IsApproximateTransformation IsInterventionallyFaithful
  change _ ↔ meanStatistic (studyResiduals L H τ base realize target d) ≤ _
  rw [approximationScore_uniform_eq (base := base) hsim hd,
    ENNReal.le_ofReal_iff_toReal_le meanFinite nonneg]
  constructor <;> intro h <;> linarith

/-- **Max-statistic faithfulness bounds Equation (6) for every distribution.** If every arm has
defect residual at most `ε` (Equation 6.25 with `T = max`), the score is at least `1 - ε`. -/
theorem approximationScore_ge_of_faithful_max (P : PMF ι)
    (hsim : ∀ a b, sim a b = 1 - (d.dist (Codiscrete.mk a) (Codiscrete.mk (some b))).toReal)
    (hd : ∀ a b, d.dist a b ≤ 1) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (faithful : IsInterventionallyFaithful (interventionStudy L H τ base realize target) d (𝟭 _)
      maxStatistic ε) :
    IsApproximateTransformation (1 - ε.toReal) expectation P sim τ L H realize target := by
  have perArm := (isInterventionallyFaithful_max_iff _ d (𝟭 _) ε).1 faithful
  have expectedBound :
      expectation P (fun i => (studyResiduals L H τ base realize target d i).toReal)
      ≤ ε.toReal :=
    expectation_le_of_le P _ (fun _ => ENNReal.toReal_nonneg) fun i =>
      ENNReal.toReal_mono hε (perArm i)
  unfold IsApproximateTransformation
  rw [approximationScore_eq_one_sub_expectation (base := base) P hsim hd]
  linarith

/-- **Causal faithfulness bounds Equation (6).** An `ε`-causally faithful interpretation
(Wanderings, Section 6: Equations 6.8, 6.25 and 6.36 together) is in particular
`ε`-interventionally faithful. Under the max statistic it is therefore a `(1 - ε)`-approximate
transformation for every distribution. -/
theorem approximateTransformation_of_causallyFaithful [Add (Discrete Case)]
    [MeasurableSpace (Discrete Case)] {Effect : Type*} [SeminormedAddCommGroup Effect]
    {dY : LawvereMetric (Codiscrete (Option (TotalSetting ValH)))}
    {noise : Measure (Discrete Case)}
    {effect : Codiscrete (Option (TotalSetting ValH)) → Effect}
    {counterfactualStatistic : (ι × Discrete Case → ℝ≥0∞) → ℝ≥0∞} {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (h : IsCausallyFaithful (translation L τ base)
      (interventionStudy L H τ base realize target) (𝟭 _) dY d noise effect maxStatistic
      counterfactualStatistic ε)
    (P : PMF ι)
    (hsim : ∀ a b, sim a b = 1 - (d.dist (Codiscrete.mk a) (Codiscrete.mk (some b))).toReal)
    (hd : ∀ a b, d.dist a b ≤ 1) :
    IsApproximateTransformation (1 - ε.toReal) expectation P sim τ L H realize target :=
  approximationScore_ge_of_faithful_max (base := base) P hsim hd hε h.interventional

end Study

/-! ### Sanity checks: the bounds are attained, and max and mean differ -/

namespace Toy

/-- The value types of a one-variable model: its single variable takes values in `Bool`. -/
abbrev Val := fun _ : Unit => Bool

/-- The single case has the empty base input, which fixes no variable. -/
def unitBase : Unit → PartialSetting Val := fun _ => 1

/-- Fix the variable to `b`, as a hard intervention that fixes every variable. -/
def fixTo (b : Bool) : Interventional Val := hard (TotalSetting.toPartial fun _ => b)

/-- Fixing every variable leaves one solution: the fixed setting. -/
theorem solve_fixTo (M : CausalModel Val) (b : Bool) :
    (M.intervene (fixTo b)).solve = fun _ => b :=
  solve_of_solutions_eq_singleton (solutions_hard_toPartial M _)

/-- The low-level intervention of name `b` fixes the variable to `b`; every high-level target
fixes it to `true`. So name `true` matches and name `false` does not. -/
theorem residuals_eq (b : Bool) :
    studyResiduals constTrue constTrue (fun v => some v) unitBase fixTo (fun _ => fixTo true)
        exactMetric b
      = if b then 0 else 1 := by
  rw [studyResiduals, interventionStudy_residual, solve_fixTo, solve_fixTo]
  cases b
  · exact discreteMetric_dist_of_ne fun h => by
      have := congrFun (Option.some.inj h) ()
      exact Bool.noConfusion this
  · exact discreteMetric_dist_eq_zero_iff.2 rfl

/-- **Max and mean differ.** On two interventions drawn uniformly, one matching and one not, the
score of Equation (6) is `1/2`, so `H` is a `1/2`-approximate transformation and the study is
`1/2`-faithful under the mean. Yet the max residual is `1`, so the study is not `1/2`-faithful
under the max: the converse of `approximationScore_ge_of_faithful_max` fails. -/
theorem max_differs :
    approximationScore expectation (uniformPMF Finset.univ Finset.univ_nonempty) exactMatch
        (fun v => some v) constTrue constTrue fixTo (fun _ => fixTo true) = 1 / 2 ∧
      IsInterventionallyFaithful
        (interventionStudy constTrue constTrue (fun v => some v) unitBase fixTo fun _ => fixTo true)
        exactMetric (𝟭 _) meanStatistic (1 / 2) ∧
      ¬ IsInterventionallyFaithful
        (interventionStudy constTrue constTrue (fun v => some v) unitBase fixTo fun _ => fixTo true)
        exactMetric (𝟭 _) maxStatistic (1 / 2) := by
  have mean : meanStatistic (studyResiduals constTrue constTrue (fun v => some v) unitBase fixTo
      (fun _ => fixTo true) exactMetric) = 1 / 2 := by
    rw [meanStatistic, Fintype.sum_bool, residuals_eq, residuals_eq]
    simp
  refine ⟨?_, mean.le, fun h => ?_⟩
  · rw [approximationScore_uniform_eq (base := unitBase) exactMatch_eq_one_sub
      exactMetric_dist_le_one, mean]
    norm_num
  · have hfalse := (isInterventionallyFaithful_max_iff _ _ _ _).1 h false
    change studyResiduals constTrue constTrue (fun v => some v) unitBase fixTo (fun _ => fixTo true)
      exactMetric false ≤ 1 / 2 at hfalse
    rw [residuals_eq] at hfalse
    norm_num at hfalse

/-- **The equivalence applies.** The toy study meets every hypothesis of
`isApproximateTransformation_iff_faithful_mean` with `η = 1/2`. Its mean faithfulness then makes
`H` a `1/2`-approximate transformation of `L`. -/
theorem approximate_of_mean :
    IsApproximateTransformation (1 / 2) expectation (uniformPMF Finset.univ Finset.univ_nonempty)
      exactMatch (fun v => some v) constTrue constTrue fixTo (fun _ => fixTo true) := by
  have half : ENNReal.ofReal (1 - 1 / 2) = 1 / 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  refine (isApproximateTransformation_iff_faithful_mean (base := unitBase) exactMatch_eq_one_sub
    exactMetric_dist_le_one (by norm_num)).2 ?_
  rw [half]
  exact max_differs.2.1

/-- **The hypotheses of the causal bound hold.** Take `L = H = constTrue`, the model whose
mechanism always outputs `true`, the identity `τ`, and the same two interventions (fix the
variable to `false`, fix it to `true`) on both sides. Then translating commutes with every edit,
on the nose. So the interpretation is `0`-causally faithful, with zero noise measure and the zero
effect map. `approximateTransformation_of_causallyFaithful` then makes `H` a `1`-approximate
transformation of `L`. -/
theorem causallyFaithful_example :
    letI : Add (Discrete Unit) := ⟨fun a _ => a⟩
    letI : MeasurableSpace (Discrete Unit) := ⊤
    IsCausallyFaithful (translation constTrue (fun v => some v) unitBase)
        (interventionStudy constTrue constTrue (fun v => some v) unitBase fixTo fixTo) (𝟭 _)
        exactMetric exactMetric 0 (fun _ => (0 : ℝ)) maxStatistic maxStatistic 0 ∧
      IsApproximateTransformation 1 expectation (uniformPMF Finset.univ Finset.univ_nonempty)
        exactMatch (fun v => some v) constTrue constTrue fixTo fixTo := by
  let _ : Add (Discrete Unit) := ⟨fun a _ => a⟩
  let _ : MeasurableSpace (Discrete Unit) := ⊤
  have faithful := isCausallyFaithful_zero_of_perfect
    (translation constTrue (fun v => some v) unitBase)
    (interventionStudy constTrue constTrue (fun v => some v) unitBase fixTo fixTo) (𝟭 _)
    exactMetric exactMetric 0 (fun _ => (0 : ℝ))
    (codiscrete_functor_ext fun _ => rfl)
    (fun _ => codiscrete_functor_ext fun _ => rfl)
    (fun _ => codiscrete_functor_ext fun _ => rfl)
  refine ⟨faithful, ?_⟩
  have bound := approximateTransformation_of_causallyFaithful ENNReal.zero_ne_top faithful
    (uniformPMF Finset.univ Finset.univ_nonempty) exactMatch_eq_one_sub exactMetric_dist_le_one
  simpa using bound

end Toy

end Bridges.WanderingsGeiger
