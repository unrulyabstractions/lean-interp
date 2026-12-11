import LeanInterp.Wanderings.Observational
import LeanInterp.CausalAbstraction.ConstructiveAbstraction
import LeanInterp.CausalAbstraction.BijectiveTranslation
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Bridge: Geiger et al.'s exact transformations are strict Wanderings interpretations

Geiger et al. (Section 2.3, Definition 25) compare a low-level causal model `L` with a
high-level model `H` through two maps. The map `τ` translates low-level settings into high-level
settings. The map `ω` translates low-level interventions into high-level interventions. The
diagram commutes when intervening and then translating gives the same solutions as translating
and then intervening (Equation 3).

Rios-Sialer's *Wanderings* (Section 5, Figure 7) compares a target explanation with a proxy
explanation through transports and gaps. An interpretation is **strict** when every gap is an
identity (Equation 5.17).

This file builds the dictionary between the two.

* The low-level model is the target mechanism. Its inputs are the low-level interventions in the
  domain of `ω`, and its observations are solution sets.
* The high-level model is the proxy mechanism. Its inputs are high-level interventions.
* `ω` is the input transport `𝘐𝕏` and `τ`, applied to solution sets, is the observation transport
  `𝘐𝕐`.

All categories are codiscrete (one arrow between any two objects), as in `Wanderings.Production`,
so every gap exists and only the transports carry information.

Main results:

* `geigerInterpretation`: the interpretation induced by `(τ, ω)`.
* `geigerInterpretation_isStrict_iff`: it is strict **exactly when** Equation (3) holds for every
  intervention in the domain of `ω`. No uniqueness of solutions is needed.
* `IsExactTransformation.geigerInterpretation_isStrict`, `isConstructiveAbstraction_iff_isStrict`:
  exact transformations (Definition 25) give strict interpretations, and constructive
  abstractions (Definition 33) are exactly the alignments whose interpretation is strict.
* `discreteMetric`: the Lawvere metric that is `0` on equal points and `1` otherwise.
* `geigerObservationalResidual_eq_zero_iff`, `geigerObservationalResidual_eq_one_iff`: with this
  metric the observational residual `r_o` (Equation 6.7) is `0` when Equation (3) holds on the
  domain of `ω` and `1` when it fails somewhere.
* `translate_geigerInterpretation_isStrict`: every bijective translation (Theorem 30) gives a
  strict interpretation, so the hypothesis of the exact-transformation result is met.
* `Toy.strict_example`, `Toy.not_strict_example`: one strict and one non-strict instance.
-/

noncomputable section

namespace Bridges.WanderingsGeiger

open CategoryTheory CausalAbstraction Wanderings
open scoped ENNReal

universe u v u' v'

/-! ### Two small tools: the discrete metric and functors into codiscrete categories -/

open Classical in
/-- **The discrete metric**: distance `0` between equal points and `1` between different points.
It is a Lawvere metric. With it, the size of a gap only says whether two observations agree. It
is the distance behind every "0/1" score: Geiger's exact match is `1` minus this distance. -/
def discreteMetric (α : Type*) : LawvereMetric α where
  dist a b := if a = b then 0 else 1
  dist_self a := by simp
  triangle a b c := by
    by_cases hab : a = b
    · subst hab
      simp
    · calc (if a = c then 0 else 1 : ℝ≥0∞) ≤ 1 := by split_ifs <;> simp
        _ = if a = b then 0 else 1 := by simp [hab]
        _ ≤ _ := le_self_add

variable {α : Type*}

/-- Two points are at discrete distance `0` exactly when they are equal. -/
@[simp] theorem discreteMetric_dist_eq_zero_iff {a b : α} :
    (discreteMetric α).dist a b = 0 ↔ a = b := by
  classical
  simp only [discreteMetric]
  split_ifs with h <;> simp [h]

/-- Two different points are at discrete distance `1`. -/
theorem discreteMetric_dist_of_ne {a b : α} (h : a ≠ b) : (discreteMetric α).dist a b = 1 := by
  classical
  simp [discreteMetric, h]

/-- Every discrete distance is `0` or `1`. -/
theorem discreteMetric_dist_eq_zero_or_one (a b : α) :
    (discreteMetric α).dist a b = 0 ∨ (discreteMetric α).dist a b = 1 := by
  by_cases h : a = b
  · exact Or.inl (discreteMetric_dist_eq_zero_iff.2 h)
  · exact Or.inr (discreteMetric_dist_of_ne h)

/-- Every discrete distance is at most `1`. -/
theorem discreteMetric_dist_le_one (a b : α) : (discreteMetric α).dist a b ≤ 1 := by
  rcases discreteMetric_dist_eq_zero_or_one a b with h | h <;> simp [h]

/-- The largest discrete distance between two families is `0` exactly when the families agree
everywhere. -/
theorem discreteMetric_supDist_eq_zero_iff {ι : Type*} {f g : ι → α} :
    (discreteMetric α).supDist f g = 0 ↔ ∀ i, f i = g i := by
  simp [LawvereMetric.supDist, ENNReal.iSup_eq_zero]

/-- The largest discrete distance between two families is `1` exactly when they disagree
somewhere. -/
theorem discreteMetric_supDist_eq_one_iff {ι : Type*} {f g : ι → α} :
    (discreteMetric α).supDist f g = 1 ↔ ∃ i, f i ≠ g i := by
  constructor
  · intro h
    by_contra hall
    have agree : ∀ i, f i = g i := fun i => by_contra fun hi => hall ⟨i, hi⟩
    rw [discreteMetric_supDist_eq_zero_iff.2 agree] at h
    exact zero_ne_one h
  · rintro ⟨i, hi⟩
    refine le_antisymm (iSup_le fun j => discreteMetric_dist_le_one _ _) ?_
    rw [← discreteMetric_dist_of_ne hi]
    exact (discreteMetric α).dist_le_supDist f g i

/-- Two functors into a codiscrete category are equal when they agree on objects. Arrows carry no
information there. -/
theorem codiscrete_functor_ext {C : Type*} [Category C] {A : Type*} {F G : C ⥤ Codiscrete A}
    (h : ∀ x, F.obj x = G.obj x) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-! ### The interpretation induced by `(τ, ω)` -/

variable {VL : Type u} {ValL : VL → Type v} {VH : Type u'} {ValH : VH → Type v'}

/-- The low-level interventions on which the partial map `ω` is defined. These are the cases of
the interpretation: one case per intervention that Definition 25 asks to commute. -/
def OmegaDomain (ω : Interventional ValL → Option (Interventional ValH)) : Type _ :=
  {I : Interventional ValL // (ω I).isSome}

/-- `ω` on its domain, as a total function. -/
def omegaOn (ω : Interventional ValL → Option (Interventional ValH)) (I : OmegaDomain ω) :
    Interventional ValH :=
  (ω I.val).get I.property

/-- `omegaOn` returns the value of `ω`. -/
theorem omega_eq_some_omegaOn (ω : Interventional ValL → Option (Interventional ValH))
    (I : OmegaDomain ω) : ω I.val = some (omegaOn ω I) :=
  (Option.some_get I.property).symm

/-- **The target mechanism.** A low-level intervention `I` in the domain of `ω` is sent to the
solution set of the intervened model `L_I` (Definition 8). -/
def lowMechanism (L : CausalModel ValL) (ω : Interventional ValL → Option (Interventional ValH)) :
    Codiscrete (OmegaDomain ω) ⥤ Codiscrete (Set (TotalSetting ValL)) :=
  Codiscrete.functorOfFun fun I => (L.intervene I.val).solutions

/-- **The proxy mechanism.** A high-level intervention `I'` is sent to the solution set of
`H_{I'}`, seen inside the partial settings: `some '' Solve(H_{I'})`. The `some` matches the
partial map `τ`, whose undefined value `none` is Geiger's `⊥` (footnote 5). -/
def highMechanism (H : CausalModel ValH) :
    Codiscrete (Interventional ValH) ⥤ Codiscrete (Set (Option (TotalSetting ValH))) :=
  Codiscrete.functorOfFun fun I' => some '' (H.intervene I').solutions

/-- **The target evaluation.** Each case is its own low-level intervention. -/
def lowEvaluation (ω : Interventional ValL → Option (Interventional ValH)) :
    Discrete (OmegaDomain ω) ⥤ Codiscrete (OmegaDomain ω) :=
  Codiscrete.functor Discrete.as

/-- **The proxy evaluation.** Each case is the high-level intervention `ω(I)`. -/
def highEvaluation (ω : Interventional ValL → Option (Interventional ValH)) :
    Discrete (OmegaDomain ω) ⥤ Codiscrete (Interventional ValH) :=
  Codiscrete.functor fun c => omegaOn ω c.as

/-- **The interpretation induced by an exact transformation's maps** (Wanderings, Figure 7 and
Equation 5.7, under Ideal Prediction 5.3). The input transport is `𝘐𝕏 = ω`. The observation
transport is `𝘐𝕐 = τ`, applied to solution sets. Every gap is the unique arrow of a codiscrete
category. -/
def geigerInterpretation (L : CausalModel ValL) (H : CausalModel ValH)
    (τ : TotalSetting ValL → Option (TotalSetting ValH))
    (ω : Interventional ValL → Option (Interventional ValH)) :
    IdealInterpretation (lowEvaluation ω) (lowMechanism L ω) (highEvaluation ω)
      (highMechanism H) where
  inputTransport := Codiscrete.functorOfFun (omegaOn ω)
  observationTransport := Codiscrete.functorOfFun (Set.image τ)
  evaluationGap := Codiscrete.natTrans
  observationGap := Codiscrete.natTrans
  mechanismGap := Codiscrete.natTrans

variable {L : CausalModel ValL} {H : CausalModel ValH}
  {τ : TotalSetting ValL → Option (TotalSetting ValH)}
  {ω : Interventional ValL → Option (Interventional ValH)}

/-- The mechanism square of `geigerInterpretation` commutes at the intervention `I` exactly when
Equation (3) holds for `I` and `ω(I)`. -/
theorem mechanismSquare_obj_iff (I : OmegaDomain ω) :
    ((lowMechanism L ω ⋙ Codiscrete.functorOfFun (Set.image τ)).obj ⟨I⟩ =
        (Codiscrete.functorOfFun (omegaOn ω) ⋙ highMechanism H).obj ⟨I⟩) ↔
      SolutionsCorrespond τ L I.val H (omegaOn ω I) := by
  change (Codiscrete.mk _ = Codiscrete.mk _) ↔ _
  rw [Codiscrete.mk.injEq]
  rfl

/-- Equation (3) on the whole domain of `ω`, stated with `omegaOn`. -/
theorem commutes_iff_forall_omegaOn :
    (∀ I I', ω I = some I' → SolutionsCorrespond τ L I H I') ↔
      ∀ I : OmegaDomain ω, SolutionsCorrespond τ L I.val H (omegaOn ω I) := by
  constructor
  · intro h I
    exact h I.val _ (omega_eq_some_omegaOn ω I)
  · intro h I I' hI
    have hdom : (ω I).isSome := by simp [hI]
    have := h ⟨I, hdom⟩
    rwa [show omegaOn ω ⟨I, hdom⟩ = I' by simp [omegaOn, hI]] at this

/-- The perfect transport of Equation 5.17 for `geigerInterpretation` is Equation (3) on the
domain of `ω`. The evaluation, analysis and synthesis squares always commute; the mechanism and
observation squares are Equation (3). -/
theorem perfectTransport_iff :
    Interpretation.PerfectTransport (Explanation.ofMechanism (lowEvaluation ω) (lowMechanism L ω))
        (Explanation.ofMechanism (highEvaluation ω) (highMechanism H))
        (Codiscrete.functorOfFun (omegaOn ω)) (Codiscrete.functorOfFun (Set.image τ))
        (Codiscrete.functorOfFun (Set.image τ)) ↔
      ∀ I I', ω I = some I' → SolutionsCorrespond τ L I H I' := by
  rw [commutes_iff_forall_omegaOn]
  constructor
  · intro h I
    exact (mechanismSquare_obj_iff I).1 (congrArg (fun F => F.obj ⟨I⟩) h.mechanism_eq)
  · intro h
    have mechanism : lowMechanism L ω ⋙ Codiscrete.functorOfFun (Set.image τ) =
        Codiscrete.functorOfFun (omegaOn ω) ⋙ highMechanism H :=
      codiscrete_functor_ext fun I => (mechanismSquare_obj_iff I.as).2 (h I.as)
    exact
      { evaluation_eq := codiscrete_functor_ext fun _ => rfl
        observation_eq := codiscrete_functor_ext fun c => (mechanismSquare_obj_iff c.as).2 (h c.as)
        mechanism_eq := mechanism
        analysis_eq := codiscrete_functor_ext fun _ => rfl
        synthesis_eq := codiscrete_functor_ext fun _ => rfl }

/-- **Exact transformations are strict interpretations, and only they are** (Geiger et al.,
Equation 3; Wanderings, Equation 5.17). The interpretation induced by `(τ, ω)` is strict, that is,
all its gaps are identities, exactly when Equation (3) holds for every intervention in the domain
of `ω`. Solutions need not be unique: both sides compare solution sets. -/
theorem geigerInterpretation_isStrict_iff :
    (geigerInterpretation L H τ ω).toInterpretation.IsStrict ↔
      ∀ I I', ω I = some I' → SolutionsCorrespond τ L I H I' := by
  constructor
  · rintro ⟨h, -⟩
    exact perfectTransport_iff.1 h
  · intro hcomm
    refine ⟨perfectTransport_iff.2 hcomm, ?_⟩
    -- Every gap is an arrow of a codiscrete category, so the gaps agree too.
    simp only [IdealInterpretation.toInterpretation, geigerInterpretation,
      Interpretation.ofPerfectTransport]
    congr 1

/-- **Definition 25 gives a strict interpretation.** An exact transformation in the full sense of
Definition 25 (intervention algebras, surjectivity, monotonicity and Equation 3) induces a strict
interpretation. Only its commuting condition is used. -/
theorem _root_.CausalAbstraction.IsExactTransformation.geigerInterpretation_isStrict
    {Ψ : Subsemigroup (Interventional ValL)} {Ψ' : Subsemigroup (Interventional ValH)}
    (h : IsExactTransformation L H Ψ Ψ' τ ω) :
    (geigerInterpretation L H τ ω).toInterpretation.IsStrict :=
  geigerInterpretation_isStrict_iff.2 h.commutes

/-- **Definition 33 gives a strict interpretation.** A constructive abstraction under the
alignment `A` induces a strict interpretation with `τ = τ^π` and `ω = ω^π` (Remark 32), and
conversely. We assume, as `isConstructiveAbstraction_iff` does, that every low-level variable has
two values. -/
theorem isConstructiveAbstraction_iff_isStrict [∀ X, Nonempty (ValL X)]
    [∀ X, Nontrivial (ValL X)] (A : Alignment ValL ValH) :
    IsConstructiveAbstraction L H A ↔
      (geigerInterpretation L H A.tau A.omega).toInterpretation.IsStrict := by
  rw [isConstructiveAbstraction_iff, geigerInterpretation_isStrict_iff]

/-- **Bijective translations give strict interpretations.** Geiger et al.'s Theorem 30 makes the
bijective translation `τ(M)` an exact transformation of `M`, with `ω` the map of Remark 29. So the
hypothesis of `IsExactTransformation.geigerInterpretation_isStrict` holds for every model `M` and
every bijection `τ` of total settings, and the induced interpretation is strict. -/
theorem translate_geigerInterpretation_isStrict {W W' : Type u} {ValW : W → Type u}
    {ValW' : W' → Type u} [∀ X, Nonempty (ValW X)] [∀ X, Nontrivial (ValW' X)]
    (τ : TotalSetting ValW ≃ TotalSetting ValW') (M : CausalModel ValW) :
    (geigerInterpretation M (M.translate τ) (fun v => some (τ v))
        (translationMap τ)).toInterpretation.IsStrict :=
  (translate_isExactTransformation τ M).geigerInterpretation_isStrict

/-! ### Graded: the observational residual under the discrete metric -/

/-- **The observational residual of the induced interpretation** (Wanderings, Equation 6.7):
`r_o = ‖φ𝕐‖`, the largest distance between the translated low-level solution set and the
high-level solution set, over the domain of `ω`. -/
def geigerObservationalResidual (L : CausalModel ValL) (H : CausalModel ValH)
    (τ : TotalSetting ValL → Option (TotalSetting ValH))
    (ω : Interventional ValL → Option (Interventional ValH)) : ℝ≥0∞ :=
  (discreteMetric _).size (geigerInterpretation L H τ ω).toInterpretation.observationGap

/-- The residual spelled out: the largest discrete distance, over the domain of `ω`, between
`τ '' Solve(L_I)` and `some '' Solve(H_{ω(I)})`. -/
theorem geigerObservationalResidual_eq :
    geigerObservationalResidual L H τ ω =
      (discreteMetric _).supDist
        (fun c : Discrete (OmegaDomain ω) =>
          Codiscrete.mk (τ '' (L.intervene c.as.val).solutions))
        fun c => Codiscrete.mk (some '' (H.intervene (omegaOn ω c.as)).solutions) := rfl

/-- **A zero residual is exactly Equation (3).** Under the discrete metric, `r_o = 0` exactly when
Equation (3) holds on the domain of `ω`, that is, exactly when the interpretation is strict. -/
theorem geigerObservationalResidual_eq_zero_iff :
    geigerObservationalResidual L H τ ω = 0 ↔
      ∀ I I', ω I = some I' → SolutionsCorrespond τ L I H I' := by
  rw [geigerObservationalResidual_eq, discreteMetric_supDist_eq_zero_iff,
    commutes_iff_forall_omegaOn]
  constructor
  · intro h I
    exact Codiscrete.mk.inj (h ⟨I⟩)
  · intro h c
    exact congrArg Codiscrete.mk (h c.as)

/-- **A residual of one is a failure of Equation (3).** Under the discrete metric, `r_o = 1`
exactly when some intervention in the domain of `ω` breaks Equation (3). So `r_o` takes only the
values `0` and `1`. -/
theorem geigerObservationalResidual_eq_one_iff :
    geigerObservationalResidual L H τ ω = 1 ↔
      ∃ I I', ω I = some I' ∧ ¬ SolutionsCorrespond τ L I H I' := by
  rw [geigerObservationalResidual_eq, discreteMetric_supDist_eq_one_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.as.val, _, omega_eq_some_omegaOn ω c.as, fun h => hc (congrArg Codiscrete.mk h)⟩
  · rintro ⟨I, I', hI, hfail⟩
    have hdom : (ω I).isSome := by simp [hI]
    refine ⟨⟨⟨I, hdom⟩⟩, fun h => hfail ?_⟩
    have hcorr := Codiscrete.mk.inj h
    rwa [show omegaOn ω ⟨I, hdom⟩ = I' by simp [omegaOn, hI]] at hcorr

/-! ### Sanity checks on a one-variable model -/

namespace Toy

/-- A model with one Boolean variable whose mechanism is the constant `true`. -/
def constTrue : CausalModel fun _ : Unit => Bool := ⟨fun _ _ => true⟩

/-- The only solution of `constTrue` sets the variable to `true`. -/
theorem solutions_constTrue :
    (constTrue.intervene 1).solutions = {fun _ => true} := by
  ext v
  simp only [CausalModel.intervene_one, CausalModel.mem_solutions, constTrue,
    Set.mem_singleton_iff]
  exact ⟨fun h => funext h, fun h X => congrFun h X⟩

open Classical in
/-- The `ω` defined only on the identity intervention, which it sends to the identity. -/
def omegaOnlyId : Interventional (fun _ : Unit => Bool) →
    Option (Interventional fun _ : Unit => Bool) :=
  fun I => if I = 1 then some 1 else none

/-- The `ω` that sends every intervention to the identity intervention. -/
def omegaId : Interventional (fun _ : Unit => Bool) →
    Option (Interventional fun _ : Unit => Bool) :=
  fun _ => some 1

/-- **A strict instance.** The model `constTrue` with `τ` the identity and `ω` constant at the
identity intervention is an exact transformation of itself on the identity intervention. The
induced interpretation is strict, and its observational residual is `0`. -/
theorem strict_example :
    (geigerInterpretation constTrue constTrue (fun v => some v)
        omegaOnlyId).toInterpretation.IsStrict ∧
      geigerObservationalResidual constTrue constTrue (fun v => some v) omegaOnlyId = 0 := by
  have commutes : ∀ I I', omegaOnlyId I = some I' →
      SolutionsCorrespond (fun v => some v) constTrue I constTrue I' := by
    intro I I' h
    unfold omegaOnlyId at h
    split_ifs at h with hI
    cases h
    subst hI
    simp [SolutionsCorrespond]
  exact ⟨geigerInterpretation_isStrict_iff.2 commutes,
    geigerObservationalResidual_eq_zero_iff.2 commutes⟩

/-- **A non-strict instance.** With `τ` the negation, the translated solution `false` is not the
high-level solution `true`. The induced interpretation is not strict, and its observational
residual is `1`. -/
theorem not_strict_example :
    ¬ (geigerInterpretation constTrue constTrue (fun v => some fun X => !(v X))
        omegaId).toInterpretation.IsStrict ∧
      geigerObservationalResidual constTrue constTrue (fun v => some fun X => !(v X))
        omegaId = 1 := by
  have fails : ¬ SolutionsCorrespond (fun v => some fun X => !(v X)) constTrue 1 constTrue 1 := by
    intro h
    have hmem : some (fun _ : Unit => false) ∈ some '' (constTrue.intervene 1).solutions := by
      rw [← h, solutions_constTrue]
      exact ⟨fun _ => true, rfl, rfl⟩
    rw [solutions_constTrue] at hmem
    obtain ⟨w, hw, hsome⟩ := hmem
    rw [Set.mem_singleton_iff] at hw
    subst hw
    have := congrFun (Option.some.inj hsome) ()
    exact Bool.noConfusion this
  refine ⟨fun h => fails (geigerInterpretation_isStrict_iff.1 h 1 1 rfl), ?_⟩
  exact geigerObservationalResidual_eq_one_iff.2 ⟨1, 1, rfl, fails⟩

end Toy

end Bridges.WanderingsGeiger
