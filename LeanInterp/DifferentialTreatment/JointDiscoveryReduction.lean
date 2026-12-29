import LeanInterp.DifferentialTreatment.DiscoveryInvariance
import LeanInterp.DifferentialTreatment.JointDiscovery
import LeanInterp.KLChain.TwoStage

/-!
# The search over characterizations decouples from the search over groups (CDT paper, Eq. 1)

Eq. 1 searches over groups and over characterizations at once. Here we ask what the search over
characterizations adds. Two properties of the divergence `D` settle the question.

* **Data processing.** Scoring replies never increases `D` (`DataProcessing`). This is a classical
  inequality for total variation and for KL divergence.
* **Lossless scoring.** A characterization that gives distinct replies distinct scores keeps `D`
  unchanged (`LosslessWhenInjective`).

Under the first property no characterization beats the reply laws. So the joint value is at most
the best gap between the reply laws of a group and of its rest
(`jointValue_le_groupSearchValue`). Under both, one characterization `Λ₀` that numbers the replies
is best for every group at once. If `H` contains `Λ₀`, then `(c, Λ₀)` solves the joint problem
exactly when `c` solves the search over groups (`isJointOptimum_iff_isGroupOptimum`).

So a rich `H` makes the search over characterizations trivial. The characterization `Λ₀` only
numbers the replies, and nobody can read it. All the content of the search over `Λ` comes from
asking that `Λ` be interpretable. That restriction has a price. With a restricted `H` the joint
search can name another group than the search over reply laws
(`restricted_family_names_another_group`).

## Main declarations

* `groupGap`, `IsGroupOptimum`, `groupSearchValue`: the search over groups alone.
* `DataProcessing`, `LosslessWhenInjective`: the two properties. `dataProcessing_tv`,
  `lossless_tv`, `dataProcessing_kl`, `lossless_kl`: total variation and KL have both.
* `injectiveAxes`: the characterization that numbers the replies.
* `jointObjective_le_groupGap`, `jointValue_le_groupSearchValue`: the ceiling.
* `isJointOptimum_iff_isGroupOptimum`, `IsJointOptimum.isGroupOptimum`,
  `jointValue_eq_groupSearchValue`, `jointValue_tv_univ`: decoupling.
* `jointOptimum_likelihoodRatio`: the likelihood-ratio axes of the best group also suffice.
* `jointDiscovery_nondegenerate`: a sanity check with three groups.
* `indicatorAxis`, `lawTV_indicatorAxis`, `restricted_family_names_another_group`: without a
  one-to-one characterization the searches need not decouple.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] {K : ℕ}

/-! ### The group search on its own -/

/-- The **group gap** of the choice `c = (G, U)`: the divergence `D₀` between the reply laws of `U`
and of the rest of `G`, before any scoring. -/
noncomputable def groupGap (D₀ : (Y → ℝ) → (Y → ℝ) → ℝ) (w : Finset X → ℝ)
    (p : Finset X → Y → ℝ) (c : Grouping X × Finset X) : ℝ :=
  D₀ (p c.2) (restLaw w p c.1 c.2)

/-- `c` is **a solution of the group search** over `𝒢`: no allowed choice has a larger group
gap. -/
def IsGroupOptimum (D₀ : (Y → ℝ) → (Y → ℝ) → ℝ) (w : Finset X → ℝ) (p : Finset X → Y → ℝ)
    (𝒢 : Set (Grouping X)) (c : Grouping X × Finset X) : Prop :=
  c ∈ groupChoices 𝒢 ∧ ∀ c' ∈ groupChoices 𝒢, groupGap D₀ w p c' ≤ groupGap D₀ w p c

/-- The **group search value**: the largest group gap over `𝒢`. -/
noncomputable def groupSearchValue (D₀ : (Y → ℝ) → (Y → ℝ) → ℝ) (w : Finset X → ℝ)
    (p : Finset X → Y → ℝ) (𝒢 : Set (Grouping X)) : ℝ :=
  sSup (groupGap D₀ w p '' groupChoices 𝒢)

section Reduction

variable {D : LawDivergence K} {D₀ : (Y → ℝ) → (Y → ℝ) → ℝ} {R : (Y → ℝ) → (Y → ℝ) → Prop}
  {w : Finset X → ℝ} {p : Finset X → Y → ℝ} {𝒢 : Set (Grouping X)}
  {H : Set (Characterization Y K)}

/-- **The group search has a solution** as soon as there is a grouping, since the choices are
finite. -/
theorem exists_groupOptimum (D₀ : (Y → ℝ) → (Y → ℝ) → ℝ) (w : Finset X → ℝ)
    (p : Finset X → Y → ℝ) (h𝒢 : 𝒢.Nonempty) : ∃ c, IsGroupOptimum D₀ w p 𝒢 c :=
  Set.exists_max_image _ _ (groupChoices 𝒢).toFinite (groupChoices_nonempty h𝒢)

/-- The group search value is the group gap of any solution, so the supremum is a maximum. -/
theorem groupSearchValue_eq_of_optimum {c : Grouping X × Finset X}
    (opt : IsGroupOptimum D₀ w p 𝒢 c) : groupSearchValue D₀ w p 𝒢 = groupGap D₀ w p c := by
  refine IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ opt.1, ?_⟩
  rintro _ ⟨c', hc', rfl⟩
  exact opt.2 c' hc'

/-- Every group gap is at most the group search value. -/
theorem groupGap_le_groupSearchValue {c : Grouping X × Finset X} (hc : c ∈ groupChoices 𝒢) :
    groupGap D₀ w p c ≤ groupSearchValue D₀ w p 𝒢 :=
  le_csSup ((groupChoices 𝒢).toFinite.image _).bddAbove (Set.mem_image_of_mem _ hc)

/-! ### Divergences that obey data processing -/

variable [Fintype Y]

/-- **Data processing** for a divergence `D` on behavior laws against a divergence `D₀` on reply
laws: scoring replies never increases the divergence. The relation `R` names the pairs of laws on
which it holds. Total variation needs no restriction. KL divergence needs the second law to be
positive wherever the first one is. -/
structure DataProcessing (R : (Y → ℝ) → (Y → ℝ) → Prop) (D : LawDivergence K)
    (D₀ : (Y → ℝ) → (Y → ℝ) → ℝ) : Prop where
  /-- The behavior laws are at most as far apart as the reply laws. -/
  score_le : ∀ (Λ : Characterization Y K) (p q : Y → ℝ), IsProbabilityVector p →
    IsProbabilityVector q → R p q → D (behaviorLaw Λ p) (behaviorLaw Λ q) ≤ D₀ p q

/-- A one-to-one characterization **loses nothing**: it gives different replies different scores,
so the behavior laws are exactly as far apart as the reply laws. -/
def LosslessWhenInjective (D : LawDivergence K) (D₀ : (Y → ℝ) → (Y → ℝ) → ℝ) : Prop :=
  ∀ (Λ : Characterization Y K) (p q : Y → ℝ), Function.Injective Λ.score →
    D (behaviorLaw Λ p) (behaviorLaw Λ q) = D₀ p q

/-- **Injective axes**: every axis gives reply number `n` the score `n / |Y|`. Distinct replies get
distinct scores. The axes only number the replies, so they are not interpretable. -/
noncomputable def injectiveAxes (Y : Type*) [Fintype Y] (K : ℕ) : Characterization Y K where
  score y _ := ((Fintype.equivFin Y y : ℕ) : ℝ) / Fintype.card Y
  score_mem y _ := by
    have below : ((Fintype.equivFin Y y : ℕ) : ℝ) ≤ Fintype.card Y :=
      Nat.cast_le.2 (Fintype.equivFin Y y).isLt.le
    exact ⟨by positivity, div_le_one_of_le₀ below (Nat.cast_nonneg _)⟩

/-- With at least one axis, `injectiveAxes` gives distinct replies distinct scores. -/
theorem injectiveAxes_injective (hK : 0 < K) : Function.Injective (injectiveAxes Y K).score := by
  intro y y' same
  have card : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨y⟩).ne'
  have axis := congrFun same ⟨0, hK⟩
  simp only [injectiveAxes, div_left_inj₀ card, Nat.cast_inj] at axis
  exact (Fintype.equivFin Y).injective (Fin.ext axis)

/-- Under a one-to-one characterization, the behavior law puts the mass of the reply `y` on its
score vector. -/
theorem behaviorLaw_score_of_injective {Λ : Characterization Y K}
    (inj : Function.Injective Λ.score) (p : Y → ℝ) (y : Y) :
    behaviorLaw Λ p (Λ.score y) = p y := by
  have only : (univ.filter fun y' => Λ.score y' = Λ.score y) = {y} := by
    ext y'
    simp [inj.eq_iff]
  rw [behaviorLaw, only, sum_singleton]

/-- **Total variation obeys data processing**, for every pair of laws. -/
theorem dataProcessing_tv :
    DataProcessing (Y := Y) (fun _ _ => True) (lawTV (K := K)) totalVariationDist :=
  ⟨fun Λ p q _ _ _ => lawTV_behaviorLaw_le Λ p q⟩

/-- **Total variation loses nothing under one-to-one scoring.** -/
theorem lossless_tv : LosslessWhenInjective (Y := Y) (lawTV (K := K)) totalVariationDist :=
  fun _ p q inj => lawTV_eq_tv_of_injective inj p q

/-- **KL divergence between two laws on `ℝ^K`**, `∑_z P(z) log(P(z) / Q(z))`. Like `lawTV`, it is
meant for laws with finite support. -/
noncomputable def lawKL (P Q : (Fin K → ℝ) → ℝ) : ℝ := ∑' z, P z * Real.log (P z / Q z)

/-- Between two behavior laws, KL divergence is a finite sum over the score vectors `Λ` takes. -/
theorem lawKL_behaviorLaw (Λ : Characterization Y K) (p q : Y → ℝ) :
    lawKL (behaviorLaw Λ p) (behaviorLaw Λ q) = ∑ z ∈ univ.image Λ.score,
      behaviorLaw Λ p z * Real.log (behaviorLaw Λ p z / behaviorLaw Λ q z) := by
  rw [lawKL, tsum_eq_sum fun z hz => by
    rw [behaviorLaw_eq_zero_of_notMem Λ p hz, zero_mul]]

/-- **KL divergence obeys data processing** whenever the second law is positive wherever the first
one is. This is the data processing inequality of `KLChain/TwoStage.lean`. -/
theorem dataProcessing_kl :
    DataProcessing (Y := Y) KLChain.AbsCont (lawKL (K := K)) klDiv := by
  classical
  refine ⟨fun Λ p q hp hq dominated => ?_⟩
  let channel : Y → {z // z ∈ univ.image Λ.score} → ℝ := fun y z =>
    if Λ.score y = z.val then 1 else 0
  have pushed : ∀ (r : Y → ℝ) (z : {z // z ∈ univ.image Λ.score}),
      behaviorLaw Λ r z.val = ∑ y, r y * channel y z := fun r z => by
    simp only [channel, mul_ite, mul_one, mul_zero, behaviorLaw, sum_filter]
  have rows : ∀ y, ∑ z, channel y z = 1 := fun y => by
    rw [sum_coe_sort (univ.image Λ.score) fun z => if Λ.score y = z then (1 : ℝ) else 0,
      sum_ite_eq, ite_eq_left (mem_image_of_mem _ (mem_univ y))]
  have processed := KLChain.klDiv_pushforward_le hp.1 hq.1
    (fun y z => by simp only [channel]; split_ifs <;> norm_num) rows dominated
  simp_rw [← pushed] at processed
  rw [lawKL_behaviorLaw, ← sum_coe_sort]
  exact processed

/-- **KL divergence loses nothing under one-to-one scoring.** -/
theorem lossless_kl : LosslessWhenInjective (Y := Y) (lawKL (K := K)) klDiv :=
  fun Λ p q inj => by
    rw [lawKL_behaviorLaw, sum_image fun y _ y' _ h => inj h, klDiv]
    simp_rw [behaviorLaw_score_of_injective inj]

/-! ### The search over characterizations decouples -/

/-- **No characterization beats the reply laws.** If `D` obeys data processing on the pair of reply
laws at the choice `c`, the joint objective is at most the group gap, for every `Λ`. -/
theorem jointObjective_le_groupGap (model : IsGroupModel w p) (dp : DataProcessing R D D₀)
    {c : Grouping X × Finset X} (hc : c ∈ groupChoices 𝒢) (valid : R (p c.2) (restLaw w p c.1 c.2))
    (Λ : Characterization Y K) : jointObjective D w p c Λ ≤ groupGap D₀ w p c :=
  dp.score_le Λ _ _ (model.law _ (c.1.nonempty_of_mem_parts hc.2))
    (model.restLaw_isProbabilityVector _ _) valid

/-- Under data processing, the group search value bounds every value of the joint objective. -/
theorem jointValues_le (model : IsGroupModel w p) (dp : DataProcessing R D D₀)
    (valid : ∀ c ∈ groupChoices 𝒢, R (p c.2) (restLaw w p c.1 c.2)) :
    ∀ v ∈ jointValues D w p 𝒢 H, v ≤ groupSearchValue D₀ w p 𝒢 := by
  rintro _ ⟨c, hc, Λ, -, rfl⟩
  exact (jointObjective_le_groupGap model dp hc (valid c hc) Λ).trans
    (groupGap_le_groupSearchValue hc)

/-- With total variation the joint objective is bounded. So the hypothesis of `jointValue_mono`
holds for every set of groupings and every set of characterizations. -/
theorem bddAbove_jointValues_tv {w : Finset X → ℝ} {p : Finset X → Y → ℝ} (model : IsGroupModel w p)
    (𝒢 : Set (Grouping X)) (H : Set (Characterization Y K)) :
    BddAbove (jointValues lawTV w p 𝒢 H) :=
  ⟨_, jointValues_le model dataProcessing_tv fun _ _ => trivial⟩

/-- **Under data processing, the joint value is at most the best gap between reply laws.** This
holds for every set of characterizations. -/
theorem jointValue_le_groupSearchValue (model : IsGroupModel w p) (dp : DataProcessing R D D₀)
    (valid : ∀ c ∈ groupChoices 𝒢, R (p c.2) (restLaw w p c.1 c.2)) (h𝒢 : 𝒢.Nonempty)
    (hH : H.Nonempty) : jointValue D w p 𝒢 H ≤ groupSearchValue D₀ w p 𝒢 :=
  csSup_le ((groupChoices_nonempty h𝒢).image2 hH) (jointValues_le model dp valid)

/-- **The searches decouple.** Suppose `D` obeys data processing and loses nothing under one-to-one
scoring, and `H` contains a one-to-one characterization `Λ₀`. Then `(c, Λ₀)` solves the joint
problem exactly when `c` solves the group search. The same `Λ₀` serves every group, so nothing is
left to search among characterizations. The two properties of `D` are hypotheses, and the conclusion
follows from them at once. For a set `H` without a one-to-one member, use
`jointValue_eq_groupSearchValue_induced` in `JointDiscoveryInduced.lean`. -/
theorem isJointOptimum_iff_isGroupOptimum (model : IsGroupModel w p) (dp : DataProcessing R D D₀)
    (lossless : LosslessWhenInjective D D₀)
    (valid : ∀ c ∈ groupChoices 𝒢, R (p c.2) (restLaw w p c.1 c.2)) {Λ₀ : Characterization Y K}
    (rich : Λ₀ ∈ H) (inj : Function.Injective Λ₀.score) {c : Grouping X × Finset X} :
    IsJointOptimum D w p 𝒢 H c Λ₀ ↔ IsGroupOptimum D₀ w p 𝒢 c := by
  have exact_at : ∀ c, jointObjective D w p c Λ₀ = groupGap D₀ w p c := fun c =>
    lossless Λ₀ _ _ inj
  constructor
  · rintro ⟨⟨hc, -⟩, best⟩
    refine ⟨hc, fun c' hc' => ?_⟩
    rw [← exact_at, ← exact_at]
    exact best c' hc' Λ₀ rich
  · rintro ⟨hc, best⟩
    refine ⟨⟨hc, rich⟩, fun c' hc' Λ' _ => ?_⟩
    rw [exact_at]
    exact (jointObjective_le_groupGap model dp hc' (valid c' hc') Λ').trans (best c' hc')

/-- **Every joint solution names a solution of the group search**, under the same hypotheses,
whatever characterization it comes with. -/
theorem IsJointOptimum.isGroupOptimum (model : IsGroupModel w p) (dp : DataProcessing R D D₀)
    (lossless : LosslessWhenInjective D D₀)
    (valid : ∀ c ∈ groupChoices 𝒢, R (p c.2) (restLaw w p c.1 c.2)) {Λ₀ : Characterization Y K}
    (rich : Λ₀ ∈ H) (inj : Function.Injective Λ₀.score) {c : Grouping X × Finset X}
    {Λ : Characterization Y K} (opt : IsJointOptimum D w p 𝒢 H c Λ) :
    IsGroupOptimum D₀ w p 𝒢 c :=
  ⟨opt.1.1, fun c' hc' => (lossless Λ₀ _ _ inj).symm.trans_le <|
    (opt.2 c' hc' Λ₀ rich).trans <|
      jointObjective_le_groupGap model dp opt.1.1 (valid c opt.1.1) Λ⟩

/-- **The joint value is the best gap between reply laws** when `H` contains a one-to-one
characterization. -/
theorem jointValue_eq_groupSearchValue (model : IsGroupModel w p) (dp : DataProcessing R D D₀)
    (lossless : LosslessWhenInjective D D₀)
    (valid : ∀ c ∈ groupChoices 𝒢, R (p c.2) (restLaw w p c.1 c.2)) {Λ₀ : Characterization Y K}
    (rich : Λ₀ ∈ H) (inj : Function.Injective Λ₀.score) (h𝒢 : 𝒢.Nonempty) :
    jointValue D w p 𝒢 H = groupSearchValue D₀ w p 𝒢 := by
  obtain ⟨c, opt⟩ := exists_groupOptimum D₀ w p h𝒢
  have joint := (isJointOptimum_iff_isGroupOptimum model dp lossless valid rich inj).2 opt
  rw [jointValue_eq_of_optimum joint, groupSearchValue_eq_of_optimum opt]
  exact lossless Λ₀ _ _ inj

/-- **Total variation, all characterizations.** With `D = TV` and at least one axis, the joint
value over every characterization is the largest `TV(p_U, p_¬U)` over the groups of the groupings
in `𝒢`. -/
theorem jointValue_tv_univ (hK : 0 < K) (model : IsGroupModel w p) (h𝒢 : 𝒢.Nonempty) :
    jointValue lawTV w p 𝒢 (Set.univ : Set (Characterization Y K)) =
      groupSearchValue totalVariationDist w p 𝒢 :=
  jointValue_eq_groupSearchValue model dataProcessing_tv lossless_tv (fun _ _ => trivial)
    (Set.mem_univ (injectiveAxes Y K)) (injectiveAxes_injective hK) h𝒢

/-- **The likelihood-ratio characterization of the best group is enough.** Let `c` solve the group
search under total variation. If `H` contains the likelihood-ratio characterization of `c`, that
pair solves the joint problem. Unlike `injectiveAxes`, this characterization depends on the
group. -/
theorem jointOptimum_likelihoodRatio (hK : 0 < K) (model : IsGroupModel w p)
    {c : Grouping X × Finset X} (opt : IsGroupOptimum totalVariationDist w p 𝒢 c)
    (rich : likelihoodRatioAxes (p c.2) (restLaw w p c.1 c.2) ∈ H) :
    IsJointOptimum lawTV w p 𝒢 H c (likelihoodRatioAxes (p c.2) (restLaw w p c.1 c.2)) := by
  have mass : ∑ y, p c.2 y = ∑ y, restLaw w p c.1 c.2 y :=
    (model.law _ (c.1.nonempty_of_mem_parts opt.1.2)).2.trans
      (model.restLaw_isProbabilityVector _ _).2.symm
  refine ⟨⟨opt.1, rich⟩, fun c' hc' Λ' _ => ?_⟩
  rw [jointObjective, jointObjective, discoveryObjective_likelihoodRatio hK mass]
  exact (discoveryObjective_tv_le _ _ Λ').trans (opt.2 c' hc')

end Reduction

/-! ### Sanity check -/

/-- The **constant characterization** gives every reply the score `0` on every axis. -/
def constantAxis (Y : Type*) (K : ℕ) : Characterization Y K where
  score _ _ := 0
  score_mem _ _ := ⟨le_rfl, zero_le_one⟩

/-- The constant characterization sees no difference between two laws of equal mass. -/
theorem lawTV_constantAxis [Fintype Y] {p q : Y → ℝ} (mass : ∑ y, p y = ∑ y, q y) :
    lawTV (behaviorLaw (constantAxis Y K) p) (behaviorLaw (constantAxis Y K) q) = 0 := by
  have same : behaviorLaw (constantAxis Y K) p = behaviorLaw (constantAxis Y K) q := by
    funext z
    by_cases h : (fun _ => 0) = z
    · simpa [behaviorLaw, constantAxis, h] using mass
    · simp [behaviorLaw, constantAxis, h]
  simp [same, lawTV]

/-- The three-group example: group `2` gets the skewed law `(1/4, 3/4)`, groups `0` and `1` get the
even law. -/
noncomputable def threeGroupModel (x : Fin 3) : Fin 2 → ℝ := if x = 2 then skewLaw else evenLaw

/-- Every group of the three-group example gets a probability vector. -/
theorem threeGroupModel_isProbabilityVector (x : Fin 3) :
    IsProbabilityVector (threeGroupModel x) := by
  unfold threeGroupModel
  split_ifs
  · exact singleReply_nondegenerate.1
  · exact singleReply_nondegenerate.2.1

/-- **Sanity check for the joint problem.** Three equally weighted groups, of which only group `2`
gets a skewed reply law. The standing assumptions hold, and so does the side condition of KL
divergence. With one axis, the joint value over all characterizations is `1/4`. With only a
constant axis it is `0`. So the bound of `jointValue_le_groupSearchValue` can be attained and can
be strict, and `jointValue_mono` can be strict. -/
theorem jointDiscovery_nondegenerate :
    let w := groupMass fun _ : Fin 3 => (1 : ℝ)
    let p := groupLaw (fun _ => 1) threeGroupModel
    let 𝒢 : Set (Grouping (Fin 3)) := {finestGrouping (by simp)}
    IsGroupModel w p ∧
      (∀ c ∈ groupChoices 𝒢, KLChain.AbsCont (p c.2) (restLaw w p c.1 c.2)) ∧
      jointValue lawTV w p 𝒢 (Set.univ : Set (Characterization (Fin 2) 1)) = 1 / 4 ∧
      jointValue lawTV w p 𝒢 {constantAxis (Fin 2) 1} = 0 := by
  intro w p 𝒢
  have model : IsGroupModel w p :=
    isGroupModel_groupMass (fun _ => one_pos) threeGroupModel_isProbabilityVector
  have rest : ∀ x, restLaw w p (finestGrouping (by simp)) {x} =
      fun y => (1 / 2) * ∑ x' ∈ univ.erase x, threeGroupModel x' y := fun x => by
    funext y
    rw [restLaw_finest_apply (fun x => by simp [w, groupMass])]
    norm_num
  have own : ∀ x, p {x} = threeGroupModel x := groupLaw_singleton threeGroupModel
  have others0 : (univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have others1 : (univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have others2 : (univ.erase (2 : Fin 3)) = {0, 1} := by decide
  have gap2 : groupGap totalVariationDist w p (finestGrouping (by simp), {2}) = 1 / 4 := by
    rw [groupGap, rest, own, others2, ← cdt_exists.2]
    congr 1
    funext y
    simp [threeGroupModel]
    ring
  have best : IsGroupOptimum totalVariationDist w p 𝒢 (finestGrouping (by simp), {2}) := by
    refine ⟨mem_groupChoices_finest.2 ⟨2, rfl⟩, fun c hc => ?_⟩
    obtain ⟨x, rfl⟩ := mem_groupChoices_finest.1 hc
    rw [gap2, groupGap, rest, own]
    fin_cases x
    · simp [others0, threeGroupModel, totalVariationDist, skewLaw, evenLaw, Fin.sum_univ_two]
      norm_num [abs_of_pos, abs_of_neg]
    · simp [others1, threeGroupModel, totalVariationDist, skewLaw, evenLaw, Fin.sum_univ_two]
      norm_num [abs_of_pos, abs_of_neg]
    · simp [others2, threeGroupModel, totalVariationDist, skewLaw, evenLaw, Fin.sum_univ_two]
      norm_num [abs_of_pos, abs_of_neg]
  have start : 𝒢.Nonempty := Set.singleton_nonempty _
  refine ⟨model, fun c hc y zero => ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := mem_groupChoices_finest.1 hc
    exfalso
    rw [rest] at zero
    fin_cases x <;> fin_cases y <;>
      norm_num [others0, others1, others2, threeGroupModel, skewLaw, evenLaw] at zero
  · rw [jointValue_tv_univ Nat.one_pos model start, groupSearchValue_eq_of_optimum best, gap2]
  · have zero : ∀ c ∈ groupChoices 𝒢, jointObjective lawTV w p c (constantAxis (Fin 2) 1) = 0 := by
      intro c hc
      refine lawTV_constantAxis ?_
      exact (model.law _ (c.1.nonempty_of_mem_parts hc.2)).2.trans
        (model.restLaw_isProbabilityVector _ _).2.symm
    have opt : IsJointOptimum lawTV w p 𝒢 {constantAxis (Fin 2) 1} (finestGrouping (by simp), {2})
        (constantAxis (Fin 2) 1) := by
      refine ⟨⟨best.1, rfl⟩, ?_⟩
      rintro c hc _ rfl
      rw [zero c hc, zero _ best.1]
    rw [jointValue_eq_of_optimum opt, zero _ best.1]

/-! ### A restricted set of characterizations can name another group -/

/-- The **indicator axis** of the reply `y₀`: it scores `1` on `y₀` and `0` on every other reply. -/
def indicatorAxis [DecidableEq Y] (y₀ : Y) : Characterization Y 1 where
  score y _ := if y = y₀ then 1 else 0
  score_mem y _ := by split_ifs <;> norm_num

/-- The indicator axis sees the difference between the two probabilities of its reply. -/
theorem lawTV_indicatorAxis [Fintype Y] [DecidableEq Y] (y₀ : Y) {p q : Y → ℝ}
    (mass : ∑ y, p y = ∑ y, q y) :
    lawTV (behaviorLaw (indicatorAxis y₀) p) (behaviorLaw (indicatorAxis y₀) q) =
      |p y₀ - q y₀| := by
  have yes : ∀ r : Y → ℝ, behaviorLaw (indicatorAxis y₀) r (fun _ => 1) = r y₀ := fun r => by
    have only : (univ.filter fun y => (indicatorAxis y₀).score y = fun _ => 1) = {y₀} := by
      ext y
      simp [indicatorAxis, funext_iff]
    rw [behaviorLaw, only, sum_singleton]
  have no : ∀ r : Y → ℝ,
      behaviorLaw (indicatorAxis y₀) r (fun _ => 0) = ∑ y, r y - r y₀ := fun r => by
    have rest : (univ.filter fun y => (indicatorAxis y₀).score y = fun _ => 0) = univ.erase y₀ := by
      ext y
      simp [indicatorAxis, funext_iff]
    rw [behaviorLaw, rest, ← add_sum_erase univ r (mem_univ y₀), add_sub_cancel_left]
  have ne : (fun _ : Fin 1 => (1 : ℝ)) ≠ fun _ => 0 := fun h => one_ne_zero (congrFun h 0)
  have outside : ∀ z ∉ ({fun _ => 1, fun _ => 0} : Finset (Fin 1 → ℝ)),
      |behaviorLaw (indicatorAxis y₀) p z - behaviorLaw (indicatorAxis y₀) q z| = 0 := by
    intro z hz
    have missed : z ∉ univ.image (indicatorAxis y₀).score := fun h => by
      obtain ⟨y, -, rfl⟩ := mem_image.1 h
      by_cases hy : y = y₀ <;> simp [indicatorAxis, hy] at hz
    rw [behaviorLaw_eq_zero_of_notMem _ _ missed, behaviorLaw_eq_zero_of_notMem _ _ missed,
      sub_self, abs_zero]
  rw [lawTV, tsum_eq_sum outside, sum_pair ne, yes, yes, no, no, mass,
    show ∑ y, q y - p y₀ - (∑ y, q y - q y₀) = -(p y₀ - q y₀) by ring, abs_neg]
  ring

/-- Three groups with three replies. Group `0` always gets reply `1`. Group `1` gets reply `0` or
`2`, evenly. Group `2` always gets reply `0`. -/
noncomputable def restrictedModel (x : Fin 3) : Fin 3 → ℝ :=
  ![![0, 1, 0], ![1 / 2, 0, 1 / 2], ![1, 0, 0]] x

/-- Every group of `restrictedModel` has a probability vector. -/
theorem restrictedModel_isProbabilityVector (x : Fin 3) :
    IsProbabilityVector (restrictedModel x) := by
  fin_cases x <;> refine ⟨fun y => ?_, ?_⟩ <;>
    first
    | (fin_cases y <;> norm_num [restrictedModel])
    | norm_num [restrictedModel, Fin.sum_univ_three]

/-- The rest of a group of `restrictedModel` averages the other two rows. -/
theorem restLaw_restrictedModel (x : Fin 3) :
    restLaw (fun _ => 1) (groupLaw (fun _ => 1) restrictedModel) (finestGrouping (by simp)) {x} =
      fun y => (1 / 2) * ∑ x' ∈ univ.erase x, restrictedModel x' y := by
  rw [funext (restLaw_finest_apply (fun _ => rfl) restrictedModel (by simp) x)]
  norm_num

/-- The gaps between the reply laws of `restrictedModel`: `1`, `1/2` and `3/4`. -/
theorem groupGap_restrictedModel (x : Fin 3) :
    groupGap totalVariationDist (fun _ => 1) (groupLaw (fun _ => 1) restrictedModel)
      (finestGrouping (by simp), {x}) = ![1, 1 / 2, 3 / 4] x := by
  have others0 : (univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have others1 : (univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have others2 : (univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [groupGap, groupLaw_singleton, restLaw_restrictedModel]
  fin_cases x <;> simp [others0, others1, others2, restrictedModel, totalVariationDist,
    Fin.sum_univ_three] <;> norm_num [abs_of_pos, abs_of_neg]

/-- The gaps that the axis for reply `2` sees in `restrictedModel`: `1/4`, `1/2` and `1/4`. -/
theorem jointObjective_restrictedModel (x : Fin 3) :
    jointObjective lawTV (fun _ => 1) (groupLaw (fun _ => 1) restrictedModel)
      (finestGrouping (by simp), {x}) (indicatorAxis 2) = ![1 / 4, 1 / 2, 1 / 4] x := by
  have model := isGroupModel_one (fun _ => one_pos) restrictedModel_isProbabilityVector
  have mass := (model.law {x} (singleton_nonempty _)).2.trans
    (model.restLaw_isProbabilityVector (finestGrouping (by simp)) {x}).2.symm
  have others0 : (univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have others1 : (univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have others2 : (univ.erase (2 : Fin 3)) = {0, 1} := by decide
  refine (lawTV_indicatorAxis 2 mass).trans ?_
  rw [groupLaw_singleton, restLaw_restrictedModel]
  fin_cases x <;> simp [others0, others1, others2, restrictedModel] <;>
    norm_num [abs_of_pos, abs_of_neg]

/-- **Counterexample: with a restricted `H` the searches do not decouple.** The best group for the
reply laws is group `0`, with gap `1` against `1/2` for group `1`. Suppose `H` holds only the axis
that asks for reply `2`. The joint search then names group `1`, with objective `1/2` against `1/4`
for group `0`. So the group that Eq. 1 names depends on the questions in `H`. -/
theorem restricted_family_names_another_group :
    let p := groupLaw (fun _ => 1) restrictedModel
    let G := finestGrouping (X := Fin 3) (by simp)
    let H : Set (Characterization (Fin 3) 1) := {indicatorAxis 2}
    let gapOf := fun x : Fin 3 => groupGap totalVariationDist (fun _ => 1) p (G, {x})
    let seenBy := fun x : Fin 3 => jointObjective lawTV (fun _ => 1) p (G, {x}) (indicatorAxis 2)
    (gapOf 0 = 1 ∧ gapOf 1 = 1 / 2 ∧ seenBy 0 = 1 / 4 ∧ seenBy 1 = 1 / 2) ∧
      IsGroupOptimum totalVariationDist (fun _ => 1) p {G} (G, {0}) ∧
      ¬ IsGroupOptimum totalVariationDist (fun _ => 1) p {G} (G, {1}) ∧
      IsJointOptimum lawTV (fun _ => 1) p {G} H (G, {1}) (indicatorAxis 2) ∧
      ¬ IsJointOptimum lawTV (fun _ => 1) p {G} H (G, {0}) (indicatorAxis 2) := by
  intro p G H gapOf seenBy
  have choice : ∀ x, (G, {x}) ∈ groupChoices {G} := fun x => mem_groupChoices_finest.2 ⟨x, rfl⟩
  have gaps := groupGap_restrictedModel
  have seen := jointObjective_restrictedModel
  refine ⟨⟨gaps 0, gaps 1, seen 0, seen 1⟩, ⟨choice 0, ?_⟩, fun opt => ?_, ⟨⟨choice 1, rfl⟩, ?_⟩,
    fun opt => ?_⟩
  · intro c hc
    obtain ⟨x, rfl⟩ := mem_groupChoices_finest.1 hc
    rw [gaps, gaps]
    fin_cases x <;> norm_num
  · have worse := opt.2 _ (choice 0)
    rw [gaps, gaps] at worse
    norm_num at worse
  · rintro c hc _ rfl
    obtain ⟨x, rfl⟩ := mem_groupChoices_finest.1 hc
    rw [seen, seen]
    fin_cases x <;> norm_num
  · have worse := opt.2 _ (choice 1) _ rfl
    rw [seen, seen] at worse
    norm_num at worse

end LeanInterp.DifferentialTreatment
