import LeanInterp.BehaviorCategory.Basic
import LeanInterp.Homogenization.AxisExamples

/-!
# Statistics as invariants of the category of characterizations

A **statistic** of a behavior characterization is a number we compute from it, for a fixed law
`P` on responses: the deviance of a response (Rios-Sialer, Eq. 11), the expected deviance
(Eq. 13), the profile entropy (Eq. 12), the covariance rank and the whitened deviance (the axis
properties section of `Homogenization/STATUS.md`). A statistic is a function on the objects of
the category `CharCat Y`.

Fix a class `W` of morphisms, such as the permutations or the isomorphisms. A statistic is
**invariant** under `W` when every morphism of `W` keeps its value. This happens exactly when it
factors through the quotient of the objects by `W`: the statistic sees only the class of a
characterization, never its encoding (`invariantUnder_iff_factors`). A failure of invariance is a
single morphism of `W` that moves the value (`not_invariantUnder_iff`).

The existing invariance theorems of `Homogenization` become invariance statements here, with no
new proof. Two are new and general.

* `covarianceRankStat_invariant_injectiveLinear`: the covariance rank is unchanged by every
  morphism whose linear part is injective. Duplication, permutation, negation and every
  isomorphism are of this kind.
* `whitenedDevianceStat_invariant_isomorphisms`: the whitened deviance is unchanged by every
  isomorphism, that is every invertible affine re-encoding.

The counterexamples become failures of invariance. Negation (an isomorphism) moves the profile
entropy, duplication moves the deviance and the profile entropy, and halving (an isomorphism)
moves the deviance.

| statistic | permutation | negation | duplication | isomorphism |
|---|---|---|---|---|
| deviance (Eq. 11, 13) | invariant | invariant | fails | fails |
| profile entropy (Eq. 12) | invariant | fails | fails | fails |
| covariance rank | invariant | invariant | invariant | invariant |
| whitened deviance | invariant | invariant | open | invariant |
-/

namespace LeanInterp.BehaviorCategory

open CategoryTheory LeanInterp.Homogenization

universe u

variable {Y : Type u}

/-! ### Invariance and the quotient by a class of morphisms -/

section General

variable {α : Type*} (W : MorphismProperty (CharCat Y))

/-- **A statistic invariant under a class `W` of morphisms**: every morphism in `W` keeps its
value. -/
def InvariantUnder (s : CharCat Y → α) : Prop :=
  ∀ ⦃X X' : CharCat Y⦄ (f : X ⟶ X'), W f → s X = s X'

/-- Two characterizations are **related by `W`** when some morphism of `W` goes from the first
to the second. The quotient by this relation is the set of characterizations up to `W`. -/
def Related (X X' : CharCat Y) : Prop :=
  ∃ f : X ⟶ X', W f

variable {W}

/-- **Invariant exactly when it factors through the quotient.** A statistic is invariant under
`W` if and only if it is a function of the class of a characterization modulo `W`. For `W` the
isomorphisms, the classes are the isomorphism classes, and an invariant statistic is a function
on the groupoid of characterizations up to isomorphism. -/
theorem invariantUnder_iff_factors (s : CharCat Y → α) :
    InvariantUnder W s ↔ ∃ t : Quot (Related W) → α, s = t ∘ Quot.mk (Related W) := by
  constructor
  · intro h
    exact ⟨Quot.lift s fun _ _ ⟨f, hf⟩ => h f hf, rfl⟩
  · rintro ⟨t, rfl⟩ X X' f hf
    exact congrArg t (Quot.sound ⟨f, hf⟩)

/-- **A failure of invariance is one morphism that moves the value.** -/
theorem not_invariantUnder_iff (s : CharCat Y → α) :
    ¬ InvariantUnder W s ↔ ∃ (X X' : CharCat Y) (f : X ⟶ X'), W f ∧ s X ≠ s X' := by
  simp only [InvariantUnder, not_forall, exists_prop]

/-- **Invariance passes to smaller classes**, and failure passes to larger ones. -/
theorem InvariantUnder.mono {V : MorphismProperty (CharCat Y)}
    (hWV : ∀ ⦃X X' : CharCat Y⦄ (f : X ⟶ X'), W f → V f) {s : CharCat Y → α}
    (hs : InvariantUnder V s) : InvariantUnder W s :=
  fun _ _ f hf => hs f (hWV f hf)

end General

/-! ### Classes of morphisms -/

/-- **The permutation morphisms** `permute B σ`. -/
inductive permutations : MorphismProperty (CharCat Y)
  | mk {n : ℕ} (B : BehaviorCharacterization Y n) (σ : Equiv.Perm (Fin n)) :
      permutations (permute B σ)

/-- **The negation morphisms** `negate B k`. -/
inductive negations : MorphismProperty (CharCat Y)
  | mk {n : ℕ} (B : BehaviorCharacterization Y n) (k : Fin n) : negations (negate B k)

/-- **The duplication morphisms** `duplicate B k`. -/
inductive duplications : MorphismProperty (CharCat Y)
  | mk {n : ℕ} (B : BehaviorCharacterization Y n) (k : Fin n) : duplications (duplicate B k)

/-- **The morphisms with an injective linear part**: re-encodings that lose no information
about the score vector. -/
def injectiveLinear : MorphismProperty (CharCat Y) :=
  fun _ _ f => Function.Injective f.map.linear

/-- Negations are isomorphisms. -/
theorem negations_le_isomorphisms ⦃X X' : CharCat Y⦄ (f : X ⟶ X') (hf : negations f) :
    MorphismProperty.isomorphisms _ f := by
  cases hf
  exact (MorphismProperty.isomorphisms.iff _).2 inferInstance

/-- Permutations are isomorphisms. -/
theorem permutations_le_isomorphisms ⦃X X' : CharCat Y⦄ (f : X ⟶ X') (hf : permutations f) :
    MorphismProperty.isomorphisms _ f := by
  cases hf
  exact (MorphismProperty.isomorphisms.iff _).2 inferInstance

/-- Isomorphisms have an injective linear part. -/
theorem isomorphisms_le_injectiveLinear ⦃X X' : CharCat Y⦄ (f : X ⟶ X')
    (hf : MorphismProperty.isomorphisms _ f) : injectiveLinear f := by
  have hb := (isIso_iff_bijective f).1 ((MorphismProperty.isomorphisms.iff _).1 hf)
  exact (AffineEquiv.ofBijective hb).linear.injective

/-- Duplications have an injective linear part: the index map of a duplication is onto. -/
theorem duplications_le_injectiveLinear ⦃X X' : CharCat Y⦄ (f : X ⟶ X')
    (hf : duplications f) : injectiveLinear f := by
  cases hf with
  | mk B k =>
    exact LinearMap.funLeft_injective_of_surjective ℝ ℝ _
      fun j => ⟨Fin.castSucc j, duplicateIndex_castSucc k j⟩

/-! ### The statistics -/

section Statistics

variable [Finite Y]

/-- The **deviance** of a response `y` (Eq. 11), measured from the default of `P`. -/
noncomputable def localDevianceStat (P : PMF Y) (y : Y) (X : CharCat Y) : ℝ :=
  localDeviance P X.char y

/-- The **expected deviance** under `P` (Eq. 13). -/
noncomputable def expectedDevianceStat (P : PMF Y) (X : CharCat Y) : ℝ :=
  expectedDeviance P X.char

/-- The **profile entropy** of the default behavior under `P` (Eq. 12). -/
noncomputable def profileEntropyStat (P : PMF Y) (X : CharCat Y) : ℝ :=
  profileEntropy (defaultBehavior P X.char)

/-- The **covariance rank** under `P`. -/
noncomputable def covarianceRankStat (P : PMF Y) (X : CharCat Y) : ℕ :=
  covarianceRank P X.char

/-- The **whitened deviance** of a response `y`, with reference law `P₀` and default from `P`. -/
noncomputable def whitenedDevianceStat (P₀ P : PMF Y) (y : Y) (X : CharCat Y) : ℝ :=
  behaviorWhitenedDeviance P₀ P X.char y

/-! ### Invariance, restated from `Homogenization` -/

omit [Finite Y] in
/-- The deviance is invariant under permutations (`localDeviance_permuteAxes`). -/
theorem localDevianceStat_invariant_permutations (P : PMF Y) (y : Y) :
    InvariantUnder permutations (localDevianceStat P y) := by
  rintro _ _ _ ⟨B, σ⟩
  exact (localDeviance_permuteAxes P B σ y).symm

/-- The deviance is invariant under negations (`localDeviance_negateAxisAt`). -/
theorem localDevianceStat_invariant_negations (P : PMF Y) (y : Y) :
    InvariantUnder negations (localDevianceStat P y) := by
  rintro _ _ _ ⟨B, k⟩
  exact (localDeviance_negateAxisAt P B k y).symm

omit [Finite Y] in
/-- The expected deviance is invariant under permutations (`expectedDeviance_permuteAxes`). -/
theorem expectedDevianceStat_invariant_permutations (P : PMF Y) :
    InvariantUnder permutations (expectedDevianceStat P) := by
  rintro _ _ _ ⟨B, σ⟩
  exact (expectedDeviance_permuteAxes P B σ).1.symm

/-- The expected deviance is invariant under negations (`expectedDeviance_negateAxisAt`). -/
theorem expectedDevianceStat_invariant_negations (P : PMF Y) :
    InvariantUnder negations (expectedDevianceStat P) := by
  rintro _ _ _ ⟨B, k⟩
  exact (expectedDeviance_negateAxisAt P B k).1.symm

omit [Finite Y] in
/-- The profile entropy is invariant under permutations (`profileEntropy_permuteAxes`). -/
theorem profileEntropyStat_invariant_permutations (P : PMF Y) :
    InvariantUnder permutations (profileEntropyStat P) := by
  rintro _ _ _ ⟨B, σ⟩
  exact (profileEntropy_permuteAxes P B σ).symm

/-- The covariance rank is invariant under duplications (`covarianceRank_duplicateAxisAt`). -/
theorem covarianceRankStat_invariant_duplications (P : PMF Y) :
    InvariantUnder duplications (covarianceRankStat P) := by
  rintro _ _ _ ⟨B, k⟩
  exact (covarianceRank_duplicateAxisAt P B k).symm

/-- The covariance rank is invariant under permutations (`covarianceRank_permuteAxes`). -/
theorem covarianceRankStat_invariant_permutations (P : PMF Y) :
    InvariantUnder permutations (covarianceRankStat P) := by
  rintro _ _ _ ⟨B, σ⟩
  exact (covarianceRank_permuteAxes P B σ).symm

/-- The covariance rank is invariant under negations (`covarianceRank_negateAxisAt`). -/
theorem covarianceRankStat_invariant_negations (P : PMF Y) :
    InvariantUnder negations (covarianceRankStat P) := by
  rintro _ _ _ ⟨B, k⟩
  exact (covarianceRank_negateAxisAt P B k).symm

/-! ### Two general invariance theorems -/

/-- **The covariance rank is invariant under every morphism with an injective linear part.**
The target's covariance is `A Σ Aᵀ` (`covMat_affine`), and a left inverse of `A` keeps the rank
(`rank_conj_of_leftInverse`). This covers duplications, permutations, negations and all
isomorphisms at once. -/
theorem covarianceRankStat_invariant_injectiveLinear (P : PMF Y) :
    InvariantUnder injectiveLinear (covarianceRankStat P) := by
  intro X X' f hf
  obtain ⟨g, hg⟩ :=
    LinearMap.exists_leftInverse_of_injective f.map.linear (LinearMap.ker_eq_bot.2 hf)
  have hLA : LinearMap.toMatrix' g * linearMatrix f.map = 1 := by
    rw [linearMatrix, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  simp only [covarianceRankStat, covarianceRank, covarianceMatrix]
  rw [score_eq_matrix f, covMat_affine, rank_conj_of_leftInverse _ _ hLA]

/-- **The whitened deviance is invariant under every isomorphism.** Isomorphic characterizations
have the same number of axes (`axes_eq_of_isIso`), the linear part of the isomorphism has a unit
determinant (`isUnit_det_of_isIso`), and `whitenedDeviance_affine` applies. -/
theorem whitenedDevianceStat_invariant_isomorphisms (P₀ P : PMF Y) (y : Y) :
    InvariantUnder (MorphismProperty.isomorphisms _) (whitenedDevianceStat P₀ P y) := by
  intro X X' f hf
  have : IsIso f := (MorphismProperty.isomorphisms.iff _).1 hf
  rcases X with @⟨n, B⟩
  rcases X' with @⟨m, B'⟩
  have hnm : n = m := axes_eq_of_isIso f
  subst hnm
  simp only [whitenedDevianceStat, behaviorWhitenedDeviance]
  rw [score_eq_matrix f, whitenedDeviance_affine _ _ _ _ (isUnit_det_of_isIso f)]

/-- The covariance rank is invariant under isomorphisms. -/
theorem covarianceRankStat_invariant_isomorphisms (P : PMF Y) :
    InvariantUnder (MorphismProperty.isomorphisms _) (covarianceRankStat P) :=
  (covarianceRankStat_invariant_injectiveLinear P).mono isomorphisms_le_injectiveLinear

/-- The whitened deviance is invariant under negations, as an instance of isomorphisms. -/
theorem whitenedDevianceStat_invariant_negations (P₀ P : PMF Y) (y : Y) :
    InvariantUnder negations (whitenedDevianceStat P₀ P y) :=
  (whitenedDevianceStat_invariant_isomorphisms P₀ P y).mono negations_le_isomorphisms

/-- The whitened deviance is invariant under permutations, as an instance of isomorphisms. -/
theorem whitenedDevianceStat_invariant_permutations (P₀ P : PMF Y) (y : Y) :
    InvariantUnder permutations (whitenedDevianceStat P₀ P y) :=
  (whitenedDevianceStat_invariant_isomorphisms P₀ P y).mono permutations_le_isomorphisms

end Statistics

/-! ### Failures of invariance, restated from `Homogenization` -/

/-- **Negation moves the profile entropy** (`negate_changes_profileEntropy`): under the uniform
law on four responses, negating axis `0` of `twoRareAxes` lowers the entropy below `log 2`. -/
theorem profileEntropyStat_not_invariant_negations :
    ¬ InvariantUnder negations (profileEntropyStat (uniformResponses (Fin 4))) := by
  intro h
  have hne := negate_changes_profileEntropy
  have heq := h (negate twoRareAxes 0) (negations.mk twoRareAxes 0)
  simp only [profileEntropyStat] at heq
  rw [← heq] at hne
  exact lt_irrefl _ (hne.1 ▸ hne.2)

/-- **The profile entropy is not an isomorphism invariant**: negation is an isomorphism. -/
theorem profileEntropyStat_not_invariant_isomorphisms :
    ¬ InvariantUnder (MorphismProperty.isomorphisms _)
      (profileEntropyStat (uniformResponses (Fin 4))) := fun h =>
  profileEntropyStat_not_invariant_negations (h.mono negations_le_isomorphisms)

/-- **Duplication moves the deviance** (`duplicate_changes_deviance`): duplicating axis `0` of
`twoRareAxes` changes the deviance of response `0`. -/
theorem localDevianceStat_not_invariant_duplications :
    ¬ InvariantUnder duplications (localDevianceStat (uniformResponses (Fin 4)) 0) := fun h =>
  duplicate_changes_deviance (h (duplicate twoRareAxes 0) (duplications.mk twoRareAxes 0)).symm

/-- **The deviance is not invariant under injective re-encodings**, since duplications are. -/
theorem localDevianceStat_not_invariant_injectiveLinear :
    ¬ InvariantUnder injectiveLinear (localDevianceStat (uniformResponses (Fin 4)) 0) := fun h =>
  localDevianceStat_not_invariant_duplications (h.mono duplications_le_injectiveLinear)

/-- Under a point mass at `y₀`, the deviance of a one-axis characterization at `y` is the
distance `|B(y) - B(y₀)|`. -/
theorem localDeviance_pure_one_axis {Y : Type*} [Finite Y] (B : BehaviorCharacterization Y 1)
    (y₀ y : Y) : localDeviance (PMF.pure y₀) B y = |B.score y 0 - B.score y₀ 0| := by
  simp only [localDeviance, deviance, rms_one_axis, orientation, defaultBehavior,
    expectation_pure]

/-- **Halving moves the deviance (new).** Under the point mass at `true`, the response `false`
has deviance `1` for the even split and `1/2` after halving. Halving is an isomorphism, so the
deviance is not an isomorphism invariant. -/
theorem localDevianceStat_halve :
    localDevianceStat (PMF.pure true) false (obj evenSplit) = 1 ∧
      localDevianceStat (PMF.pure true) false (obj (halveChar evenSplit)) = 1 / 2 := by
  simp only [localDevianceStat, localDeviance_pure_one_axis, halveChar, evenSplit]
  norm_num

/-- **The deviance is not an isomorphism invariant** (new), by `localDevianceStat_halve`. -/
theorem localDevianceStat_not_invariant_isomorphisms :
    ¬ InvariantUnder (MorphismProperty.isomorphisms _)
      (localDevianceStat (PMF.pure true) false) := by
  intro h
  have heq := h (halve evenSplit) ((MorphismProperty.isomorphisms.iff _).2 inferInstance)
  rw [localDevianceStat_halve.1, localDevianceStat_halve.2] at heq
  norm_num at heq

/-- **Duplication moves the profile entropy** (`duplicate_changes_profile_not_responses`): under
the point mass at `true`, the even split has entropy `0` and its duplicate has entropy
`log 2`. -/
theorem profileEntropyStat_not_invariant_duplications :
    ¬ InvariantUnder duplications (profileEntropyStat (PMF.pure true)) := by
  intro h
  have hpos : 0 < defaultBehavior (PMF.pure true) evenSplit 0 := by
    simp [defaultBehavior, expectation_pure, evenSplit]
  obtain ⟨h0, h2, -⟩ := duplicate_changes_profile_not_responses (PMF.pure true) evenSplit hpos
  have hdup : duplicateAxisAt evenSplit 0 = duplicateAxis evenSplit :=
    char_ext (duplicateAxisAt_zero evenSplit)
  have heq := h (duplicate evenSplit 0) (duplications.mk evenSplit 0)
  simp only [profileEntropyStat, hdup] at heq
  rw [h0, h2] at heq
  exact (Real.log_pos one_lt_two).ne' heq.symm

end LeanInterp.BehaviorCategory
