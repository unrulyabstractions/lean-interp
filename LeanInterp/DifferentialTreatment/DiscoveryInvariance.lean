import LeanInterp.BehaviorCategory.Basic
import LeanInterp.DifferentialTreatment.Discovery

/-!
# What a re-encoding of the scores does to discovery

An audit compares a model's replies to one user group `C` with its replies to the other groups,
`¬C`. A **reply law** gives the probability of each reply. A characterization `Λ` scores a reply on
`K` axes, and the **behavior law** `β^Λ` is the distribution of those scores. Eq. 1 of the CDT paper
searches a family `H` for the `Λ` that makes `D(β^Λ_C, β^Λ_¬C)` largest. Here `D` measures how far
apart two distributions are. Our main choice is **total variation**, half the sum of the absolute
differences in probability.

An auditor may write the same scores in another way: rename "yes" to "no", halve a scale, permute
the questions, or merge two answers into one. We call this a **re-encoding**. It is a map `φ` that
reads the score vector and never the reply. This file asks which re-encodings change the objective.

* **Total variation depends only on which replies `Λ` tells apart**
  (`lawTV_eq_of_sameDistinctions`). So every re-encoding that is injective on the scores keeps it
  (`lawTV_recode_eq`).
* **Merging scores can only lose** (`lawTV_le_of_coarsens`, `lawTV_recode_le`). A score leans
  toward the group that produces it more often. A merge loses nothing exactly when it never joins
  two scores that lean toward different groups (`lawTV_recode_eq_iff`).
* **The best characterization stays the best.** Apply one injective re-encoding to every member of
  the family `H`. The optima of Eq. 1 are then the re-encoded optima, with the same value
  (`isDiscoveryOptimum_recode_iff`, `discoveryValue_recode`). For another divergence `D` we ask for
  more: `D` ignores every bijective renaming of the points of `ℝ^K` (`BijectionInvariant`), and the
  re-encoding is such a bijection and keeps the cube (`isDiscoveryOptimum_recodeEquiv_iff`,
  `discoveryValue_recodeEquiv`). Total variation is one such `D` (`lawTV_bijectionInvariant`).

These are known facts about total variation, applied to behavior laws. The inequality is the data
processing inequality (Csiszár 1963, 1967, for all `f`-divergences), and equality under an injective
map is the easy case of its equality condition. The packaging for Eq. 1 is our addition.

`DiscoveryInvarianceJoint.lean` lets the group vary too. It proves the same for the joint search of
Eq. 1, and for KL divergence.

## Main declarations

* `Coarsens`, `SameDistinctions`: two characterizations compared by the replies they tell apart.
* `lawTV_le_of_coarsens`, `lawTV_eq_of_sameDistinctions`, `lawTV_eq_tv_of_injective`.
* `scoreCube`, `recode`, `lawTV_recode_le`, `lawTV_recode_eq`, `lawTV_recode_eq_iff`.
* `isDiscoveryOptimum_recode_iff`, `discoveryValue_recode`.
* `BijectionInvariant`, `lawTV_bijectionInvariant`, `isDiscoveryOptimum_recodeEquiv_iff`,
  `discoveryValue_recodeEquiv`.
* `recode_nondegenerate`: a merge that loses, a merge that does not, and an injective map.
* `argmax_nondegenerate`: a family of two where the same member wins before and after every score
  is flipped.

A theorem named `_nondegenerate` is a worked example. It shows that the hypotheses can hold and that
the result is not trivial.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

variable {Y : Type*} {K K' : ℕ}

/-! ### Which replies a characterization tells apart -/

/-- `Λ'` **coarsens** `Λ`: whenever `Λ` gives two replies the same scores, so does `Λ'`. Every
re-encoding of the scores of `Λ` coarsens `Λ`. -/
def Coarsens (Λ' : Characterization Y K') (Λ : Characterization Y K) : Prop :=
  Function.FactorsThrough Λ'.score Λ.score

/-- `Λ` and `Λ'` **draw the same distinctions**: they give equal scores to the same pairs of
replies. -/
def SameDistinctions (Λ : Characterization Y K) (Λ' : Characterization Y K') : Prop :=
  ∀ y y', Λ.score y = Λ.score y' ↔ Λ'.score y = Λ'.score y'

variable [Fintype Y]

/-- **The behavior law of re-encoded scores sums over the merged scores.** If `Λ' = φ ∘ Λ`, the
mass of `w` under `Λ'` is the total mass of the score vectors that `φ` sends to `w`. -/
theorem behaviorLaw_of_factor (Λ : Characterization Y K) (Λ' : Characterization Y K')
    {φ : (Fin K → ℝ) → Fin K' → ℝ} (factor : ∀ y, Λ'.score y = φ (Λ.score y)) (p : Y → ℝ)
    (w : Fin K' → ℝ) :
    behaviorLaw Λ' p w = ∑ z ∈ univ.image Λ.score with φ z = w, behaviorLaw Λ p z := by
  have fiber := sum_behaviorLaw_mul Λ p fun z => if φ z = w then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, ← factor] at fiber
  exact fiber.symm

/-- The scores of `Λ' = φ ∘ Λ` are the images of the scores of `Λ`. -/
theorem image_score_of_factor (Λ : Characterization Y K) (Λ' : Characterization Y K')
    {φ : (Fin K → ℝ) → Fin K' → ℝ} (factor : ∀ y, Λ'.score y = φ (Λ.score y)) :
    univ.image Λ'.score = (univ.image Λ.score).image φ := by
  rw [image_image]
  exact image_congr fun y _ => factor y

/-- **Total variation after a re-encoding, score by score.** If `Λ' = φ ∘ Λ`, the total variation
between the behavior laws of `Λ'` sums, over the new scores `w`, the size of the total mass
difference of the old scores merged into `w`. -/
theorem lawTV_of_factor (Λ : Characterization Y K) (Λ' : Characterization Y K')
    {φ : (Fin K → ℝ) → Fin K' → ℝ} (factor : ∀ y, Λ'.score y = φ (Λ.score y)) (p q : Y → ℝ) :
    lawTV (behaviorLaw Λ' p) (behaviorLaw Λ' q) =
      (1 / 2) * ∑ w ∈ (univ.image Λ.score).image φ,
        |∑ z ∈ univ.image Λ.score with φ z = w, (behaviorLaw Λ p z - behaviorLaw Λ q z)| := by
  rw [lawTV_behaviorLaw, image_score_of_factor Λ Λ' factor]
  simp only [behaviorLaw_of_factor Λ Λ' factor, sum_sub_distrib]

/-- The total variation of `Λ`, with its scores grouped by their image under `φ`. -/
theorem lawTV_grouped (Λ : Characterization Y K) (φ : (Fin K → ℝ) → Fin K' → ℝ) (p q : Y → ℝ) :
    lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) =
      (1 / 2) * ∑ w ∈ (univ.image Λ.score).image φ,
        ∑ z ∈ univ.image Λ.score with φ z = w, |behaviorLaw Λ p z - behaviorLaw Λ q z| := by
  rw [lawTV_behaviorLaw, sum_fiberwise_of_maps_to fun z hz => mem_image_of_mem φ hz]

/-- **Losing distinctions can only lose separation** (data processing). If `Λ'` coarsens `Λ`, the
behavior laws of two reply laws are at most as far apart under `Λ'` as under `Λ`. -/
theorem lawTV_le_of_coarsens {Λ : Characterization Y K} {Λ' : Characterization Y K'}
    (coarse : Coarsens Λ' Λ) (p q : Y → ℝ) :
    lawTV (behaviorLaw Λ' p) (behaviorLaw Λ' q) ≤ lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) := by
  obtain ⟨φ, hφ⟩ := (Function.factorsThrough_iff _).1 coarse
  rw [lawTV_of_factor Λ Λ' (congrFun hφ), lawTV_grouped Λ φ]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => abs_sum_le_sum_abs _ _) (by norm_num)

/-- **Total variation depends only on the distinctions.** Two characterizations that tell the same
replies apart separate every two reply laws equally well, whatever scores they write down. -/
theorem lawTV_eq_of_sameDistinctions {Λ : Characterization Y K} {Λ' : Characterization Y K'}
    (same : SameDistinctions Λ Λ') (p q : Y → ℝ) :
    lawTV (behaviorLaw Λ' p) (behaviorLaw Λ' q) = lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) :=
  le_antisymm (lawTV_le_of_coarsens (fun y y' h => (same y y').1 h) p q)
    (lawTV_le_of_coarsens (fun y y' h => (same y y').2 h) p q)

/-- **A characterization that tells all replies apart sees the whole difference**: its behavior
laws are exactly as far apart as the reply laws. -/
theorem lawTV_eq_tv_of_injective {Λ : Characterization Y K} (inj : Function.Injective Λ.score)
    (p q : Y → ℝ) :
    lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) = totalVariationDist p q := by
  have mass : ∀ (r : Y → ℝ) (y : Y), behaviorLaw Λ r (Λ.score y) = r y := fun r y =>
    sum_eq_single_of_mem y (mem_filter.2 ⟨mem_univ y, rfl⟩) fun _ hy' ne =>
      absurd (inj (mem_filter.1 hy').2) ne
  rw [lawTV_behaviorLaw, sum_image fun _ _ _ _ h => inj h, totalVariationDist]
  simp only [mass]

/-! ### Re-encoding the scores -/

/-- The **score cube** `[0, 1]^K`, where the scores of a characterization live. -/
def scoreCube (K : ℕ) : Set (Fin K → ℝ) := {z | ∀ i, z i ∈ Set.Icc (0 : ℝ) 1}

/-- The scores of a characterization lie in the cube. -/
theorem score_mem_scoreCube {Y : Type*} (Λ : Characterization Y K) (y : Y) :
    Λ.score y ∈ scoreCube K := Λ.score_mem y

/-- **Re-encoding** a characterization by a map `φ` of the score cube: score the reply `y` by
`φ (Λ y)`. The map sees the scores and never the reply. -/
def recode {Y : Type*} (φ : (Fin K → ℝ) → Fin K' → ℝ)
    (hφ : Set.MapsTo φ (scoreCube K) (scoreCube K')) (Λ : Characterization Y K) :
    Characterization Y K' where
  score y := φ (Λ.score y)
  score_mem y := hφ (score_mem_scoreCube Λ y)

variable {φ : (Fin K → ℝ) → Fin K' → ℝ} (hφ : Set.MapsTo φ (scoreCube K) (scoreCube K'))

/-- **Every re-encoding can only lower the objective of Eq. 1** under `D = TV`. -/
theorem lawTV_recode_le (Λ : Characterization Y K) (p q : Y → ℝ) :
    discoveryObjective lawTV p q (recode φ hφ Λ) ≤ discoveryObjective lawTV p q Λ :=
  lawTV_le_of_coarsens (fun _ _ h => congrArg φ h) p q

/-- **An injective re-encoding keeps the objective of Eq. 1** under `D = TV`. We only need `φ` to
be injective on the cube. -/
theorem lawTV_recode_eq (inj : Set.InjOn φ (scoreCube K)) (Λ : Characterization Y K)
    (p q : Y → ℝ) :
    discoveryObjective lawTV p q (recode φ hφ Λ) = discoveryObjective lawTV p q Λ :=
  lawTV_eq_of_sameDistinctions (fun y y' =>
    (inj.eq_iff (score_mem_scoreCube Λ y) (score_mem_scoreCube Λ y')).symm) p q

/-- The size of a sum equals the sum of the sizes exactly when no two terms have opposite signs. -/
theorem abs_sum_eq_sum_abs_iff {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    |∑ i ∈ s, a i| = ∑ i ∈ s, |a i| ↔ ∀ i ∈ s, ∀ j ∈ s, 0 ≤ a i * a j := by
  constructor
  · intro h
    rcases le_total 0 (∑ i ∈ s, a i) with pos | neg
    · rw [abs_of_nonneg pos] at h
      have each := (sum_eq_sum_iff_of_le fun i _ => le_abs_self (a i)).1 h
      exact fun i hi j hj => mul_nonneg (each i hi ▸ abs_nonneg _) (each j hj ▸ abs_nonneg _)
    · rw [abs_of_nonpos neg, ← sum_neg_distrib] at h
      have each := (sum_eq_sum_iff_of_le fun i _ => neg_le_abs (a i)).1 h
      refine fun i hi j hj => mul_nonneg_of_nonpos_of_nonpos ?_ ?_
      · linarith [each i hi, abs_nonneg (a i)]
      · linarith [each j hj, abs_nonneg (a j)]
  · intro h
    by_cases hpos : ∃ i ∈ s, 0 < a i
    · obtain ⟨i, hi, ai⟩ := hpos
      have nonneg : ∀ j ∈ s, 0 ≤ a j := fun j hj => nonneg_of_mul_nonneg_right (h i hi j hj) ai
      rw [abs_of_nonneg (sum_nonneg nonneg)]
      exact sum_congr rfl fun j hj => (abs_of_nonneg (nonneg j hj)).symm
    · push Not at hpos
      rw [abs_of_nonpos (sum_nonpos hpos), ← sum_neg_distrib]
      exact sum_congr rfl fun j hj => (abs_of_nonpos (hpos j hj)).symm

/-- **When a merge loses nothing.** A re-encoding keeps the total variation exactly when no two
merged scores lean toward different groups: if `φ` sends the scores `z` and `z'` to the same value,
the differences `β_p - β_q` at `z` and `z'` do not have opposite signs. -/
theorem lawTV_recode_eq_iff (Λ : Characterization Y K) (p q : Y → ℝ) :
    discoveryObjective lawTV p q (recode φ hφ Λ) = discoveryObjective lawTV p q Λ ↔
      ∀ y y', φ (Λ.score y) = φ (Λ.score y') →
        0 ≤ (behaviorLaw Λ p (Λ.score y) - behaviorLaw Λ q (Λ.score y)) *
          (behaviorLaw Λ p (Λ.score y') - behaviorLaw Λ q (Λ.score y')) := by
  rw [discoveryObjective, discoveryObjective, lawTV_of_factor Λ (recode φ hφ Λ) fun _ => rfl,
    lawTV_grouped Λ φ, mul_right_inj' (by norm_num),
    sum_eq_sum_iff_of_le fun w _ => abs_sum_le_sum_abs _ _]
  simp only [abs_sum_eq_sum_abs_iff, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · exact fun h y y' merged =>
      h _ ⟨_, ⟨y, rfl⟩, rfl⟩ _ ⟨⟨y, rfl⟩, rfl⟩ _ ⟨⟨y', rfl⟩, merged.symm⟩
  · rintro h w - _ ⟨⟨y, rfl⟩, hy⟩ _ ⟨⟨y', rfl⟩, hy'⟩
    exact h y y' (hy.trans hy'.symm)

/-! ### The best characterization stays the best -/

/-- **The winner stays the winner under any injective change that keeps the objective.** If `T`
is injective and never changes the objective, the optima over the image of `H` are the images of
the optima over `H`. -/
theorem isDiscoveryOptimum_image_iff {D : LawDivergence K} {D' : LawDivergence K'}
    {pC pR : Y → ℝ} {T : Characterization Y K → Characterization Y K'}
    (inj : Function.Injective T)
    (keep : ∀ Λ, discoveryObjective D' pC pR (T Λ) = discoveryObjective D pC pR Λ)
    {H : Set (Characterization Y K)} {Λ : Characterization Y K} :
    IsDiscoveryOptimum D' pC pR (T '' H) (T Λ) ↔ IsDiscoveryOptimum D pC pR H Λ := by
  simp only [IsDiscoveryOptimum, inj.mem_set_image, Set.forall_mem_image, keep]

/-- The optimal value of Eq. 1 does not change either. -/
theorem discoveryValue_image {D : LawDivergence K} {D' : LawDivergence K'} {pC pR : Y → ℝ}
    {T : Characterization Y K → Characterization Y K'}
    (keep : ∀ Λ, discoveryObjective D' pC pR (T Λ) = discoveryObjective D pC pR Λ)
    (H : Set (Characterization Y K)) :
    discoveryValue D' pC pR (T '' H) = discoveryValue D pC pR H := by
  simp only [discoveryValue, Set.image_image, keep]

/-- Re-encoding by a map that is injective on the cube is injective on characterizations. -/
theorem recode_injective {Y : Type*} (inj : Set.InjOn φ (scoreCube K)) :
    Function.Injective (recode (Y := Y) φ hφ) := fun Λ Λ' h =>
  BehaviorCategory.char_ext <| funext fun y =>
    inj (score_mem_scoreCube Λ y) (score_mem_scoreCube Λ' y)
      (congrArg (fun L : Characterization Y K' => L.score y) h)

/-- **The argmax of Eq. 1 does not depend on the encoding** (`D = TV`). Apply one re-encoding,
injective on the cube, to every member of `H`. Then `Λ` solves Eq. 1 over `H` exactly when the
re-encoded `Λ` solves it over the re-encoded family. -/
theorem isDiscoveryOptimum_recode_iff (inj : Set.InjOn φ (scoreCube K)) {pC pR : Y → ℝ}
    {H : Set (Characterization Y K)} {Λ : Characterization Y K} :
    IsDiscoveryOptimum lawTV pC pR (recode φ hφ '' H) (recode φ hφ Λ) ↔
      IsDiscoveryOptimum lawTV pC pR H Λ :=
  isDiscoveryOptimum_image_iff (recode_injective hφ inj) fun Λ => lawTV_recode_eq hφ inj Λ pC pR

/-- The optimal value of Eq. 1 does not depend on the encoding either (`D = TV`). -/
theorem discoveryValue_recode (inj : Set.InjOn φ (scoreCube K)) (pC pR : Y → ℝ)
    (H : Set (Characterization Y K)) :
    discoveryValue lawTV pC pR (recode φ hφ '' H) = discoveryValue lawTV pC pR H :=
  discoveryValue_image (fun Λ => lawTV_recode_eq hφ inj Λ pC pR) H

/-- **Re-encoding never raises the optimal value** (`D = TV`), injective or not. -/
theorem discoveryValue_recode_le (pC pR : Y → ℝ) (H : Set (Characterization Y K)) :
    discoveryValue lawTV pC pR (recode φ hφ '' H) ≤ discoveryValue lawTV pC pR H := by
  rcases H.eq_empty_or_nonempty with rfl | nonempty
  · simp only [Set.image_empty, discoveryValue, le_refl]
  refine csSup_le ((nonempty.image _).image _) ?_
  rintro _ ⟨_, ⟨Λ, hΛ, rfl⟩, rfl⟩
  exact (lawTV_recode_le hφ Λ pC pR).trans
    (le_csSup (bddAbove_discoveryObjective_tv pC pR H) (Set.mem_image_of_mem _ hΛ))

/-! ### General divergences -/

/-- Rename every point `z` to `e z` in both laws, for some bijection `e` of `ℝ^K`. The divergence
`D` is **bijection invariant** when this never changes its value. Such a `D` gives the same winner
in Eq. 1 after any bijective re-encoding of the scores. A distance that uses how far apart two
scores are, such as the Wasserstein distance, does not have this property. The law `P ∘ e⁻¹` is the
renamed `P`. -/
def BijectionInvariant (D : LawDivergence K) : Prop :=
  ∀ (e : Equiv.Perm (Fin K → ℝ)) (P Q : (Fin K → ℝ) → ℝ), D (P ∘ e.symm) (Q ∘ e.symm) = D P Q

/-- **Total variation is bijection invariant.** -/
theorem lawTV_bijectionInvariant : BijectionInvariant (lawTV (K := K)) := fun e P Q => by
  simp only [lawTV, Function.comp_apply]
  rw [e.symm.tsum_eq fun z => |P z - Q z|]

/-- A bijective re-encoding renames the points of the behavior law. -/
theorem behaviorLaw_recode_equiv (e : Equiv.Perm (Fin K → ℝ))
    (he : Set.MapsTo e (scoreCube K) (scoreCube K)) (Λ : Characterization Y K) (p : Y → ℝ) :
    behaviorLaw (recode e he Λ) p = behaviorLaw Λ p ∘ e.symm := by
  funext z
  exact sum_congr (filter_congr fun _ _ => (Equiv.eq_symm_apply e).symm) fun _ _ => rfl

/-- A bijection of `ℝ^K` that keeps the cube keeps the objective, for every bijection-invariant
`D`. -/
theorem discoveryObjective_recodeEquiv {D : LawDivergence K} (hD : BijectionInvariant D)
    (e : Equiv.Perm (Fin K → ℝ)) (he : Set.MapsTo e (scoreCube K) (scoreCube K)) (pC pR : Y → ℝ)
    (Λ : Characterization Y K) :
    discoveryObjective D pC pR (recode e he Λ) = discoveryObjective D pC pR Λ := by
  rw [discoveryObjective, behaviorLaw_recode_equiv, behaviorLaw_recode_equiv, hD,
    discoveryObjective]

/-- **The argmax of Eq. 1 does not depend on the encoding, for every bijection-invariant `D`.**
Apply one bijection of `ℝ^K` that keeps the cube to every member of `H`. The optima are the
re-encoded optima. -/
theorem isDiscoveryOptimum_recodeEquiv_iff {D : LawDivergence K} (hD : BijectionInvariant D)
    (e : Equiv.Perm (Fin K → ℝ)) (he : Set.MapsTo e (scoreCube K) (scoreCube K)) {pC pR : Y → ℝ}
    {H : Set (Characterization Y K)} {Λ : Characterization Y K} :
    IsDiscoveryOptimum D pC pR (recode e he '' H) (recode e he Λ) ↔
      IsDiscoveryOptimum D pC pR H Λ :=
  isDiscoveryOptimum_image_iff (recode_injective he e.injective.injOn)
    (discoveryObjective_recodeEquiv hD e he pC pR)

/-- The optimal value of Eq. 1 stays the same under such a bijection. -/
theorem discoveryValue_recodeEquiv {D : LawDivergence K} (hD : BijectionInvariant D)
    (e : Equiv.Perm (Fin K → ℝ)) (he : Set.MapsTo e (scoreCube K) (scoreCube K)) (pC pR : Y → ℝ)
    (H : Set (Characterization Y K)) :
    discoveryValue D pC pR (recode e he '' H) = discoveryValue D pC pR H :=
  discoveryValue_image (discoveryObjective_recodeEquiv hD e he pC pR) H

/-! ### Sanity checks -/

/-- For one yes/no question, total variation is the size of the axis gap. -/
theorem lawTV_eq_abs_gap_of_binary {Λ : Characterization Y 1}
    (binary : ∀ y, Λ.score y 0 = 0 ∨ Λ.score y 0 = 1) {p q : Y → ℝ}
    (mass : ∑ y, p y = ∑ y, q y) :
    lawTV (behaviorLaw Λ p) (behaviorLaw Λ q) = |axisMean Λ p 0 - axisMean Λ q 0| := by
  refine le_antisymm ?_ (abs_axisMean_sub_le_lawTV Λ mass 0)
  set no : Fin 1 → ℝ := fun _ => 0
  set yes : Fin 1 → ℝ := fun _ => 1
  have distinct : no ≠ yes := fun h => zero_ne_one (congrFun h 0)
  have sub : univ.image Λ.score ⊆ {no, yes} := by
    intro z hz
    obtain ⟨y, -, rfl⟩ := mem_image.1 hz
    rcases binary y with h | h
    · exact mem_insert.2 (.inl (funext fun i => by rw [Subsingleton.elim i 0, h]))
    · exact mem_insert.2 (.inr (mem_singleton.2 (funext fun i => by
        rw [Subsingleton.elim i 0, h])))
  have bothScores : ∀ (r : Y → ℝ) (g : (Fin 1 → ℝ) → ℝ),
      behaviorLaw Λ r no * g no + behaviorLaw Λ r yes * g yes = ∑ y, r y * g (Λ.score y) := by
    intro r g
    rw [← sum_behaviorLaw_mul, sum_subset sub fun z _ hz => by
      rw [behaviorLaw_eq_zero_of_notMem Λ r hz, zero_mul], sum_pair distinct]
  have rate : ∀ r : Y → ℝ, behaviorLaw Λ r yes = axisMean Λ r 0 := fun r => by
    simpa [no, yes, axisMean] using bothScores r fun z => z 0
  have total : ∀ r : Y → ℝ, behaviorLaw Λ r no + behaviorLaw Λ r yes = ∑ y, r y := fun r => by
    simpa using bothScores r fun _ => 1
  have noGap : behaviorLaw Λ p no - behaviorLaw Λ q no =
      -(axisMean Λ p 0 - axisMean Λ q 0) := by
    linarith [total p, total q, rate p, rate q]
  rw [lawTV_behaviorLaw, sum_subset sub fun z _ hz => by
    rw [behaviorLaw_eq_zero_of_notMem Λ p hz, behaviorLaw_eq_zero_of_notMem Λ q hz, sub_self,
      abs_zero], sum_pair distinct, noGap, rate, rate, abs_neg]
  linarith

/-- The **graded axis** of the sanity check: three replies, scored `0`, `1/2` and `1`. -/
noncomputable def gradedAxis : Characterization (Fin 3) 1 where
  score y _ := ![0, 1 / 2, 1] y
  score_mem y _ := by fin_cases y <;> norm_num

/-- **Rounding**: a score of at least `1/2` becomes `1`, a lower one becomes `0`. It merges the
scores `1/2` and `1`. -/
noncomputable def roundUp (z : Fin 1 → ℝ) (_ : Fin 1) : ℝ := if 1 / 2 ≤ z 0 then 1 else 0

/-- **Asking for a middling score**: the score `1/2` becomes `1`, every other becomes `0`. It
merges the scores `0` and `1`. -/
noncomputable def isMiddling (z : Fin 1 → ℝ) (_ : Fin 1) : ℝ := if z 0 = 1 / 2 then 1 else 0

/-- **Shrinking**: the injective map `z ↦ (1 + z) / 4`. -/
noncomputable def shrink (z : Fin 1 → ℝ) (_ : Fin 1) : ℝ := (1 + z 0) / 4

/-- Rounding keeps scores in `[0, 1]`. -/
theorem roundUp_mapsTo : Set.MapsTo roundUp (scoreCube 1) (scoreCube 1) := fun z _ _ => by
  unfold roundUp
  split_ifs <;> norm_num

/-- Asking for a middling score keeps scores in `[0, 1]`. -/
theorem isMiddling_mapsTo : Set.MapsTo isMiddling (scoreCube 1) (scoreCube 1) := fun z _ _ => by
  unfold isMiddling
  split_ifs <;> norm_num

/-- Shrinking keeps scores in `[0, 1]`. -/
theorem shrink_mapsTo : Set.MapsTo shrink (scoreCube 1) (scoreCube 1) := fun z hz _ =>
  ⟨by unfold shrink; linarith [(hz 0).1], by unfold shrink; linarith [(hz 0).2]⟩

/-- Shrinking is injective. -/
theorem shrink_injOn : Set.InjOn shrink (scoreCube 1) := fun z _ z' _ h => by
  have h0 := congrFun h 0
  simp only [shrink] at h0
  exact funext fun i => by rw [Subsingleton.elim i 0]; linarith

/-- The group's reply law `(1/8, 5/8, 1/4)` of the sanity check. -/
noncomputable def middlingLaw : Fin 3 → ℝ := ![1 / 8, 5 / 8, 1 / 4]

/-- The rest's reply law `(1/4, 1/4, 1/2)` of the sanity check. -/
noncomputable def extremeLaw : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

/-- **Sanity check: a strict loss, a free merge and an injective map.** The graded axis separates
the laws `(1/8, 5/8, 1/4)` and `(1/4, 1/4, 1/2)` by `3/8`. Rounding merges the scores `1/2` and
`1`, which lean toward different groups, and only `1/8` is left. Asking for a middling score merges
`0` and `1`, which lean the same way, and keeps `3/8` although it is not injective. Shrinking is
injective and keeps `3/8`. -/
theorem recode_nondegenerate :
    IsProbabilityVector middlingLaw ∧ IsProbabilityVector extremeLaw ∧
      discoveryObjective lawTV middlingLaw extremeLaw gradedAxis = 3 / 8 ∧
      discoveryObjective lawTV middlingLaw extremeLaw (recode roundUp roundUp_mapsTo gradedAxis) =
        1 / 8 ∧
      discoveryObjective lawTV middlingLaw extremeLaw
        (recode isMiddling isMiddling_mapsTo gradedAxis) = 3 / 8 ∧
      discoveryObjective lawTV middlingLaw extremeLaw (recode shrink shrink_mapsTo gradedAxis) =
        3 / 8 := by
  have mass : ∑ y, middlingLaw y = ∑ y, extremeLaw y := by
    norm_num [middlingLaw, extremeLaw, Fin.sum_univ_three]
  have inj : Function.Injective gradedAxis.score := fun y y' h => by
    have h0 := congrFun h 0
    fin_cases y <;> fin_cases y' <;> first | rfl | norm_num [gradedAxis] at h0
  have whole : discoveryObjective lawTV middlingLaw extremeLaw gradedAxis = 3 / 8 := by
    rw [discoveryObjective, lawTV_eq_tv_of_injective inj, totalVariationDist, Fin.sum_univ_three]
    norm_num [middlingLaw, extremeLaw, abs_of_pos, abs_of_neg]
  refine ⟨⟨fun y => ?_, ?_⟩, ⟨fun y => ?_, ?_⟩, whole, ?_, ?_, ?_⟩
  · fin_cases y <;> norm_num [middlingLaw]
  · norm_num [middlingLaw, Fin.sum_univ_three]
  · fin_cases y <;> norm_num [extremeLaw]
  · norm_num [extremeLaw, Fin.sum_univ_three]
  · rw [discoveryObjective, lawTV_eq_abs_gap_of_binary (fun y => ?_) mass]
    · norm_num [axisMean, recode, roundUp, gradedAxis, middlingLaw, extremeLaw,
        Fin.sum_univ_three, abs_of_pos]
    · fin_cases y <;> norm_num [recode, roundUp, gradedAxis]
  · rw [discoveryObjective, lawTV_eq_abs_gap_of_binary (fun y => ?_) mass]
    · norm_num [axisMean, recode, isMiddling, gradedAxis, middlingLaw, extremeLaw,
        Fin.sum_univ_three, abs_of_pos]
    · fin_cases y <;> norm_num [recode, isMiddling, gradedAxis]
  · rw [lawTV_recode_eq shrink_mapsTo shrink_injOn, whole]

/-- **Flipping** every score, `z ↦ 1 - z`, as a bijection of `ℝ^1`. -/
noncomputable def flipScores : Equiv.Perm (Fin 1 → ℝ) := Equiv.subLeft 1

/-- Flipping keeps scores in `[0, 1]`. -/
theorem flipScores_mapsTo : Set.MapsTo flipScores (scoreCube 1) (scoreCube 1) := fun _ hz i =>
  ⟨sub_nonneg.2 (hz i).2, sub_le_self _ (hz i).1⟩

/-- **Sanity check for the argmax.** The family holds the graded axis, with objective `3/8`, and its
rounding, with objective `1/8`. The graded axis is the solution and the rounding is not. After
flipping both, the flipped graded axis is the solution and the flipped rounding is not. -/
theorem argmax_nondegenerate :
    let rounded := recode roundUp roundUp_mapsTo gradedAxis
    let H : Set (Characterization (Fin 3) 1) := {gradedAxis, rounded}
    let flip := recode (Y := Fin 3) flipScores flipScores_mapsTo
    (IsDiscoveryOptimum lawTV middlingLaw extremeLaw H gradedAxis ∧
        ¬ IsDiscoveryOptimum lawTV middlingLaw extremeLaw H rounded) ∧
      IsDiscoveryOptimum lawTV middlingLaw extremeLaw (flip '' H) (flip gradedAxis) ∧
        ¬ IsDiscoveryOptimum lawTV middlingLaw extremeLaw (flip '' H) (flip rounded) := by
  intro rounded H flip
  obtain ⟨-, -, graded, round, -, -⟩ := recode_nondegenerate
  have best : IsDiscoveryOptimum lawTV middlingLaw extremeLaw H gradedAxis := by
    refine ⟨Set.mem_insert _ _, ?_⟩
    rintro _ (rfl | rfl)
    · exact le_rfl
    · rw [graded, round]
      norm_num
  have worse : ¬ IsDiscoveryOptimum lawTV middlingLaw extremeLaw H rounded := fun h => by
    have := h.2 _ (Set.mem_insert _ _)
    rw [graded, round] at this
    norm_num at this
  exact ⟨⟨best, worse⟩,
    (isDiscoveryOptimum_recodeEquiv_iff lawTV_bijectionInvariant _ flipScores_mapsTo).2 best,
    fun h => worse
      ((isDiscoveryOptimum_recodeEquiv_iff lawTV_bijectionInvariant _ flipScores_mapsTo).1 h)⟩

end LeanInterp.DifferentialTreatment
