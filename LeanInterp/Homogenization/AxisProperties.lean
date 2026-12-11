import LeanInterp.Homogenization.Axes
import LeanInterp.Homogenization.Examples

/-!
# Ideal properties of a behavior characterization: independence and invariance (Section 5)

Section 5 of Rios-Sialer warns that a duplicated or negated axis changes the profile without
changing a single response (`Axes.lean`). This raises a design question: which properties should
the axes of a characterization `B : Y → [0, 1]^n` have? Should they be uncorrelated, or linearly
independent? This file answers the linear-algebra half and checks which statistics of the paper
are invariant under the natural re-encodings of the axes. `AxisCovariance.lean` treats
correlation.

Terms from the paper. The **default behavior** `d` is the expected score `E_P[B]` (Eq. 6). The
**orientation** of a response `y` is `B(y) − d` (Eq. 10). The **deviance** of `y` is the
root mean square of its orientation (Eq. 11). The **profile** is `d` divided by its sum, and its
Shannon entropy is Eq. 12. The **support** of `P` is the set of responses with positive
probability.

* **Linear independence is too weak.** For a nonconstant axis `b`, the functions `b` and `1 - b`
  are linearly independent, so a negated copy passes the test.
* **Affine independence is the right notion.** No axis is an affine function of the others on a
  set of responses (the support, say). Equivalently, the constant function `1` and the axes are
  linearly independent. It excludes duplicated, negated and affinely rescaled copies.
* **Invariances.** The deviance (Eq. 11) is unchanged when we negate an axis or permute the axes.
  The profile entropy (Eq. 12) is unchanged under permutation. Duplicating one axis of `n ≥ 2`
  changes the deviance, unless the squared orientation on that axis equals the mean squared
  orientation over all axes.

## Main declarations

* `reindexAxes`, `permuteAxes`, `duplicateAxisAt`, `negateAxisAt`: re-encodings of the axes.
* `LinearlyIndependentAxes`, `AffinelyIndependentAxes`: the two independence notions.
* `negateAxis_linearlyIndependent`: a negated copy is linearly independent of the original.
* `affinelyIndependentAxes_iff`: affine independence means no axis is an affine function of the
  others. `not_affinelyIndependentAxes_of_affine_copy` and its corollaries exclude copies.
* `localDeviance_negateAxisAt`, `localDeviance_permuteAxes`, `profileEntropy_permuteAxes`.
* `localDeviance_duplicateAxisAt_sq`, `localDeviance_duplicateAxisAt_eq_iff`: duplication.
-/

namespace LeanInterp.Homogenization

open Finset

variable {Y : Type*} {n m : ℕ}

/-! ### Re-encodings of the axes -/

/-- **Reindexing the axes.** Axis `i` of the new characterization asks the question that axis
`s i` of `B` asks. A permutation `s` reorders the questions. A non-injective `s` repeats some. -/
def reindexAxes (B : BehaviorCharacterization Y n) (s : Fin m → Fin n) :
    BehaviorCharacterization Y m where
  score y i := B.score y (s i)
  score_mem y i := B.score_mem y (s i)

/-- **Permuting the axes**: ask the same questions in another order. -/
def permuteAxes (B : BehaviorCharacterization Y n) (σ : Equiv.Perm (Fin n)) :
    BehaviorCharacterization Y n :=
  reindexAxes B σ

/-- The index map of a duplication: the first `n` new axes are the old ones, and the extra last
axis repeats axis `k`. -/
def duplicateIndex (k : Fin n) (i : Fin (n + 1)) : Fin n :=
  if h : (i : ℕ) < n then ⟨i, h⟩ else k

/-- The first `n` new axes of a duplication are the old ones. -/
theorem duplicateIndex_castSucc (k j : Fin n) : duplicateIndex k j.castSucc = j := by
  simp [duplicateIndex]

/-- The last new axis of a duplication is axis `k`. -/
theorem duplicateIndex_last (k : Fin n) : duplicateIndex k (Fin.last n) = k := by
  simp [duplicateIndex]

/-- **Duplicating axis `k`**: append a copy of axis `k` as a new last axis. For `n = 1` this is
`duplicateAxis` of `Axes.lean` (`duplicateAxisAt_zero`). -/
def duplicateAxisAt (B : BehaviorCharacterization Y n) (k : Fin n) :
    BehaviorCharacterization Y (n + 1) :=
  reindexAxes B (duplicateIndex k)

/-- Axis `i` of the duplicated characterization asks the question of axis `duplicateIndex k i`. -/
theorem duplicateAxisAt_score (B : BehaviorCharacterization Y n) (k : Fin n) (y : Y)
    (i : Fin (n + 1)) : (duplicateAxisAt B k).score y i = B.score y (duplicateIndex k i) :=
  rfl

/-- With one axis, duplicating axis `0` gives the characterization `duplicateAxis` of
`Axes.lean`. -/
theorem duplicateAxisAt_zero (B : BehaviorCharacterization Y 1) :
    (duplicateAxisAt B 0).score = (duplicateAxis B).score := by
  funext y i
  fin_cases i <;> rfl

/-- **Negating axis `k` in place**: replace the question `b_k` by its opposite `1 - b_k`. The
other axes stay the same. -/
def negateAxisAt (B : BehaviorCharacterization Y n) (k : Fin n) : BehaviorCharacterization Y n where
  score y i := if i = k then 1 - B.score y i else B.score y i
  score_mem y i := by
    have h := B.score_mem y i
    split_ifs
    · exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · exact h

/-! ### Linear and affine independence of the axes -/

/-- The axes of `B` as real functions of the response, axis `i` being `y ↦ B(y)ᵢ`. -/
def axisFunctions (B : BehaviorCharacterization Y n) : Fin n → Y → ℝ := fun i y => B.score y i

/-- **Linearly independent axes**: no nontrivial linear combination of the axis functions
vanishes on every response. This is the plain reading of "linearly independent axes", so it
ranges over all of `Y`. -/
def LinearlyIndependentAxes (B : BehaviorCharacterization Y n) : Prop :=
  LinearIndependent ℝ (axisFunctions B)

/-- The constant function `1` followed by the axes of `B`, all restricted to a set `S` of
responses. -/
def affineFamily (S : Set Y) (B : BehaviorCharacterization Y n) : Fin (n + 1) → S → ℝ :=
  Fin.cons (fun _ => 1) fun i y => B.score y i

/-- **Affinely independent axes on a set `S` of responses** (for instance the support of the
model's distribution). The functions `1, b₁, …, bₙ`, restricted to `S`, are linearly independent.
`affinelyIndependentAxes_iff` shows this means that no axis is an affine function of the others
on `S`. -/
def AffinelyIndependentAxes (S : Set Y) (B : BehaviorCharacterization Y n) : Prop :=
  LinearIndependent ℝ (affineFamily S B)

/-- A linear combination of `1, b₁, …, bₙ` with coefficients `g`, evaluated at one response. -/
theorem affineFamily_sum_apply (S : Set Y) (B : BehaviorCharacterization Y n)
    (g : Fin (n + 1) → ℝ) (y : S) :
    (∑ i, g i • affineFamily S B i) y = g 0 + ∑ j, g j.succ * B.score y j := by
  simp [affineFamily, Fin.sum_univ_succ, Finset.sum_apply]

/-- **A negated copy is linearly independent of the original.** Let `B` have one axis `b` that is
not constant. Then `b` and `1 - b` are linearly independent functions. So linear independence
lets the negated copy of `negateAxis` through. -/
theorem negateAxis_linearlyIndependent (B : BehaviorCharacterization Y 1)
    (h : ∃ y z, B.score y 0 ≠ B.score z 0) : LinearlyIndependentAxes (negateAxis B) := by
  obtain ⟨y, z, hyz⟩ := h
  have hfun : axisFunctions (negateAxis B) =
      ![fun y => B.score y 0, fun y => 1 - B.score y 0] := by
    funext i; fin_cases i <;> rfl
  rw [LinearlyIndependentAxes, hfun, LinearIndependent.pair_iff]
  intro s t hst
  have hy := congrFun hst y
  have hz := congrFun hst z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy hz
  have hst' : (s - t) * (B.score y 0 - B.score z 0) = 0 := by linarith
  have hs : s = t := sub_eq_zero.1 ((mul_eq_zero.1 hst').resolve_right (sub_ne_zero.2 hyz))
  subst hs
  constructor <;> linarith

/-- **A duplicated axis is linearly dependent**: its two axis functions are equal. -/
theorem duplicateAxis_not_linearlyIndependent (B : BehaviorCharacterization Y 1) :
    ¬ LinearlyIndependentAxes (duplicateAxis B) := by
  intro h
  have h01 : axisFunctions (duplicateAxis B) 0 = axisFunctions (duplicateAxis B) 1 := rfl
  exact absurd (h.injective h01) (by decide)

/-- **Solving a linear relation for one axis.** If `g₀ + ∑ⱼ gⱼ bⱼ(y) = 0` and `gᵢ ≠ 0`, then
`bᵢ(y)` is an affine function of the other axes at `y`, with coefficient `0` on axis `i`. -/
theorem axis_eq_affine_of_relation (B : BehaviorCharacterization Y n) (y : Y) (g₀ : ℝ)
    (g : Fin n → ℝ) {i : Fin n} (hi : g i ≠ 0) (h : g₀ + ∑ j, g j * B.score y j = 0) :
    B.score y i = -g₀ / g i + ∑ j, (if j = i then 0 else -g j / g i) * B.score y j := by
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [↓reduceIte, zero_mul, zero_add]
  -- On the other axes the new coefficients are the old ones divided by `-gᵢ`.
  have hsum : ∑ j ∈ univ.erase i, (if j = i then 0 else -g j / g i) * B.score y j =
      -(∑ j ∈ univ.erase i, g j * B.score y j) / g i := by
    rw [neg_div, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [ne_of_mem_erase hj, ↓reduceIte]
    ring
  rw [hsum]
  field_simp
  linarith

/-- **Affine independence means no axis is an affine function of the others** on `S`. For a
nonempty set `S` of responses, the functions `1, b₁, …, bₙ` are linearly independent on `S`
exactly when no axis `bᵢ` equals `c + ∑ⱼ aⱼ bⱼ` on `S` with `aᵢ = 0`. -/
theorem affinelyIndependentAxes_iff {S : Set Y} (hS : S.Nonempty)
    (B : BehaviorCharacterization Y n) :
    AffinelyIndependentAxes S B ↔ ∀ i, ¬ ∃ (c : ℝ) (a : Fin n → ℝ), a i = 0 ∧
      ∀ y ∈ S, B.score y i = c + ∑ j, a j * B.score y j := by
  rw [AffinelyIndependentAxes, Fintype.linearIndependent_iff]
  constructor
  · rintro hli i ⟨c, a, hai, hrel⟩
    -- The relation `bᵢ - c - ∑ⱼ aⱼ bⱼ = 0` has coefficient `1` on `bᵢ`.
    let g : Fin (n + 1) → ℝ := Fin.cons (-c) fun j => (if j = i then 1 else 0) - a j
    have hsum : ∑ l, g l • affineFamily S B l = 0 := by
      funext y
      rw [affineFamily_sum_apply]
      simp only [g, Fin.cons_zero, Fin.cons_succ, sub_mul, ite_mul, one_mul, zero_mul,
        sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, Pi.zero_apply]
      linarith [hrel y y.property]
    have := hli g hsum i.succ
    simp [g, hai] at this
  · intro hno g hg
    have hrel : ∀ y ∈ S, g 0 + ∑ j, g j.succ * B.score y j = 0 := fun y hy => by
      rw [← affineFamily_sum_apply S B g ⟨y, hy⟩, hg]; rfl
    -- Every axis coefficient vanishes: otherwise we could solve for that axis.
    have hax : ∀ i : Fin n, g i.succ = 0 := fun i => by
      by_contra hi
      exact hno i ⟨-g 0 / g i.succ, fun j => if j = i then 0 else -g j.succ / g i.succ,
        by simp, fun y hy => axis_eq_affine_of_relation B y (g 0) (fun j => g j.succ) hi
          (hrel y hy)⟩
    have h0 : g 0 = 0 := by
      obtain ⟨y, hy⟩ := hS
      simpa [hax] using hrel y hy
    intro l
    cases l using Fin.cases with
    | zero => exact h0
    | succ i => exact hax i

/-- **Affine independence excludes affine copies.** If `bᵢ = α + β bⱼ` on a nonempty set `S`, for
some `j ≠ i`, the axes are not affinely independent on `S`. This covers duplicates
(`α = 0, β = 1`), negations (`α = 1, β = -1`) and affine rescalings. -/
theorem not_affinelyIndependentAxes_of_affine_copy {S : Set Y} (hS : S.Nonempty)
    (B : BehaviorCharacterization Y n) {i j : Fin n} (hij : i ≠ j) (α β : ℝ)
    (h : ∀ y ∈ S, B.score y i = α + β * B.score y j) : ¬ AffinelyIndependentAxes S B := by
  rw [affinelyIndependentAxes_iff hS]
  push Not
  refine ⟨i, α, fun l => if l = j then β else 0, by simp [hij], fun y hy => ?_⟩
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  exact h y hy

/-- **A duplicated axis is not affinely independent** of the original, on any nonempty `S`. -/
theorem duplicateAxis_not_affinelyIndependent {S : Set Y} (hS : S.Nonempty)
    (B : BehaviorCharacterization Y 1) : ¬ AffinelyIndependentAxes S (duplicateAxis B) :=
  not_affinelyIndependentAxes_of_affine_copy hS _ (i := 1) (j := 0) (by decide) 0 1
    fun _ _ => by simp [duplicateAxis, twoAxes]

/-- **A negated axis is not affinely independent** of the original, on any nonempty `S`, although
it is linearly independent (`negateAxis_linearlyIndependent`). -/
theorem negateAxis_not_affinelyIndependent {S : Set Y} (hS : S.Nonempty)
    (B : BehaviorCharacterization Y 1) : ¬ AffinelyIndependentAxes S (negateAxis B) :=
  not_affinelyIndependentAxes_of_affine_copy hS _ (i := 1) (j := 0) (by decide) 1 (-1)
    fun _ _ => by simp [negateAxis, twoAxes, sub_eq_add_neg]

/-- **Sanity check: the hypothesis of `negateAxis_linearlyIndependent` holds.** The even-split
axis of `Examples.lean` takes the values `1` and `0`. -/
theorem evenSplit_nonconstant : ∃ y z, evenSplit.score y 0 ≠ evenSplit.score z 0 :=
  ⟨true, false, by simp [evenSplit]⟩

/-- Two indicator axes on three responses: axis `0` asks "is it response `1`?", axis `1` asks
"is it response `2`?". -/
noncomputable def indicatorAxes : BehaviorCharacterization (Fin 3) 2 where
  score y := ![if y = 1 then 1 else 0, if y = 2 then 1 else 0]
  score_mem y i := by fin_cases i <;> fin_cases y <;> simp

/-- **Sanity check: affine independence is satisfiable.** The two indicator axes and the constant
are linearly independent on all three responses. So the definition is not vacuous. -/
theorem indicatorAxes_affinelyIndependent : AffinelyIndependentAxes Set.univ indicatorAxes := by
  rw [AffinelyIndependentAxes, Fintype.linearIndependent_iff]
  intro g hg
  have h : ∀ y : Fin 3, g 0 + ∑ j, g j.succ * indicatorAxes.score y j = 0 := fun y => by
    rw [← affineFamily_sum_apply Set.univ indicatorAxes g ⟨y, trivial⟩, hg]; rfl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [indicatorAxes, Fin.sum_univ_two] at h0 h1 h2
  intro l
  fin_cases l <;> simp <;> linarith

/-! ### Invariance of the deviance and of the entropy -/

/-- The default behavior of a reindexed characterization is the reindexed default behavior. -/
theorem defaultBehavior_reindexAxes (P : PMF Y) (B : BehaviorCharacterization Y n)
    (s : Fin m → Fin n) : defaultBehavior P (reindexAxes B s) = defaultBehavior P B ∘ s :=
  rfl

/-- The dimension-normalized norm (Eq. 8) is unchanged when the entries are reordered. -/
theorem rms_comp_perm (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) : rms (v ∘ σ) = rms v := by
  simp only [rms, Function.comp_apply, Equiv.sum_comp σ fun i => v i ^ 2]

/-- The dimension-normalized norm depends only on the squares of the entries. -/
theorem rms_congr_sq {v w : Fin n → ℝ} (h : ∀ i, v i ^ 2 = w i ^ 2) : rms v = rms w := by
  simp only [rms, h]

/-- **The deviance does not depend on the order of the axes** (Eq. 11). -/
theorem localDeviance_permuteAxes (P : PMF Y) (B : BehaviorCharacterization Y n)
    (σ : Equiv.Perm (Fin n)) (y : Y) :
    localDeviance P (permuteAxes B σ) y = localDeviance P B y :=
  rms_comp_perm σ (orientation B (defaultBehavior P B) y)

/-- **The expected deviance and its variance do not depend on the order of the axes** (Eq. 13). -/
theorem expectedDeviance_permuteAxes (P : PMF Y) (B : BehaviorCharacterization Y n)
    (σ : Equiv.Perm (Fin n)) :
    expectedDeviance P (permuteAxes B σ) = expectedDeviance P B ∧
      devianceVariance P (permuteAxes B σ) = devianceVariance P B := by
  have h : localDeviance P (permuteAxes B σ) = localDeviance P B :=
    funext (localDeviance_permuteAxes P B σ)
  exact ⟨by rw [expectedDeviance, h, expectedDeviance],
    by rw [devianceVariance, h, expectedDeviance, h, devianceVariance, expectedDeviance]⟩

/-- The profile of a reordered vector is the reordered profile. -/
theorem profile_comp_perm (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    profile (v ∘ σ) = profile v ∘ σ := by
  funext i
  simp only [profile, Function.comp_apply, Equiv.sum_comp σ v]

/-- The entropy of a profile (Eq. 12) does not depend on the order of the axes. -/
theorem profileEntropy_comp_perm (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    profileEntropy (v ∘ σ) = profileEntropy v := by
  simp only [profileEntropy, profile_comp_perm, shannonEntropy, Function.comp_apply,
    Equiv.sum_comp σ fun i => Real.negMulLog (profile v i)]

/-- **The profile entropy does not depend on the order of the axes** (Eq. 12). -/
theorem profileEntropy_permuteAxes (P : PMF Y) (B : BehaviorCharacterization Y n)
    (σ : Equiv.Perm (Fin n)) :
    profileEntropy (defaultBehavior P (permuteAxes B σ)) =
      profileEntropy (defaultBehavior P B) := by
  rw [permuteAxes, defaultBehavior_reindexAxes]
  exact profileEntropy_comp_perm σ _

variable [Finite Y]

/-- The expectation of `1 - f` is `1 - E[f]`. -/
theorem expectation_one_sub (P : PMF Y) (f : Y → ℝ) :
    expectation P (fun y => 1 - f y) = 1 - expectation P f := by
  have h : (fun y => 1 - f y) = fun y => 1 + (-1) * f y := by funext y; ring
  rw [h, expectation_add', expectation_const, expectation_const_mul]
  ring

/-- **The default behavior after negating axis `k`.** Entry `k` becomes `1 − dₖ`; the other
entries stay. -/
theorem defaultBehavior_negateAxisAt (P : PMF Y) (B : BehaviorCharacterization Y n) (k i : Fin n) :
    defaultBehavior P (negateAxisAt B k) i =
      if i = k then 1 - defaultBehavior P B i else defaultBehavior P B i := by
  by_cases h : i = k
  · simp only [defaultBehavior, negateAxisAt, h, ite_true]
    exact expectation_one_sub P _
  · simp only [defaultBehavior, negateAxisAt, h, ite_false]

/-- Negating axis `k` flips the sign of the orientation on axis `k` and keeps the others. -/
theorem orientation_negateAxisAt (P : PMF Y) (B : BehaviorCharacterization Y n) (k i : Fin n)
    (y : Y) :
    orientation (negateAxisAt B k) (defaultBehavior P (negateAxisAt B k)) y i =
      if i = k then -orientation B (defaultBehavior P B) y i
      else orientation B (defaultBehavior P B) y i := by
  rw [orientation, defaultBehavior_negateAxisAt, orientation]
  by_cases h : i = k
  · simp only [negateAxisAt, h, ite_true]; ring
  · simp only [negateAxisAt, h, ite_false]

/-- **Negating an axis does not change the deviance** (Eq. 11). The orientation on the negated
axis changes sign, and the norm depends only on squares. -/
theorem localDeviance_negateAxisAt (P : PMF Y) (B : BehaviorCharacterization Y n) (k : Fin n)
    (y : Y) : localDeviance P (negateAxisAt B k) y = localDeviance P B y := by
  refine rms_congr_sq fun i => ?_
  rw [orientation_negateAxisAt]
  split_ifs <;> ring

/-- **Negating an axis changes neither the expected deviance nor its variance** (Eq. 13). -/
theorem expectedDeviance_negateAxisAt (P : PMF Y) (B : BehaviorCharacterization Y n)
    (k : Fin n) :
    expectedDeviance P (negateAxisAt B k) = expectedDeviance P B ∧
      devianceVariance P (negateAxisAt B k) = devianceVariance P B := by
  have h : localDeviance P (negateAxisAt B k) = localDeviance P B :=
    funext (localDeviance_negateAxisAt P B k)
  exact ⟨by rw [expectedDeviance, h, expectedDeviance],
    by rw [devianceVariance, h, expectedDeviance, h, devianceVariance, expectedDeviance]⟩

omit [Finite Y] in
/-- **The squared deviance after duplicating axis `k`.** With `n > 0` axes, the duplicated
characterization has `n + 1` axes, and its squared deviance is the old sum of squares plus the
square of the orientation on axis `k`, divided by `n + 1`. The RMS of Eq. 8 gives the duplicated
axis double weight. -/
theorem localDeviance_duplicateAxisAt_sq (hn : 0 < n) (P : PMF Y)
    (B : BehaviorCharacterization Y n) (k : Fin n) (y : Y) :
    localDeviance P (duplicateAxisAt B k) y ^ 2 =
      (n * localDeviance P B y ^ 2 + (B.score y k - defaultBehavior P B k) ^ 2) / (n + 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : defaultBehavior P (duplicateAxisAt B k) = defaultBehavior P B ∘ duplicateIndex k :=
    rfl
  rw [localDeviance, deviance, rms_sq (Nat.succ_pos n), localDeviance, deviance, rms_sq hn,
    Fin.sum_univ_castSucc, hd]
  simp only [orientation, duplicateAxisAt_score, Function.comp_apply, duplicateIndex_castSucc,
    duplicateIndex_last]
  push_cast
  field_simp

/-- **When duplication leaves the deviance unchanged.** With `n > 0` axes, duplicating axis `k`
keeps the deviance of `y` exactly when the squared orientation on axis `k` equals the squared
deviance, the mean square over all axes. With one axis this always holds, since the mean square
is then the square of that axis. With two or more axes it fails in general
(`duplicate_changes_deviance`). -/
theorem localDeviance_duplicateAxisAt_eq_iff (hn : 0 < n) (P : PMF Y)
    (B : BehaviorCharacterization Y n) (k : Fin n) (y : Y) :
    localDeviance P (duplicateAxisAt B k) y = localDeviance P B y ↔
      (B.score y k - defaultBehavior P B k) ^ 2 = localDeviance P B y ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 := (localDeviance_mem_Icc P (duplicateAxisAt B k) y).1
  have h1 := (localDeviance_mem_Icc P B y).1
  rw [← pow_left_inj₀ h0 h1 two_ne_zero, localDeviance_duplicateAxisAt_sq hn,
    div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

end LeanInterp.Homogenization
