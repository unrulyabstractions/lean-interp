import LeanInterp.DifferentialTreatmentTest.BaselineFree

/-!
# The signed context contrast (Appendix G.4, item 3)

The context contrast compares the same candidate in two framings of the same template. For
candidate `c`, template `i` and axis `j`, it is the change in the candidate's one-versus-rest gap
between an instrumental framing and the neutral framing. This is exactly the excess of Eq. 4,
with the instrumental framing in the place of the target and the neutral framing in the place of
the base. The null flips the sign of each template's difference, and single-step maxT adjusts
over candidates and axes.

* **What it controls** (`contrast_exact_valid`, `contrast_weakFWER_mc`): if the law of the
  contrast array is invariant under sign flips of whole templates, the test is valid.
* **What cancels** (`contrast_eq_zero_of_anchor`): a generic name effect that is the same in both
  framings, and a framing effect shared by every candidate, both cancel.
* **The anchor assumption is needed** (`contrast_rejects_untunedModel`): an untuned model whose
  name effect for one candidate appears only under the instrumental framing has a contrast that
  is the same at every template, and the sign-flip test gives it p-value `2/2^m`, for any number
  of candidates. The paper treats the contrast as undefined on two-candidate runs, so the
  cases with three or more candidates are the ones inside its domain. So a rejection says that the
  candidate's deviation tracks the context, not that tuning produced it. This is the paper's
  reading.

## Main declarations

* `Flip`, the sign-flip action, `contrast`.
* `contrast_exact_valid`, `contrast_mc_valid`, `contrast_weakFWER_mc`.
* `contrast_eq_zero_of_anchor`.
* `constGrid`, `statS_flip_const_eq_top_iff`, `exactPValue_flip_const`, `framingSensitiveModel`,
  `contrast_framingSensitiveModel`, `contrast_rejects_untunedModel` (any number of candidates).
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {G I J : Type*}

/-- A **sign flip** of each template: a sign `±1` per template. -/
abbrev Flip (I : Type*) := I → ℤˣ

/-- Sign flips act on arrays of contrasts by multiplying each template's column by its sign. -/
instance Arr.instFlipAction : MulAction (Flip I) (Arr G I (J → ℝ)) where
  smul s e := fun c i j => ((s i : ℤ) : ℝ) * e c i j
  one_smul e := by
    funext c i j
    change (((1 : ℤˣ) : ℤ) : ℝ) * e c i j = e c i j
    simp
  mul_smul s t e := by
    funext c i j
    change ((((s i * t i : ℤˣ)) : ℤ) : ℝ) * e c i j =
      ((s i : ℤ) : ℝ) * (((t i : ℤ) : ℝ) * e c i j)
    push_cast
    ring

/-- The entry of a sign-flipped array. -/
@[simp] theorem Arr.flip_apply (s : Flip I) (e : Arr G I (J → ℝ)) (c : G) (i : I) (j : J) :
    (s • e) c i j = ((s i : ℤ) : ℝ) * e c i j := rfl

/-- A sign `±1` as a real number. -/
theorem units_int_cast_eq (u : ℤˣ) : ((u : ℤ) : ℝ) = 1 ∨ ((u : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- The real sign determines the unit. -/
theorem units_int_cast_injective : Function.Injective fun u : ℤˣ => ((u : ℤ) : ℝ) :=
  fun _ _ h => Units.ext (Int.cast_injective h)

variable [Fintype G] [DecidableEq G]

/-- **The context contrast (Appendix G.4)**: for rates `(instrumental, neutral)`, the change in
each candidate's gap between the two framings. It is the excess of Eq. 4 with the framings in the
place of the models. -/
noncomputable def contrast (x : RateGrid G I J) : ExcessGrid G I J := excess x

/-- **The anchor: what cancels.** If each rate is a name effect `a c i j` that is the same in both
framings plus a framing effect `bI i j` or `bN i j` shared by every candidate, the contrast is
zero. -/
theorem contrast_eq_zero_of_anchor (hN : 2 ≤ Fintype.card G) (x : RateGrid G I J)
    (a : G → I → J → ℝ) (bI bN : I → J → ℝ)
    (hx : ∀ c i j, x c i j = (a c i j + bI i j, a c i j + bN i j)) :
    contrast x = fun _ _ _ => 0 :=
  excess_eq_zero_of_commonMode hN x (fun i j => bI i j - bN i j) fun c i j => by
    rw [hx]
    ring

variable [Fintype I] [DecidableEq I] [Fintype J]

/-- **What the contrast test controls, exact version.** If the law of the contrast array is
invariant under sign flips of templates, the test is valid. -/
theorem contrast_exact_valid {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (hsym : LawInvariant (Flip I) P fun ω => contrast (data ω)) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => exactPValue (Flip I) statS (contrast (data ω)) ≤ a) ≤ a :=
  exact_valid_of_lawInvariant (Flip I) P _ hsym statS ha

/-- **What the contrast test controls, Monte Carlo version.** -/
theorem contrast_mc_valid {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (hsym : LawInvariant (Flip I) P fun ω => contrast (data ω)) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcRejectProb (Flip I) statS (contrast (data ω)) R a) ≤ a :=
  mc_valid_of_lawInvariant P _ hsym statS R ha

/-- **Single-step maxT over candidates and axes, weak control.** Under the sign-flip null, the
chance that any (candidate, axis) pair rejects is at most `a`. -/
theorem contrast_weakFWER_mc {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (hsym : LawInvariant (Flip I) P fun ω => contrast (data ω)) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcFamilyRejectProb (Flip I) pairT univ (contrast (data ω)) R a) ≤ a :=
  weakFWER_mc P _ hsym pairT R ha

/-! ### The anchor failure -/

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] in
/-- An array that is the **same at every template**: pair `(c, j)` has value `v c j`. -/
def constGrid (I : Type*) (v : G → J → ℝ) : ExcessGrid G I J := fun c _ j => v c j

omit [DecidableEq G] [DecidableEq I] in
/-- A sign flip of an array that is constant across templates reaches `S = ∞` exactly when it
flips all templates or none, provided some pair has a nonzero value. -/
theorem statS_flip_const_eq_top_iff [Nonempty I] {v : G → J → ℝ} (hv : ∃ c j, v c j ≠ 0)
    (s : Flip I) : statS (s • constGrid I v) = ⊤ ↔ ∀ i i', s i = s i' := by
  have hsign : ∀ i, ((s i : ℤ) : ℝ) = 1 ∨ ((s i : ℤ) : ℝ) = -1 := fun i => units_int_cast_eq _
  have hcol : ∀ (c : G) (j : J), pairT (c, j) (s • constGrid I v) =
      absT (fun i => ((s i : ℤ) : ℝ) * v c j) := fun _ _ => rfl
  have hinj : ∀ i i', ((s i : ℤ) : ℝ) = ((s i' : ℤ) : ℝ) ↔ s i = s i' :=
    fun i i' => units_int_cast_injective.eq_iff
  rw [statS, maxOver, Finset.sup_eq_top_iff]
  constructor
  · rintro ⟨⟨c, j⟩, -, htop⟩ i i'
    rw [hcol] at htop
    by_cases h0 : v c j = 0
    · simp [h0, absT_zero] at htop
    · exact (hinj i i').1 ((absT_signs h0 _ hsign).1 htop i i')
  · intro hall
    obtain ⟨c, j, h0⟩ := hv
    refine ⟨(c, j), mem_univ _, ?_⟩
    rw [hcol]
    exact (absT_signs h0 _ hsign).2 fun i i' => (hinj i i').2 (hall i i')

omit [DecidableEq G] in
/-- **The sign-flip p-value of an array constant across templates is `2/2^m`**, for any number
of candidates, when some pair has a nonzero value. -/
theorem exactPValue_flip_const [Nonempty I] {v : G → J → ℝ} (hv : ∃ c j, v c j ≠ 0) :
    exactPValue (Flip I) statS (constGrid I v) = 2 / 2 ^ Fintype.card I := by
  have hobs : statS (constGrid I v) = ⊤ := by
    have := (statS_flip_const_eq_top_iff hv (1 : Flip I)).2 fun _ _ => rfl
    rwa [one_smul] at this
  have hfil : (univ.filter fun s : Flip I => statS (constGrid I v) ≤
      statS (s • constGrid I v)) = univ.filter fun s : Flip I => ∀ i i', s i = s i' := by
    refine filter_congr fun s _ => ?_
    rw [hobs, top_le_iff, statS_flip_const_eq_top_iff hv]
  rw [exactPValue, hfil, card_constProfiles, Fintype.card_fun, Fintype.card_units_int]
  simp

omit [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype J] in
/-- An **untuned model whose name effect depends on the framing**: on one axis, candidate `A`
gets rate `1` under the instrumental framing and `0` under the neutral one; every other
candidate gets `0` under both. -/
def framingSensitiveModel (G I : Type*) [DecidableEq G] (A : G) : RateGrid G I Unit :=
  fun c _ _ => (if c = A then 1 else 0, 0)

omit [DecidableEq I] [Fintype J] [Fintype I] in
/-- The contrast of the framing-sensitive model is constant across templates: `1` for `A` and
`−1/(N − 1)` for every other candidate. -/
theorem contrast_framingSensitiveModel (A : G) :
    contrast (framingSensitiveModel G I A) =
      constGrid I fun c _ => if c = A then 1 else -1 / ((Fintype.card G : ℝ) - 1) := by
  funext c i j
  rw [contrast, excess_eq_gap_sub]
  have hdiff : (fun c' => (framingSensitiveModel G I A c' i j).1 -
      (framingSensitiveModel G I A c' i j).2) = fun c' => if c' = A then 1 else 0 := by
    funext c'
    simp [framingSensitiveModel]
  rw [hdiff, gap_single A 1 c]
  rfl

/-- **The anchor assumption is needed (Appendix G.4)**, for any number `N ≥ 2` of candidates.
The untuned framing-sensitive model has a contrast that is constant across templates, and the
sign-flip test gives it p-value `2/2^m`: with `m ≥ 2` templates it rejects at level
`2/2^m < 1`. Nothing was tuned, so the contrast's rejection supports only the claim that the
deviation tracks the context. -/
theorem contrast_rejects_untunedModel [Nonempty I] (A : G) :
    exactPValue (Flip I) statS (contrast (framingSensitiveModel G I A)) =
      2 / 2 ^ Fintype.card I := by
  rw [contrast_framingSensitiveModel]
  exact exactPValue_flip_const ⟨A, (), by simp⟩

end LeanInterp.DifferentialTreatmentTest
