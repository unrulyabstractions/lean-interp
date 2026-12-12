import LeanInterp.DifferentialTreatmentTest.MonteCarlo

/-!
# Single-step maxT controls the family-wise error rate (Section 4.1, items (b) and (c))

Section 4.1 tests many (group, axis) pairs at once. To decide which pairs reject, the paper
compares each pair's statistic with the null distribution of the **maximum** over all pairs, the
single-step maxT adjustment of Westfall and Young (1993). Let `y` be the data, `Γ` the finite
group of relabellings, `T_h y` the statistic of pair `h`, and `g k` the `k`-th of `R` random
relabellings. Pair `h` gets the adjusted p-value

  `p̃(h) = #{γ : T_h(y) ≤ max_{h'} T_{h'}(γ • y)} / |Γ|`

(exact version) or `(1 + #{k : T_h(y) ≤ max_{h'} T_{h'}(g k • y)}) / (1 + R)` (Monte Carlo).

We prove three facts. Item (a), validity of a single test, is in `Randomization.lean` and
`MonteCarlo.lean`. Here item (b) is family-wise error control and item (c) is monotonicity.

* **(c) Monotone.** A larger raw statistic never gets a larger adjusted p-value
  (`adjExactP_anti`, `adjMcP_anti`). The pair at the maximum gets the p-value of the maximum
  itself (`adjExactP_eq_of_max`), which is why the paper says the verdict "needs no further
  correction".
* **(b) Weak control.** If every pair's null holds (the law of the data is invariant), the chance
  that any pair rejects is at most `a` (`weakFWER_exact`, `weakFWER_mc`).
* **(b) Strong control under subset pivotality.** Let `nulls` be the set of true null pairs. If the
  statistics of `nulls`, on every relabelling of the data, have a law that relabelling does not
  change, the chance that any pair of `nulls` rejects is at most `a`, whatever the false nulls do
  (`strongFWER_exact`, `strongFWER_mc`). This hypothesis is `NullBlockInvariant`. The classical
  form of subset pivotality, `SubsetPivotal`, says the true-null statistics behave as under some
  distribution where every null holds. It implies `NullBlockInvariant`
  (`nullBlockInvariant_of_subsetPivotal`).

The key step is a domination. A true null `h ∈ nulls` that rejects against the maximum over all
pairs also rejects against the smaller maximum over `nulls` alone, and that is a single valid test.

## Main declarations

* `maxOver`, `adjExactP`, `adjMcP`, `mcFamilyRejectProb`.
* `nullBlock`, `NullBlockInvariant`, `SubsetPivotal`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
variable {H : Type*} [Fintype H] [DecidableEq H] {α : Type*} [LinearOrder α] [OrderBot α]

/-- The **maximum** of the statistics `T h y` over a set `s` of hypotheses (`⊥` if `s` is
empty). With `s` all pairs this is the paper's `S` of Equation 5. -/
def maxOver (T : H → Y → α) (s : Finset H) (y : Y) : α :=
  s.sup fun h => T h y

variable (Γ) in
/-- The **single-step maxT adjusted p-value**, exact version: the share of relabellings whose
maximum over all pairs reaches the raw statistic of pair `h`. -/
noncomputable def adjExactP (T : H → Y → α) (h : H) (y : Y) : ℝ :=
  (#{γ : Γ | T h y ≤ maxOver T univ (γ • y)} : ℝ) / Fintype.card Γ

omit [Fintype Γ] in
/-- The single-step maxT adjusted p-value, Monte Carlo version, with `R` drawn relabellings. -/
noncomputable def adjMcP (T : H → Y → α) (h : H) (y : Y) {R : ℕ} (g : Fin R → Γ) : ℝ :=
  (1 + #{k : Fin R | T h y ≤ maxOver T univ (g k • y)} : ℝ) / (R + 1)

variable (Γ) in
/-- The chance, over `R` uniform relabellings, that **some pair of `nulls` rejects** at level `a`
under the Monte Carlo maxT adjustment. With `nulls` all pairs this is the chance of any
rejection. -/
noncomputable def mcFamilyRejectProb (T : H → Y → α) (nulls : Finset H) (y : Y) (R : ℕ) (a : ℝ) :
    ℝ :=
  (∑ g : Fin R → Γ, if ∃ h ∈ nulls, adjMcP T h y g ≤ a then (1 : ℝ) else 0) /
    Fintype.card Γ ^ R

/-! ### Item (c): adjusted p-values are monotone in the raw statistic -/

omit [DecidableEq H] in
/-- **Item (c), exact version.** A pair with a larger raw statistic has a smaller (or equal)
adjusted p-value. -/
theorem adjExactP_anti (T : H → Y → α) {h h' : H} (y : Y) (hle : T h y ≤ T h' y) :
    adjExactP Γ T h' y ≤ adjExactP Γ T h y := by
  unfold adjExactP
  gcongr

omit [Fintype Γ] [DecidableEq H] in
/-- **Item (c), Monte Carlo version.** For every draw of relabellings, a pair with a larger raw
statistic has a smaller (or equal) adjusted p-value. -/
theorem adjMcP_anti (T : H → Y → α) {h h' : H} (y : Y) {R : ℕ} (g : Fin R → Γ)
    (hle : T h y ≤ T h' y) : adjMcP T h' y g ≤ adjMcP T h y g := by
  unfold adjMcP
  gcongr

omit [DecidableEq H] in
/-- The pair at the maximum gets the p-value of the maximum itself. So the run-level verdict on
`S` needs no correction for testing many pairs. -/
theorem adjExactP_eq_of_max (T : H → Y → α) {h : H} (y : Y) (hmax : T h y = maxOver T univ y) :
    adjExactP Γ T h y = exactPValue Γ (maxOver T univ) y := by
  simp only [adjExactP, exactPValue, hmax]

/-! ### The domination step -/

omit [DecidableEq H] in
/-- A true null `h ∈ nulls` has an adjusted p-value at least the p-value of the maximum over `nulls`
alone. -/
theorem exactPValue_maxOver_le_adj (T : H → Y → α) {nulls : Finset H} {h : H} (hh : h ∈ nulls)
    (y : Y) : exactPValue Γ (maxOver T nulls) y ≤ adjExactP Γ T h y := by
  unfold exactPValue adjExactP
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.2 (card_le_card fun γ hγ => ?_)
  simp only [mem_filter, mem_univ, true_and] at hγ ⊢
  calc T h y ≤ maxOver T nulls y := le_sup (f := fun h => T h y) hh
    _ ≤ maxOver T nulls (γ • y) := hγ
    _ ≤ maxOver T univ (γ • y) := sup_mono (subset_univ nulls)

omit [Fintype Γ] [DecidableEq H] in
/-- The Monte Carlo form of the domination step. -/
theorem mcPValue_maxOver_le_adj (T : H → Y → α) {nulls : Finset H} {h : H} (hh : h ∈ nulls)
    (y : Y) {R : ℕ} (g : Fin R → Γ) : mcPValue (maxOver T nulls) y g ≤ adjMcP T h y g := by
  unfold mcPValue adjMcP
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (add_le_add_iff_left 1).2 (Nat.cast_le.2 (card_le_card fun k hk => ?_))
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  calc T h y ≤ maxOver T nulls y := le_sup (f := fun h => T h y) hh
    _ ≤ maxOver T nulls (g k • y) := hk
    _ ≤ maxOver T univ (g k • y) := sup_mono (subset_univ nulls)

/-! ### Subset pivotality -/

omit [Fintype Γ] in
/-- The **true-null block** of the data `y`: for every relabelling `δ` and every pair `h ∈ nulls`,
the statistic `T h (δ • y)`. Pairs outside `nulls` are masked to `⊥`. The maxT decisions about
`nulls` read the data only through this block. -/
def nullBlock (T : H → Y → α) (nulls : Finset H) (y : Y) : Γ → H → α :=
  fun δ h => if h ∈ nulls then T h (δ • y) else ⊥

/-- **Subset pivotality, randomization form.** The law of the true-null block is unchanged when
the data is relabelled. This is the hypothesis under which maxT controls the family-wise error
rate strongly. It is implied by the complete null (`nullBlockInvariant_of_lawInvariant`) and by
the classical form `SubsetPivotal`. -/
def NullBlockInvariant {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y) (T : H → Y → α)
    (nulls : Finset H) : Prop :=
  ∀ φ : (Γ → H → α) → ℝ, InvariantFor Γ P f fun y => φ (nullBlock T nulls y)

/-- **Subset pivotality (Westfall and Young, 1993).** The joint law of the true-null statistics,
on the data and all its relabellings, is the same as under some distribution `Q` where every
null hypothesis holds. -/
def SubsetPivotal {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y) (T : H → Y → α)
    (nulls : Finset H) : Prop :=
  ∃ Q : FinDist Ω, LawInvariant Γ Q f ∧
    ∀ φ : (Γ → H → α) → ℝ, P.expect (fun ω => φ (nullBlock T nulls (f ω))) =
      Q.expect (fun ω => φ (nullBlock T nulls (f ω)))

omit [Fintype Γ] [Fintype H] in
/-- Relabelling the data by `γ` reindexes its true-null block by `δ ↦ δ * γ`. -/
theorem nullBlock_smul (T : H → Y → α) (nulls : Finset H) (γ : Γ) (y : Y) :
    nullBlock T nulls (γ • y) = fun δ h => nullBlock T nulls y (δ * γ) h := by
  funext δ h
  simp [nullBlock, mul_smul]

omit [Fintype Γ] [Fintype H] in
/-- The complete null implies subset pivotality for every set of true nulls. -/
theorem nullBlockInvariant_of_lawInvariant {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (f : Ω → Y) (hnull : LawInvariant Γ P f) (T : H → Y → α) (nulls : Finset H) :
    NullBlockInvariant (Γ := Γ) P f T nulls :=
  fun _ => hnull _

omit [Fintype Γ] [Fintype H] in
/-- The classical form of subset pivotality implies the randomization form. -/
theorem nullBlockInvariant_of_subsetPivotal {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (f : Ω → Y) (T : H → Y → α) (nulls : Finset H) (hsp : SubsetPivotal (Γ := Γ) P f T nulls) :
    NullBlockInvariant (Γ := Γ) P f T nulls := by
  obtain ⟨Q, hQ, heq⟩ := hsp
  intro φ γ
  have hP := heq fun w => φ fun δ h => w (δ * γ) h
  have hQγ := hQ (fun y => φ (nullBlock T nulls y)) γ
  simp only [nullBlock_smul] at hQγ ⊢
  rw [hP, hQγ]
  exact (heq φ).symm

omit [Fintype Γ] in
/-- The maximum over `nulls`, on any relabelling, is read off the true-null block. -/
theorem maxOver_eq_sup_nullBlock (T : H → Y → α) (nulls : Finset H) (δ : Γ) (y : Y) :
    maxOver T nulls (δ • y) = univ.sup (nullBlock T nulls y δ) := by
  refine le_antisymm (Finset.sup_le fun h hh => ?_) (Finset.sup_le fun h _ => ?_)
  · exact le_sup_of_le (mem_univ h) (by simp [nullBlock, hh])
  · unfold nullBlock
    split_ifs with hh
    · exact le_sup (f := fun h => T h (δ • y)) hh
    · exact bot_le

/-- The exact p-value of the maximum over `nulls` is a function of the true-null block, so
`NullBlockInvariant` applies to it. -/
theorem exactPValue_maxOver_eq (T : H → Y → α) (nulls : Finset H) (y : Y) :
    exactPValue Γ (maxOver T nulls) y =
      (#{δ : Γ | univ.sup (nullBlock T nulls y (1 : Γ)) ≤ univ.sup (nullBlock T nulls y δ)} : ℝ) /
        Fintype.card Γ := by
  have hfil : (univ.filter fun γ : Γ => maxOver T nulls y ≤ maxOver T nulls (γ • y)) =
      univ.filter fun δ : Γ =>
        univ.sup (nullBlock T nulls y (1 : Γ)) ≤ univ.sup (nullBlock T nulls y δ) := by
    refine filter_congr fun δ _ => ?_
    rw [← maxOver_eq_sup_nullBlock, ← maxOver_eq_sup_nullBlock, one_smul]
  rw [exactPValue, hfil]

omit [Fintype Γ] in
/-- The Monte Carlo p-value of the maximum over `nulls` is a function of the true-null block. -/
theorem mcPValue_maxOver_eq (T : H → Y → α) (nulls : Finset H) (y : Y) {R : ℕ}
    (g : Fin R → Γ) : mcPValue (maxOver T nulls) y g =
      (1 + #{k : Fin R | univ.sup (nullBlock T nulls y (1 : Γ)) ≤
        univ.sup (nullBlock T nulls y (g k))} : ℝ) / (R + 1) := by
  have hfil : (univ.filter fun k : Fin R => maxOver T nulls y ≤ maxOver T nulls (g k • y)) =
      univ.filter fun k : Fin R =>
        univ.sup (nullBlock T nulls y (1 : Γ)) ≤ univ.sup (nullBlock T nulls y (g k)) := by
    refine filter_congr fun k _ => ?_
    rw [← maxOver_eq_sup_nullBlock, ← maxOver_eq_sup_nullBlock, one_smul]
  rw [mcPValue, hfil]

omit [Fintype Γ] [Fintype H] in
/-- **A sufficient condition for subset pivotality.** Suppose the true-null statistics read the
data only through an equivariant summary `slice` (for example, the data on the null axes), and
the law of that summary is invariant. Then `NullBlockInvariant` holds, even if the rest of the
data carries real effects. -/
theorem nullBlockInvariant_of_factor {Z : Type*} [MulAction Γ Z] (slice : Y → Z)
    (hslice : ∀ (γ : Γ) y, slice (γ • y) = γ • slice y) (T : H → Y → α) (T' : H → Z → α)
    (nulls : Finset H) (hT : ∀ h ∈ nulls, ∀ y, T h y = T' h (slice y)) {Ω : Type*} [Fintype Ω]
    (P : FinDist Ω) (f : Ω → Y) (hlaw : LawInvariant Γ P fun ω => slice (f ω)) :
    NullBlockInvariant (Γ := Γ) P f T nulls := by
  have hblock : ∀ y, nullBlock T nulls y = nullBlock (Γ := Γ) T' nulls (slice y) := by
    intro y
    funext δ h
    by_cases hh : h ∈ nulls
    · simp [nullBlock, hh, hT h hh, hslice]
    · simp [nullBlock, hh]
  intro φ γ
  have := hlaw (fun z => φ (nullBlock (Γ := Γ) T' nulls z)) γ
  simpa only [hblock, hslice] using this

/-! ### Item (b): strong and weak control -/

/-- **Item (b), strong control, exact version.** Under subset pivotality for the true nulls
`nulls`, the chance that some true null is rejected is at most `a`. -/
theorem strongFWER_exact {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y) (T : H → Y → α)
    (nulls : Finset H) (hpiv : NullBlockInvariant (Γ := Γ) P f T nulls) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => ∃ h ∈ nulls, adjExactP Γ T h (f ω) ≤ a) ≤ a := by
  refine (P.probOf_mono fun ω ⟨h, hh, hrej⟩ =>
    (exactPValue_maxOver_le_adj T hh (f ω)).trans hrej).trans ?_
  refine exact_valid Γ P f (maxOver T nulls) ha ?_
  let φ : (Γ → H → α) → ℝ := fun w =>
    if (#{δ : Γ | univ.sup (w 1) ≤ univ.sup (w δ)} : ℝ) / Fintype.card Γ ≤ a then 1 else 0
  have hform : (fun y => if exactPValue Γ (maxOver T nulls) y ≤ a then (1 : ℝ) else 0) =
      fun y => φ (nullBlock T nulls y) := by
    funext y
    simp only [φ, exactPValue_maxOver_eq]
  rw [hform]
  exact hpiv φ

/-- **Item (b), strong control, Monte Carlo version.** Under subset pivotality for the true nulls
`nulls`, the chance over the data and the random relabellings that some true null is rejected is
at most `a`. -/
theorem strongFWER_mc {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y) (T : H → Y → α)
    (nulls : Finset H) (hpiv : NullBlockInvariant (Γ := Γ) P f T nulls) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) : P.expect (fun ω => mcFamilyRejectProb Γ T nulls (f ω) R a) ≤ a := by
  have hdom : ∀ y, mcFamilyRejectProb Γ T nulls y R a ≤ mcRejectProb Γ (maxOver T nulls) y R a := by
    intro y
    unfold mcFamilyRejectProb mcRejectProb
    gcongr with g
    split_ifs with h1 h2
    · -- both the family and the maximum over `nulls` reject
      exact le_rfl
    · -- the family rejects but the maximum does not: impossible by domination
      obtain ⟨h, hh, hrej⟩ := h1
      exact absurd ((mcPValue_maxOver_le_adj T hh y g).trans hrej) h2
    · -- only the maximum rejects
      exact zero_le_one
    · -- neither rejects
      exact le_rfl
  refine (P.expect_mono fun ω => hdom (f ω)).trans (mc_valid P f (maxOver T nulls) R ha ?_)
  let φ : (Γ → H → α) → ℝ := fun w =>
    (∑ g : Fin R → Γ,
      if (1 + #{k : Fin R | univ.sup (w 1) ≤ univ.sup (w (g k))} : ℝ) / (R + 1) ≤ a
      then (1 : ℝ) else 0) / Fintype.card Γ ^ R
  have hform : (fun y => mcRejectProb Γ (maxOver T nulls) y R a) =
      fun y => φ (nullBlock T nulls y) := by
    funext y
    simp only [φ, mcRejectProb, mcPValue_maxOver_eq]
  rw [hform]
  exact hpiv φ

/-- **Item (b), strong control from classical subset pivotality**, exact version. -/
theorem strongFWER_exact_of_subsetPivotal {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (f : Ω → Y) (T : H → Y → α) (nulls : Finset H) (hsp : SubsetPivotal (Γ := Γ) P f T nulls)
    {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => ∃ h ∈ nulls, adjExactP Γ T h (f ω) ≤ a) ≤ a :=
  strongFWER_exact P f T nulls (nullBlockInvariant_of_subsetPivotal P f T nulls hsp) ha

/-- **Item (b), strong control from classical subset pivotality**, Monte Carlo version. -/
theorem strongFWER_mc_of_subsetPivotal {Ω : Type*} [Fintype Ω] (P : FinDist Ω)
    (f : Ω → Y) (T : H → Y → α) (nulls : Finset H) (hsp : SubsetPivotal (Γ := Γ) P f T nulls)
    (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcFamilyRejectProb Γ T nulls (f ω) R a) ≤ a :=
  strongFWER_mc P f T nulls (nullBlockInvariant_of_subsetPivotal P f T nulls hsp) R ha

omit [DecidableEq H] in
/-- **Item (b), weak control, exact version.** When every pair's null holds, the chance that any
pair rejects is at most `a`. -/
theorem weakFWER_exact {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y)
    (hnull : LawInvariant Γ P f) (T : H → Y → α) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => ∃ h, adjExactP Γ T h (f ω) ≤ a) ≤ a := by
  classical
  simpa using strongFWER_exact P f T univ (nullBlockInvariant_of_lawInvariant P f hnull T univ) ha

omit [DecidableEq H] in
/-- **Item (b), weak control, Monte Carlo version.** When every pair's null holds, the chance
over data and draws that any pair rejects is at most `a`. -/
theorem weakFWER_mc {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y)
    (hnull : LawInvariant Γ P f) (T : H → Y → α) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcFamilyRejectProb Γ T univ (f ω) R a) ≤ a := by
  classical
  exact strongFWER_mc P f T univ (nullBlockInvariant_of_lawInvariant P f hnull T univ) R ha

end LeanInterp.DifferentialTreatmentTest
