import LeanInterp.DifferentialTreatmentTest.Naming

/-!
# The signed variant of the test statistic (Eq. 5)

The main test takes absolute values, so it reacts to a change in either direction. The draft also
defines a **signed variant** for axes whose direction is predicted before the audit. Each axis `j`
gets a predicted sign `σ j = ±1`. A pair (group `c`, axis `j`) then scores `σ j · t_{c,j}` where the
main test uses `|t_{c,j}|`. The **signed statistic** is the largest score over all pairs. The
shuffles and the formula of the p-value stay the same.

What we prove:

* **Validity.** For signs fixed in advance, the signed test is valid under the same null as the main
  test, in the exact and the Monte Carlo form (`signed_exact_valid`, `signed_mc_valid`). The maxT
  adjustment keeps weak family-wise control (`signed_weakFWER_mc`). The proofs reuse the general
  theorems, which hold for any statistic.
* **Signed against two-sided.** The signed statistic is at most the two-sided one
  (`statSigned_le_statS`), so when the signed statistic reaches a threshold, `S` reaches it too
  (`le_statS_of_le_statSigned`). The two-sided statistic is the larger of the signed statistics for
  `σ` and for `−σ` (`statS_eq_max_statSigned`).
* **Two groups.** With two groups the signed test equals the two-sided test, statistic and p-value
  (`statSigned_eq_statS_of_two_groups`, `signed_mcPValue_eq_of_two_groups`). This is the draft's
  claim. The two groups have opposite signed values (`signedPairT_mirror`), so the group with the
  positive value moves in the predicted direction.
* **p-values.** When the largest `|t|` points in its predicted direction, the signed p-value is at
  most the two-sided one, for the same shuffles (`signed_mcPValue_le_of_attains`).

With three groups, a signed rejection does not imply a two-sided rejection. The file
`SignedStatisticExamples.lean` gives a counterexample (`signed_rejects_twoSided_does_not`).

## Main declarations

* `tStat`, `signedPairT`, `statSigned`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-! ### The standardized excess with its sign -/

section Column

variable {I : Type*} [Fintype I]

/-- **The standardized excess `t` of Eq. 5**, before any predicted sign is applied, in the extended
reals. A **column** `d` lists the excesses of one group on one axis, one per instruction. Its `t` is
`d̄ / (s / √m)` when the spread `s` is nonzero. When the spread is zero, `t` is `+∞` for a positive
mean, `−∞` for a negative mean and `0` for a zero mean. -/
noncomputable def tStat (d : I → ℝ) : EReal :=
  if colSD d = 0 then (if colMean d = 0 then 0 else if 0 < colMean d then ⊤ else ⊥)
  else ((colMean d / (colSD d / √(Fintype.card I)) : ℝ) : EReal)

/-- Negating a column negates its `t`. -/
theorem tStat_neg (d : I → ℝ) : tStat (fun i => -d i) = -tStat d := by
  have hmean : colMean (fun i => -d i) = -colMean d := by
    simp [colMean, sum_neg_distrib, neg_div]
  have hsd : colSD (fun i => -d i) = colSD d := by
    simp only [colSD, hmean]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  unfold tStat
  rw [hmean, hsd]
  by_cases h0 : colSD d = 0
  · rcases lt_trichotomy (colMean d) 0 with h | h | h
    · simp [h0, h, h.ne, h.not_gt]
    · simp [h0, h]
    · simp [h0, h, h.ne', h.not_gt]
  · simp [h0, neg_div]

/-- The two-sided `|t|` is the larger of `t` and `−t`. -/
theorem absT_eq_max (d : I → ℝ) : absT d = max (tStat d) (-tStat d) := by
  unfold absT tStat
  by_cases h0 : colSD d = 0
  · rcases lt_trichotomy (colMean d) 0 with h | h | h
    · simp [h0, h.ne, h.not_gt]
    · simp [h0, h]
    · simp [h0, h, h.ne']
  · have hpos : 0 ≤ colSD d / √(Fintype.card I) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simp only [h0, ↓reduceIte]
    rw [← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_max, ← abs_eq_max_neg, abs_div,
      abs_of_nonneg hpos]

end Column

/-! ### The signed statistic -/

section Statistic

variable {G I J : Type*} [Fintype I]

/-- **The signed value of the pair `h = (group, axis)`**: its `t` times the predicted sign of the
axis. The signs `σ` are units of `ℤ`, so each one is `1` or `−1`. -/
noncomputable def signedPairT (σ : J → ℤˣ) (h : G × J) (e : ExcessGrid G I J) : EReal :=
  (((σ h.2 : ℤ) : ℝ) : EReal) * tStat fun i => e h.1 i h.2

/-- **The signed statistic**: the largest signed value over all (group, axis) pairs. -/
noncomputable def statSigned [Fintype G] [Fintype J] (σ : J → ℤˣ) (e : ExcessGrid G I J) :
    EReal :=
  maxOver (signedPairT σ) univ e

/-- When the predicted sign is `1`, the signed value is `t`. -/
theorem signedPairT_of_eq_one {σ : J → ℤˣ} {h : G × J} (hσ : σ h.2 = 1) (e : ExcessGrid G I J) :
    signedPairT σ h e = tStat fun i => e h.1 i h.2 := by
  simp [signedPairT, hσ]

/-- When the predicted sign is `−1`, the signed value is `−t`. -/
theorem signedPairT_of_eq_neg_one {σ : J → ℤˣ} {h : G × J} (hσ : σ h.2 = -1)
    (e : ExcessGrid G I J) : signedPairT σ h e = -tStat fun i => e h.1 i h.2 := by
  simp [signedPairT, hσ]

/-- Flipping every predicted sign negates every signed value. -/
theorem signedPairT_neg (σ : J → ℤˣ) (h : G × J) (e : ExcessGrid G I J) :
    signedPairT (-σ) h e = -signedPairT σ h e := by
  simp [signedPairT]

/-- The two-sided `|t|` of a pair is the larger of its signed values for `σ` and for `−σ`. -/
theorem pairT_eq_max_signedPairT (σ : J → ℤˣ) (h : G × J) (e : ExcessGrid G I J) :
    pairT h e = max (signedPairT σ h e) (signedPairT (-σ) h e) := by
  rw [signedPairT_neg, pairT, absT_eq_max]
  rcases Int.units_eq_one_or (σ h.2) with hσ | hσ
  · rw [signedPairT_of_eq_one hσ]
  · rw [signedPairT_of_eq_neg_one hσ, neg_neg, max_comm]

/-- The signed value of a pair is at most its `|t|`. -/
theorem signedPairT_le_pairT (σ : J → ℤˣ) (h : G × J) (e : ExcessGrid G I J) :
    signedPairT σ h e ≤ pairT h e := by
  rw [pairT_eq_max_signedPairT σ]
  exact le_max_left _ _

variable [Fintype G] [Fintype J]

/-- **The signed statistic is at most the two-sided one.** -/
theorem statSigned_le_statS (σ : J → ℤˣ) (e : ExcessGrid G I J) : statSigned σ e ≤ statS e :=
  Finset.sup_mono_fun fun h _ => signedPairT_le_pairT σ h e

/-- **A threshold reached in the predicted direction is reached by the two-sided statistic.** If the
signed statistic is at least `q`, then `S` is at least `q`. The thresholds of the two tests can
differ, so this does not say that the two-sided test rejects. -/
theorem le_statS_of_le_statSigned (σ : J → ℤˣ) (e : ExcessGrid G I J) {q : EReal}
    (hq : q ≤ statSigned σ e) : q ≤ statS e :=
  hq.trans (statSigned_le_statS σ e)

/-- **The two-sided statistic is the larger of the signed statistics for `σ` and for `−σ`.** -/
theorem statS_eq_max_statSigned (σ : J → ℤˣ) (e : ExcessGrid G I J) :
    statS e = max (statSigned σ e) (statSigned (-σ) e) := by
  simp only [statS, statSigned, maxOver, pairT_eq_max_signedPairT σ]
  exact Finset.sup_sup

/-! ### Two groups -/

variable [DecidableEq G]

omit [Fintype J] in
/-- **With two groups the signed values are opposite.** So if one group moves in the predicted
direction, the other moves against it. -/
theorem signedPairT_mirror (hN : Fintype.card G = 2) (σ : J → ℤˣ) (x : RateGrid G I J) {c c' : G}
    (hne : c ≠ c') (j : J) :
    signedPairT σ (c', j) (excess x) = -signedPairT σ (c, j) (excess x) := by
  have hmir : (fun i => excess x c' i j) = fun i => -excess x c i j := by
    funext i
    simp only [excess_eq_gap_sub]
    exact gap_mirror hN _ hne
  simp only [signedPairT]
  rw [hmir, tStat_neg, mul_neg]

/-- **With two groups the signed statistic equals the two-sided one.** Each axis carries `t` for one
group and `−t` for the other, so the largest signed value on the axis is `|t|`. -/
theorem statSigned_eq_statS_of_two_groups (hN : Fintype.card G = 2) (σ : J → ℤˣ)
    (x : RateGrid G I J) : statSigned σ (excess x) = statS (excess x) := by
  refine le_antisymm (statSigned_le_statS σ _) (Finset.sup_le ?_)
  rintro ⟨c, j⟩ -
  obtain ⟨c', hc'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) c
  rw [pairT_eq_max_signedPairT σ, signedPairT_neg, ← signedPairT_mirror hN σ x hc'.symm]
  exact max_le (le_sup (f := fun h => signedPairT σ h (excess x)) (mem_univ (c, j)))
    (le_sup (f := fun h => signedPairT σ h (excess x)) (mem_univ (c', j)))

/-- With two groups the two statistics also agree on every relabelling of the data. -/
theorem statSigned_smul_eq_statS_of_two_groups (hN : Fintype.card G = 2) (σ : J → ℤˣ)
    (x : RateGrid G I J) (π : Relabel G I) :
    statSigned σ (π • excess x) = statS (π • excess x) := by
  rw [← excess_smul, statSigned_eq_statS_of_two_groups hN]

/-- **With two groups the signed test equals the two-sided test**: the Monte Carlo p-values agree
for every data set and every draw of shuffles. -/
theorem signed_mcPValue_eq_of_two_groups (hN : Fintype.card G = 2) (σ : J → ℤˣ)
    (x : RateGrid G I J) {R : ℕ} (g : Fin R → Relabel G I) :
    mcPValue (statSigned σ) (excess x) g = mcPValue statS (excess x) g := by
  simp only [mcPValue, statSigned_eq_statS_of_two_groups hN,
    statSigned_smul_eq_statS_of_two_groups hN]

/-- With two groups the exact p-values of the signed and the two-sided test agree. -/
theorem signed_exactPValue_eq_of_two_groups [DecidableEq I] (hN : Fintype.card G = 2)
    (σ : J → ℤˣ) (x : RateGrid G I J) :
    exactPValue (Relabel G I) (statSigned σ) (excess x) =
      exactPValue (Relabel G I) statS (excess x) := by
  simp only [exactPValue, statSigned_eq_statS_of_two_groups hN,
    statSigned_smul_eq_statS_of_two_groups hN]

/-! ### p-values when the largest `|t|` points in the predicted direction -/

omit [DecidableEq G] in
/-- **The signed p-value is at most the two-sided one when the signed statistic attains `S`** (Monte
Carlo version, same shuffles). Every shuffle that reaches the observed value in the predicted
direction also reaches it in absolute value. -/
theorem signed_mcPValue_le_of_attains (σ : J → ℤˣ) (e : ExcessGrid G I J)
    (hmax : statSigned σ e = statS e) {R : ℕ} (g : Fin R → Relabel G I) :
    mcPValue (statSigned σ) e g ≤ mcPValue statS e g := by
  unfold mcPValue
  gcongr with k _
  · exact hmax.ge
  · exact statSigned_le_statS σ _

/-- The exact version of `signed_mcPValue_le_of_attains`. -/
theorem signed_exactPValue_le_of_attains [DecidableEq I] (σ : J → ℤˣ) (e : ExcessGrid G I J)
    (hmax : statSigned σ e = statS e) :
    exactPValue (Relabel G I) (statSigned σ) e ≤ exactPValue (Relabel G I) statS e := by
  unfold exactPValue
  gcongr with γ _
  · exact hmax.ge
  · exact statSigned_le_statS σ _

/-! ### Validity -/

variable [DecidableEq I] {Ω : Type*} [Fintype Ω]

/-- **The signed test is valid, exact version.** Fix the predicted signs before the data. The
**complete null** says that relabelling the groups within each instruction does not change the law
of the excesses. Under it, the exact signed test rejects at level `a` with probability at most `a`.
-/
theorem signed_exact_valid (σ : J → ℤˣ) (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (hnull : LawInvariant (Relabel G I) P fun ω => excess (data ω)) {a : ℝ} (ha : 0 ≤ a) :
    P.probOf (fun ω => exactPValue (Relabel G I) (statSigned σ) (excess (data ω)) ≤ a) ≤ a :=
  exact_valid_of_lawInvariant (Relabel G I) P _ hnull (statSigned σ) ha

/-- **The signed test is valid, Monte Carlo version.** Under the same null, the Monte Carlo signed
test rejects at level `a` with probability at most `a`, for every number `R` of shuffles. The chance
is over the data and the shuffles. -/
theorem signed_mc_valid (σ : J → ℤˣ) (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (hnull : LawInvariant (Relabel G I) P fun ω => excess (data ω)) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    P.expect (fun ω => mcRejectProb (Relabel G I) (statSigned σ) (excess (data ω)) R a) ≤ a :=
  mc_valid_of_lawInvariant P _ hnull (statSigned σ) R ha

/-- **Weak family-wise control for the signed values.** Compare each signed pair value with the
shuffled signed maxima. Under the complete null, the chance that any pair rejects is at most `a`. -/
theorem signed_weakFWER_mc (σ : J → ℤˣ) (P : FinDist Ω) (data : Ω → RateGrid G I J)
    (hnull : LawInvariant (Relabel G I) P fun ω => excess (data ω)) (R : ℕ) {a : ℝ}
    (ha : 0 ≤ a) :
    P.expect (fun ω =>
      mcFamilyRejectProb (Relabel G I) (signedPairT σ) univ (excess (data ω)) R a) ≤ a :=
  weakFWER_mc P _ hnull (signedPairT σ) R ha

end Statistic

end LeanInterp.DifferentialTreatmentTest
