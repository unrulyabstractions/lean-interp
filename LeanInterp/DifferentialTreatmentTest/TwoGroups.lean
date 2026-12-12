import LeanInterp.DifferentialTreatmentTest.Naming

/-!
# Two groups with mirrored excess: the null distribution in closed form

Several counterexamples in this folder share one data pattern. There are two groups and `m`
instructions, and the
excess of group `0` on axis `j` is `δ j` at every instruction, while group `1` has `−δ j`. We
call this the **mirror excess**. With two groups, every excess array has mirrored groups
(`gap_mirror`); here the excess is also constant across instructions.

For this pattern we compute the registered test exactly.

* The observed statistic is `S = ∞`, since every column has zero spread and nonzero mean.
* A relabelling `π` swaps the two groups at some instructions. The relabelled column is then
  `± δ j`, with the sign flipping at the swapped instructions. It has zero spread only if `π`
  swaps at every instruction or at none. So exactly `2` of the `2^m` relabellings reach `∞`
  (`statS_smul_mirror_eq_top_iff`).
* Hence the exact p-value is `2 / 2^m` (`exactPValue_mirror`), and the Monte Carlo test at any
  level `a ≥ 1/(R + 1)` rejects with chance at least `1 − 2R / 2^m` (`mcRejectProb_mirror_ge`).

So data of this form, held fixed, always gets a small p-value. Whenever such data can arise
while the hypothesis we care about holds, the test is invalid for that hypothesis.

## Main declarations

* `mirrorExcess`, `swapSign`, `smul_mirrorExcess`.
* `absT_signs`: a column `± v` has `|t| = ∞` exactly when its signs are constant.
* `signedMirror`, `statS_signedMirror_eq_top_iff`: the same for the whole grid.
* `card_constProfiles`: there are as many constant profiles as group elements.
* `exactPValue_mirror`, `mcRejectProb_mirror_ge`.
* `untreatedGroup_rejects`: an untreated group's pairs reject (strong control fails for the
  per-group reading of the pair nulls).
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {I J : Type*} [Fintype I]

/-- The **mirror excess**: group `0` has excess `δ j` on axis `j` at every instruction, and
group `1` has `−δ j`. -/
def mirrorExcess (I : Type*) (δ : J → ℝ) : ExcessGrid (Fin 2) I J :=
  fun c _ j => if c = 0 then δ j else -δ j

/-- The sign of a permutation of two groups: `1` for the identity and `−1` for the swap. -/
def swapSign (σ : Equiv.Perm (Fin 2)) : ℝ := if σ = 1 then 1 else -1

/-- A permutation of two groups that is not the identity is the swap. -/
theorem perm_fin_two_eq_swap (σ : Equiv.Perm (Fin 2)) (hσ : σ ≠ 1) :
    σ = Equiv.swap 0 1 := by
  revert σ
  decide

/-- The sign of a permutation of two groups determines it. -/
theorem swapSign_injective : Function.Injective swapSign := by
  intro σ τ h
  by_cases hσ : σ = 1 <;> by_cases hτ : τ = 1
  · rw [hσ, hτ]
  · simp only [swapSign, hσ, hτ, ↓reduceIte] at h
    norm_num at h
  · simp only [swapSign, hσ, hτ, ↓reduceIte] at h
    norm_num at h
  · rw [perm_fin_two_eq_swap σ hσ, perm_fin_two_eq_swap τ hτ]

omit [Fintype I] in
/-- Relabelling a mirror excess multiplies each instruction's column by the sign of that
instruction's permutation. -/
theorem smul_mirrorExcess (δ : J → ℝ) (π : Relabel (Fin 2) I) (c : Fin 2) (i : I) (j : J) :
    (π • mirrorExcess I δ) c i j = swapSign (π i) * mirrorExcess I δ c i j := by
  rw [Arr.smul_apply]
  by_cases hπ : π i = 1
  · simp [hπ, swapSign]
  · rw [perm_fin_two_eq_swap (π i) hπ]
    simp only [swapSign, Equiv.swap_inv]
    fin_cases c <;> simp [mirrorExcess]

/-- A column `s i · v`, with signs `s i = ±1` and `v ≠ 0`, has `|t| = ∞` exactly when the signs
are constant. -/
theorem absT_signs [Nonempty I] {v : ℝ} (hv : v ≠ 0) (s : I → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    absT (fun i => s i * v) = ⊤ ↔ ∀ i i', s i = s i' := by
  constructor
  · intro htop i i'
    have h := eq_of_colSD_eq_zero ((absT_eq_top_iff _).1 htop).1 i i'
    exact mul_right_cancel₀ hv h
  · intro hall
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hcol : (fun i => s i * v) = fun _ => s i₀ * v := funext fun i => by rw [hall i i₀]
    rw [hcol]
    refine absT_const_of_ne (mul_ne_zero ?_ hv)
    rcases hs i₀ with h | h <;> rw [h] <;> norm_num

/-- The number of **constant profiles** `I → Γ₀` equals the number of elements of `Γ₀`. -/
theorem card_constProfiles [Nonempty I] [DecidableEq I] {Γ₀ : Type*} [Fintype Γ₀]
    [DecidableEq Γ₀] : #{π : I → Γ₀ | ∀ i i', π i = π i'} = Fintype.card Γ₀ := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have himg : (univ.filter fun π : I → Γ₀ => ∀ i i', π i = π i') =
      univ.image fun σ : Γ₀ => fun _ : I => σ := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      exact ⟨π i₀, funext fun i => h i₀ i⟩
    · rintro ⟨σ, rfl⟩ i i'
      rfl
  rw [himg, card_image_of_injective _ fun σ τ h => congrFun h i₀, card_univ]

variable [Fintype J]

omit [Fintype I] in
/-- The mirror excess with the column of instruction `i` multiplied by a sign `s i`. -/
def signedMirror (I : Type*) (s : I → ℝ) (δ : J → ℝ) : ExcessGrid (Fin 2) I J :=
  fun c i j => s i * mirrorExcess I δ c i j

/-- **When a signed mirror excess reaches `S = ∞`.** If some axis has `δ j ≠ 0` and every sign
is `±1`, the statistic is infinite exactly when the signs are constant. -/
theorem statS_signedMirror_eq_top_iff [Nonempty I] {δ : J → ℝ} (hδ : ∃ j, δ j ≠ 0)
    (s : I → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    statS (signedMirror I s δ) = ⊤ ↔ ∀ i i', s i = s i' := by
  have hcol : ∀ (c : Fin 2) (j : J), pairT (c, j) (signedMirror I s δ) =
      absT (fun i => s i * (if c = 0 then δ j else -δ j)) := fun c j => rfl
  rw [statS, maxOver, Finset.sup_eq_top_iff]
  constructor
  · rintro ⟨⟨c, j⟩, -, htop⟩
    rw [hcol] at htop
    by_cases hj : δ j = 0
    · simp [hj, absT_zero] at htop
    · have hv : (if c = 0 then δ j else -δ j) ≠ 0 := by split_ifs <;> simp [hj]
      exact (absT_signs hv s hs).1 htop
  · intro hall
    obtain ⟨j, hj⟩ := hδ
    refine ⟨(0, j), mem_univ _, ?_⟩
    rw [hcol]
    simp only [↓reduceIte]
    exact (absT_signs hj s hs).2 hall

/-- **When the relabelled mirror excess reaches `S = ∞`.** If some axis has `δ j ≠ 0`, the
relabelled statistic is infinite exactly for the relabellings that do the same thing at every
instruction. -/
theorem statS_smul_mirror_eq_top_iff [Nonempty I] {δ : J → ℝ} (hδ : ∃ j, δ j ≠ 0)
    (π : Relabel (Fin 2) I) : statS (π • mirrorExcess I δ) = ⊤ ↔ ∀ i i', π i = π i' := by
  have hsign : ∀ i, swapSign (π i) = 1 ∨ swapSign (π i) = -1 := fun i => by
    unfold swapSign
    split_ifs <;> simp
  have heq : π • mirrorExcess I δ = signedMirror I (fun i => swapSign (π i)) δ :=
    funext fun c => funext fun i => funext fun j => smul_mirrorExcess δ π c i j
  rw [heq, statS_signedMirror_eq_top_iff hδ _ hsign]
  exact forall₂_congr fun i i' => swapSign_injective.eq_iff

/-- The observed statistic of the mirror excess is infinite. -/
theorem statS_mirror [Nonempty I] {δ : J → ℝ} (hδ : ∃ j, δ j ≠ 0) :
    statS (mirrorExcess I δ) = ⊤ := by
  have := (statS_smul_mirror_eq_top_iff hδ (1 : Relabel (Fin 2) I)).2 fun _ _ => rfl
  rwa [one_smul] at this

/-- **The exact p-value of the mirror excess is `2 / 2^m`**, where `m` is the number of
instructions. -/
theorem exactPValue_mirror [Nonempty I] [DecidableEq I] {δ : J → ℝ} (hδ : ∃ j, δ j ≠ 0) :
    exactPValue (Relabel (Fin 2) I) statS (mirrorExcess I δ) =
      2 / 2 ^ Fintype.card I := by
  have hfil : (univ.filter fun π : Relabel (Fin 2) I => statS (mirrorExcess I δ) ≤
      statS (π • mirrorExcess I δ)) = univ.filter fun π : Relabel (Fin 2) I => ∀ i i', π i = π i'
      := by
    refine filter_congr fun π _ => ?_
    rw [statS_mirror hδ, top_le_iff, statS_smul_mirror_eq_top_iff hδ]
  rw [exactPValue, hfil, card_constProfiles, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_perm]
  simp

/-- **The Monte Carlo test rejects the mirror excess with high chance.** At any level
`a ≥ 1/(R + 1)`, the chance over `R` uniform shuffles that the test rejects is at least
`1 − R · 2 / 2^m`: it rejects whenever no shuffle is constant across instructions. -/
theorem mcRejectProb_mirror_ge [Nonempty I] [DecidableEq I] {δ : J → ℝ} (hδ : ∃ j, δ j ≠ 0)
    (R : ℕ) {a : ℝ} (ha : 1 / ((R : ℝ) + 1) ≤ a) :
    1 - R * (2 / 2 ^ Fintype.card I) ≤
      mcRejectProb (Relabel (Fin 2) I) statS (mirrorExcess I δ) R a := by
  set m := Fintype.card I
  set S : Finset (Relabel (Fin 2) I) := {π | ¬ ∀ i i', π i = π i'} with hS
  have hcardΓ : Fintype.card (Relabel (Fin 2) I) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_perm]
    simp [m]
  have hcardS : (#S : ℝ) = 2 ^ m - 2 := by
    have h := card_filter_add_card_filter_not
      (s := (univ : Finset (Relabel (Fin 2) I))) (fun π => ∀ i i', π i = π i')
    rw [card_constProfiles, Fintype.card_perm, card_univ, hcardΓ] at h
    simp only [Fintype.card_fin, Nat.factorial_two] at h
    have h' : #S = 2 ^ m - 2 := by rw [hS]; omega
    rw [h', Nat.cast_sub (by omega)]
    simp
  -- Outline: (1) `2^m − 2` relabellings are not constant; (2) a draw of only non-constant
  -- relabellings always rejects; (3) there are `(2^m − 2)^R` such draws; (4) Bernoulli's
  -- inequality bounds their share from below.
  have allNonConst_rejects : ∀ g : Fin R → Relabel (Fin 2) I,
      (if ∀ k, g k ∈ S then (1 : ℝ) else 0) ≤
        if mcPValue statS (mirrorExcess I δ) g ≤ a then 1 else 0 := by
    intro g
    split_ifs with hg hrej
    · exact le_rfl
    · refine absurd ?_ hrej
      have hzero : #{k : Fin R | statS (mirrorExcess I δ) ≤
          statS (g k • mirrorExcess I δ)} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro k _ hk
        rw [statS_mirror hδ, top_le_iff, statS_smul_mirror_eq_top_iff hδ] at hk
        exact (mem_filter.1 (hg k)).2 hk
      rw [mcPValue, hzero]
      simpa using ha
    · exact zero_le_one
    · exact le_rfl
  have hcount : (∑ g : Fin R → Relabel (Fin 2) I, if ∀ k, g k ∈ S then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ m - 2) ^ R := by
    rw [← natCast_card_filter]
    have hpi : (univ.filter fun g : Fin R → Relabel (Fin 2) I => ∀ k, g k ∈ S) =
        Fintype.piFinset fun _ => S := by
      ext g
      simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    push_cast
    rw [hcardS]
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  have hbern := one_add_mul_le_pow (a := -(2 / (2 : ℝ) ^ m))
    (by
      have : 2 / (2 : ℝ) ^ m ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
      linarith) R
  calc 1 - R * (2 / 2 ^ m) = 1 + R * -(2 / (2 : ℝ) ^ m) := by ring
    _ ≤ (1 + -(2 / (2 : ℝ) ^ m)) ^ R := hbern
    _ = ((2 : ℝ) ^ m - 2) ^ R / ((2 : ℝ) ^ m) ^ R := by
        rw [← div_pow]
        congr 1
        field_simp
        ring
    _ ≤ mcRejectProb (Relabel (Fin 2) I) statS (mirrorExcess I δ) R a := by
        rw [mcRejectProb, ← hcount, hcardΓ]
        push_cast
        gcongr with g
        exact allNonConst_rejects g

/-- **An untreated group's pairs reject.** Two groups; only group `0`'s target rates move, by
`δ j` at every instruction; group `1` is untreated (target equals base). The excess is the
mirror excess, so group `1`'s pair on any axis with `δ j ≠ 0` gets exact adjusted p-value
`2/2^m` and rejects at every level `a ≥ 2/2^m`. Read as "group 1 is not treated differently on
axis `j`", the pair null is true and is rejected with probability one: single-step maxT does
not control the family-wise error rate for per-group nulls. The pair nulls it does control are
statements about the gap, which mixes in the other groups. -/
theorem untreatedGroup_rejects [Nonempty I] [DecidableEq I]
    (x : RateGrid (Fin 2) I J) (δ : J → ℝ)
    (hx : ∀ c i j, (x c i j).1 = (x c i j).2 + if c = 0 then δ j else 0) {j : J} (hj : δ j ≠ 0)
    {a : ℝ} (ha : 2 / 2 ^ Fintype.card I ≤ a) :
    (1, j) ∈ rejectSetExact (excess x) a := by
  have hex : excess x = mirrorExcess I δ := by
    funext c i j'
    rw [excess_eq_gap_sub]
    simp only [hx, add_sub_cancel_left]
    rw [gap_single 0 (δ j') c]
    fin_cases c <;> norm_num [mirrorExcess]
  have htop : pairT (1, j) (mirrorExcess I δ) = ⊤ := by
    simp only [pairT, mirrorExcess]
    exact absT_const_of_ne (by simp [hj])
  rw [rejectSetExact, mem_filter, hex]
  refine ⟨mem_univ _, ?_⟩
  rw [adjExactP_eq_of_max (Γ := Relabel (Fin 2) I) pairT (mirrorExcess I δ)
    (htop.trans (statS_mirror ⟨j, hj⟩).symm)]
  change exactPValue (Relabel (Fin 2) I) statS (mirrorExcess I δ) ≤ a
  rw [exactPValue_mirror ⟨j, hj⟩]
  exact ha

end LeanInterp.DifferentialTreatmentTest
