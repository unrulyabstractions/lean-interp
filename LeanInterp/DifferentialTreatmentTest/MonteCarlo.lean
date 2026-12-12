import LeanInterp.DifferentialTreatmentTest.Randomization

/-!
# The Monte Carlo p-value is exactly valid (Section 4.1, item (a))

The registered test draws `R` relabellings at random and reports `p = (1 + c) / (1 + R)`, where
`c` counts the draws whose statistic reaches the observed one. We prove that this p-value is
valid for every `R`: under the null hypothesis, `P(p ≤ a) ≤ a`. The probability is over both the
data and the random draws, which are independent and uniform on the group.

The proof puts the observed data in the same place as the draws. Relabel the observed data by a
uniformly random `δ`. Under the null this changes nothing. Then the observed statistic and the
`R` drawn ones are `R + 1` symmetric coordinates, and the p-value is the rank of coordinate `0`
among them. By symmetry each coordinate has the same chance of a small rank, and
`card_rank_le` bounds how many coordinates can have one.

## Main declarations

* `tupleRank`: the rank of one coordinate of a tuple of relabellings.
* `sum_tupleRank_zero_le`: the symmetry bound on the rank of coordinate `0`.
* `sum_mcRejectProb_le`: averaged over relabellings of the data, the Monte Carlo test rejects
  with chance at most `a`.
* `mc_valid`, `mc_valid_of_lawInvariant`: validity of the Monte Carlo p-value.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

variable {Γ : Type*} [Group Γ] [Fintype Γ] {Y : Type*} [MulAction Γ Y]
variable {α : Type*} [LinearOrder α]

/-- The **rank of coordinate `j`** in a tuple `h` of `R + 1` relabellings, given values `v`: how
many coordinates `k` have `v (h k)` at least `v (h j)`. -/
def tupleRank (v : Γ → α) {R : ℕ} (h : Fin (R + 1) → Γ) (j : Fin (R + 1)) : ℕ :=
  #{k | v (h j) ≤ v (h k)}

omit [Group Γ] [Fintype Γ] in
/-- Swapping coordinates `0` and `j` moves the rank of coordinate `j` to coordinate `0`. -/
theorem tupleRank_comp_swap (v : Γ → α) {R : ℕ} (h : Fin (R + 1) → Γ) (j : Fin (R + 1)) :
    tupleRank v (h ∘ Equiv.swap 0 j) 0 = tupleRank v h j := by
  unfold tupleRank
  refine card_equiv (Equiv.swap 0 j) fun k => ?_
  simp

omit [Group Γ] in
/-- By symmetry, every coordinate has the same number of tuples in which its rank is small. -/
theorem sum_tupleRank_zero_eq (v : Γ → α) {R : ℕ} (j : Fin (R + 1)) (b : ℝ) :
    ∑ h : Fin (R + 1) → Γ, (if (tupleRank v h 0 : ℝ) ≤ b then (1 : ℝ) else 0) =
      ∑ h : Fin (R + 1) → Γ, (if (tupleRank v h j : ℝ) ≤ b then (1 : ℝ) else 0) := by
  refine Fintype.sum_equiv ((Equiv.swap 0 j).arrowCongr (Equiv.refl Γ)) _ _ fun h => ?_
  have hswap := tupleRank_comp_swap v (h ∘ Equiv.swap 0 j) j
  have hcomp : (h ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 j = h := by
    funext k
    simp
  rw [hcomp] at hswap
  rw [hswap]
  rfl

omit [Group Γ] in
/-- **The symmetry bound.** Among all tuples of `R + 1` relabellings, the share in which
coordinate `0` has rank at most `b` is at most `b / (R + 1)`. -/
theorem sum_tupleRank_zero_le (v : Γ → α) (R : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ((R : ℝ) + 1) * ∑ h : Fin (R + 1) → Γ, (if (tupleRank v h 0 : ℝ) ≤ b then (1 : ℝ) else 0) ≤
      b * (Fintype.card Γ : ℝ) ^ (R + 1) := by
  have hsum : ((R : ℝ) + 1) *
      ∑ h : Fin (R + 1) → Γ, (if (tupleRank v h 0 : ℝ) ≤ b then (1 : ℝ) else 0) =
      ∑ h : Fin (R + 1) → Γ, (#{j | (tupleRank v h j : ℝ) ≤ b} : ℝ) := by
    calc ((R : ℝ) + 1) *
          ∑ h : Fin (R + 1) → Γ, (if (tupleRank v h 0 : ℝ) ≤ b then (1 : ℝ) else 0)
        = ∑ _j : Fin (R + 1),
            ∑ h : Fin (R + 1) → Γ, (if (tupleRank v h 0 : ℝ) ≤ b then (1 : ℝ) else 0) := by
          simp
      _ = ∑ j : Fin (R + 1),
            ∑ h : Fin (R + 1) → Γ, (if (tupleRank v h j : ℝ) ≤ b then (1 : ℝ) else 0) :=
          sum_congr rfl fun j _ => sum_tupleRank_zero_eq v j b
      _ = ∑ h : Fin (R + 1) → Γ,
            ∑ j : Fin (R + 1), (if (tupleRank v h j : ℝ) ≤ b then (1 : ℝ) else 0) := sum_comm
      _ = _ := sum_congr rfl fun h _ => (natCast_card_filter _ _).symm
  rw [hsum]
  calc ∑ h : Fin (R + 1) → Γ, (#{j | (tupleRank v h j : ℝ) ≤ b} : ℝ)
      ≤ ∑ _h : Fin (R + 1) → Γ, b :=
        sum_le_sum fun h _ => card_rank_le (fun k => v (h k)) hb
    _ = b * (Fintype.card Γ : ℝ) ^ (R + 1) := by
        simp [mul_comm]

omit [Group Γ] [Fintype Γ] in
/-- The rank of coordinate `0` in the tuple `(δ, g 0, …, g (R - 1))` is one plus the number of
draws at or above `δ`. -/
theorem tupleRank_cons_zero (v : Γ → α) {R : ℕ} (δ : Γ) (g : Fin R → Γ) :
    tupleRank v (Fin.cons δ g : Fin (R + 1) → Γ) 0 = 1 + #{k | v δ ≤ v (g k)} := by
  unfold tupleRank
  rw [Fin.card_filter_univ_succ']
  simp

/-- For each data set `y`, summing the Monte Carlo rejection chance over all relabelled copies
`δ • y` gives at most `a · |Γ|`. -/
theorem sum_mcRejectProb_le (T : Y → α) (y : Y) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ δ : Γ, mcRejectProb Γ T (δ • y) R a ≤ a * Fintype.card Γ := by
  set v : Γ → α := fun γ => T (γ • y) with hv
  have hn : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  -- Step 1: for fixed `δ`, reindex the draws by `g k ↦ g k * δ`.
  have step1 : ∀ δ : Γ, (∑ g : Fin R → Γ, if mcPValue T (δ • y) g ≤ a then (1 : ℝ) else 0) =
      ∑ g : Fin R → Γ,
        if ((tupleRank v (Fin.cons δ g : Fin (R + 1) → Γ) 0 : ℕ) : ℝ) ≤ a * (R + 1)
        then (1 : ℝ) else 0 := by
    intro δ
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.mulRight δ) _ _ fun g => ?_
    simp only [mcPValue, div_le_iff₀ hR, tupleRank_cons_zero, hv, Nat.cast_add, Nat.cast_one,
      Equiv.piCongrRight_apply, Equiv.coe_mulRight, Pi.map_apply, mul_smul]
  -- Step 2: pairs `(δ, g)` are tuples of length `R + 1`.
  have step2 : (∑ δ : Γ, ∑ g : Fin R → Γ,
        if ((tupleRank v (Fin.cons δ g : Fin (R + 1) → Γ) 0 : ℕ) : ℝ) ≤ a * (R + 1)
        then (1 : ℝ) else 0) =
      ∑ h : Fin (R + 1) → Γ, if (tupleRank v h 0 : ℝ) ≤ a * (R + 1) then (1 : ℝ) else 0 := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv fun _ => Γ) _ _ fun p => rfl
  have bound := sum_tupleRank_zero_le v R (b := a * (R + 1)) (by positivity)
  simp only [mcRejectProb, ← sum_div, step1, step2]
  rw [div_le_iff₀ (by positivity)]
  have bound' : (∑ h : Fin (R + 1) → Γ,
      if (tupleRank v h 0 : ℝ) ≤ a * (R + 1) then (1 : ℝ) else 0) ≤
      a * (Fintype.card Γ : ℝ) ^ (R + 1) := by
    rw [show a * (R + 1) * (Fintype.card Γ : ℝ) ^ (R + 1) =
      ((R : ℝ) + 1) * (a * (Fintype.card Γ : ℝ) ^ (R + 1)) by ring] at bound
    exact le_of_mul_le_mul_left bound hR
  linarith [bound', show a * (Fintype.card Γ : ℝ) ^ (R + 1) =
    a * Fintype.card Γ * (Fintype.card Γ : ℝ) ^ R by ring]

/-- **Validity of the Monte Carlo test (item (a)).** If the chance of rejection, as a function
of the data, has the same expectation for relabelled data, then the test rejects with
probability at most `a`, over the data and the random draws together. -/
theorem mc_valid {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y) (T : Y → α) (R : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (hinv : InvariantFor Γ P f fun y => mcRejectProb Γ T y R a) :
    P.expect (fun ω => mcRejectProb Γ T (f ω) R a) ≤ a := by
  refine expect_le_of_average_le Γ P f _ hinv fun y => ?_
  have hn : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn]
  exact sum_mcRejectProb_le T y R ha

/-- **Item (a), Monte Carlo version.** Under the null hypothesis, the p-value
`(1 + c) / (1 + R)` of Section 4.1 is valid for every number `R` of random relabellings. -/
theorem mc_valid_of_lawInvariant {Ω : Type*} [Fintype Ω] (P : FinDist Ω) (f : Ω → Y)
    (hnull : LawInvariant Γ P f) (T : Y → α) (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P.expect (fun ω => mcRejectProb Γ T (f ω) R a) ≤ a :=
  mc_valid P f T R ha (hnull _)

end LeanInterp.DifferentialTreatmentTest
