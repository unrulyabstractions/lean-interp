import LeanInterp.CausalAbstraction.Approximate
import LeanInterp.CausalAbstraction.ConstructiveAbstraction

/-!
# Remarks 13, 42, 43 and 47, and graded faithfulness (Geiger et al., Sections 2 and 3.2)

This file proves the precise content of four remarks and of Section 3.2.

* **Remark 13.** Interventionals on all variables are exactly the functions from causal models to
  causal models with the same signature (`interventionalEquiv`).
* **Remark 42.** If every intervention that a distribution can draw fixes all input variables,
  the mechanisms of the inputs do not affect the score of Equation (6)
  (`approximationScore_congr_of_fixes_inputs`).
* **Remark 43.** The `d_max` approximation of Beckers et al. is the score of Equation (6) with a
  distance as `Sim` and the maximum as the statistic. Its score is at most `α` exactly when every
  intervention in the support is at distance at most `α` (`dMax_le_iff`).
* **Section 3.2.** Expected exact match grades Equation (3): with unique solutions, the score is
  `1` exactly when the diagram commutes on the support of the distribution
  (`expectedScore_eq_one_iff`).
* **Remark 47.** If `H` is a constructive abstraction of `L`, the cell map `π_{Y_H}` is forced on
  every low-level value that an aligned intervention realizes (`remark47`). So two such runs that
  agree on the cell of `Y_H` agree on `Y_H` (`remark47_wellDefined`): the paper's construction of
  `π` is then well defined.
-/

namespace CausalAbstraction

universe u v u' v'

/-! ## Remark 13 -/

section Remark13

variable {V : Type u} {Val : V → Type v}

/-- **Remark 13.** An interventional on all variables is the same thing as a function from causal
models to causal models with the same signature: it sends `M` to `M_I`. -/
def interventionalEquiv : Interventional Val ≃ (CausalModel Val → CausalModel Val) where
  toFun I M := M.intervene I
  -- apply `f` to the model whose mechanisms are `F`, and read off its mechanisms
  invFun f := ⟨fun F ↦ (f ⟨F⟩).mech⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The function that `interventionalEquiv` gives for `I` is `M ↦ M_I`. -/
@[simp] theorem interventionalEquiv_apply (I : Interventional Val) (M : CausalModel Val) :
    interventionalEquiv I M = M.intervene I := rfl

end Remark13

/-! ## Remark 42 -/

section Remark42

variable {V : Type u} {Val : V → Type v} {V' : Type u'} {Val' : V' → Type v'}
  [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)]

omit [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)] in
/-- A hard intervention replaces the mechanism of every variable it fixes. So two models whose
mechanisms agree on the unfixed variables become the same model. -/
theorem intervene_hard_congr {M₁ M₂ : CausalModel Val} {i : PartialSetting Val}
    (h : ∀ X, i X = none → M₁.mech X = M₂.mech X) :
    M₁.intervene (hard i) = M₂.intervene (hard i) := by
  ext1
  funext X
  cases hX : i X with
  | none => simp [hard, hX, h X hX]
  | some x => simp [hard, hX]

/-- The expectation reads a random variable only on the support of the distribution. -/
theorem expectation_congr {ι : Type*} (P : PMF ι) {f g : ι → ℝ}
    (h : ∀ i ∈ P.support, f i = g i) : expectation P f = expectation P g := by
  unfold expectation
  congr 1
  funext i
  by_cases hi : i ∈ P.support
  · rw [h i hi]
  · simp [(P.apply_eq_zero_iff i).2 hi]

/-- **Remark 42.** Suppose every hard intervention in the support of `P` fixes all input
variables. Then the expected score of Equation (6) does not depend on the mechanisms of the
inputs: two low-level models that agree on every variable outside the inputs get the same score. -/
theorem approximationScore_congr_of_fixes_inputs {ι : Type*} (P : PMF ι)
    (sim : Option (TotalSetting Val') → TotalSetting Val' → ℝ)
    (τ : TotalSetting Val → Option (TotalSetting Val')) {M₁ M₂ : CausalModel Val}
    (M' : CausalModel Val') (inputs : Set V) (hmech : ∀ X ∉ inputs, M₁.mech X = M₂.mech X)
    (low : ι → PartialSetting Val) (hfix : ∀ i ∈ P.support, ∀ X ∈ inputs, low i X ≠ none)
    (target : ι → Interventional Val') :
    approximationScore expectation P sim τ M₁ M' (fun i ↦ hard (low i)) target =
      approximationScore expectation P sim τ M₂ M' (fun i ↦ hard (low i)) target := by
  refine expectation_congr P fun i hi ↦ ?_
  have hmodel : M₁.intervene (hard (low i)) = M₂.intervene (hard (low i)) :=
    intervene_hard_congr fun X hX ↦ hmech X fun hin ↦ hfix i hi X hin hX
  simp only [hmodel]

end Remark42

/-! ## Remark 43 -/

section Remark43

/-- The statistic "maximum over the support": the largest value of `f` on an intervention that
`P` can draw. It is the true maximum only when the support is finite. -/
noncomputable def maxStatistic {ι : Type*} (P : PMF ι) (f : ι → ℝ) : ℝ := sSup (f '' P.support)

/-- On a finite support, the maximum is at most `α` exactly when every value is. -/
theorem maxStatistic_le_iff {ι : Type*} (P : PMF ι) (f : ι → ℝ) (hfin : P.support.Finite)
    (α : ℝ) : maxStatistic P f ≤ α ↔ ∀ i ∈ P.support, f i ≤ α := by
  rw [maxStatistic, csSup_le_iff (hfin.image f).bddAbove (P.support_nonempty.image f),
    Set.forall_mem_image]

/-- The maximum under a point mass is the value at that point. -/
theorem maxStatistic_pure {ι : Type*} (i : ι) (f : ι → ℝ) : maxStatistic (PMF.pure i) f = f i := by
  simp [maxStatistic, PMF.support_pure]

variable {V : Type u} {Val : V → Type v} {V' : Type u'} {Val' : V' → Type v'}
  [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)]

/-- **Remark 43** (`d_max`-`α`-approximate abstraction, after Beckers et al.). Take a distance
`dist` as `Sim` and the maximum as the statistic. On a finite support, the score of Equation (6)
is at most `α` exactly when every intervention in the support has distance at most `α`. -/
theorem dMax_le_iff {ι : Type*} (P : PMF ι) (hfin : P.support.Finite)
    (dist : Option (TotalSetting Val') → TotalSetting Val' → ℝ)
    (τ : TotalSetting Val → Option (TotalSetting Val')) (M : CausalModel Val)
    (M' : CausalModel Val') (realize : ι → Interventional Val)
    (target : ι → Interventional Val') (α : ℝ) :
    approximationScore maxStatistic P dist τ M M' realize target ≤ α ↔
      ∀ i ∈ P.support,
        dist (τ (M.intervene (realize i)).solve) (M'.intervene (target i)).solve ≤ α :=
  maxStatistic_le_iff P _ hfin α

end Remark43

/-! ## Section 3.2 -/

section Faithfulness

variable {V : Type u} {Val : V → Type v} {V' : Type u'} {Val' : V' → Type v'}
  [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)]

/-- A random variable with values in `[0, 1]` has expectation `1` exactly when it is `1` on the
support. -/
theorem expectation_eq_one_iff {ι : Type*} (P : PMF ι) (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) : expectation P f = 1 ↔ ∀ i ∈ P.support, f i = 1 := by
  refine ⟨fun hE i hi ↦ ?_, expectation_eq_one P f⟩
  have hP : Summable fun i ↦ (P i).toReal :=
    ENNReal.summable_toReal (P.tsum_coe ▸ ENNReal.one_ne_top)
  have hPf : Summable fun i ↦ (P i).toReal * f i :=
    hP.of_nonneg_of_le (fun i ↦ mul_nonneg ENNReal.toReal_nonneg (h0 i))
      fun i ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 i)
  have hone : ∑' i, (P i).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]
  -- the gap `∑ P(i) (1 - f i)` is a sum of nonnegative terms equal to zero
  have hgap : HasSum (fun i ↦ (P i).toReal * (1 - f i)) 0 := by
    have hs := hP.hasSum.sub hPf.hasSum
    simp only [← mul_one_sub] at hs
    rwa [hone, ← expectation, hE, sub_self] at hs
  -- every term of the gap is zero
  have hzero := (hasSum_zero_iff_of_nonneg fun i ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (h1 i))).1 hgap
  -- `P i` is positive on the support, so `f i = 1`
  have hterm := congrFun hzero i
  have hpos : (P i).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨(P.mem_support_iff i).1 hi, P.apply_ne_top i⟩
  simp only [Pi.zero_apply, mul_eq_zero, hpos, false_or, sub_eq_zero] at hterm
  exact hterm.symm

omit [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)] in
/-- Exact match scores between `0` and `1`. -/
theorem exactMatch_mem_unit (a : Option (TotalSetting Val')) (b : TotalSetting Val') :
    0 ≤ exactMatch a b ∧ exactMatch a b ≤ 1 := by
  unfold exactMatch
  split_ifs <;> norm_num

/-- **Graded faithfulness (Section 3.2).** With unique solutions on both sides, the expected
exact-match score of Equation (6) is `1` exactly when the diagram of Equation (3) commutes for
every intervention in the support of `P`. So the score grades exact transformation. -/
theorem expectedScore_eq_one_iff {ι : Type*} (P : PMF ι)
    (τ : TotalSetting Val → Option (TotalSetting Val'))
    (M : CausalModel Val) (M' : CausalModel Val')
    (realize : ι → Interventional Val) (target : ι → Interventional Val')
    (hunique : ∀ i, ∃! v, v ∈ (M.intervene (realize i)).solutions)
    (hunique' : ∀ i, ∃! v, v ∈ (M'.intervene (target i)).solutions) :
    approximationScore expectation P exactMatch τ M M' realize target = 1 ↔
      ∀ i ∈ P.support, SolutionsCorrespond τ M (realize i) M' (target i) := by
  rw [approximationScore, expectation_eq_one_iff P _ (fun _ ↦ (exactMatch_mem_unit _ _).1)
    (fun _ ↦ (exactMatch_mem_unit _ _).2)]
  refine forall₂_congr fun i _ ↦ ?_
  rw [solutionsCorrespond_iff_of_unique (hunique i) (hunique' i), exactMatch]
  split_ifs with h <;> simp [h]

end Faithfulness

/-! ## Remark 47 -/

section Remark47

variable {VL : Type u} {ValL : VL → Type v} {VH : Type u'} {ValH : VH → Type v'}
  [∀ X, Nonempty (ValL X)] [∀ X, Nonempty (ValH X)]

/-- **Remark 47, the cell map is forced.** Let `H` be a constructive abstraction of `L`. For an
aligned low-level intervention with unique solutions on both sides, the cell map `π_{Y_H}` reads
the low-level run as the value of `Y_H` in the high-level run. Input interventions are the case
the remark uses: there this is the paper's definition `π_{Y_H}(z_L) = Proj_{Y_H}(Solve(H_{x_H}))`.
-/
theorem remark47 {L : CausalModel ValL} {H : CausalModel ValH} {A : Alignment ValL ValH}
    (h : IsConstructiveAbstraction L H A) {xL : PartialSetting ValL} {xH : PartialSetting ValH}
    (hmap : A.interventionMap xL = some xH)
    (huL : ∃! v, v ∈ (L.intervene (hard xL)).solutions)
    (huH : ∃! v, v ∈ (H.intervene (hard xH)).solutions) (YH : VH) :
    A.map YH (L.intervene (hard xL)).solve = some ((H.intervene (hard xH)).solve YH) :=
  A.tau_eq_some.1 ((h xL xH hmap).tau_solve huL huH) YH

/-- **Remark 47, the construction is well defined.** Under a constructive abstraction, two aligned
runs that agree on the cell of `Y_H` give the same value of `Y_H` at the high level. So if two
such runs agree on the cell but differ on `Y_H`, no alignment with these cells is a constructive
abstraction. -/
theorem remark47_wellDefined {L : CausalModel ValL} {H : CausalModel ValH}
    {A : Alignment ValL ValH} (h : IsConstructiveAbstraction L H A)
    {xL yL : PartialSetting ValL} {xH yH : PartialSetting ValH}
    (hx : A.interventionMap xL = some xH) (hy : A.interventionMap yL = some yH)
    (huxL : ∃! v, v ∈ (L.intervene (hard xL)).solutions)
    (huxH : ∃! v, v ∈ (H.intervene (hard xH)).solutions)
    (huyL : ∃! v, v ∈ (L.intervene (hard yL)).solutions)
    (huyH : ∃! v, v ∈ (H.intervene (hard yH)).solutions) (YH : VH)
    (hcell : ∀ XL, A.cell XL = some YH →
      (L.intervene (hard xL)).solve XL = (L.intervene (hard yL)).solve XL) :
    (H.intervene (hard xH)).solve YH = (H.intervene (hard yH)).solve YH := by
  have hsame := A.map_local YH _ _ hcell
  rw [remark47 h hx huxL huxH, remark47 h hy huyL huyH] at hsame
  exact Option.some_injective _ hsame

end Remark47

end CausalAbstraction
