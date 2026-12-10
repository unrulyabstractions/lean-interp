import LeanInterp.TextMagnitude.Homology.Degree1
import LeanInterp.TextMagnitude.Homology.Vanishing
import LeanInterp.TextMagnitude.MagnitudeFormula

/-!
# The magnitude function as an Euler characteristic (Proposition 3.14, Equation 14)

Proposition 3.14 writes the magnitude function of `M` through magnitude homology. Put
`q = e^{-t}`. Then

`Mag(tM) = ∑_ℓ q^ℓ ∑_k (-1)^k rank H_{k,ℓ}(M)`.

The inner sum is the **Euler characteristic** of the complex at length `ℓ`. The outer sum runs
over the finitely many lengths `ℓ` that some generator has.

Here `M` is the set of texts with `d(x, y) = -ln π(y | x)`, `Mag(tM)` is its magnitude
function (the sum of the entries of the inverse of `ζ_t(x, y) = π(y | x)^t`), `#ob(M)` is the
number of texts, and `x ⋖ y` means that `y` is `x` followed by one symbol. The rank of a free
abelian group is the number of its basis elements (`Module.finrank`).

The paper derives this from the Möbius inversion formula (Proposition 3.6) and a general fact
about Euler characteristics of bounded complexes of free groups. We take a different route,
through the homology we computed. `H_{k,ℓ} = 0` for `k ≥ 2` (`Vanishing`). `H_{0,ℓ}` is free
on the texts at `ℓ = 0` and zero otherwise (`Degree0`). `H_{1,ℓ}` is free on the covering
pairs of length `ℓ` (`Degree1`). So the right side is
`#ob(M) - ∑_{x ⋖ y} q^{d(x, y)} = #ob(M) - ∑_{x ⋖ y} π(y | x)^t`. This is Equation 10, which
`MagnitudeFormula` proves from Proposition 3.6. The same computation gives Equation 14,
`Mag(tM) = rank H_{0,0} - ∑_ℓ q^ℓ rank H_{1,ℓ}`.

We do not need the cited theorems of Leinster and Shulman (Theorems 4.1, 4.3 and 7.14): we
prove the statements for `M` directly.

Main declarations:

* `LanguageModel.lengths`: the finite set of lengths `ℓ` with `G_{k,ℓ} ≠ ∅` for some `k`.
* `LanguageModel.finrank_homology_eq_zero_of_le`: the complex is bounded, so the sum over
  `k ≥ 0` is the sum over `k < N`.
* `LanguageModel.magnitudeFunction_eq_sum_euler`: Proposition 3.14.
* `LanguageModel.magnitudeFunction_eq_finrank_sub`: Equation 14.
-/

namespace TextMagnitude

open scoped ENNReal NNReal

namespace LanguageModel

variable {A : Type*} [Fintype A] (p : LanguageModel A) {N : ℕ}

/-! ### The lengths that occur -/

variable (N) in
/-- **The lengths that occur**: the finite set of `ℓ ∈ [0, ∞)` that are finite distances
`d(x, y)`. This is our description of the range of `ℓ` in Proposition 3.14. These are exactly
the lengths of generators (`mem_lengths_iff`). -/
noncomputable def lengths : Finset ℝ≥0 :=
  open scoped Classical in
  (Finset.univ.filter fun xy : Text A N × Text A N => p.dist xy.1 xy.2 ≠ ⊤).image
    fun xy => (p.dist xy.1 xy.2).toNNReal

/-- **`ℓ` occurs exactly when some `G_{k,ℓ}` is nonempty.** A generator of length `ℓ` has
`d(y₀, y_k) = ℓ`. Conversely, take a finite distance `d(x, y) = ℓ`. If `x = y`, then `ℓ = 0`
and `(x)` is a generator. Otherwise `(x, y)` is. -/
theorem mem_lengths_iff {ℓ : ℝ≥0} :
    ℓ ∈ p.lengths N ↔ ∃ k, Nonempty (p.Generator N k ℓ) := by
  classical
  simp only [lengths, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, y⟩, hfin, rfl⟩
    have hd : p.dist x y = ((p.dist x y).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
    rcases eq_or_ne x y with rfl | hne
    · exact ⟨0, ⟨⟨fun _ => x, p.isGenerator_zero_iff.2 (by simp)⟩⟩⟩
    · exact ⟨1, ⟨⟨![x, y], p.isGenerator_pair_iff.2
        ⟨lt_of_le_of_ne (p.le_of_dist_ne_top hfin) hne, hd⟩⟩⟩⟩
  · rintro ⟨k, ⟨y⟩⟩
    refine ⟨(y.val 0, y.val (Fin.last k)), by rw [y.dist_eq]; exact ENNReal.coe_ne_top, ?_⟩
    simp [y.dist_eq]

/-- Off the lengths that occur, all homology vanishes: there are no generators. -/
theorem finrank_homology_eq_zero_of_notMem_lengths {ℓ : ℝ≥0} (hℓ : ℓ ∉ p.lengths N) (k : ℕ) :
    Module.finrank ℤ (p.Homology N k ℓ) = 0 := by
  have : IsEmpty (p.Generator N k ℓ) :=
    not_nonempty_iff.1 fun h => hℓ (p.mem_lengths_iff.2 ⟨k, h⟩)
  have := p.subsingleton_homology_of_isEmpty this
  exact Module.finrank_zero_of_subsingleton

/-- **The complex is bounded**: `H_{k,ℓ} = 0` for `k ≥ N`, since `G_{k,ℓ}` is empty. So the
paper's sum over `k ≥ 0` is a finite sum over `k < N`. -/
theorem finrank_homology_eq_zero_of_le {k : ℕ} (hk : N ≤ k) (ℓ : ℝ≥0) :
    Module.finrank ℤ (p.Homology N k ℓ) = 0 :=
  haveI := p.subsingleton_homology_of_isEmpty (p.isEmpty_generator ℓ hk)
  Module.finrank_zero_of_subsingleton

/-! ### The Euler characteristic at each length -/

/-- **The Euler characteristic at length `ℓ`** is `rank H_{0,ℓ} - rank H_{1,ℓ}`. The terms
with `k ≥ 2` vanish (`Vanishing`), and so do the terms with `k ≥ N`. -/
theorem sum_range_finrank_homology (ℓ : ℝ≥0) :
    ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * Module.finrank ℤ (p.Homology N k ℓ) =
      Module.finrank ℤ (p.Homology N 0 ℓ) - Module.finrank ℤ (p.Homology N 1 ℓ) := by
  have hzero : ∀ k, (N ≤ k ∨ 2 ≤ k) →
      (-1 : ℝ) ^ k * Module.finrank ℤ (p.Homology N k ℓ) = 0 := by
    rintro k (hk | hk)
    · rw [p.finrank_homology_eq_zero_of_le hk, Nat.cast_zero, mul_zero]
    · rw [p.finrank_homology_of_two_le hk, Nat.cast_zero, mul_zero]
  have hN : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * Module.finrank ℤ (p.Homology N k ℓ) =
      ∑ k ∈ Finset.range (max N 2), (-1 : ℝ) ^ k * Module.finrank ℤ (p.Homology N k ℓ) :=
    Finset.sum_subset (Finset.range_subset_range.2 (le_max_left _ _)) fun k _ hk =>
      hzero k (Or.inl (by simpa using hk))
  have h2 : ∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k * Module.finrank ℤ (p.Homology N k ℓ) =
      ∑ k ∈ Finset.range (max N 2), (-1 : ℝ) ^ k * Module.finrank ℤ (p.Homology N k ℓ) :=
    Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ _)) fun k _ hk =>
      hzero k (Or.inr (by simp only [Finset.mem_range, not_lt] at hk; omega))
  -- Both sums extend to `range (max N 2)`, since the extra terms vanish.
  rw [hN, ← h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, pow_one, neg_one_mul]
  ring

/-! ### From lengths to probabilities -/

/-- **`q^{d(x, y)} = π(y | x)^t`** for `q = e^{-t}` and a finite distance. This is how the
weight `q^ℓ` of Proposition 3.14 turns into a probability. -/
theorem exp_neg_rpow_dist {t : ℝ} {x y : Text A N} (h : p.dist x y ≠ ⊤) :
    Real.exp (-t) ^ ((p.dist x y).toNNReal : ℝ) = p.prob y x ^ t := by
  have hpos : 0 < p.prob y x :=
    lt_of_le_of_ne (p.prob_nonneg y x) (p.dist_ne_top_iff.1 h).symm
  have hlog : 0 ≤ -Real.log (p.prob y x) :=
    neg_nonneg.2 (Real.log_nonpos hpos.le (p.prob_le_one y x))
  rw [dist, negLog_of_pos hpos, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal hlog,
    ← Real.exp_mul, Real.rpow_def_of_pos hpos]
  ring_nf

variable (N) in
/-- The covering pairs `x ⋖ y` at finite distance, as a finite set of pairs of texts. -/
noncomputable def finiteCoveringPairs : Finset (Text A N × Text A N) :=
  open scoped Classical in
  Finset.univ.filter fun xy => xy.1 ⋖ xy.2 ∧ p.dist xy.1 xy.2 ≠ ⊤

open scoped Classical in
/-- **Counting covering pairs by length.** The covering pairs of length `ℓ` are the covering
pairs at finite distance whose distance is `ℓ`. -/
theorem natCard_coveringPair (ℓ : ℝ≥0) :
    Nat.card (p.CoveringPair N ℓ) =
      ((p.finiteCoveringPairs N).filter fun xy => (p.dist xy.1 xy.2).toNNReal = ℓ).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, finiteCoveringPairs, Finset.filter_filter]
  congr 1
  ext xy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hcov, hd⟩
    exact ⟨⟨hcov, by rw [hd]; exact ENNReal.coe_ne_top⟩, by simp [hd]⟩
  · rintro ⟨⟨hcov, hfin⟩, hd⟩
    exact ⟨hcov, by rw [← hd, ENNReal.coe_toNNReal hfin]⟩

open scoped Classical in
/-- **Covering pairs at infinite distance add nothing.** Summing `q^{d(x, y)}` over the
covering pairs at finite distance is summing `π(y | x)^t` over all covering pairs: a pair with
`d(x, y) = ∞` has `π(y | x)^t = 0^t = 0`. -/
theorem sum_finiteCoveringPairs {t : ℝ} (ht : 0 < t) :
    ∑ xy ∈ p.finiteCoveringPairs N, Real.exp (-t) ^ ((p.dist xy.1 xy.2).toNNReal : ℝ) =
      ∑ xy ∈ Finset.univ.filter fun xy : Text A N × Text A N => xy.1 ⋖ xy.2,
        p.prob xy.2 xy.1 ^ t := by
  rw [finiteCoveringPairs, Finset.filter_and]
  refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left (fun xy hxy => ?_)
    (fun xy hxy => p.exp_neg_rpow_dist (Finset.mem_filter.1 (Finset.mem_inter.1 hxy).2).2)
  have hinf : p.dist xy.1 xy.2 = ⊤ := by
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and] at hxy
    exact not_not.1 fun h => hxy.2 ⟨hxy.1, h⟩
  have h0 : p.prob xy.2 xy.1 = 0 := not_not.1 fun h => p.dist_ne_top_iff.2 h hinf
  rw [h0, Real.zero_rpow ht.ne']

omit [Fintype A] in
open scoped Classical in
/-- **Covering pairs are texts with their children.** A sum over the pairs `x ⋖ y` is a sum
over the non-terminal texts `x` and their one-symbol extensions `y`. A terminal text has no
children. -/
theorem sum_covBy_eq_sum_children [Finite A] (f : Text A N → Text A N → ℝ) :
    ∑ xy ∈ Finset.univ.filter fun xy : Text A N × Text A N => xy.1 ⋖ xy.2, f xy.1 xy.2 =
      ∑ x ∈ (Text.nonterminal : Finset (Text A N)), ∑ y ∈ x.children, f x y := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  symm
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).trans
    (Finset.sum_congr rfl fun x _ => ?_)
  · rw [Text.children_eq_empty (not_not.1 fun h => hx (Text.mem_nonterminal.2 h)),
      Finset.sum_empty]
  · rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext y; simp [Text.mem_children]) fun _ _ => rfl

open scoped Classical in
/-- **The weighted count of covering pairs.** Summing `q^ℓ` times the number of covering
pairs of length `ℓ` gives `∑_{x ⋖ y} π(y | x)^t`. This is the sum over non-terminal texts `x`
and their children `y` in Equation 10. -/
theorem sum_lengths_mul_card_coveringPair {t : ℝ} (ht : 0 < t) :
    ∑ ℓ ∈ p.lengths N, Real.exp (-t) ^ (ℓ : ℝ) * (Nat.card (p.CoveringPair N ℓ) : ℝ) =
      ∑ x ∈ (Text.nonterminal : Finset (Text A N)), ∑ y ∈ x.children, p.prob y x ^ t := by
  -- Each covering pair at finite distance has its distance among the lengths.
  have hmaps : ∀ xy ∈ p.finiteCoveringPairs N, (p.dist xy.1 xy.2).toNNReal ∈ p.lengths N :=
    fun xy hxy => by
      simp only [lengths, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [finiteCoveringPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      exact ⟨xy, hxy.2, rfl⟩
  -- Write `q^ℓ · #(pairs of length ℓ)` as a sum of `q^ℓ` over those pairs.
  have hterm : ∀ ℓ : ℝ≥0, Real.exp (-t) ^ (ℓ : ℝ) * (Nat.card (p.CoveringPair N ℓ) : ℝ) =
      ∑ xy ∈ (p.finiteCoveringPairs N).filter fun xy => (p.dist xy.1 xy.2).toNNReal = ℓ,
        Real.exp (-t) ^ (ℓ : ℝ) := by
    intro ℓ
    rw [p.natCard_coveringPair, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Regroup by length, drop infinite distances, and reindex by texts and children.
  rw [Finset.sum_congr rfl fun ℓ _ => hterm ℓ,
    Finset.sum_fiberwise_of_maps_to' hmaps (fun ℓ : ℝ≥0 => Real.exp (-t) ^ (ℓ : ℝ)),
    p.sum_finiteCoveringPairs ht, sum_covBy_eq_sum_children (fun x y => p.prob y x ^ t)]

/-! ### Degree 0 summed over the lengths -/

/-- `rank H_{0,ℓ}` is the number of texts at `ℓ = 0` and `0` otherwise. -/
theorem finrank_homology_zero (ℓ : ℝ≥0) :
    Module.finrank ℤ (p.Homology N 0 ℓ) = if ℓ = 0 then Fintype.card (Text A N) else 0 := by
  split_ifs with hℓ
  · rw [hℓ, finrank_homology_zero_zero]
  · exact p.finrank_homology_zero_of_pos (pos_iff_ne_zero.2 hℓ)

/-- Summed over the lengths with weights `q^ℓ`, degree `0` contributes `#ob(M)`. Only `ℓ = 0`
counts, with weight `q^0 = 1`. -/
theorem sum_lengths_mul_finrank_homology_zero (t : ℝ) :
    ∑ ℓ ∈ p.lengths N, Real.exp (-t) ^ (ℓ : ℝ) * (Module.finrank ℤ (p.Homology N 0 ℓ) : ℝ) =
      Fintype.card (Text A N) := by
  simp only [p.finrank_homology_zero, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h0
  · rw [NNReal.coe_zero, Real.rpow_zero, one_mul]
  · -- If `0` is not a length, there are no texts: a text `x` has `d(x, x) = 0`.
    have hempty : IsEmpty (Text A N) := ⟨fun x =>
      h0 (p.mem_lengths_iff.2 ⟨0, ⟨⟨fun _ => x, p.isGenerator_zero_iff.2 rfl⟩⟩⟩)⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]

/-! ### Proposition 3.14 and Equation 14 -/

-- `magnitudeFunction` needs decidable equality of tokens.
variable [DecidableEq A]

/-- **Proposition 3.14.** For `t > 0` and `q = e^{-t}`,

`Mag(tM) = ∑_ℓ q^ℓ ∑_k (-1)^k rank H_{k,ℓ}(M)`.

The outer sum runs over the finitely many lengths `ℓ` with some `G_{k,ℓ} ≠ ∅`
(`mem_lengths_iff`). The inner sum runs over `k < N`; every term with `k ≥ N` is zero
(`finrank_homology_eq_zero_of_le`), so this is the paper's sum over all `k ≥ 0`. The proof
computes the right side from our homology results: it is `#ob(M) - ∑_{x ⋖ y} π(y|x)^t`. This
is Equation 10, which `MagnitudeFormula` proves for the left side. -/
theorem magnitudeFunction_eq_sum_euler {t : ℝ} (ht : 0 < t) :
    p.magnitudeFunction (N := N) t = ∑ ℓ ∈ p.lengths N, Real.exp (-t) ^ (ℓ : ℝ) *
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * Module.finrank ℤ (p.Homology N k ℓ) := by
  simp only [p.sum_range_finrank_homology, mul_sub, Finset.sum_sub_distrib,
    p.finrank_homology_one]
  rw [p.sum_lengths_mul_finrank_homology_zero, p.sum_lengths_mul_card_coveringPair ht,
    p.magnitudeFunction_eq_card_sub_sum_children ht]

/-- **Equation 14.** For `t > 0` and `q = e^{-t}`,
`Mag(tM) = rank H_{0,0}(M) - ∑_ℓ q^ℓ rank H_{1,ℓ}(M)`. The paper derives it from the
descriptions of `H_0` and `H_1` in Remark 3.15. The sum runs over the lengths that occur;
`H_{1,ℓ} = 0` for every other `ℓ` (`finrank_homology_eq_zero_of_notMem_lengths`). -/
theorem magnitudeFunction_eq_finrank_sub {t : ℝ} (ht : 0 < t) :
    p.magnitudeFunction (N := N) t = Module.finrank ℤ (p.Homology N 0 0) -
      ∑ ℓ ∈ p.lengths N, Real.exp (-t) ^ (ℓ : ℝ) * Module.finrank ℤ (p.Homology N 1 ℓ) := by
  simp only [p.finrank_homology_one]
  rw [p.finrank_homology_zero_zero, p.sum_lengths_mul_card_coveringPair ht,
    p.magnitudeFunction_eq_card_sub_sum_children ht]

end LanguageModel

end TextMagnitude
