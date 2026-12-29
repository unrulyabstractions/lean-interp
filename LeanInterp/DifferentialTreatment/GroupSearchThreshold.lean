import LeanInterp.DifferentialTreatment.GroupSearch

/-!
# One axis: the best group is a threshold set (CDT paper, Section 3, our addition)

Fix one axis. Each prompt `x` has a rate `r x` and a weight `w x`. We look for the group with the
largest gap, `splitGap w r S`. There are `2^n - 2` splits of `n` prompts, yet the search is easy.

* **Fixed size** (`isBestOfSize_iff_isTopSet`). With equal weights, a group of `k` prompts has the
  largest gap among groups of size `k` exactly when it holds the `k` highest rates. So we sort the
  prompts by rate and keep the top `k`.
* **Any size, any weights** (`IsLocalBest.threshold`). A group with a positive gap that no single
  addition or removal improves is a strict threshold set. Every member's rate lies above the cut
  `(W' m₁ + W m₀) / (W + W')`, and every other prompt's rate lies below it. Here `m₁` and `m₀` are
  the average rates of the group and of the rest, and `W` and `W'` are their weights.
* **At most `n` candidates** (`exists_threshold_best`, `card_thresholds_le`). Some set
  `{x | c ≤ r x}`, with `c` one of the rates, is a best group.
* **Weights break the fixed-size rule** (`weighted_fixed_size_fails`). With unequal weights the
  best group of size `1` need not be the prompt with the highest rate.

These are results of a known kind. Sorting by the mean response solves the best binary split of a
categorical variable (Fisher 1958; Breiman, Friedman, Olshen and Stone 1984). Neill (2012) calls it
the linear-time subset scanning property when the best subset is a top set of one priority. His
Theorem 1 proves it for every score that is quasi-convex in two additive statistics and increases
in the first. The gap, cut off at zero, is such a score. So for distinct rates
`exists_threshold_best` is an instance of his theorem. We do not formalize that link. Our addition
is the strict cut, which also keeps tied prompts together and already holds for local bests.

## Main declarations

* `IsTopSet`, `IsBestOfSize`, `sum_le_sum_of_isTopSet`, `isBestOfSize_iff_isTopSet`,
  `exists_isTopSet_card`.
* `gapCut`, `IsLocalBest.threshold`, `IsBestGroup.eq_filter`, `exists_threshold_best`,
  `card_thresholds_le`, `isBestGroup_abs`.
* `weighted_fixed_size_fails`, `threshold_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment.GroupSearch

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Fixed size: keep the top `k` -/

/-- `S` is a **top set** of the rate `r`: no prompt outside `S` has a higher rate than a prompt
inside. With distinct rates there is one top set of each size, the `k` highest rates. -/
def IsTopSet (r : X → ℝ) (S : Finset X) : Prop := ∀ x ∈ S, ∀ y ∉ S, r y ≤ r x

/-- `S` is a **best group of size `k`**: it has `k` prompts, and no group of `k` prompts scores
higher. -/
def IsBestOfSize (obj : Finset X → ℝ) (k : ℕ) (S : Finset X) : Prop :=
  #S = k ∧ ∀ T : Finset X, #T = k → obj T ≤ obj S

omit [Fintype X] [DecidableEq X] in
/-- **A top set has the largest sum among sets of its size.** -/
theorem sum_le_sum_of_isTopSet {r : X → ℝ} {S T : Finset X} (top : IsTopSet r S)
    (card : #T = #S) : ∑ x ∈ T, r x ≤ ∑ x ∈ S, r x := by
  classical
  have same : #(T \ S) = #(S \ T) := card_sdiff_comm card
  suffices moved : ∑ x ∈ T \ S, r x ≤ ∑ x ∈ S \ T, r x by
    have splitT := sum_inter_add_sum_sdiff T S r
    have splitS := sum_inter_add_sum_sdiff S T r
    rw [inter_comm] at splitT
    linarith
  rcases (S \ T).eq_empty_or_nonempty with none | some
  · rw [none, card_empty, card_eq_zero] at same
    rw [none, same]
  · -- The smallest rate that `S` gains bounds every rate that it loses.
    obtain ⟨x₀, hx₀, least⟩ := exists_min_image (S \ T) r some
    calc ∑ x ∈ T \ S, r x ≤ #(T \ S) • r x₀ := sum_le_card_nsmul _ _ _ fun y hy =>
          top x₀ (mem_sdiff.1 hx₀).1 y (mem_sdiff.1 hy).2
      _ = #(S \ T) • r x₀ := by rw [same]
      _ ≤ ∑ x ∈ S \ T, r x := card_nsmul_le_sum _ _ _ least

/-- With equal weights, the gap of a group of `k` out of `n` prompts depends on the group only
through the sum of its rates. -/
theorem splitGap_one (r : X → ℝ) (S : Finset X) :
    splitGap (fun _ => 1) r S =
      (∑ x ∈ S, r x) / #S - (∑ x, r x - ∑ x ∈ S, r x) / ((Fintype.card X : ℝ) - #S) := by
  have rest : ∑ x ∈ Sᶜ, r x = ∑ x, r x - ∑ x ∈ S, r x := by rw [← sum_add_sum_compl S r]; ring
  have size : ((#Sᶜ : ℕ) : ℝ) = (Fintype.card X : ℝ) - #S := by
    rw [card_compl, Nat.cast_sub (card_le_univ S)]
  simp only [splitGap, groupMean, groupMass, one_mul, sum_const, nsmul_eq_mul, mul_one, rest, size]

/-- With equal weights, between two groups of the same size the larger gap goes with the larger
sum of rates. -/
theorem splitGap_one_le_iff (r : X → ℝ) {S T : Finset X} (card : #T = #S) (pos : 0 < #S)
    (lt : #S < Fintype.card X) :
    splitGap (fun _ => 1) r T ≤ splitGap (fun _ => 1) r S ↔ ∑ x ∈ T, r x ≤ ∑ x ∈ S, r x := by
  have hk : (0 : ℝ) < #S := by exact_mod_cast pos
  have hk' : (0 : ℝ) < (Fintype.card X : ℝ) - #S := sub_pos.2 (by exact_mod_cast lt)
  have difference : splitGap (fun _ => 1) r S - splitGap (fun _ => 1) r T =
      (∑ x ∈ S, r x - ∑ x ∈ T, r x) * (1 / #S + 1 / ((Fintype.card X : ℝ) - #S)) := by
    rw [splitGap_one, splitGap_one, card]
    ring
  rw [← sub_nonneg, difference, mul_nonneg_iff_of_pos_right (by positivity), sub_nonneg]

/-- **Sorting solves the fixed-size search.** With equal weights, a group of `k` prompts,
`0 < k < n`, has the largest gap of its size exactly when it is a top set. -/
theorem isBestOfSize_iff_isTopSet (r : X → ℝ) {S : Finset X} (pos : 0 < #S)
    (lt : #S < Fintype.card X) :
    IsBestOfSize (splitGap (fun _ => 1) r) #S S ↔ IsTopSet r S := by
  constructor
  · rintro ⟨-, best⟩ x hx y hy
    -- Swap the member `x` for the outsider `y`. The swap cannot raise the sum of rates.
    have fresh : y ∉ S.erase x := fun h => hy (mem_of_mem_erase h)
    have card : #(insert y (S.erase x)) = #S := by
      rw [card_insert_of_notMem fresh, card_erase_add_one hx]
    have swap := (splitGap_one_le_iff r card pos lt).1 (best _ card)
    rw [sum_insert fresh, ← add_sum_erase S r hx] at swap
    linarith
  · exact fun top => ⟨rfl, fun T card =>
      (splitGap_one_le_iff r card pos lt).2 (sum_le_sum_of_isTopSet top card)⟩

omit [DecidableEq X] in
/-- For every size `k` up to the number of prompts there is a top set of size `k`. -/
theorem exists_isTopSet_card (r : X → ℝ) {k : ℕ} (hk : k ≤ Fintype.card X) :
    ∃ S : Finset X, #S = k ∧ IsTopSet r S := by
  classical
  obtain ⟨S, hS, best⟩ := exists_max_image (powersetCard k (univ : Finset X))
    (fun S => ∑ x ∈ S, r x) (powersetCard_nonempty.2 (by simpa using hk))
  have card : #S = k := (mem_powersetCard.1 hS).2
  refine ⟨S, card, fun x hx y hy => ?_⟩
  have fresh : y ∉ S.erase x := fun h => hy (mem_of_mem_erase h)
  have swap := best (insert y (S.erase x)) (mem_powersetCard.2 ⟨subset_univ _, by
    rw [card_insert_of_notMem fresh, card_erase_add_one hx, card]⟩)
  rw [sum_insert fresh, ← add_sum_erase S r hx] at swap
  linarith

/-! ### Any size and any weights: a strict threshold -/

/-- The **cut** of a group, `(W' m₁ + W m₀) / (W + W')`: a weighted average of the group's average
rate `m₁` and the rest's average rate `m₀`. The rest's weight `W'` goes to the group's average. -/
noncomputable def gapCut (w r : X → ℝ) (S : Finset X) : ℝ :=
  (mass w Sᶜ * groupMean w r S + mass w S * groupMean w r Sᶜ) / (mass w S + mass w Sᶜ)

/-- The arithmetic of moving one prompt. A prompt of weight `u` and rate `ρ` leaves a group of
weight `W` and average `m₁` for a rest of weight `W'` and average `m₀`. If the gap does not grow,
the prompt's rate is above the cut. -/
private theorem cut_lt_of_move {W W' u m₁ m₀ ρ : ℝ} (hu : 0 < u) (hW : 0 < W - u) (hW' : 0 < W')
    (gap : m₀ < m₁)
    (noGain : (W * m₁ - u * ρ) / (W - u) - (W' * m₀ + u * ρ) / (W' + u) ≤ m₁ - m₀) :
    (W' * m₁ + W * m₀) / (W + W') < ρ := by
  have hsum : 0 < W' + u := by linarith
  have change : (W * m₁ - u * ρ) / (W - u) - (W' * m₀ + u * ρ) / (W' + u) - (m₁ - m₀) =
      -(u * (((ρ - m₁) * (W' + u) + (ρ - m₀) * (W - u)) / ((W - u) * (W' + u)))) := by
    field_simp
    ring
  have sign : 0 ≤ ((ρ - m₁) * (W' + u) + (ρ - m₀) * (W - u)) / ((W - u) * (W' + u)) :=
    nonneg_of_mul_nonneg_right (by linarith) hu
  have numerator : 0 ≤ (ρ - m₁) * (W' + u) + (ρ - m₀) * (W - u) := by
    by_contra negative
    exact absurd sign (not_le.2 (div_neg_of_neg_of_pos (not_le.1 negative) (by positivity)))
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos hu (sub_pos.2 gap)]

/-- **Members lie above the cut.** If the group has a positive gap and removing the prompt `x` does
not raise it, then the rate of `x` is above the cut. -/
theorem gapCut_lt_of_erase {w r : X → ℝ} (hw : ∀ x, 0 < w x) {S : Finset X} (hS : IsSplit S)
    (pos : 0 < splitGap w r S) {x : X} (hx : x ∈ S)
    (noGain : IsSplit (S.erase x) → splitGap w r (S.erase x) ≤ splitGap w r S) :
    gapCut w r S < r x := by
  have hW := mass_pos hw hS.1
  have hW' := mass_pos hw hS.2
  have means : groupMean w r Sᶜ < groupMean w r S := sub_pos.1 pos
  have massErase : mass w (S.erase x) = mass w S - w x := by
    rw [mass, mass, groupMass, groupMass, ← add_sum_erase S w hx]
    ring
  rcases (S.erase x).eq_empty_or_nonempty with alone | some
  · -- `x` is the whole group, so its rate is the group's average.
    have single : S = {x} := by rw [← insert_erase hx, alone, insert_empty_eq]
    have rate : groupMean w r S = r x := by rw [single, groupMean_singleton hw]
    rw [gapCut, div_lt_iff₀ (by linarith), ← rate]
    nlinarith
  · have rest : (S.erase x)ᶜ = insert x Sᶜ := compl_erase
    have outside : x ∉ Sᶜ := by simpa using hx
    have split : IsSplit (S.erase x) := ⟨some, by rw [rest]; exact insert_nonempty _ _⟩
    have massRest : mass w (insert x Sᶜ) = mass w Sᶜ + w x := by
      rw [mass, groupMass, sum_insert outside, mass, groupMass, add_comm]
    have sumErase : ∑ z ∈ S.erase x, w z * r z = mass w S * groupMean w r S - w x * r x := by
      rw [mass_mul_groupMean hw r hS.1, ← add_sum_erase S (fun z => w z * r z) hx]
      ring
    have sumRest : ∑ z ∈ insert x Sᶜ, w z * r z =
        mass w Sᶜ * groupMean w r Sᶜ + w x * r x := by
      rw [mass_mul_groupMean hw r hS.2, sum_insert outside, add_comm]
    have moved := noGain split
    rw [splitGap, rest, groupMean, groupMean, sumErase, sumRest, massErase, massRest] at moved
    exact cut_lt_of_move (hw x) (massErase ▸ mass_pos hw some) hW' means moved

/-- The cut of the rest is minus the cut of the group, for the rate `-r`. -/
private theorem gapCut_compl_neg (w r : X → ℝ) (S : Finset X) :
    gapCut w (fun x => -r x) Sᶜ = -gapCut w r S := by
  have flip : ∀ T : Finset X, groupMean w (fun x => -r x) T = -groupMean w r T := fun T => by
    simp only [groupMean, mul_neg, sum_neg_distrib, neg_div]
  rw [gapCut, gapCut, compl_compl, flip, flip, add_comm (mass w Sᶜ) (mass w S)]
  ring

/-- Negating the rate and swapping the group with the rest leaves the gap unchanged. -/
theorem splitGap_compl_neg (w r : X → ℝ) (S : Finset X) :
    splitGap w (fun x => -r x) Sᶜ = splitGap w r S := by
  rw [splitGap_compl]
  simp only [splitGap, groupMean, mul_neg, sum_neg_distrib, neg_div]
  ring

/-- **Outsiders lie below the cut.** If the group has a positive gap and adding the prompt `y` does
not raise it, then the rate of `y` is below the cut. -/
theorem lt_gapCut_of_insert {w r : X → ℝ} (hw : ∀ x, 0 < w x) {S : Finset X} (hS : IsSplit S)
    (pos : 0 < splitGap w r S) {y : X} (hy : y ∉ S)
    (noGain : IsSplit (insert y S) → splitGap w r (insert y S) ≤ splitGap w r S) :
    r y < gapCut w r S := by
  -- Adding `y` to the group removes it from the rest. Apply the previous theorem to the rest.
  have rest : (insert y S)ᶜ = Sᶜ.erase y := compl_insert
  have mirrored := gapCut_lt_of_erase (r := fun x => -r x) hw hS.compl
    (by rwa [splitGap_compl_neg]) (mem_compl.2 hy) fun split => by
      have grown : IsSplit (insert y S) := by
        rw [← compl_compl (insert y S), rest]
        exact split.compl
      rw [← rest, splitGap_compl_neg, splitGap_compl_neg]
      exact noGain grown
  rw [gapCut_compl_neg] at mirrored
  linarith

/-- **A local best is a strict threshold set.** Suppose the group has a positive gap, and neither
adding nor removing a single prompt raises it. Then every member's rate is above the cut and every
other prompt's rate is below it. The weights are arbitrary positive numbers. -/
theorem IsLocalBest.threshold {w r : X → ℝ} (hw : ∀ x, 0 < w x) {S : Finset X}
    (loc : IsLocalBest (splitGap w r) S) (pos : 0 < splitGap w r S) (x : X) :
    (x ∈ S → gapCut w r S < r x) ∧ (x ∉ S → r x < gapCut w r S) :=
  ⟨fun hx => gapCut_lt_of_erase hw loc.1 pos hx (loc.2.1 x hx),
    fun hx => lt_gapCut_of_insert hw loc.1 pos hx (loc.2.2 x hx)⟩

/-- **The best group is a threshold set.** A best group with a positive gap is exactly the set of
prompts whose rate exceeds the cut. -/
theorem IsBestGroup.eq_filter {w r : X → ℝ} (hw : ∀ x, 0 < w x) {S : Finset X}
    (best : IsBestGroup (splitGap w r) S) (pos : 0 < splitGap w r S) :
    S = univ.filter fun x => gapCut w r S < r x := by
  ext x
  have side := best.isLocalBest.threshold hw pos x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨side.1, fun above => by_contra fun outside => (side.2 outside).not_gt above⟩

/-- If two prompts have different rates, the best gap is positive. -/
theorem IsBestGroup.gap_pos {w r : X → ℝ} (hw : ∀ x, 0 < w x) {S : Finset X}
    (best : IsBestGroup (splitGap w r) S) {x₁ x₂ : X} (differ : r x₁ ≠ r x₂) :
    0 < splitGap w r S := by
  have : Nontrivial X := best.1.nontrivial
  by_contra small
  -- Then no single prompt has a gap, so every rate is the overall average.
  have zero : ∀ x, r x = groupMean w r univ := fun x => by
    have split := isSplit_singleton x
    have up := best.2 _ split
    have down := best.2 _ split.compl
    rw [splitGap_compl] at down
    have none : splitGap w r {x} = 0 := le_antisymm (by linarith) (by linarith)
    rw [splitGap_singleton hw r split, mul_eq_zero] at none
    have factor := div_pos (mass_pos hw ⟨x, mem_univ x⟩) (mass_pos hw split.2)
    linarith [none.resolve_right factor.ne']
  exact differ ((zero x₁).trans (zero x₂).symm)

/-- **Some threshold on the rates gives a best group.** If two prompts have different rates, then
for some prompt's rate `c` the set `{x | c ≤ r x}` is a best group. -/
theorem exists_threshold_best {w r : X → ℝ} (hw : ∀ x, 0 < w x) {x₁ x₂ : X}
    (differ : r x₁ ≠ r x₂) :
    ∃ c ∈ univ.image r, IsBestGroup (splitGap w r) (univ.filter fun x => c ≤ r x) := by
  have : Nontrivial X := ⟨x₁, x₂, fun h => differ (h ▸ rfl)⟩
  obtain ⟨S, best⟩ := exists_isBestGroup (splitGap w r)
  have side := best.isLocalBest.threshold hw (best.gap_pos hw differ)
  obtain ⟨x₀, hx₀, least⟩ := exists_min_image S r best.1.1
  refine ⟨r x₀, mem_image_of_mem r (mem_univ x₀), ?_⟩
  have same : (univ.filter fun x => r x₀ ≤ r x) = S := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun above => by_contra fun outside =>
      absurd (((side x).2 outside).trans ((side x₀).1 hx₀)) above.not_gt, least x⟩
  rwa [same]

omit [DecidableEq X] in
/-- There are at most `n` thresholds to try, one per distinct rate. -/
theorem card_thresholds_le (r : X → ℝ) : #(univ.image r) ≤ Fintype.card X :=
  card_image_le

/-- **The size of the gap.** A best group for `|gap|` is a best group for the gap, or its rest is.
So up to swapping the group with the rest, the threshold results cover the two-sided search. -/
theorem isBestGroup_abs {w r : X → ℝ} {S : Finset X}
    (best : IsBestGroup (fun T => |splitGap w r T|) S) :
    IsBestGroup (splitGap w r) S ∨ IsBestGroup (splitGap w r) Sᶜ := by
  rcases le_total 0 (splitGap w r S) with sign | sign
  · refine Or.inl ⟨best.1, fun T hT => (le_abs_self _).trans ?_⟩
    simpa only [abs_of_nonneg sign] using best.2 T hT
  · refine Or.inr ⟨best.1.compl, fun T hT => (le_abs_self _).trans ?_⟩
    rw [splitGap_compl]
    simpa only [abs_of_nonpos sign] using best.2 T hT

/-! ### Explicit instances -/

/-- **Weights break the fixed-size rule.** Three prompts have weights `1, 8, 1` and rates
`1, 9/10, 0`. The first prompt has the highest rate, but its gap is `1/5`. The heavy second
prompt has gap `2/5`. So the best single prompt is not the top one. -/
theorem weighted_fixed_size_fails :
    let w : Fin 3 → ℝ := ![1, 8, 1]
    let r : Fin 3 → ℝ := ![1, 9 / 10, 0]
    IsTopSet r {0} ∧ splitGap w r {0} = 1 / 5 ∧ splitGap w r {1} = 2 / 5 := by
  intro w r
  have rest₀ : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  have rest₁ : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide
  refine ⟨fun x hx y _ => ?_, ?_, ?_⟩
  · rw [mem_singleton.1 hx]
    fin_cases y <;> norm_num [r]
  · rw [splitGap, rest₀]
    norm_num [groupMean, groupMass, w, r]
  · rw [splitGap, rest₁]
    norm_num [groupMean, groupMass, w, r]

/-- **Sanity check.** Four prompts of equal weight have rates `9/10, 1/10, 7/10, 3/10`. The two
highest, prompts `0` and `2`, have gap `3/5`. That is the best gap over all fourteen splits, the
cut is `1/2`, and `{0, 2}` is the set of rates above it. -/
theorem threshold_nondegenerate :
    let r : Fin 4 → ℝ := ![9 / 10, 1 / 10, 7 / 10, 3 / 10]
    IsBestGroup (splitGap (fun _ => 1) r) {0, 2} ∧ splitGap (fun _ => 1) r {0, 2} = 3 / 5 ∧
      gapCut (fun _ => 1) r {0, 2} = 1 / 2 ∧ IsTopSet r {0, 2} := by
  intro r
  have rest : ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} := by decide
  have total : ∑ x, r x = 2 := by norm_num [r, Fin.sum_univ_four]
  have value : splitGap (fun _ => 1) r {0, 2} = 3 / 5 := by
    rw [splitGap, rest]
    norm_num [groupMean, groupMass, r]
  have top : IsTopSet r {0, 2} := by
    intro x hx y hy
    fin_cases x <;> fin_cases y <;> simp_all [r] <;> norm_num
  refine ⟨⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, fun T hT => ?_⟩, value, ?_, top⟩
  · -- Some top set of the size of `T` is at least as good, and there are three sizes to check.
    rw [value]
    have cases : ∀ U : Finset (Fin 4), U.Nonempty → Uᶜ.Nonempty →
        #U = 1 ∨ #U = 2 ∨ #U = 3 := by decide
    have sums : (#T = 1 → ∑ x ∈ T, r x ≤ 9 / 10) ∧ (#T = 2 → ∑ x ∈ T, r x ≤ 16 / 10) ∧
        (#T = 3 → ∑ x ∈ T, r x ≤ 19 / 10) := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨x, rfl⟩ := card_eq_one.1 h
        fin_cases x <;> norm_num [r]
      · refine (sum_le_sum_of_isTopSet top (h.trans (by decide))).trans ?_
        norm_num [r]
      · have one : #Tᶜ = 1 := by rw [card_compl, h]; rfl
        obtain ⟨x, hx⟩ := card_eq_one.1 one
        have split := sum_add_sum_compl T r
        rw [hx, sum_singleton, total] at split
        have least : 1 / 10 ≤ r x := by fin_cases x <;> norm_num [r]
        linarith
    rw [splitGap_one, total, Fintype.card_fin]
    rcases cases T hT.1 hT.2 with h | h | h
    · have := sums.1 h
      rw [h]
      norm_num
      linarith
    · have := sums.2.1 h
      rw [h]
      norm_num
      linarith
    · have := sums.2.2 h
      rw [h]
      norm_num
      linarith
  · rw [gapCut, rest]
    norm_num [groupMean, groupMass, r]

end LeanInterp.DifferentialTreatment.GroupSearch
