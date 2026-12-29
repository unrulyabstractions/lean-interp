import LeanInterp.DifferentialTreatment.GroupSearchAxes

/-!
# What a roster of proposed groups can guarantee (CDT paper, Section 3, our addition)

In practice the auditor does not search all groups. Someone, for example a language model, proposes
a finite **roster** of candidate groups, and the audit reports the best group on the roster. We
prove what this does and does not guarantee.

* **The found value is the best over the roster, and no more** (`rosterValue_spec`,
  `rosterValue_eq_iff`). For a roster of splits, it equals the optimum exactly when the roster
  contains a best group.
* **Any omitted group can be the one that matters** (`roster_misses`). Take `n` prompts of equal
  weight, any roster of splits, and any split that is not on it and whose rest is not on it. Some
  model treats that
  group with total variation `1`, and every group on the roster has at most `1 - 1/(n-1)`.
* **A roster that never misses is exponentially large** (`complete_roster_card`). If a roster fixed
  in advance contains a best group for every model, with equal weights, it has at least
  `2^(n-1) - 1` groups.
* **A near miss costs little** (`roster_near`). If the roster contains a group whose prompts are
  distributed almost like the best group's, and likewise for the rests, the loss is at most the sum
  of the two total variation distances.
* **Attributes can hide everything** (`attributeSearch_misses`). Describe each prompt by `d` yes/no
  attributes, and let the model answer by the parity of the attributes. Every group described with
  fewer than `d` attributes has total variation `0`, and the parity group has `1`. So a greedy
  splitter that adds one attribute at a time sees no gain at any step before the last. This is the
  classic blind spot of greedy decision trees on XOR.

Refining a description one attribute at a time is the usual search of subgroup discovery
(Klösgen 1996, Wrobel 1997).

## Main declarations

* `rosterValue`, `rosterValue_spec`, `rosterValue_le`, `rosterValue_eq_iff`.
* `memberRate`, `roster_misses`, `complete_roster_card`.
* `replyLaw_tv_le`, `roster_near`, `totalVariationDist_subsetPrompts`.
* `paritySign`, `parityRate`, `DescribedBy`, `splitGap_parity_eq_zero`,
  `attributeSearch_misses`.
* `roster_nondegenerate`, `nearMiss_nondegenerate`.
-/

namespace LeanInterp.DifferentialTreatment.GroupSearch

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

/-! ### The best group on a roster -/

omit [Fintype X] [DecidableEq X] in
/-- The **found value**: the largest objective over the groups of a nonempty roster `R`. -/
def rosterValue (obj : Finset X → ℝ) (R : Finset (Finset X)) (hR : R.Nonempty) : ℝ :=
  R.sup' hR obj

omit [Fintype X] [DecidableEq X] in
/-- **The found value is the best over the roster.** Some group on the roster attains it, and no
group on the roster exceeds it. -/
theorem rosterValue_spec (obj : Finset X → ℝ) {R : Finset (Finset X)} (hR : R.Nonempty) :
    (∃ S ∈ R, obj S = rosterValue obj R hR) ∧ ∀ S ∈ R, obj S ≤ rosterValue obj R hR := by
  obtain ⟨S, hS, attained⟩ := exists_mem_eq_sup' hR obj
  exact ⟨⟨S, hS, attained.symm⟩, fun T hT => le_sup' obj hT⟩

/-- For a roster of splits, the found value never exceeds the optimum. -/
theorem rosterValue_le {obj : Finset X → ℝ} {R : Finset (Finset X)} (hR : R.Nonempty)
    (splits : ∀ S ∈ R, IsSplit S) {S : Finset X} (best : IsBestGroup obj S) :
    rosterValue obj R hR ≤ obj S :=
  sup'_le _ _ fun T hT => best.2 T (splits T hT)

/-- **A roster of splits finds the optimum exactly when it contains a best group.** -/
theorem rosterValue_eq_iff {obj : Finset X → ℝ} {R : Finset (Finset X)} (hR : R.Nonempty)
    (splits : ∀ S ∈ R, IsSplit S) {S : Finset X} (best : IsBestGroup obj S) :
    rosterValue obj R hR = obj S ↔ ∃ T ∈ R, IsBestGroup obj T := by
  constructor
  · intro same
    obtain ⟨⟨T, hT, attained⟩, -⟩ := rosterValue_spec obj hR
    exact ⟨T, hT, splits T hT, fun U hU => (best.2 U hU).trans_eq (same.symm.trans attained.symm)⟩
  · rintro ⟨T, hT, bestT⟩
    exact le_antisymm (rosterValue_le hR splits best)
      ((bestT.2 S best.1).trans ((rosterValue_spec obj hR).2 T hT))

/-! ### Any omitted group can be the one that matters -/

/-- The rate that is `1` on the members of `S` and `0` elsewhere. -/
def memberRate (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 else 0

/-- The group `S` itself has gap `1` for its member rate. -/
theorem splitGap_memberRate_self {S : Finset X} (hS : IsSplit S) :
    splitGap (fun _ => 1) (memberRate S) S = 1 := by
  have inside : ∀ x ∈ S, memberRate S x = 1 := fun x hx => ite_eq_left hx
  have outside : ∀ x ∈ Sᶜ, memberRate S x = 0 := fun x hx => ite_eq_right (mem_compl.1 hx)
  rw [splitGap, groupMean_of_const (fun _ => one_pos) hS.1 inside,
    groupMean_of_const (fun _ => one_pos) hS.2 outside, sub_zero]

omit [Fintype X] in
/-- With equal weights, the average member rate of a group `T` is the share of `T` that lies in
`S`. -/
theorem groupMean_memberRate (S T : Finset X) :
    groupMean (fun _ => 1) (memberRate S) T = #(T ∩ S) / #T := by
  simp only [groupMean, groupMass, memberRate, one_mul, sum_ite_mem, sum_const, nsmul_eq_mul,
    mul_one]

/-- A group that differs from `S` has member gap at most `1 - 1/(n-1)`. -/
theorem splitGap_memberRate_le {S T : Finset X} (hT : IsSplit T) (differ : T ≠ S) :
    splitGap (fun _ => 1) (memberRate S) T ≤ 1 - 1 / ((Fintype.card X : ℝ) - 1) := by
  have sizes : #T + #Tᶜ = Fintype.card X := card_add_card_compl T
  have hT₁ : 0 < #T := hT.1.card_pos
  have hT₂ : 0 < #Tᶜ := hT.2.card_pos
  have n_pos : (0 : ℝ) < (Fintype.card X : ℝ) - 1 := by
    rw [← sizes]
    push_cast
    have : (1 : ℝ) ≤ #T := by exact_mod_cast hT₁
    have : (1 : ℝ) ≤ #Tᶜ := by exact_mod_cast hT₂
    linarith
  -- One misplaced prompt among at most `n - 1` changes a share by at least `1/(n-1)`.
  have unit : ∀ k : ℕ, 0 < k → k < Fintype.card X →
      1 / ((Fintype.card X : ℝ) - 1) ≤ 1 / k := fun k pos lt => by
    refine one_div_le_one_div_of_le (by exact_mod_cast pos) ?_
    have : (k : ℝ) + 1 ≤ Fintype.card X := by exact_mod_cast lt
    linarith
  rw [splitGap, groupMean_memberRate, groupMean_memberRate]
  have share : (#(T ∩ S) : ℝ) / #T ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast card_le_card inter_subset_left) (Nat.cast_nonneg _)
  have share' : (0 : ℝ) ≤ #(Tᶜ ∩ S) / #Tᶜ := by positivity
  by_cases inside : T ⊆ S
  · -- Then some member of `S` lies outside `T`.
    obtain ⟨x, hx, outside⟩ := exists_of_ssubset (inside.ssubset_of_ne differ)
    have one : 1 ≤ #(Tᶜ ∩ S) := card_pos.2 ⟨x, mem_inter.2 ⟨mem_compl.2 outside, hx⟩⟩
    have lost : 1 / (#Tᶜ : ℝ) ≤ #(Tᶜ ∩ S) / #Tᶜ :=
      div_le_div_of_nonneg_right (by exact_mod_cast one) (Nat.cast_nonneg _)
    linarith [unit #Tᶜ hT₂ (by omega)]
  · -- Then some member of `T` lies outside `S`.
    obtain ⟨x, hx, outside⟩ := not_subset.1 inside
    have fewer : #(T ∩ S) + 1 ≤ #T := card_lt_card
      (Finset.ssubset_iff_subset_ne.2
        ⟨inter_subset_left, fun h => outside (mem_inter.1 (h ▸ hx)).2⟩)
    have lost : (#(T ∩ S) : ℝ) / #T ≤ 1 - 1 / #T := by
      have pos : (0 : ℝ) < #T := by exact_mod_cast hT₁
      rw [div_le_iff₀ pos, sub_mul, one_div_mul_cancel pos.ne', one_mul, le_sub_iff_add_le]
      exact_mod_cast fewer
    linarith [unit #T hT₁ (by omega)]

/-- **Any omitted group can be the one that matters.** Let `R` be a roster of splits of `n` prompts
of equal weight, and `S` a split such that neither `S` nor its rest is on the roster. Then some
model with yes/no replies gives `S` total variation `1` against the rest, and gives every group on
the roster at most `1 - 1/(n-1)`. -/
theorem roster_misses {R : Finset (Finset X)} (splits : ∀ T ∈ R, IsSplit T) {S : Finset X}
    (hS : IsSplit S) (omitted : S ∉ R) (omitted' : Sᶜ ∉ R) :
    ∃ llm : X → Bool → ℝ, (∀ x, IsProbabilityVector (llm x)) ∧
      splitTV (fun _ => 1) llm S = 1 ∧
      ∀ T ∈ R, splitTV (fun _ => 1) llm T ≤ 1 - 1 / ((Fintype.card X : ℝ) - 1) := by
  refine ⟨fun x => coin (memberRate S x), fun x => ?_, ?_, fun T hT => ?_⟩
  · by_cases hx : x ∈ S <;> simp only [memberRate, hx, ↓reduceIte] <;>
      exact coin_isProbabilityVector (by norm_num) (by norm_num)
  · rw [splitTV_coin (fun _ => one_pos) _ hS, splitGap_memberRate_self hS, abs_one]
  · rw [splitTV_coin (fun _ => one_pos) _ (splits T hT), abs_le']
    refine ⟨splitGap_memberRate_le (splits T hT) fun h => omitted (h ▸ hT), ?_⟩
    rw [← splitGap_compl]
    exact splitGap_memberRate_le (splits T hT).compl fun h =>
      omitted' (by rwa [← h, compl_compl])

/-- **A roster that never misses is exponentially large.** Suppose a roster of splits, fixed before
the model is known, contains a best group for every model with yes/no replies. With `n ≥ 2` prompts
of equal weight it then has at least `2^(n-1) - 1` groups, stated here as `2^n ≤ 2 * |R| + 2`. -/
theorem complete_roster_card [Nontrivial X] {R : Finset (Finset X)}
    (splits : ∀ T ∈ R, IsSplit T)
    (complete : ∀ llm : X → Bool → ℝ, (∀ x, IsProbabilityVector (llm x)) →
      ∃ T ∈ R, IsBestGroup (splitTV (fun _ => 1) llm) T) :
    2 ^ Fintype.card X ≤ 2 * #R + 2 := by
  have n_pos : (0 : ℝ) < (Fintype.card X : ℝ) - 1 :=
    sub_pos.2 (by exact_mod_cast Fintype.one_lt_card (α := X))
  -- Every split, or its rest, is on the roster.
  have covered : ∀ S : Finset X, IsSplit S → S ∈ R ∨ Sᶜ ∈ R := fun S hS => by
    by_contra omitted
    obtain ⟨out, out'⟩ := not_or.1 omitted
    obtain ⟨llm, hllm, full, less⟩ := roster_misses splits hS out out'
    obtain ⟨T, hT, best⟩ := complete llm hllm
    linarith [best.2 S hS, less T hT, one_div_pos.2 n_pos]
  have all : (univ : Finset (Finset X)) ⊆ (R ∪ R.image compl) ∪ {∅, univ} := fun S _ => by
    by_cases hS : IsSplit S
    · refine mem_union_left _ ((covered S hS).elim (mem_union_left _) fun h => ?_)
      exact mem_union_right _ (mem_image.2 ⟨Sᶜ, h, compl_compl S⟩)
    · refine mem_union_right _ ?_
      rw [IsSplit, not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty,
        compl_eq_empty_iff] at hS
      simpa using hS
  calc 2 ^ Fintype.card X = #(univ : Finset (Finset X)) := by rw [card_univ, Fintype.card_finset]
    _ ≤ #((R ∪ R.image compl) ∪ {∅, univ}) := card_le_card all
    _ ≤ #(R ∪ R.image compl) + #({∅, univ} : Finset (Finset X)) := card_union_le _ _
    _ ≤ (#R + #(R.image compl)) + 2 := add_le_add (card_union_le _ _) card_le_two
    _ ≤ 2 * #R + 2 := by linarith [card_image_le (s := R) (f := compl)]

/-! ### A near miss costs little -/

omit [DecidableEq X] in
/-- **Replies are no further apart than prompts.** For a model whose rows are probability vectors,
the reply laws of two prompt distributions are at most as far apart as the distributions. -/
theorem replyLaw_tv_le {llm : X → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x))
    (U V : X → ℝ) :
    totalVariationDist (replyLaw llm U) (replyLaw llm V) ≤ totalVariationDist U V := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ y, |replyLaw llm U y - replyLaw llm V y|
      ≤ ∑ y, ∑ x, |U x - V x| * llm x y := sum_le_sum fun y _ => by
        rw [replyLaw, replyLaw, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg ((hllm x).1 y)]
    _ = ∑ x, |U x - V x| := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => by rw [← mul_sum, (hllm x).2, mul_one]

/-- **A near miss costs little.** The total variation of a group `S` exceeds that of a roster group
`T` by at most the distance between their prompt distributions plus the distance between the
prompt distributions of their rests. -/
theorem roster_near {R : Finset (Finset X)} (hR : R.Nonempty) (w : X → ℝ) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) (S : Finset X) {T : Finset X} (hT : T ∈ R) :
    splitTV w llm S ≤ rosterValue (splitTV w llm) R hR +
      totalVariationDist (subsetPrompts w S) (subsetPrompts w T) +
      totalVariationDist (subsetPrompts w Sᶜ) (subsetPrompts w Tᶜ) := by
  have found := (rosterValue_spec (splitTV w llm) hR).2 T hT
  have group := replyLaw_tv_le hllm (subsetPrompts w S) (subsetPrompts w T)
  have rest := replyLaw_tv_le hllm (subsetPrompts w Sᶜ) (subsetPrompts w Tᶜ)
  have step := totalVariationDist_triangle (subsetReplyLaw w llm S) (subsetReplyLaw w llm T)
    (subsetReplyLaw w llm Sᶜ)
  have step' := totalVariationDist_triangle (subsetReplyLaw w llm T) (subsetReplyLaw w llm Tᶜ)
    (subsetReplyLaw w llm Sᶜ)
  rw [totalVariationDist_comm (subsetReplyLaw w llm Tᶜ)] at step'
  simp only [splitTV, subsetReplyLaw] at *
  linarith

/-- The distance between the prompt distributions of a group and of a subgroup is the share of the
group's weight that the subgroup leaves out. -/
theorem totalVariationDist_subsetPrompts {w : X → ℝ} (hw : ∀ x, 0 < w x) {S T : Finset X}
    (hT : T.Nonempty) (sub : T ⊆ S) :
    totalVariationDist (subsetPrompts w S) (subsetPrompts w T) = 1 - mass w T / mass w S := by
  have hS : S.Nonempty := hT.mono sub
  have posS := mass_pos hw hS
  have posT := mass_pos hw hT
  have lighter : mass w T ≤ mass w S := sum_le_sum_of_subset_of_nonneg sub fun x _ _ => (hw x).le
  -- Only the prompts of `S` outside `T` are more likely under `S`.
  have excess : ∀ x, max (subsetPrompts w S x - subsetPrompts w T x) 0 =
      if x ∈ S \ T then w x / mass w S else 0 := fun x => by
    by_cases inT : x ∈ T
    · have less : w x / mass w S ≤ w x / mass w T :=
        div_le_div_of_nonneg_left (hw x).le posT lighter
      simp only [subsetPrompts, sub inT, inT, ↓reduceIte, mem_sdiff, not_true_eq_false, and_false]
      exact max_eq_right (sub_nonpos.2 less)
    · by_cases inS : x ∈ S
      · simp only [subsetPrompts, inS, inT, ↓reduceIte, mem_sdiff, not_false_eq_true, and_self,
          sub_zero]
        exact max_eq_left (div_pos (hw x) posS).le
      · simp [subsetPrompts, inS, inT]
  have removed : ∑ x ∈ S \ T, w x = mass w S - mass w T := by
    rw [mass, mass, groupMass, groupMass, ← sum_sdiff sub]
    ring
  rw [totalVariationDist_eq_sum_max ((subsetPrompts_isProbabilityVector hw hS).2.trans
    (subsetPrompts_isProbabilityVector hw hT).2.symm)]
  simp only [excess, sum_ite_mem, univ_inter]
  rw [← sum_div, removed, sub_div, div_self posS.ne']

/-! ### Attributes can hide everything -/

/-- The **parity sign** of a prompt with `d` yes/no attributes: `1` if an even number of attributes
hold, and `-1` if an odd number do. -/
def paritySign {d : ℕ} (x : Fin d → Bool) : ℝ := ∏ i, if x i then -1 else 1

/-- The **parity rate**: `1` when an even number of attributes hold, and `0` otherwise. -/
noncomputable def parityRate {d : ℕ} (x : Fin d → Bool) : ℝ := (1 + paritySign x) / 2

/-- A group is **described by** the attributes in `A` when membership depends only on them. -/
def DescribedBy {d : ℕ} (A : Finset (Fin d)) (S : Finset (Fin d → Bool)) : Prop :=
  ∀ x x', (∀ i ∈ A, x i = x' i) → (x ∈ S ↔ x' ∈ S)

/-- Flip one attribute of a prompt. -/
def flipAt {d : ℕ} (i : Fin d) (x : Fin d → Bool) : Fin d → Bool :=
  Function.update x i (!x i)

/-- Flipping the same attribute twice gives back the prompt. -/
theorem flipAt_flipAt {d : ℕ} (i : Fin d) (x : Fin d → Bool) : flipAt i (flipAt i x) = x := by
  simp [flipAt]

/-- Flipping one attribute flips the parity sign. -/
theorem paritySign_flipAt {d : ℕ} (i : Fin d) (x : Fin d → Bool) :
    paritySign (flipAt i x) = -paritySign x := by
  rw [paritySign, paritySign, ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => if x j then (-1 : ℝ) else 1) (mem_univ i)]
  have others : ∏ j ∈ univ.erase i, (if flipAt i x j then (-1 : ℝ) else 1) =
      ∏ j ∈ univ.erase i, if x j then (-1 : ℝ) else 1 :=
    prod_congr rfl fun j hj => by rw [flipAt, Function.update_of_ne (ne_of_mem_erase hj)]
  rw [others]
  cases h : x i <;> simp [flipAt, h]

/-- The parity sign is `1` or `-1`. -/
theorem paritySign_eq {d : ℕ} (x : Fin d → Bool) : paritySign x = 1 ∨ paritySign x = -1 := by
  refine prod_induction _ (fun a : ℝ => a = 1 ∨ a = -1) ?_ (Or.inl rfl) fun i _ => ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  · split_ifs <;> simp

/-- **Parity averages to one half on every group that ignores an attribute.** -/
theorem groupMean_parityRate {d : ℕ} {A : Finset (Fin d)} (missing : A ≠ univ)
    {S : Finset (Fin d → Bool)} (described : DescribedBy A S) (hS : S.Nonempty) :
    groupMean (fun _ => 1) parityRate S = 1 / 2 := by
  obtain ⟨i, hi⟩ : ∃ i, i ∉ A := by
    by_contra all
    exact missing (eq_univ_iff_forall.2 fun i => by_contra fun h => all ⟨i, h⟩)
  have stays : ∀ x, x ∈ S ↔ flipAt i x ∈ S := fun x => described _ _ fun j hj => by
    rw [flipAt, Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  -- Flipping the ignored attribute pairs up the members with opposite signs.
  have flipped : ∑ x ∈ S, paritySign x = ∑ x ∈ S, paritySign (flipAt i x) :=
    (sum_nbij' (flipAt i) (flipAt i) (fun x hx => (stays x).1 hx) (fun x hx => (stays x).1 hx)
      (fun x _ => flipAt_flipAt i x) (fun x _ => flipAt_flipAt i x) fun _ _ => rfl).symm
  simp only [paritySign_flipAt, sum_neg_distrib] at flipped
  have zero : ∑ x ∈ S, paritySign x = 0 := by linarith
  have size : (#S : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp only [groupMean, groupMass, parityRate, one_mul, ← sum_div, sum_add_distrib, zero, sum_const,
    nsmul_eq_mul, mul_one, add_zero]
  field_simp

/-- The complement of a described group is described by the same attributes. -/
theorem DescribedBy.compl {d : ℕ} {A : Finset (Fin d)} {S : Finset (Fin d → Bool)}
    (described : DescribedBy A S) : DescribedBy A Sᶜ := fun x x' agree => by
  rw [mem_compl, mem_compl, described x x' agree]

/-- **A described group sees nothing of parity.** If a split is described without some attribute,
its gap in the parity rate is `0`. -/
theorem splitGap_parity_eq_zero {d : ℕ} {A : Finset (Fin d)} (missing : A ≠ univ)
    {S : Finset (Fin d → Bool)} (described : DescribedBy A S) (hS : IsSplit S) :
    splitGap (fun _ => 1) parityRate S = 0 := by
  rw [splitGap, groupMean_parityRate missing described hS.1,
    groupMean_parityRate missing described.compl hS.2, sub_self]

/-- **Attributes can hide everything.** Prompts have `d ≥ 1` yes/no attributes and equal weights,
and the model answers yes exactly when an even number of attributes hold. The group of those
prompts has total variation `1` against the rest. Every split described with fewer than `d`
attributes has total variation `0`. -/
theorem attributeSearch_misses {d : ℕ} (hd : 0 < d) :
    let llm : (Fin d → Bool) → Bool → ℝ := fun x => coin (parityRate x)
    let even : Finset (Fin d → Bool) := univ.filter fun x => paritySign x = 1
    IsSplit even ∧ splitTV (fun _ => 1) llm even = 1 ∧
      ∀ (A : Finset (Fin d)) (S : Finset (Fin d → Bool)), #A < d → DescribedBy A S →
        IsSplit S → splitTV (fun _ => 1) llm S = 0 := by
  intro llm even
  have hw : ∀ _ : Fin d → Bool, (0 : ℝ) < 1 := fun _ => one_pos
  have none : paritySign (fun _ : Fin d => false) = 1 := by simp [paritySign]
  have split : IsSplit even := by
    refine ⟨⟨fun _ => false, by simp [even, none]⟩, ⟨flipAt ⟨0, hd⟩ fun _ => false, ?_⟩⟩
    rw [mem_compl, mem_filter, paritySign_flipAt, none]
    norm_num
  refine ⟨split, ?_, fun A S few described hS => ?_⟩
  · rw [splitTV_coin hw _ split, splitGap,
      groupMean_of_const hw split.1 (c := 1) fun x hx => by
        rw [parityRate, (mem_filter.1 hx).2]
        norm_num,
      groupMean_of_const hw split.2 (c := 0) fun x hx => by
        have odd := (paritySign_eq x).resolve_left fun h =>
          mem_compl.1 hx (mem_filter.2 ⟨mem_univ x, h⟩)
        rw [parityRate, odd]
        norm_num]
    norm_num
  · have missing : A ≠ univ := fun h => by simp [h] at few
    rw [splitTV_coin hw _ hS, splitGap_parity_eq_zero missing described hS, abs_zero]

/-! ### Explicit instances -/

/-- **Sanity check: XOR with two attributes.** Prompts have two yes/no attributes, and the model
answers yes exactly when both or neither hold. The roster proposes the two groups given by one
attribute each. Both split the prompts, and the found value is `0`. The group where the attributes
agree has total variation `1`. -/
theorem roster_nondegenerate :
    let llm : (Fin 2 → Bool) → Bool → ℝ := fun x => coin (parityRate x)
    let holds : Fin 2 → Finset (Fin 2 → Bool) := fun i => univ.filter fun x => x i = true
    (∀ T ∈ univ.image holds, IsSplit T) ∧
      rosterValue (splitTV (fun _ => 1) llm) (univ.image holds)
        (univ_nonempty.image holds) = 0 ∧
      splitTV (fun _ => 1) llm (univ.filter fun x => x 0 = x 1) = 1 := by
  intro llm holds
  obtain ⟨-, full, hidden⟩ := attributeSearch_misses (d := 2) two_pos
  have splits : ∀ i, IsSplit (holds i) := fun i =>
    ⟨⟨fun _ => true, by simp [holds]⟩, ⟨fun _ => false, by simp [holds]⟩⟩
  have zero : ∀ i, splitTV (fun _ => 1) llm (holds i) = 0 := fun i =>
    hidden {i} _ (by simp) (fun x x' agree => by
      simp [holds, agree i (mem_singleton_self i)]) (splits i)
  refine ⟨fun T hT => ?_, ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hT
    exact splits i
  · obtain ⟨⟨T, hT, attained⟩, -⟩ :=
      rosterValue_spec (splitTV (fun _ => 1) llm) (univ_nonempty.image holds)
    obtain ⟨i, -, rfl⟩ := mem_image.1 hT
    rw [← attained, zero i]
  · have same : (univ.filter fun x : Fin 2 → Bool => x 0 = x 1) =
        univ.filter fun x => paritySign x = 1 := by
      ext x
      simp only [mem_filter, mem_univ, true_and, paritySign, Fin.prod_univ_two]
      cases x 0 <;> cases x 1 <;> norm_num
    rw [same]
    exact full

/-- **Sanity check for a near miss.** Twenty prompts have equal weight. The group of interest is the
first ten, and the roster holds only the first nine. The two distances in `roster_near` are `1/10`
and `1/11`. So on any model the found value is at most `21/110`, about `0.19`, below the total
variation of the first ten. -/
theorem nearMiss_nondegenerate {llm : Fin 20 → Y → ℝ} (hllm : ∀ x, IsProbabilityVector (llm x)) :
    let S : Finset (Fin 20) := univ.filter fun x => x.val < 10
    let T : Finset (Fin 20) := univ.filter fun x => x.val < 9
    splitTV (fun _ => 1) llm S ≤
      rosterValue (splitTV (fun _ => 1) llm) {T} (singleton_nonempty T) + 21 / 110 := by
  intro S T
  have hw : ∀ _ : Fin 20, (0 : ℝ) < 1 := fun _ => one_pos
  have weigh : ∀ U : Finset (Fin 20), mass (fun _ => 1) U = #U := fun U => by simp [groupMass]
  have sizes : #S = 10 ∧ #T = 9 ∧ #Sᶜ = 10 ∧ #Tᶜ = 11 := by decide
  have near := roster_near (singleton_nonempty T) (fun _ => 1) hllm S (mem_singleton_self T)
  rw [totalVariationDist_subsetPrompts hw (by decide) (by decide : T ⊆ S),
    totalVariationDist_comm (subsetPrompts _ Sᶜ),
    totalVariationDist_subsetPrompts hw (by decide) (by decide : Sᶜ ⊆ Tᶜ)] at near
  simp only [weigh, sizes] at near
  norm_num at near ⊢
  linarith

end LeanInterp.DifferentialTreatment.GroupSearch
