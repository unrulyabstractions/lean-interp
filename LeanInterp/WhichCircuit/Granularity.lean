import LeanInterp.WhichCircuit.Scores

/-!
# Score granularity (post 4, finding G)

The code scores bits, not logits. On a pair whose two full-model bits differ, each of the four
per-pair scores is `0` or `1`. A mean over `n` such pairs is therefore a multiple of `1 / n`.
A Boolean gate on `m` canonical inputs that outputs `1` on `a` of them has `2 · a · (m - a)`
canonical pairs. XOR has `2 · 2 · 2 = 8`, so every counterfactual mean on XOR is a multiple of
`1 / 8`. The replication table reports only such values (`0.250`, `0.375`, `0.500`, …).

## Main declarations

* `sufficiency_eq_ite` and its three siblings: the per-pair scores as indicators.
* `meanScore_eq_nat_div`: a mean of `0`/`1` scores is `k / n`.
* `card_canonicalPairs`: the number of canonical pairs is `2 · a · b`.
* `cfMatrix_eighths`: on a canonical input set split two and two, as for XOR, every entry of the
  matrix is `k / 8` with `k ≤ 8`.
-/

namespace WhichCircuit

variable {X N : Type*}

section Indicators

variable (M : PatchModel X N) {p : X × X}

/-- On a pair with different full-model bits, sufficiency is `1` when the patched output has the
clean bit and `0` otherwise. -/
theorem sufficiency_eq_ite (S : Finset N) (hp : outBit (M.logit p.1) ≠ outBit (M.logit p.2)) :
    sufficiency M S p =
      if outBit (M.patched S p.1 p.2) = outBit (M.logit p.1) then 1 else 0 :=
  recovery_bitVal hp

/-- On a pair with different full-model bits, necessity is `1` when the patched output has the
corrupted bit and `0` otherwise. -/
theorem necessity_eq_ite (S : Finset N) (hp : outBit (M.logit p.1) ≠ outBit (M.logit p.2)) :
    necessity M S p =
      if outBit (M.patched S p.2 p.1) = outBit (M.logit p.2) then 1 else 0 :=
  disruption_bitVal hp

/-- On a pair with different full-model bits, completeness is `1` when the patched output keeps
the corrupted bit and `0` otherwise. -/
theorem completeness_eq_ite (T : Finset N) (hp : outBit (M.logit p.1) ≠ outBit (M.logit p.2)) :
    completeness M T p =
      if outBit (M.patched T p.1 p.2) = outBit (M.logit p.2) then 1 else 0 :=
  disruption_bitVal hp

/-- On a pair with different full-model bits, independence is `1` when the patched output keeps
the clean bit and `0` otherwise. -/
theorem independence_eq_ite (T : Finset N) (hp : outBit (M.logit p.1) ≠ outBit (M.logit p.2)) :
    independence M T p =
      if outBit (M.patched T p.2 p.1) = outBit (M.logit p.1) then 1 else 0 :=
  recovery_bitVal hp

end Indicators

/-- An indicator takes the value `0` or `1`. -/
theorem ite_zero_one_mem (q : Prop) [Decidable q] :
    ((if q then 1 else 0 : ℝ) = 0 ∨ (if q then 1 else 0 : ℝ) = 1) := by
  split_ifs <;> simp

/-- A mean of scores that are each `0` or `1` is `k / n`, where `n` is the number of pairs and
`k ≤ n` is the number of pairs scoring `1`. -/
theorem meanScore_eq_nat_div {S : Finset N} {P : Finset (X × X)} {score : X × X → ℝ}
    (h01 : ∀ p ∈ P, score p = 0 ∨ score p = 1) :
    ∃ k : ℕ, k ≤ P.card ∧ meanScore S P score = k / P.card := by
  classical
  by_cases hne : S.Nonempty ∧ P.Nonempty
  · refine ⟨(P.filter fun p => score p = 1).card, Finset.card_filter_le _ _, ?_⟩
    have hsum : ∑ p ∈ P, score p = ∑ p ∈ P, if score p = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases h01 p hp with h | h <;> simp [h]
    rw [meanScore, ite_eq_left hne, hsum, Finset.sum_boole]
  · exact ⟨0, Nat.zero_le _, by simp [meanScore, hne]⟩

/-- The canonical inputs on which the full model outputs the bit `b`. -/
noncomputable def bitClass [DecidableEq X] (M : PatchModel X N) (C : Finset X) (b : Bool) :
    Finset X :=
  C.filter fun x => outBit (M.logit x) = b

/-- The number of canonical pairs is `2 · a · b`, where `a` and `b` count the canonical inputs
with output bit `1` and `0`. Each pair takes one input from each class, in either order. -/
theorem card_canonicalPairs [DecidableEq X] (M : PatchModel X N) (C : Finset X) :
    (canonicalPairs M C).card =
      2 * (bitClass M C true).card * (bitClass M C false).card := by
  have hdisj : Disjoint (bitClass M C true ×ˢ bitClass M C false)
      (bitClass M C false ×ˢ bitClass M C true) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_product, bitClass, Finset.mem_filter] at hp hq
    simp_all
  have hsplit : canonicalPairs M C =
      (bitClass M C true ×ˢ bitClass M C false).disjUnion
        (bitClass M C false ×ˢ bitClass M C true) hdisj := by
    ext p
    simp only [canonicalPairs, bitClass, Finset.disjUnion_eq_union, Finset.mem_union,
      Finset.mem_product, Finset.mem_filter]
    cases outBit (M.logit p.1) <;> cases outBit (M.logit p.2) <;> tauto
  rw [hsplit, Finset.card_disjUnion, Finset.card_product, Finset.card_product]
  ring

/-- Every pair in the canonical set has different full-model bits. -/
theorem outBit_ne_of_mem_canonicalPairs [DecidableEq X] {M : PatchModel X N} {C : Finset X}
    {p : X × X} (hp : p ∈ canonicalPairs M C) :
    outBit (M.logit p.1) ≠ outBit (M.logit p.2) :=
  (Finset.mem_filter.mp hp).2

/-- On the canonical pairs, each of the four per-pair scores is `0` or `1`. -/
theorem cf_scores_zero_one [DecidableEq X] (M : PatchModel X N) (S : Finset N) (C : Finset X)
    {p : X × X} (hp : p ∈ canonicalPairs M C) :
    (sufficiency M S p = 0 ∨ sufficiency M S p = 1) ∧
    (necessity M S p = 0 ∨ necessity M S p = 1) ∧
    (completeness M S p = 0 ∨ completeness M S p = 1) ∧
    (independence M S p = 0 ∨ independence M S p = 1) := by
  have h := outBit_ne_of_mem_canonicalPairs hp
  rw [sufficiency_eq_ite M S h, necessity_eq_ite M S h, completeness_eq_ite M S h,
    independence_eq_ite M S h]
  exact ⟨ite_zero_one_mem _, ite_zero_one_mem _, ite_zero_one_mem _, ite_zero_one_mem _⟩

/-- A value of the form `k / 8` with `k ≤ 8`. -/
def IsEighth (r : ℝ) : Prop := ∃ k : ℕ, k ≤ 8 ∧ r = k / 8

/-- **Every counterfactual mean on XOR is a multiple of `1 / 8`.** If the full model outputs `1`
on exactly two canonical inputs and `0` on exactly two, as XOR does on its four inputs, then each
entry of the counterfactual matrix is `k / 8` for some `k ≤ 8`. This holds for every node mask. -/
theorem cfMatrix_eighths [Fintype N] [DecidableEq N] [DecidableEq X] (M : PatchModel X N)
    (S : Finset N) (C : Finset X) (h1 : (bitClass M C true).card = 2)
    (h0 : (bitClass M C false).card = 2) :
    IsEighth (cfMatrix M S (canonicalPairs M C)).suff ∧
    IsEighth (cfMatrix M S (canonicalPairs M C)).nec ∧
    IsEighth (cfMatrix M S (canonicalPairs M C)).compl ∧
    IsEighth (cfMatrix M S (canonicalPairs M C)).indep := by
  have hcard : (canonicalPairs M C).card = 8 := by rw [card_canonicalPairs, h1, h0]
  have key : ∀ {T : Finset N} {score : X × X → ℝ},
      (∀ p ∈ canonicalPairs M C, score p = 0 ∨ score p = 1) →
      IsEighth (meanScore T (canonicalPairs M C) score) := by
    intro T score h01
    obtain ⟨k, hk, hmean⟩ := meanScore_eq_nat_div (S := T) h01
    rw [hcard] at hk hmean
    exact ⟨k, hk, by rw [hmean]; norm_num⟩
  exact ⟨key fun p hp => (cf_scores_zero_one M S C hp).1,
    key fun p hp => (cf_scores_zero_one M S C hp).2.1,
    key fun p hp => (cf_scores_zero_one M Sᶜ C hp).2.2.1,
    key fun p hp => (cf_scores_zero_one M Sᶜ C hp).2.2.2⟩

end WhichCircuit
