import LeanInterp.WhichCircuit.Scores

/-!
# The counterfactual matrix carries two numbers (post 4, finding A)

Necessity on a pair `(c, k)` runs `c` and patches the in-circuit neurons with `k`'s activations.
Sufficiency on the swapped pair `(k, c)` runs `c` and patches the in-circuit neurons with `k`'s
activations. These are the same intervention. Both scores ask whether the output bit moved to
`k`'s bit, so they are equal. Completeness and independence are related the same way.

On a swap-closed set of pairs, such as the canonical pairs, the means are equal too. Mean
sufficiency equals mean necessity, and mean completeness equals mean independence, for every
model and every node mask. The `2 × 2` matrix therefore carries two numbers, not four. This
explains the replication table, in which the two columns of each side agree for every pattern.

## Main declarations

* `necessity_eq_sufficiency_swap`, `completeness_eq_independence_swap`: the per-pair identities.
* `sum_swap_of_swapClosed`: a sum over a swap-closed set is unchanged by swapping.
* `cfMatrix_nec_eq_suff`, `cfMatrix_indep_eq_compl`: the identities of the means.
* `cfMatrix_canonical_nec_eq_suff`, `cfMatrix_canonical_indep_eq_compl`: the canonical case.
-/

namespace WhichCircuit

variable {X N : Type*}

/-- Necessity on `(c, k)` equals sufficiency on `(k, c)`, for every patchable model and every set
of patched neurons. Both run `c` with the neurons `S` set to their values on `k`, and both score
whether the output moved to `k`'s bit. -/
theorem necessity_eq_sufficiency_swap (M : PatchModel X N) (S : Finset N) (p : X × X) :
    necessity M S p = sufficiency M S p.swap := by
  simp only [necessity, sufficiency, Prod.fst_swap, Prod.snd_swap, recovery_eq_disruption_swap]

/-- Completeness on `(c, k)` equals independence on `(k, c)`, for every patchable model and every
set of patched neurons. Both run `k` with the neurons `T` set to their values on `c`, and both
score whether the output stayed at `k`'s bit. -/
theorem completeness_eq_independence_swap (M : PatchModel X N) (T : Finset N) (p : X × X) :
    completeness M T p = independence M T p.swap := by
  simp only [completeness, independence, Prod.fst_swap, Prod.snd_swap,
    recovery_eq_disruption_swap]

/-- On a swap-closed set of pairs, summing `f ∘ swap` gives the same total as summing `f`. -/
theorem sum_swap_of_swapClosed {P : Finset (X × X)} (hP : SwapClosed P) (f : X × X → ℝ) :
    ∑ p ∈ P, f p.swap = ∑ p ∈ P, f p :=
  Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => hP p hp) (fun p hp => hP p hp)
    (fun p _ => p.swap_swap) (fun p _ => p.swap_swap) (fun _ _ => rfl)

/-- On a swap-closed set of pairs, a score and its swapped version have the same mean. -/
theorem meanScore_swap {S : Finset N} {P : Finset (X × X)} (hP : SwapClosed P)
    (f : X × X → ℝ) : meanScore S P (fun p => f p.swap) = meanScore S P f := by
  simp only [meanScore, sum_swap_of_swapClosed hP f]

/-- **Mean necessity equals mean sufficiency** on every swap-closed set of pairs, for every
patchable model and every node mask. -/
theorem cfMatrix_nec_eq_suff [Fintype N] [DecidableEq N] (M : PatchModel X N) (S : Finset N)
    {P : Finset (X × X)} (hP : SwapClosed P) : (cfMatrix M S P).nec = (cfMatrix M S P).suff := by
  simp only [cfMatrix]
  conv_lhs => enter [3, p]; rw [necessity_eq_sufficiency_swap]
  exact meanScore_swap hP _

/-- **Mean independence equals mean completeness** on every swap-closed set of pairs, for every
patchable model and every node mask. -/
theorem cfMatrix_indep_eq_compl [Fintype N] [DecidableEq N] (M : PatchModel X N) (S : Finset N)
    {P : Finset (X × X)} (hP : SwapClosed P) :
    (cfMatrix M S P).indep = (cfMatrix M S P).compl := by
  simp only [cfMatrix]
  conv_rhs => enter [3, p]; rw [completeness_eq_independence_swap]
  exact (meanScore_swap hP _).symm

/-- On the canonical pairs, mean necessity equals mean sufficiency. -/
theorem cfMatrix_canonical_nec_eq_suff [Fintype N] [DecidableEq N] [DecidableEq X]
    (M : PatchModel X N) (S : Finset N) (C : Finset X) :
    (cfMatrix M S (canonicalPairs M C)).nec = (cfMatrix M S (canonicalPairs M C)).suff :=
  cfMatrix_nec_eq_suff M S (canonicalPairs_swapClosed M C)

/-- On the canonical pairs, mean independence equals mean completeness. -/
theorem cfMatrix_canonical_indep_eq_compl [Fintype N] [DecidableEq N] [DecidableEq X]
    (M : PatchModel X N) (S : Finset N) (C : Finset X) :
    (cfMatrix M S (canonicalPairs M C)).indep = (cfMatrix M S (canonicalPairs M C)).compl :=
  cfMatrix_indep_eq_compl M S (canonicalPairs_swapClosed M C)

end WhichCircuit
