import LeanInterp.DifferentialTreatmentTest.WrongGroupCounterexample

/-!
# Sanity instance for the bound on naming a wrong group (our addition)

`wrongName_exact_le_level` assumes that the pairs on the null axes satisfy the hypothesis of strong
control, and that the treated group leads the count on the other axes. This file gives a case where
both hold, group `0` is really treated, the untreated groups really carry a leak, and the complete
null fails. So the theorem says something that weak control does not.

The data has three groups, four instructions and four axes. On axes `0`, `1` and `2` group `0` is
treated and is 25 times noisier than the other groups (`noisyTreatment`). On axis `3` no group is
treated and the noise is dealt to the groups at random.

## Main declarations

* `partialNullData`, `excess_partialNullData`.
* `sanity_partialNull`.
-/

namespace LeanInterp.DifferentialTreatmentTest

open Finset

/-- The untreated world of axis `3`: group `c`'s target rate is `1/4` plus the noise value of slot
`c`, and its base rate is `1/4`. -/
noncomputable def nullAxisWorld : RateGrid (Fin 3) (Fin 4) (Fin 4) :=
  fun c _ _ => (1 / 4 + slotNoise c, 1 / 4)

/-- **A partial null.** On axis `3` the labels are shuffled by `π`, so no group is treated there. On
the other axes group `0` is treated, with unequal noise. -/
noncomputable def partialNullData (π : Relabel (Fin 3) (Fin 4)) :
    RateGrid (Fin 3) (Fin 4) (Fin 4) :=
  fun c i j => if j = 3 then (π • nullAxisWorld) c i j else noisyTreatment c i 0

/-- The excess is computed axis by axis: on axis `3` it is the shuffled excess of the null world,
and elsewhere it is the excess of `noisyTreatment`. -/
theorem excess_partialNullData (π : Relabel (Fin 3) (Fin 4)) (c : Fin 3) (i : Fin 4)
    (j : Fin 4) : excess (partialNullData π) c i j =
      if j = 3 then (π • excess nullAxisWorld) c i j else excess noisyTreatment c i 0 := by
  rw [← excess_smul]
  by_cases hj : j = 3 <;> simp only [excess, partialNullData, hj, ↓reduceIte]

open Classical in
/-- **Sanity for `wrongName_exact_le_level`.** In `partialNullData`:

1. on axis `3` the law of the excess is invariant under relabelling;
2. group `0` leads on the other axes in every outcome;
3. the untreated group `1` has mean excess `−1/8` on axis `0`, which is the leak;
4. the complete null fails;
5. so the pipeline names a wrong group with probability at most the level `1/20`. -/
theorem sanity_partialNull :
    LawInvariant (Relabel (Fin 3) (Fin 4)) (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 4)))
        (fun π => axisSlice {3} (excess (partialNullData π))) ∧
      (∀ π, LeadsOn (excess (partialNullData π)) 0 {3}ᶜ) ∧
      (∀ π, colMean (fun i => excess (partialNullData π) 1 i 0) = -1 / 8) ∧
      ¬ LawInvariant (Relabel (Fin 3) (Fin 4))
        (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 4)))
        (fun π => excess (partialNullData π)) ∧
      (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 4))).probOf (fun π =>
        WrongName 0 (rejectSetExact (excess (partialNullData π)) (1 / 20))
          (excess (partialNullData π))) ≤ 1 / 20 := by
  have hnull : LawInvariant (Relabel (Fin 3) (Fin 4))
      (FinDist.uniform : FinDist (Relabel (Fin 3) (Fin 4)))
      (fun π => axisSlice {3} (excess (partialNullData π))) := by
    have hslice : ∀ π : Relabel (Fin 3) (Fin 4), axisSlice {3} (excess (partialNullData π)) =
        π • axisSlice {3} (excess nullAxisWorld) := by
      intro π
      funext c i j
      have hj : j.val = 3 := mem_singleton.1 j.property
      simp only [axisSlice, excess_partialNullData, hj, ↓reduceIte, Arr.smul_apply]
    simp only [hslice]
    exact lawInvariant_uniform_orbit _ _
  have hother : ∀ π c i j, j ≠ 3 →
      excess (partialNullData π) c i j = excess noisyTreatment c i 0 := fun π c i j hj => by
    simp only [excess_partialNullData, hj, ↓reduceIte]
  have hlead : ∀ π, LeadsOn (excess (partialNullData π)) 0 {3}ᶜ := by
    intro π c hc j hj
    have hj' : j ≠ 3 := by simpa using hj
    simp only [pairT, hother π _ _ j hj']
    exact sanity_uncorrelated.1 c hc 0 (mem_univ 0)
  refine ⟨hnull, hlead, fun π => ?_, fun hinv => ?_, ?_⟩
  · simp only [hother π _ _ 0 (by decide)]
    exact sanity_uncorrelated.2
  · -- group `0`'s excess at the first instruction of axis `0` changes under a swap
    have h := hinv (fun e => e 0 0 0) fun _ => Equiv.swap 0 1
    simp only [Arr.smul_apply, Equiv.swap_inv, Equiv.swap_apply_left, hother _ _ _ 0 (by decide),
      FinDist.expect_const] at h
    simp only [excess_eq_gap_sub, noisyTreatment, gap, sum_erase_eq_sub (mem_univ _),
      Fin.sum_univ_three, noiseRows] at h
    norm_num at h
  · exact wrongName_exact_le_level _ partialNullData 0 {3}
      (nullBlockInvariant_axisPairs _ _ _ hnull) (fun π => countLeadsOn_of_leadsOn (hlead π))
      (by norm_num)

end LeanInterp.DifferentialTreatmentTest
