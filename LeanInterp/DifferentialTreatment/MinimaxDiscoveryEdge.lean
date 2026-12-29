import LeanInterp.DifferentialTreatment.MinimaxDiscoveryGap

/-!
# Edge cases of the bounds for naming the treated group (our addition)

This file settles two edge cases of `MinimaxDiscoveryGap.lean`.

* **A large allowed error needs no replies** (`minNamingReplies_eq_zero`). A rule that ignores the
  data and draws one of the `N` groups at random errs with probability `1 - 1/N`. So for
  `δ ≥ 1 - 1/N` the least number of replies is `0`.
* **Positive laws do not save the bound in total variation** (`no_log_bound_from_tv_positive`). The
  counterexample `no_log_bound_from_tv` uses a law `q` under which one reply is impossible. Here
  every reply has positive probability under both laws, and still no lower bound of order
  `log N / TV²` holds. The probability of the revealing reply under `q` is positive but depends on
  `N`. A bound of this order needs a floor `m` that does not depend on `N`, as in `naming_order`.

## Main declarations

* `canName_zero`, `minNamingReplies_eq_zero`.
* `leakingLaw`, `no_log_bound_from_tv_positive`.
-/

namespace LeanInterp.DifferentialTreatment

open Finset Filter Topology

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y]

/-- **Guessing.** The rule that draws one of the `N` groups at random needs no reply and errs with
probability `1 - 1/N`. -/
theorem canName_zero [Nonempty G] {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {δ : ℝ} (large : 1 - 1 / (Fintype.card G : ℝ) ≤ δ) :
    CanName G p q δ 0 := by
  have size : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun _ _ => 1 / Fintype.card G, fun _ => ⟨fun _ => by positivity, ?_⟩, fun c => ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel size]
  · rw [errorProb, testMean, ← sum_mul, (namingLaw_isProbabilityVector hp hq 0 c).2, one_mul]
    exact large

/-- **With a large allowed error no reply is needed.** -/
theorem minNamingReplies_eq_zero [Nonempty G] {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {δ : ℝ} (large : 1 - 1 / (Fintype.card G : ℝ) ≤ δ) :
    minNamingReplies G p q δ = 0 :=
  Nat.sInf_eq_zero.2 (.inl (canName_zero hp hq large))

/-- The law `(1 - η, η)`: the second reply leaks through with probability `η`. -/
def leakingLaw (η : ℝ) : Fin 2 → ℝ := ![1 - η, η]

/-- The error of a fixed rule is continuous in the probability `η` of the leak. -/
theorem continuous_errorProb_leakingLaw {p : Fin 2 → ℝ} {n : ℕ}
    (ψ : (G → Fin n → Fin 2) → G → ℝ) (c : G) :
    Continuous fun η => errorProb (namingLaw p (leakingLaw η) n) ψ c := by
  have entry : ∀ y, Continuous fun η => leakingLaw η y := fun y => by
    fin_cases y
    · exact continuous_const.sub continuous_id
    · exact continuous_id
  have arm : ∀ k y, Continuous fun η => armLaw p (leakingLaw η) c k y := fun k y => by
    unfold armLaw
    split_ifs
    · exact continuous_const
    · exact entry y
  simp only [errorProb, testMean, namingLaw, cellLaw, iidLaw]
  fun_prop

/-- **Counterexample: no lower bound of order `log N / TV²` for positive laws either.** No constant
`C > 0` makes `C log N ≤ n TV(p, q)²` true for all `N ≥ 2`, all pairs of positive laws and all
numbers `n` of replies that name the treated group at error `1/10`. -/
theorem no_log_bound_from_tv_positive :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ p q : Fin 2 → ℝ, IsProbabilityVector p →
      IsProbabilityVector q → (∀ y, 0 < p y) → (∀ y, 0 < q y) →
        ∀ n, CanName (Fin N) p q (1 / 10) n → C * Real.log N ≤ n * totalVariationDist p q ^ 2 := by
  rintro ⟨C, hC, bound⟩
  -- Pick `N` with `log N > 1 / C`.
  obtain ⟨N, large⟩ := exists_nat_gt (Real.exp (1 / C))
  have N_two : 2 ≤ N := by
    have : (1 : ℝ) < N := (Real.one_le_exp (by positivity)).trans_lt large
    exact_mod_cast this
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have log_large : 1 / C < Real.log N :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < N))).2 large
  -- Without a leak, nine replies name the group with room to spare.
  obtain ⟨ψ, hψ, small⟩ : CanName (Fin N) (leakingLaw (1 / 4)) (leakingLaw 0) (9 / 100) 9 := by
    have := canName_revealing (G := Fin N) (ε := 1 / 4) (δ := 9 / 100) (n := 9) (by norm_num)
      (by norm_num) (by norm_num)
    simpa only [leakingLaw, sub_zero] using this
  -- So the same rule still works with a small leak.
  have near : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c,
      errorProb (namingLaw (leakingLaw (1 / 4)) (leakingLaw η) 9) ψ c < 1 / 10 :=
    eventually_all.2 fun c => ((continuous_errorProb_leakingLaw ψ c).tendsto 0).eventually_lt_const
      ((small c).trans_lt (by norm_num)) |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨η, works, η_pos, η_small⟩ := (near.and (Ioo_mem_nhdsGT (by norm_num :
    (0 : ℝ) < 1 / 4))).exists
  have law : ∀ θ : ℝ, 0 < θ → θ < 1 → IsProbabilityVector (leakingLaw θ) ∧
      ∀ y, 0 < leakingLaw θ y := fun θ pos less => by
    have entries : ∀ y, 0 < leakingLaw θ y := fun y => by
      fin_cases y
      exacts [sub_pos.2 less, pos]
    exact ⟨⟨fun y => (entries y).le, by simp [leakingLaw]⟩, entries⟩
  have treated := law (1 / 4) (by norm_num) (by norm_num)
  have others := law η η_pos (by linarith)
  have claimed := bound N N_two _ _ treated.1 others.1 treated.2 others.2 9
    ⟨ψ, hψ, fun c => (works c).le⟩
  have tv : totalVariationDist (leakingLaw (1 / 4)) (leakingLaw η) = 1 / 4 - η := by
    rw [totalVariationDist, Fin.sum_univ_two]
    simp only [leakingLaw, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
    ring
  rw [div_lt_iff₀ hC] at log_large
  rw [tv] at claimed
  push_cast at claimed
  nlinarith

end LeanInterp.DifferentialTreatment
