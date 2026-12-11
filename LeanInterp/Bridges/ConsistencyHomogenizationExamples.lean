import LeanInterp.Bridges.ConsistencyHomogenization

/-!
# Consistency, breadth and homogenization: three runs

Companion to `ConsistencyHomogenization.lean`. Three explicit runs on the naturals show what the
general results there do not imply.

* **Zero membership deviance without consistency.** A generator that names only odd numbers,
  run on an enumeration of the even numbers, is wrong at every step. Its membership default is
  `0` and its membership deviance is `0` at every step (`alwaysWrong_run`). This is the
  in-the-limit form of `zero_deviance_not_consistent` (Appendix B.3.3).
* **Mode collapse without homogenization.** On the target `ℕ`, listed in order, a generator that
  names `2^t` at step `t` is correct at every step and has breadth `0`. Yet on the content axis
  "leaves remainder `1` when divided by `3`" its run's expected deviance stays at least `4/9`
  after at least two steps (`collapse_without_homogenization`). The powers of two alternate
  between remainders `1` and `2`.
* **Homogenization without mode collapse.** On the same target, a generator that names `t` at
  step `t` is correct at every step and has breadth `1`. Yet on the content axis "is a power of
  two" its run's expected deviance tends to `0` (`homogenization_without_collapse`). A broad
  generator inherits the composition of the target, and the target is homogeneous on this axis.

So neither breadth in the sense of Definition 2.3 nor the expected deviance on a chosen content
axis determines the other. Each example picks its own axis.
-/

namespace LeanInterp.Bridges.ConsistencyHomogenization

open Filter Finset Topology LeanInterp LeanInterp.Homogenization LeanInterp.HallucinationRates

/-! ### Zero membership deviance without consistency -/

/-- The even numbers. -/
def evens : Set ℕ := {m | m % 2 = 0}

/-- **A generator that is always wrong on `evens`.** It names an odd number larger than every
shown string. -/
def oddGenerator : Generator ℕ where
  out l := 2 * l.sum + 1
  out_notMem l h := by
    have := le_sum_of_mem' h
    omega

/-- Listing `0, 2, 4, …` enumerates the even numbers. -/
theorem isEnumeration_evens : IsEnumeration evens (fun m => 2 * m) where
  injective a b h := by simpa using h
  range_eq := by
    ext m
    simp only [Set.mem_range, evens, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk⟩ => by omega, fun h => ⟨m / 2, by omega⟩⟩

/-- **Zero membership deviance does not give consistency, in the limit.** On the enumeration
`0, 2, 4, …` of `evens`, `oddGenerator` has no correct step. Its membership default is `0` and
its membership deviance is `0` after every number of steps. -/
theorem alwaysWrong_run :
    ¬ oddGenerator.FiniteError evens ∧
      ∀ t, runDefault (membershipAxis evens) (oddGenerator.outputAt fun m => 2 * m) t 0 = 0 ∧
        runDeviance (membershipAxis evens) (oddGenerator.outputAt fun m => 2 * m) t = 0 := by
  have hout : ∀ s, oddGenerator.outputAt (fun m => 2 * m) s ∉ evens := fun s h => by
    change (2 * _ + 1) % 2 = 0 at h
    omega
  have hdef : ∀ t,
      runDefault (membershipAxis evens) (oddGenerator.outputAt fun m => 2 * m) t 0 = 0 := by
    intro t
    rw [runDefault_eq]
    refine div_eq_zero_iff.2 (Or.inl (sum_eq_zero fun i _ => ?_))
    change membershipBehavior evens _ = 0
    simp [membershipBehavior, hout]
  refine ⟨fun h => ?_, fun t => ⟨hdef t, ?_⟩⟩
  · obtain ⟨N, hN⟩ := h _ isEnumeration_evens
    exact hout N (hN N le_rfl).1
  · rw [runDeviance_binary (membershipAxis_binary evens), hdef t]
    ring

/-! ### The target `ℕ`, listed in order -/

/-- Listing `0, 1, 2, …` enumerates all naturals. -/
theorem isEnumeration_univ_id : IsEnumeration (Set.univ : Set ℕ) id :=
  ⟨Function.injective_id, Set.range_id⟩

/-- On the target `ℕ` every step of every generator is correct. -/
theorem correct_univ (G : Generator ℕ) (t : ℕ) : Correct Set.univ id G t :=
  (correct_iff_mem _ _ _ _).2 (Set.mem_univ _)

/-- At step `t` of the listing `0, 1, 2, …`, the shown strings are `0, …, t - 1`. -/
theorem mem_prefixList_id {t x : ℕ} : x ∈ prefixList id t ↔ x < t := by
  simp [prefixList]

/-- The list shown at step `t` has length `t`. -/
theorem length_prefixList_id (t : ℕ) : (prefixList id t).length = t := by
  simp [prefixList]

/-- In the order of `ℕ`, the `i`-th natural is `i`. -/
theorem nth_univ (i : ℕ) : Nat.nth (· ∈ (Set.univ : Set ℕ)) i = i := by
  have hp : (· ∈ (Set.univ : Set ℕ)) = fun _ => True := by
    funext x; simp
  rw [hp, Nat.nth_true]

open Classical in
/-- **Density counts in `ℕ`.** Among the first `n` naturals, the count is the number of them in
`O`. -/
theorem densityCount_univ (O : Set ℕ) (n : ℕ) :
    densityCount id O Set.univ n = ((range n).filter (· ∈ O)).card := by
  unfold densityCount
  simp only [Set.image_id, nth_univ]

open Classical in
/-- At most `log₂ m + 1` powers of two lie below `m`. -/
theorem card_powers_lt (m : ℕ) :
    ((range m).filter (· ∈ powersOfTwo)).card ≤ Nat.log 2 m + 1 := by
  have hsub : (range m).filter (· ∈ powersOfTwo) ⊆
      (range (Nat.log 2 m + 1)).image (fun j => 2 ^ j) := by
    intro x hx
    simp only [mem_filter, mem_range] at hx
    obtain ⟨hlt, j, rfl⟩ := hx
    refine mem_image.2 ⟨j, mem_range.2 ?_, rfl⟩
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hlt.le
    omega
  refine (card_le_card hsub).trans ?_
  exact card_image_le.trans (by simp)

open Classical in
/-- **A set of powers of two has density `0` in `ℕ`.** -/
theorem upperDensity_univ_of_subset_powers {O : Set ℕ} (hO : O ⊆ powersOfTwo) :
    upperDensity id O Set.univ = 0 := by
  refine le_antisymm (upperDensity_le_of_eventually _ _ _ fun ε hε => ?_)
    (upperDensity_nonneg _ _ _)
  filter_upwards [eventually_log_div_le hε] with n hn
  have hcount : (densityCount id O Set.univ n : ℝ) ≤ (Nat.log 2 (8 * n + 4) : ℝ) + 1 := by
    rw [densityCount_univ]
    have h1 : ((range n).filter (· ∈ O)).card ≤ ((range n).filter (· ∈ powersOfTwo)).card :=
      card_le_card (monotone_filter_right _ fun _ _ hx => hO hx)
    have h2 := Nat.log_mono_right (b := 2) (by omega : n ≤ 8 * n + 4)
    have h3 := card_powers_lt n
    exact_mod_cast (by omega : ((range n).filter (· ∈ O)).card ≤ Nat.log 2 (8 * n + 4) + 1)
  unfold densityRatio
  calc (densityCount id O Set.univ n : ℝ) / n
      ≤ ((Nat.log 2 (8 * n + 4) : ℝ) + 1) / n :=
        div_le_div_of_nonneg_right hcount (Nat.cast_nonneg n)
    _ ≤ ε := hn
    _ = 0 + ε := by ring

/-! ### Mode collapse without homogenization -/

/-- **A generator that names `2^t` at step `t`** of the listing `0, 1, 2, …`. On other inputs it
falls back on a power of two larger than every shown string. -/
def powerGenerator : Generator ℕ where
  out l := if 2 ^ l.length ∈ l then 2 ^ (l.sum + 1) else 2 ^ l.length
  out_notMem l h := by
    split_ifs at h with h1
    · exact finiteErrorGenerator.out_notMem l h
    · exact h1 h

/-- On the listing `0, 1, 2, …`, `powerGenerator` names `2^t` at step `t`. -/
theorem powerGenerator_outputAt (t : ℕ) : powerGenerator.outputAt id t = 2 ^ t := by
  have hnot : 2 ^ t ∉ prefixList id t := fun h => by
    have h1 := mem_prefixList_id.1 h
    have h2 : t < 2 ^ t := Nat.lt_two_pow_self
    omega
  simp only [Generator.outputAt, powerGenerator, length_prefixList_id, hnot, ite_false]

/-- **The content axis "remainder `1` mod `3`".** It scores `1` on a natural that leaves remainder
`1` when divided by `3`. -/
def residueOneAxis : BehaviorCharacterization ℕ 1 where
  score x _ := if x % 3 = 1 then 1 else 0
  score_mem x _ := by split_ifs <;> simp

/-- The powers of two alternate between remainders `1` and `2` mod `3`. -/
theorem two_pow_mod_three (s : ℕ) : 2 ^ s % 3 = if s % 2 = 0 then 1 else 2 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- Among `2^1, …, 2^m`, exactly `⌊m / 2⌋` leave remainder `1` mod `3`. -/
theorem sum_residueOne_pow (m : ℕ) :
    ∑ i ∈ range m, residueOneAxis.score (2 ^ (i + 1)) 0 = ((m / 2 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    by_cases h : (m + 1) % 2 = 0
    · have hq : (m + 1) / 2 = m / 2 + 1 := by omega
      simp [residueOneAxis, two_pow_mod_three, h, hq]
    · have hq : (m + 1) / 2 = m / 2 := by omega
      simp [residueOneAxis, two_pow_mod_three, h, hq]

/-- **Mode collapse without homogenization.** On the target `ℕ`, listed in order,
`powerGenerator` is correct at every step and names a set of density `0`: it collapses onto the
powers of two. Yet after at least two steps its run's expected deviance on the content axis
"remainder `1` mod `3`" is at least `4/9`. -/
theorem collapse_without_homogenization :
    (∀ t, Correct Set.univ id powerGenerator t) ∧
      upperDensity id (outputSet powerGenerator id) Set.univ = 0 ∧
      ∀ t, 1 ≤ t → 4 / 9 ≤ runDeviance residueOneAxis (powerGenerator.outputAt id) t := by
  refine ⟨correct_univ _, upperDensity_univ_of_subset_powers ?_, fun t ht => ?_⟩
  · rintro x ⟨s, -, rfl⟩
    exact ⟨s, (powerGenerator_outputAt s).symm⟩
  have hbin : ∀ x, residueOneAxis.score x 0 = 0 ∨ residueOneAxis.score x 0 = 1 := fun x => by
    simp only [residueOneAxis]; split_ifs <;> simp
  have hdef : runDefault residueOneAxis (powerGenerator.outputAt id) t 0 =
      (((t + 1) / 2 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) := by
    rw [runDefault_eq]
    simp only [powerGenerator_outputAt]
    rw [sum_residueOne_pow]
    push_cast
    ring
  have hlo : 3 * ((t + 1) / 2) ≥ t + 1 := by omega
  have hhi : 2 * ((t + 1) / 2) ≤ t + 1 := by omega
  have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  set μ := runDefault residueOneAxis (powerGenerator.outputAt id) t 0 with hμ
  have hμlo : 1 / 3 ≤ μ := by
    rw [hdef, le_div_iff₀ hpos]
    have : ((t + 1 : ℕ) : ℝ) ≤ 3 * (((t + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hlo
    linarith
  have hμhi : μ ≤ 1 / 2 := by
    rw [hdef, div_le_iff₀ hpos]
    have : 2 * (((t + 1) / 2 : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hhi
    linarith
  rw [runDeviance_binary hbin, ← hμ]
  nlinarith [mul_nonneg (sub_nonneg.2 hμlo) (by linarith : (0 : ℝ) ≤ 2 / 3 - μ)]

/-! ### Homogenization without mode collapse -/

/-- **A generator that names `t` at step `t`** of the listing `0, 1, 2, …`. On other inputs it
falls back on a number larger than every shown string. -/
def nextGenerator : Generator ℕ where
  out l := if l.length ∈ l then l.sum + 1 else l.length
  out_notMem l h := by
    split_ifs at h with h1
    · have := le_sum_of_mem' h
      omega
    · exact h1 h

/-- On the listing `0, 1, 2, …`, `nextGenerator` names `t` at step `t`. -/
theorem nextGenerator_outputAt (t : ℕ) : nextGenerator.outputAt id t = t := by
  have hnot : t ∉ prefixList id t := fun h => by
    have := mem_prefixList_id.1 h
    omega
  simp only [Generator.outputAt, nextGenerator, length_prefixList_id, hnot, ite_false]

/-- `nextGenerator` names every positive natural. -/
theorem outputSet_nextGenerator : outputSet nextGenerator id = {x | 1 ≤ x} := by
  ext x
  simp only [outputSet, nextGenerator_outputAt, Set.mem_ofPred_eq]
  exact ⟨fun ⟨t, ht, hx⟩ => hx ▸ ht, fun hx => ⟨x, hx, rfl⟩⟩

open Classical in
/-- **`nextGenerator` has breadth `1`** on the target `ℕ`. -/
theorem upperDensity_nextGenerator :
    upperDensity id (outputSet nextGenerator id) Set.univ = 1 := by
  have hcount : ∀ m, densityCount id (outputSet nextGenerator id) Set.univ m = m - 1 := by
    intro m
    rw [densityCount_univ, outputSet_nextGenerator, ← Nat.card_Ico 1 m]
    congr 1
    ext x
    simp only [mem_filter, mem_range, Set.mem_ofPred_eq, mem_Ico]
    omega
  have hlim : Tendsto (densityRatio id (outputSet nextGenerator id) Set.univ) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => 1 - 1 / (m : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [densityRatio, hcount, Nat.cast_sub hm, Nat.cast_one]
    field_simp
  exact hlim.limsup_eq

open Classical in
/-- **The content axis "is a power of two".** -/
noncomputable def powerAxis : BehaviorCharacterization ℕ 1 where
  score x _ := if x ∈ powersOfTwo then 1 else 0
  score_mem x _ := by split_ifs <;> simp

/-- Among `1, …, m` at most `log₂ (m + 1) + 1` are powers of two. -/
theorem sum_powerAxis_le (m : ℕ) :
    ∑ i ∈ range m, powerAxis.score (i + 1) 0 ≤ (Nat.log 2 (m + 1) : ℝ) + 1 := by
  classical
  have hsum : ∑ i ∈ range m, powerAxis.score (i + 1) 0 =
      ((range m).filter fun i => i + 1 ∈ powersOfTwo).card := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [powerAxis]
    split_ifs <;> simp
  have hinj : ((range m).filter fun i => i + 1 ∈ powersOfTwo).card ≤
      ((range (m + 1)).filter (· ∈ powersOfTwo)).card := by
    refine card_le_card_of_injOn (· + 1) (fun i hi => ?_) (fun a _ b _ h => by simpa using h)
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi ⊢
    exact ⟨by omega, hi.2⟩
  rw [hsum]
  exact_mod_cast hinj.trans (card_powers_lt (m + 1))

/-- **Homogenization without mode collapse.** On the target `ℕ`, listed in order,
`nextGenerator` is correct at every step and has breadth `1`. Yet its run's expected deviance on
the content axis "is a power of two" tends to `0`: the generator is as broad as possible, and it
inherits the homogeneity of `ℕ` on this axis. -/
theorem homogenization_without_collapse :
    (∀ t, Correct Set.univ id nextGenerator t) ∧
      upperDensity id (outputSet nextGenerator id) Set.univ = 1 ∧
      Tendsto (fun t => runDeviance powerAxis (nextGenerator.outputAt id) t) atTop (𝓝 0) := by
  refine ⟨correct_univ _, upperDensity_nextGenerator, ?_⟩
  have hbin : ∀ x, powerAxis.score x 0 = 0 ∨ powerAxis.score x 0 = 1 := fun x => by
    simp only [powerAxis]; split_ifs <;> simp
  refine tendsto_runDeviance_of_runDefault hbin (tendsto_zero_of_eventually_le
    (fun t => (defaultBehavior_mem_Icc _ _ 0).1) fun ε hε => ?_)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_log_div_le hε)] with t ht
  have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hlog := Nat.log_mono_right (b := 2) (by omega : t + 1 + 1 ≤ 8 * (t + 1) + 4)
  have hnum : ∑ i ∈ range (t + 1), powerAxis.score (i + 1) 0 ≤
      (Nat.log 2 (8 * (t + 1) + 4) : ℝ) + 1 := by
    have : (Nat.log 2 (t + 1 + 1) : ℝ) ≤ Nat.log 2 (8 * (t + 1) + 4) := by exact_mod_cast hlog
    linarith [sum_powerAxis_le (t + 1)]
  rw [runDefault_eq]
  simp only [nextGenerator_outputAt]
  have hcast : ((t : ℝ) + 1) = ((t + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact (div_le_div_of_nonneg_right hnum hpos.le).trans ht

end LeanInterp.Bridges.ConsistencyHomogenization
