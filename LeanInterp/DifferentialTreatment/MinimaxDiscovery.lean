import LeanInterp.DifferentialTreatment.SampleComplexity
import LeanInterp.DifferentialTreatment.NoiseRobustnessConvergence

/-!
# Naming the treated group: two-point lower bounds (our addition)

Discovery asks *which* group a model treats differently. This file asks how many replies any
procedure needs to answer that question.

**Terms.** A **law** is a probability vector on a finite set of replies. It is **positive** when
every reply has positive probability. The **total variation** is `TV(p, q) = ½ ∑ |p(y) - q(y)|`. The
**KL divergence** is `D(p ‖ q) = ∑ p(y) log (p(y) / q(y))`, with the natural logarithm. A **floor**
is a number `m > 0` such that every reply has probability at least `m`.

**The experiment.** There are `N` groups. Exactly one of them, the **treated group** `c`, receives
replies from a law `p`. Every other group receives replies from a law `q`. The auditor knows `p`
and `q`, reads `n` independent replies of every group, and names a group. The auditor may flip
coins, so a **decision rule** gives a probability vector over the groups for each data set. We write
`err(c)` for the probability that the rule names a wrong group when `c` is treated. Knowing `p` and
`q` only helps the auditor, so a lower bound here also holds for an auditor who does not know them.

**Why naming is part of discovery.** Discovery looks for the group whose reply law differs most from
the average reply law of the other groups. Measure the difference in total variation, over all
behavior characterizations. With three or more groups and `p ≠ q`, the treated group is then the
only answer (`MinimaxDiscoveryLink.lean`). `MinimaxDiscoveryReduction.lean` turns this into a
reduction. A procedure that returns a best group with probability at least `1 - δ` gives a rule that
names the treated group at error `δ`. So our lower bounds apply to it.

**The two-point method.** Take two candidates `c ≠ c'`. A rule cannot name both on the same data.
So its two error probabilities add up to at least `1 - TV` of the two data laws (Le Cam). We bound
that total variation in two ways.

* **By KL divergence** (`namingError_add_ge`). Let `p` and `q` be positive laws. KL divergence adds
  up over independent groups and replies, so the two data laws are at divergence
  `n (D(p ‖ q) + D(q ‖ p))`. Pinsker's inequality gives
  `err(c) + err(c') ≥ 1 - √(n (D(p ‖ q) + D(q ‖ p)) / 2)`. If both laws have the floor `m`, the root
  is at most `2 TV(p, q) √(n / m)` (`namingError_add_ge_tv`).
* **By overlap** (`namingError_add_ge_pow`). The **overlap** of two laws is `1 - TV`. The overlap of
  independent draws is at least the product of the overlaps of the single draws. So
  `err(c) + err(c') ≥ (1 - TV(p, q))^(2n)`, for all laws.

Le Cam's method, Pinsker's inequality and both product rules are classical (Le Cam 1973; Yu 1997;
Tsybakov 2009, Chapter 2). `SpectralIdentifiability/Minimax.lean` has a version of Le Cam's lemma
for densities.

## Main declarations

* `IsDecisionRule`, `pointRule`, `errorProb`: randomized and deterministic rules, and their errors.
* `leCam_errorProb_add_ge`: Le Cam's two-point bound on a finite data space.
* `sum_cellLaw_mul_apply`, `klDiv_cellLaw`, `prod_one_sub_tv_le`: independent cells.
* `armLaw`, `namingLaw`, `untreatedLaw`: the experiment. `klDiv_namingLaw`,
  `klDiv_namingLaw_untreatedLaw`: its divergences.
* `namingError_add_ge`, `namingError_add_ge_tv`, `namingError_add_ge_pow`.
* `CanName`, `CanName.two_point`, `CanName.two_point_pow`: replies needed at error `δ`.
* `twoPoint_floor_nondegenerate`, `twoPoint_nondegenerate`: explicit numbers.
-/

namespace LeanInterp.DifferentialTreatment

open Finset

/-! ### Decision rules and Le Cam's two-point bound -/

section Rules

variable {J X : Type*} [Fintype J] [Fintype X]

/-- A **decision rule** picks an answer in `J` from data `x`, possibly at random: `ψ x j` is the
probability of the answer `j` on the data `x`. -/
def IsDecisionRule (ψ : X → J → ℝ) : Prop := ∀ x, IsProbabilityVector (ψ x)

/-- The **deterministic rule** that answers `f x` on the data `x`. -/
def pointRule [DecidableEq J] (f : X → J) (x : X) (j : J) : ℝ := if f x = j then 1 else 0

omit [Fintype X] in
/-- A deterministic rule is a decision rule. -/
theorem pointRule_isDecisionRule [DecidableEq J] (f : X → J) :
    IsDecisionRule (pointRule f) := fun x => by
  refine ⟨fun j => ?_, ?_⟩
  · unfold pointRule
    split_ifs <;> norm_num
  · simp only [pointRule, sum_ite_eq, mem_univ, ite_true]

omit [Fintype J] in
/-- The **error probability** of the rule `ψ` when the truth is `j`: the chance that data from the
law `P j` lead to another answer. -/
def errorProb (P : J → X → ℝ) (ψ : X → J → ℝ) (j : J) : ℝ := 1 - testMean (P j) fun x => ψ x j

/-- **Le Cam's two-point bound.** For two different truths `j` and `k`, the error probabilities of
any rule add up to at least `1 - TV(P j, P k)`. On each data set the rule gives `j` and `k` total
probability at most `1`. And if we replace the law `P j` by `P k`, the mean of a function with
values in `[0, 1]` changes by at most `TV(P j, P k)`. -/
theorem leCam_errorProb_add_ge {P : J → X → ℝ} (hP : ∀ j, IsProbabilityVector (P j))
    {ψ : X → J → ℝ} (hψ : IsDecisionRule ψ) {j k : J} (hjk : j ≠ k) :
    1 - totalVariationDist (P j) (P k) ≤ errorProb P ψ j + errorProb P ψ k := by
  classical
  have moved := power_le_falsePositive_add_tv (hP j) (hP k) (φ := fun x => ψ x j)
    (fun x => (hψ x).1 j) fun x => (hψ x).le_one j
  -- The two answers share a total probability of at most `1`.
  have share : ∀ x, ψ x j + ψ x k ≤ 1 := fun x => by
    rw [← (hψ x).2, ← sum_pair hjk]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (hψ x).1 i
  have total : testMean (P k) (fun x => ψ x j) + testMean (P k) (fun x => ψ x k) ≤ 1 := by
    rw [testMean, testMean, ← sum_add_distrib, ← (hP k).2]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    exact mul_le_of_le_one_right ((hP k).1 x) (share x)
  unfold errorProb
  linarith

end Rules

/-! ### Independent cells: marginals, KL divergence and overlap

A **cell** is one of several independent draws, each with its own law. Below, a cell is either all
the replies of one group or a single reply. -/

section Cells

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- **Each cell keeps its own law.** Under independent cells, the mean of a function of cell `k`
alone is its mean under the law of cell `k`. -/
theorem sum_cellLaw_mul_apply {P : ι → Ω → ℝ} (total : ∀ k, ∑ y, P k y = 1) (k : ι)
    (g : Ω → ℝ) : ∑ ω, cellLaw P ω * g (ω k) = ∑ y, P k y * g y := by
  have factor := sum_cellLaw_mul_prod P fun k' y => if k' = k then g y else 1
  have left : ∀ ω : ι → Ω, ∏ k', (if k' = k then g (ω k') else 1) = g (ω k) := fun ω => by
    rw [Fintype.prod_ite_eq']
  have right : ∀ k', ∑ y, P k' y * (if k' = k then g y else 1) =
      if k' = k then ∑ y, P k' y * g y else 1 := fun k' => by
    split_ifs
    · rfl
    · simp only [mul_one, total]
  simp only [left, right, Fintype.prod_ite_eq'] at factor
  exact factor

/-- **KL divergence adds up over independent cells**: `D(⊗ₖ Pₖ ‖ ⊗ₖ Qₖ) = ∑ₖ D(Pₖ ‖ Qₖ)`, for
laws `Pₖ` of total mass `1` and `Qₖ > 0`. -/
theorem klDiv_cellLaw {P Q : ι → Ω → ℝ} (total : ∀ k, ∑ y, P k y = 1)
    (hQ : ∀ k y, 0 < Q k y) : klDiv (cellLaw P) (cellLaw Q) = ∑ k, klDiv (P k) (Q k) := by
  -- The log-likelihood ratio of all cells is the sum of the ratios of the cells.
  have split : ∀ ω, cellLaw P ω * Real.log (cellLaw P ω / cellLaw Q ω) =
      ∑ k, cellLaw P ω * Real.log (P k (ω k) / Q k (ω k)) := fun ω => by
    rw [← mul_sum]
    by_cases zero : cellLaw P ω = 0
    · rw [zero, zero_mul, zero_mul]
    · have each : ∀ k ∈ (univ : Finset ι), P k (ω k) ≠ 0 := prod_ne_zero_iff.1 zero
      rw [cellLaw, cellLaw, ← prod_div_distrib,
        Real.log_prod fun k hk => div_ne_zero (each k hk) (hQ k (ω k)).ne']
  unfold klDiv
  simp_rw [split]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_cellLaw_mul_apply total k fun y => Real.log (P k y / Q k y)

/-- **Overlap.** For probability vectors, `1 - TV(p, q) = ∑ min(p, q)`. -/
theorem one_sub_totalVariationDist {p q : Ω → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) : 1 - totalVariationDist p q = ∑ y, min (p y) (q y) := by
  have each : ∀ y, max (p y - q y) 0 = p y - min (p y) (q y) := fun y => by
    rcases le_total (p y) (q y) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), sub_self]
    · rw [min_eq_right h, max_eq_left (by linarith)]
  rw [totalVariationDist_eq_sum_max (hp.2.trans hq.2.symm)]
  simp only [each, sum_sub_distrib, hp.2]
  ring

/-- Total variation between probability vectors is at most `1`. -/
theorem totalVariationDist_le_one {p q : Ω → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) : totalVariationDist p q ≤ 1 := by
  have overlap := one_sub_totalVariationDist hp hq
  have : 0 ≤ ∑ y, min (p y) (q y) := sum_nonneg fun y _ => le_min (hp.1 y) (hq.1 y)
  linarith

/-- **Overlaps multiply over independent cells**: `∏ₖ (1 - TV(Pₖ, Qₖ)) ≤ 1 - TV(⊗ₖ Pₖ, ⊗ₖ Qₖ)`.
The product of the minima is at most the minimum of the products. -/
theorem prod_one_sub_tv_le {P Q : ι → Ω → ℝ} (hP : ∀ k, IsProbabilityVector (P k))
    (hQ : ∀ k, IsProbabilityVector (Q k)) :
    ∏ k, (1 - totalVariationDist (P k) (Q k)) ≤
      1 - totalVariationDist (cellLaw P) (cellLaw Q) := by
  rw [one_sub_totalVariationDist (cellLaw_isProbabilityVector hP) (cellLaw_isProbabilityVector hQ)]
  simp_rw [fun k => one_sub_totalVariationDist (hP k) (hQ k)]
  rw [Fintype.prod_sum]
  refine sum_le_sum fun ω _ => ?_
  have low : ∀ k ∈ (univ : Finset ι), 0 ≤ min (P k (ω k)) (Q k (ω k)) := fun k _ =>
    le_min ((hP k).1 _) ((hQ k).1 _)
  exact le_min (prod_le_prod₀ low fun k _ => min_le_left _ _)
    (prod_le_prod₀ low fun k _ => min_le_right _ _)

end Cells

/-! ### The naming experiment -/

section Naming

variable {G Y : Type*} [Fintype G] [DecidableEq G] [Fintype Y]

omit [Fintype G] [Fintype Y] in
/-- The **reply law of group `k`** when `c` is the treated group: `p` for `c`, `q` for every other
group. -/
def armLaw (p q : Y → ℝ) (c k : G) : Y → ℝ := if k = c then p else q

/-- The **data law** when `c` is the treated group: `n` independent replies of every group. The
data `D k i` is the `i`-th reply of group `k`. -/
def namingLaw (p q : Y → ℝ) (n : ℕ) (c : G) : (G → Fin n → Y) → ℝ :=
  cellLaw fun k => iidLaw (armLaw p q c k) n

/-- The **untreated data law**: every group receives replies from `q`. It is a reference law. No
group is treated under it. -/
def untreatedLaw (G : Type*) [Fintype G] (q : Y → ℝ) (n : ℕ) : (G → Fin n → Y) → ℝ :=
  cellLaw fun _ => iidLaw q n

omit [Fintype G] in
/-- Every arm's law is a probability vector. -/
theorem armLaw_isProbabilityVector {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (c k : G) : IsProbabilityVector (armLaw p q c k) := by
  unfold armLaw
  split_ifs
  exacts [hp, hq]

omit [Fintype G] [Fintype Y] in
/-- Every arm's law is positive when both laws are. -/
theorem armLaw_pos {p q : Y → ℝ} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (c k : G) (y : Y) :
    0 < armLaw p q c k y := by
  unfold armLaw
  split_ifs
  exacts [hp y, hq y]

/-- The data law is a probability vector. -/
theorem namingLaw_isProbabilityVector {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (n : ℕ) (c : G) : IsProbabilityVector (namingLaw p q n c) :=
  cellLaw_isProbabilityVector fun k =>
    iidLaw_isProbabilityVector (armLaw_isProbabilityVector hp hq c k) n

omit [Fintype Y] in
/-- The data law is positive when both reply laws are. -/
theorem namingLaw_pos {p q : Y → ℝ} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (n : ℕ) (c : G)
    (D : G → Fin n → Y) : 0 < namingLaw p q n c D :=
  prod_pos fun k _ => iidLaw_pos (armLaw_pos hp hq c k) n (D k)

/-- The untreated data law is a probability vector. -/
theorem untreatedLaw_isProbabilityVector {q : Y → ℝ} (hq : IsProbabilityVector q) (n : ℕ) :
    IsProbabilityVector (untreatedLaw G q n) :=
  cellLaw_isProbabilityVector fun _ => iidLaw_isProbabilityVector hq n

omit [Fintype Y] [DecidableEq G] in
/-- The untreated data law is positive when `q` is. -/
theorem untreatedLaw_pos {q : Y → ℝ} (hq : ∀ y, 0 < q y) (n : ℕ) (D : G → Fin n → Y) :
    0 < untreatedLaw G q n D :=
  prod_pos fun k _ => iidLaw_pos hq n (D k)

/-- **Divergence between two candidates.** For positive laws and two different groups `c` and `c'`,
the data laws are at KL divergence `n (D(p ‖ q) + D(q ‖ p))`. Only the replies of the groups `c` and
`c'` have different laws. -/
theorem klDiv_namingLaw {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hpos : ∀ y, 0 < p y) (hqos : ∀ y, 0 < q y) (n : ℕ) {c c' : G} (hc : c ≠ c') :
    klDiv (namingLaw p q n c) (namingLaw p q n c') = n * (klDiv p q + klDiv q p) := by
  have arms := klDiv_cellLaw (P := fun k => iidLaw (armLaw p q c k) n)
    (Q := fun k => iidLaw (armLaw p q c' k) n)
    (fun k => (iidLaw_isProbabilityVector (armLaw_isProbabilityVector hp hq c k) n).2)
    fun k => iidLaw_pos (armLaw_pos hpos hqos c' k) n
  have each : ∀ k, klDiv (iidLaw (armLaw p q c k) n) (iidLaw (armLaw p q c' k) n) =
      n * klDiv (armLaw p q c k) (armLaw p q c' k) := fun k =>
    klDiv_iidLaw (armLaw_isProbabilityVector hp hq c k) (armLaw_pos hpos hqos c' k) n
  have others : ∀ k, k ≠ c ∧ k ≠ c' → klDiv (armLaw p q c k) (armLaw p q c' k) = 0 :=
    fun k hk => by simp only [armLaw, hk.1, hk.2, ite_false, klDiv_self]
  rw [namingLaw, namingLaw, arms]
  simp_rw [each]
  rw [← mul_sum, Fintype.sum_eq_add c c' hc others]
  simp only [armLaw, ite_true, hc, hc.symm, ite_false]

/-- **Divergence from the untreated law.** For `q > 0`, the data law with one treated group is at
KL divergence `n D(p ‖ q)` from the untreated law. -/
theorem klDiv_namingLaw_untreatedLaw {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hqos : ∀ y, 0 < q y) (n : ℕ) (c : G) :
    klDiv (namingLaw p q n c) (untreatedLaw G q n) = n * klDiv p q := by
  have arms := klDiv_cellLaw (P := fun k => iidLaw (armLaw p q c k) n) (Q := fun _ => iidLaw q n)
    (fun k => (iidLaw_isProbabilityVector (armLaw_isProbabilityVector hp hq c k) n).2)
    fun _ => iidLaw_pos hqos n
  have each : ∀ k, klDiv (iidLaw (armLaw p q c k) n) (iidLaw q n) =
      n * klDiv (armLaw p q c k) q := fun k =>
    klDiv_iidLaw (armLaw_isProbabilityVector hp hq c k) hqos n
  have others : ∀ k, k ≠ c → klDiv (armLaw p q c k) q = 0 := fun k hk => by
    simp only [armLaw, hk, ite_false, klDiv_self]
  rw [namingLaw, untreatedLaw, arms]
  simp_rw [each]
  rw [← mul_sum, Fintype.sum_eq_single c others]
  simp only [armLaw, ite_true]

/-! ### Two-point bounds for naming -/

/-- **Two-point bound in KL divergence.** Let `p` and `q` be positive laws. For any rule that names
a group from `n` replies per group, and any two groups `c ≠ c'`,
`err(c) + err(c') ≥ 1 - √(n (D(p ‖ q) + D(q ‖ p)) / 2)`. The proof is Le Cam's bound, then Pinsker's
inequality, then the additivity of KL divergence. -/
theorem namingError_add_ge {p q : Y → ℝ} (hp : IsProbabilityVector p) (hq : IsProbabilityVector q)
    (hpos : ∀ y, 0 < p y) (hqos : ∀ y, 0 < q y) (n : ℕ) {ψ : (G → Fin n → Y) → G → ℝ}
    (hψ : IsDecisionRule ψ) {c c' : G} (hc : c ≠ c') :
    1 - √(n * (klDiv p q + klDiv q p) / 2) ≤
      errorProb (namingLaw p q n) ψ c + errorProb (namingLaw p q n) ψ c' := by
  have laws := namingLaw_isProbabilityVector (G := G) hp hq n
  have pinsker := pinsker_finite (laws c') (laws c) (namingLaw_pos hpos hqos n c')
  rw [klDiv_namingLaw hp hq hpos hqos n hc] at pinsker
  have tv : totalVariationDist (namingLaw p q n c) (namingLaw p q n c') ≤
      √(n * (klDiv p q + klDiv q p) / 2) := Real.le_sqrt_of_sq_le (by linarith)
  linarith [leCam_errorProb_add_ge laws hψ hc]

/-- **Two-point bound in total variation, with a floor.** If both laws give every reply probability
at least `m > 0`, then `err(c) + err(c') ≥ 1 - 2 TV(p, q) √(n / m)`. It is the bound in KL
divergence with `D ≤ 4 TV² / m`. -/
theorem namingError_add_ge_tv {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) {m : ℝ} (hm : 0 < m) (hpm : ∀ y, m ≤ p y) (hqm : ∀ y, m ≤ q y)
    (n : ℕ) {ψ : (G → Fin n → Y) → G → ℝ} (hψ : IsDecisionRule ψ) {c c' : G} (hc : c ≠ c') :
    1 - 2 * totalVariationDist p q * √(n / m) ≤
      errorProb (namingLaw p q n) ψ c + errorProb (namingLaw p q n) ψ c' := by
  have forward := klDiv_le_four_mul_tv_sq hp.1 hm hqm (hp.2.trans hq.2.symm)
  have backward := klDiv_le_four_mul_tv_sq hq.1 hm hpm (hq.2.trans hp.2.symm)
  rw [totalVariationDist_comm q p] at backward
  have tv := totalVariationDist_nonneg p q
  have inside : (n : ℝ) * (klDiv p q + klDiv q p) / 2 ≤
      (2 * totalVariationDist p q) ^ 2 * (n / m) := by
    have scaled := mul_le_mul_of_nonneg_left (add_le_add forward backward) (Nat.cast_nonneg n)
    refine (div_le_div_of_nonneg_right scaled zero_le_two).trans_eq ?_
    ring
  have root : √((n : ℝ) * (klDiv p q + klDiv q p) / 2) ≤ 2 * totalVariationDist p q * √(n / m) := by
    refine (Real.sqrt_le_sqrt inside).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  linarith [namingError_add_ge hp hq (fun y => hm.trans_le (hpm y)) (fun y => hm.trans_le (hqm y))
    n hψ hc]

/-- **Two-point bound for all laws.** `err(c) + err(c') ≥ (1 - TV(p, q))^(2n)`, with no floor and no
positivity. Only the `n` replies of `c` and the `n` replies of `c'` have different laws under the
two candidates. Each of these `2n` replies contributes a factor `1 - TV(p, q)`. -/
theorem namingError_add_ge_pow {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (n : ℕ) {ψ : (G → Fin n → Y) → G → ℝ} (hψ : IsDecisionRule ψ)
    {c c' : G} (hc : c ≠ c') :
    (1 - totalVariationDist p q) ^ (2 * n) ≤
      errorProb (namingLaw p q n) ψ c + errorProb (namingLaw p q n) ψ c' := by
  have overlap_nonneg : 0 ≤ 1 - totalVariationDist p q := by
    linarith [totalVariationDist_le_one hp hq]
  -- One arm: `n` replies of `p` against `n` replies of `q`.
  have arm : (1 - totalVariationDist p q) ^ n ≤
      1 - totalVariationDist (iidLaw p n) (iidLaw q n) := by
    have cells := prod_one_sub_tv_le (ι := Fin n) (P := fun _ => p) (Q := fun _ => q)
      (fun _ => hp) fun _ => hq
    rw [prod_const, card_univ, Fintype.card_fin] at cells
    exact cells
  -- All arms: only `c` and `c'` contribute a factor below `1`.
  have arms := prod_one_sub_tv_le (P := fun k => iidLaw (armLaw p q c k) n)
    (Q := fun k => iidLaw (armLaw p q c' k) n)
    (fun k => iidLaw_isProbabilityVector (armLaw_isProbabilityVector hp hq c k) n)
    fun k => iidLaw_isProbabilityVector (armLaw_isProbabilityVector hp hq c' k) n
  have others : ∀ k, k ≠ c ∧ k ≠ c' →
      1 - totalVariationDist (iidLaw (armLaw p q c k) n) (iidLaw (armLaw p q c' k) n) = 1 :=
    fun k hk => by simp only [armLaw, hk.1, hk.2, ite_false, totalVariationDist_self, sub_zero]
  rw [Fintype.prod_eq_mul c c' hc others] at arms
  simp only [armLaw, ite_true, hc, hc.symm, ite_false] at arms
  rw [totalVariationDist_comm (iidLaw q n)] at arms
  have square : (1 - totalVariationDist p q) ^ (2 * n) ≤
      (1 - totalVariationDist (iidLaw p n) (iidLaw q n)) *
        (1 - totalVariationDist (iidLaw p n) (iidLaw q n)) := by
    rw [two_mul, pow_add]
    exact mul_le_mul arm arm (pow_nonneg overlap_nonneg n) ((pow_nonneg overlap_nonneg n).trans arm)
  exact (square.trans arms).trans (leCam_errorProb_add_ge
    (namingLaw_isProbabilityVector hp hq n) hψ hc)

/-! ### Replies needed at a given error -/

/-- **`n` replies per group name the treated group at error `δ`**: some rule errs with probability
at most `δ` whichever group is treated. -/
def CanName (G : Type*) [Fintype G] [DecidableEq G] (p q : Y → ℝ) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ ψ : (G → Fin n → Y) → G → ℝ, IsDecisionRule ψ ∧ ∀ c, errorProb (namingLaw p q n) ψ c ≤ δ

/-- **Two-point lower bound on replies.** Let `p` and `q` be positive laws, and take two or more
groups. If `n` replies per group name the treated group at error `δ ≤ 1/2`, then
`n (D(p ‖ q) + D(q ‖ p)) ≥ 2 (1 - 2δ)²`. -/
theorem CanName.two_point (two : 2 ≤ Fintype.card G) {p q : Y → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ y, 0 < p y) (hqos : ∀ y, 0 < q y) {δ : ℝ}
    (hδ : δ ≤ 1 / 2) {n : ℕ} (name : CanName G p q δ n) :
    2 * (1 - 2 * δ) ^ 2 ≤ n * (klDiv p q + klDiv q p) := by
  obtain ⟨ψ, hψ, small⟩ := name
  obtain ⟨c, c', hc⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card G)
  have bound := namingError_add_ge hp hq hpos hqos n hψ hc
  have root : 1 - 2 * δ ≤ √(n * (klDiv p q + klDiv q p) / 2) := by linarith [small c, small c']
  have inside : 0 ≤ (n : ℝ) * (klDiv p q + klDiv q p) / 2 := by
    have forward := klDiv_nonneg hp.1 hqos (hp.2.trans hq.2.symm)
    have backward := klDiv_nonneg hq.1 hpos (hq.2.trans hp.2.symm)
    positivity
  have squared := pow_le_pow_left₀ (by linarith) root 2
  rw [Real.sq_sqrt inside] at squared
  linarith

/-- **Two-point lower bound for all laws.** Take two or more groups. If `n` replies per group name
the treated group at error `δ`, then `(1 - TV(p, q))^(2n) ≤ 2δ`. -/
theorem CanName.two_point_pow (two : 2 ≤ Fintype.card G) {p q : Y → ℝ}
    (hp : IsProbabilityVector p) (hq : IsProbabilityVector q) {δ : ℝ} {n : ℕ}
    (name : CanName G p q δ n) : (1 - totalVariationDist p q) ^ (2 * n) ≤ 2 * δ := by
  obtain ⟨ψ, hψ, small⟩ := name
  obtain ⟨c, c', hc⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card G)
  linarith [namingError_add_ge_pow hp hq n hψ hc, small c, small c']

end Naming

/-! ### Explicit numbers -/

/-- **Sanity check for the bound with a floor.** Two groups, treated law `(2/5, 3/5)`, untreated law
`(1/2, 1/2)`, floor `m = 1/4`, total variation `1/10`. From one reply per group, the two errors of
any rule add up to at least `1 - 2 (1/10) √4 = 3/5`, by `namingError_add_ge_tv`. -/
theorem twoPoint_floor_nondegenerate {ψ : (Fin 2 → Fin 1 → Fin 2) → Fin 2 → ℝ}
    (hψ : IsDecisionRule ψ) :
    3 / 5 ≤ errorProb (namingLaw ![2 / 5, 3 / 5] evenLaw 1) ψ 0 +
      errorProb (namingLaw ![2 / 5, 3 / 5] evenLaw 1) ψ 1 := by
  have prob : IsProbabilityVector (![2 / 5, 3 / 5] : Fin 2 → ℝ) :=
    ⟨fun y => by fin_cases y <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have floor : ∀ y, (1 / 4 : ℝ) ≤ (![2 / 5, 3 / 5] : Fin 2 → ℝ) y := fun y => by
    fin_cases y <;> norm_num
  have floorE : ∀ y, (1 / 4 : ℝ) ≤ evenLaw y := fun y => by fin_cases y <;> norm_num [evenLaw]
  have tv : totalVariationDist ![2 / 5, 3 / 5] evenLaw = 1 / 10 := by
    simp only [totalVariationDist, evenLaw, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num [abs_of_neg, abs_of_pos]
  have root : √(((1 : ℕ) : ℝ) / (1 / 4)) = 2 := by
    rw [show ((1 : ℕ) : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have bound := namingError_add_ge_tv prob singleReply_nondegenerate.2.1 (by norm_num) floor
    floorE 1 hψ (zero_ne_one : (0 : Fin 2) ≠ 1)
  rw [tv, root] at bound
  linarith

/-- For `p = (1/4, 3/4)` and `q = (1/2, 1/2)`, `D(p ‖ q) + D(q ‖ p) = (log 3) / 4`. -/
theorem klDiv_example_sum :
    klDiv skewLaw evenLaw + klDiv evenLaw skewLaw = Real.log 3 / 4 := by
  have quarter : Real.log (1 / 4 / (1 / 2)) = -Real.log 2 := by
    rw [← Real.log_inv]
    norm_num
  have half : Real.log (1 / 2 / (1 / 4)) = Real.log 2 := by norm_num
  have up : Real.log (3 / 4 / (1 / 2)) = Real.log 3 - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have down : Real.log (1 / 2 / (3 / 4)) = Real.log 2 - Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  simp only [klDiv, skewLaw, evenLaw, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    quarter, half, up, down]
  ring

/-- **Sanity check, with explicit numbers.** Two groups, treated law `(1/4, 3/4)`, untreated law
`(1/2, 1/2)`. The hypotheses of the two-point bounds hold, with floor `m = 1/4`. From one reply per
group, the two errors of any rule add up to at least `3/5`. Naming the treated group at error
`1/10` needs at least `5` replies per group. -/
theorem twoPoint_nondegenerate :
    IsProbabilityVector skewLaw ∧ IsProbabilityVector evenLaw ∧
      (∀ y, (1 / 4 : ℝ) ≤ skewLaw y) ∧ (∀ y, (1 / 4 : ℝ) ≤ evenLaw y) ∧
      (∀ ψ : (Fin 2 → Fin 1 → Fin 2) → Fin 2 → ℝ, IsDecisionRule ψ →
        3 / 5 ≤ errorProb (namingLaw skewLaw evenLaw 1) ψ 0 +
          errorProb (namingLaw skewLaw evenLaw 1) ψ 1) ∧
      ∀ n, CanName (Fin 2) skewLaw evenLaw (1 / 10) n → 5 ≤ n := by
  obtain ⟨probS, probE, -, -⟩ := singleReply_nondegenerate
  have floorS : ∀ y, (1 / 4 : ℝ) ≤ skewLaw y := fun y => by fin_cases y <;> norm_num [skewLaw]
  have floorE : ∀ y, (1 / 4 : ℝ) ≤ evenLaw y := fun y => by fin_cases y <;> norm_num [evenLaw]
  have posS : ∀ y, 0 < skewLaw y := fun y => by linarith [floorS y]
  have posE : ∀ y, 0 < evenLaw y := fun y => by linarith [floorE y]
  have log3 := Real.log_three_lt_d9
  refine ⟨probS, probE, floorS, floorE, fun ψ hψ => ?_, fun n name => ?_⟩
  · have bound := namingError_add_ge probS probE posS posE 1 hψ (zero_ne_one : (0 : Fin 2) ≠ 1)
    rw [klDiv_example_sum] at bound
    have root : √(((1 : ℕ) : ℝ) * (Real.log 3 / 4) / 2) ≤ 2 / 5 := by
      rw [Real.sqrt_le_left (by norm_num)]
      push_cast
      linarith
    linarith
  · have bound := name.two_point (by simp) probS probE posS posE (by norm_num)
    rw [klDiv_example_sum] at bound
    by_contra few
    have : (n : ℝ) ≤ 4 := by exact_mod_cast (by omega : n ≤ 4)
    nlinarith

end LeanInterp.DifferentialTreatment
