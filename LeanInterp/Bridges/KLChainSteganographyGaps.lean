import LeanInterp.Bridges.KLChainSteganography
import LeanInterp.DifferentialTreatment.Hoeffding

/-!
# Bridge: gaps as signal (steganography, result T6, finite core)

An absence can be evidence. A disappeared body, an erased name or a missing type of record leaves
a gap. A gap registers only against an **expected law**: a law of what should be there. Here the
records take values in a finite set of cells, the expected law is `p`, and an **erasure** of cell
`j` removes it: the erased law `p_e` gives `j` no mass and rescales the rest (`erasedLaw`).

* **Keyed erasure** (`testMean_absentTest`, `absentTest_erased`, `keyedAbsence_level`). A reader
  who knows which cell to look at uses the test "cell `j` never appears". Under the expected law it
  fires with chance `(1 - q)^n`, where `q = p(j)`; under the erasure it always fires. So
  `n ≥ log(1/α) / q` records give false alarm at most `α` with power `1`.
* **Asymmetry** (`klDiv_erased`, `klDiv_erased_iid`, `not_absCont_expected_erased`,
  `iidLaw_erased_eq_zero`). Per record `D(p_e ‖ p) = -log(1 - q)`, finite. In the other direction
  the expected law is not absolutely continuous with respect to the erasure: one sighting of cell
  `j` refutes the erasure outright.
* **Blind erasure** (`blindErasure_eq`). A reader who does not know which of `K` equally likely
  cells was erased faces the average of the `K` erased laws. Its likelihood ratio against the
  uniform law is `(E / K) (K / (K - 1))^n`, where `E` counts the empty cells. So a
  likelihood-ratio reader thresholds the number of empty cells.
* **The blind reader's false alarm** (`testMean_someAbsent_le`). Under the expected law, the chance
  that some cell is empty is at most `∑_j (1 - p(j))^n`, which is `K (1 - 1/K)^n` for the uniform
  law.

A detected gap says that something is missing, never what was taken.

## Main declarations

* `absentTest`, `absentTest_eq`, `testMean_absentTest`, `absentTest_erased`,
  `keyedAbsence_level`.
* `erasedLaw`, `sum_erasedLaw`, `absCont_erasedLaw`, `klDiv_erased`, `klDiv_erased_iid`,
  `not_absCont_expected_erased`, `iidLaw_erased_eq_zero`.
* `uniformLaw`, `emptyCount`, `blindErasure`, `blindErasure_eq`.
* `someAbsent`, `testMean_someAbsent_le`, `gaps_nondegenerate`.
-/

namespace LeanInterp.Bridges.KLChainSteganography

open Finset Real LeanInterp LeanInterp.KLChain LeanInterp.DifferentialTreatment

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ### Keyed erasure -/

/-- The **absence test** of cell `j`: it is `1` when no record falls in `j`, and `0` otherwise.
It is the product over records of the indicator "this record is not `j`". -/
def absentTest (j : Y) {n : ℕ} (ys : Fin n → Y) : ℝ := ∏ k, if ys k = j then 0 else 1

omit [Fintype Y] in
/-- The absence test is the indicator that no record falls in `j`. -/
theorem absentTest_eq (j : Y) {n : ℕ} (ys : Fin n → Y) :
    absentTest j ys = if ∀ k, ys k ≠ j then 1 else 0 := by
  unfold absentTest
  split_ifs with h
  · exact prod_eq_one fun k _ => by simp [h k]
  · simp only [not_forall, not_not] at h
    obtain ⟨k, hk⟩ := h
    exact prod_eq_zero (mem_univ k) (by simp [hk])

/-- The chance that a record avoids cell `j` is `1 - p(j)`. -/
theorem sum_mul_avoid {p : Y → ℝ} (hp : ∑ y, p y = 1) (j : Y) :
    ∑ y, p y * (if y = j then 0 else 1) = 1 - p j := by
  have split : ∀ y, p y * (if y = j then (0 : ℝ) else 1) = p y - if y = j then p y else 0 :=
    fun y => by split_ifs <;> ring
  simp only [split, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hp]

/-- **Keyed absence: the false alarm is `(1 - q)^n`.** Under the expected law, the chance that
`n` independent records all avoid cell `j` is `(1 - p(j))^n`. -/
theorem testMean_absentTest {p : Y → ℝ} (hp : ∑ y, p y = 1) (j : Y) (n : ℕ) :
    testMean (iidLaw p n) (absentTest j) = (1 - p j) ^ n := by
  unfold testMean absentTest
  rw [sum_iidLaw_mul_prod p (fun y => if y = j then 0 else 1), sum_mul_avoid hp]

/-- **Keyed absence: the power is `1`.** Under a law that gives cell `j` no mass, the absence test
always fires. -/
theorem absentTest_erased {pe : Y → ℝ} (hpe : ∑ y, pe y = 1) {j : Y} (hj : pe j = 0) (n : ℕ) :
    testMean (iidLaw pe n) (absentTest j) = 1 := by
  rw [testMean_absentTest hpe, hj, sub_zero, one_pow]

/-- **Keyed absence reaches level `α` with `log(1/α) / q` records.** If `q ≤ 1`, `α > 0` and
`log(1/α) ≤ n q`, then `(1 - q)^n ≤ α`. It uses `1 - q ≤ e^{-q}`. -/
theorem keyedAbsence_level {q α : ℝ} (hq1 : q ≤ 1) (hα : 0 < α) {n : ℕ}
    (enough : Real.log (1 / α) ≤ n * q) : (1 - q) ^ n ≤ α := by
  have step : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have power := pow_le_pow_left₀ (by linarith) step n
  rw [← Real.exp_natCast_mul] at power
  have exponent : (n : ℝ) * -q ≤ Real.log α := by
    rw [one_div, Real.log_inv] at enough
    linarith
  calc (1 - q) ^ n ≤ Real.exp (n * -q) := power
    _ ≤ Real.exp (Real.log α) := Real.exp_le_exp.2 exponent
    _ = α := Real.exp_log hα

/-! ### The erased law and the asymmetry -/

/-- The **erased law**: cell `j` gets no mass, and every other cell keeps its expected mass,
rescaled by `1 / (1 - p(j))`. It is the expected law conditioned on avoiding `j`. -/
noncomputable def erasedLaw (p : Y → ℝ) (j : Y) (y : Y) : ℝ :=
  if y = j then 0 else p y / (1 - p j)

/-- The erased law has total mass `1` when `p(j) < 1`. -/
theorem sum_erasedLaw {p : Y → ℝ} (hp : ∑ y, p y = 1) {j : Y} (hj : p j < 1) :
    ∑ y, erasedLaw p j y = 1 := by
  have split : ∀ y, erasedLaw p j y = p y * (if y = j then 0 else 1) / (1 - p j) := fun y => by
    unfold erasedLaw
    split_ifs <;> simp
  simp only [split, ← sum_div, sum_mul_avoid hp]
  exact div_self (by linarith)

omit [Fintype Y] in
/-- The erased law puts mass only where the expected law does. -/
theorem absCont_erasedLaw (p : Y → ℝ) (j : Y) : AbsCont (erasedLaw p j) p := fun y hy => by
  unfold erasedLaw
  split_ifs <;> simp [hy]

/-- **An erasure costs `-log(1 - q)` nats per record.** For a probability vector `p` with
`p(j) < 1`, `D(p_e ‖ p) = -log(1 - p(j))`. -/
theorem klDiv_erased {p : Y → ℝ} (hp : ∑ y, p y = 1) {j : Y} (hj : p j < 1) :
    klDiv (erasedLaw p j) p = -Real.log (1 - p j) := by
  have hq : 1 - p j ≠ 0 := by linarith
  have term : ∀ y, erasedLaw p j y * Real.log (erasedLaw p j y / p y) =
      p y * (if y = j then 0 else 1) * (-Real.log (1 - p j) / (1 - p j)) := fun y => by
    unfold erasedLaw
    by_cases hy : y = j
    · simp [hy]
    · rcases eq_or_ne (p y) 0 with h0 | h0
      · simp [hy, h0]
      · have ratio : p y / (1 - p j) / p y = (1 - p j)⁻¹ := by field_simp
        simp only [hy, ↓reduceIte, ratio, Real.log_inv]
        ring
  simp only [klDiv, term, ← sum_mul, sum_mul_avoid hp]
  field_simp

/-- **`n` records of an erased archive cost `-n log(1 - q)` nats.** -/
theorem klDiv_erased_iid {p : Y → ℝ} (hp : ∑ y, p y = 1) {j : Y} (hj : p j < 1) (n : ℕ) :
    klDiv (iidLaw (erasedLaw p j) n) (iidLaw p n) = n * -Real.log (1 - p j) := by
  rw [klDiv_iidLaw_of_absCont (sum_erasedLaw hp hj) (absCont_erasedLaw p j), klDiv_erased hp hj]

omit [Fintype Y] in
/-- **The other direction is infinite.** If cell `j` is expected with positive mass, the expected
law is not absolutely continuous with respect to the erasure, so `D(p ‖ p_e)` is infinite in the
measure-theoretic sense (the library's finite formula does not apply). -/
theorem not_absCont_expected_erased {p : Y → ℝ} {j : Y} (hj : 0 < p j) :
    ¬ AbsCont p (erasedLaw p j) := fun h =>
  hj.ne' (h j (by simp [erasedLaw]))

omit [Fintype Y] in
/-- **One sighting refutes an erasure.** Under the erased law, any `n` records in which cell `j`
appears have probability `0`. -/
theorem iidLaw_erased_eq_zero (p : Y → ℝ) {j : Y} {n : ℕ} {ys : Fin n → Y} {k : Fin n}
    (hk : ys k = j) : iidLaw (erasedLaw p j) n ys = 0 :=
  prod_eq_zero (mem_univ k) (by simp [erasedLaw, hk])

/-! ### Blind erasure -/

/-- The uniform law on the cells. -/
noncomputable def uniformLaw : Y → ℝ := fun _ => 1 / Fintype.card Y

/-- The **number of empty cells** among `n` records. -/
def emptyCount {n : ℕ} (ys : Fin n → Y) : ℝ := ∑ j, absentTest j ys

/-- The **blind erasure law**: one cell, drawn uniformly, was erased from a uniform archive, and the
reader does not know which. -/
noncomputable def blindErasure (n : ℕ) (ys : Fin n → Y) : ℝ :=
  (Fintype.card Y : ℝ)⁻¹ * ∑ j, iidLaw (erasedLaw uniformLaw j) n ys

/-- The erased uniform law gives each remaining cell `1 / (K - 1)`. -/
theorem erasedLaw_uniform (hK : 2 ≤ Fintype.card Y) (j y : Y) :
    erasedLaw uniformLaw j y = (Fintype.card Y - 1 : ℝ)⁻¹ * (if y = j then 0 else 1) := by
  have hK' : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hK
  have h1 : (Fintype.card Y - 1 : ℝ) ≠ 0 := by linarith
  have h0 : (Fintype.card Y : ℝ) ≠ 0 := by linarith
  unfold erasedLaw uniformLaw
  split_ifs
  · simp
  · field_simp

/-- **The blind reader's likelihood ratio counts empty cells.** With `K ≥ 2` equally likely
cells, the blind erasure law equals `(E / K) (K / (K - 1))^n` times the uniform law of `n`
records, where `E` is the number of empty cells. -/
theorem blindErasure_eq (hK : 2 ≤ Fintype.card Y) (n : ℕ) (ys : Fin n → Y) :
    blindErasure n ys =
      emptyCount ys / Fintype.card Y * (Fintype.card Y / (Fintype.card Y - 1)) ^ n *
        iidLaw uniformLaw n ys := by
  have hK' : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hK
  have h1 : (Fintype.card Y - 1 : ℝ) ≠ 0 := by linarith
  have h0 : (Fintype.card Y : ℝ) ≠ 0 := by linarith
  have each : ∀ j, iidLaw (erasedLaw uniformLaw j) n ys =
      (Fintype.card Y - 1 : ℝ)⁻¹ ^ n * absentTest j ys := fun j => by
    simp only [iidLaw, erasedLaw_uniform hK, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, absentTest]
  have uniform : iidLaw (uniformLaw (Y := Y)) n ys = (Fintype.card Y : ℝ)⁻¹ ^ n := by
    simp only [iidLaw, uniformLaw, one_div, prod_const, card_univ, Fintype.card_fin]
  rw [blindErasure, uniform, emptyCount]
  simp only [each, ← mul_sum, div_pow, inv_pow]
  field_simp

/-- The indicator that some cell is empty. -/
noncomputable def someAbsent {n : ℕ} (ys : Fin n → Y) : ℝ :=
  if ∃ j, ∀ k, ys k ≠ j then 1 else 0

/-- **The blind reader's false alarm: a union bound.** Under the expected law `p`, the chance that
some cell is empty after `n` records is at most `∑_j (1 - p(j))^n`. -/
theorem testMean_someAbsent_le {p : Y → ℝ} (hp : IsProbabilityVector p) (n : ℕ) :
    testMean (iidLaw p n) someAbsent ≤ ∑ j, (1 - p j) ^ n := by
  have pointwise : ∀ ys : Fin n → Y, someAbsent ys ≤ ∑ j, absentTest j ys := fun ys => by
    unfold someAbsent
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have one : absentTest j ys = 1 := by simp [absentTest_eq, hj]
      have nonneg : ∀ j' ∈ univ, 0 ≤ absentTest j' ys := fun j' _ => by
        rw [absentTest_eq]
        split_ifs <;> norm_num
      calc (1 : ℝ) = absentTest j ys := one.symm
        _ ≤ ∑ j', absentTest j' ys := single_le_sum nonneg (mem_univ j)
    · exact sum_nonneg fun j' _ => by rw [absentTest_eq]; split_ifs <;> norm_num
  calc testMean (iidLaw p n) someAbsent
      ≤ testMean (iidLaw p n) fun ys => ∑ j, absentTest j ys :=
        sum_le_sum fun ys _ => mul_le_mul_of_nonneg_left (pointwise ys)
          ((iidLaw_isProbabilityVector hp n).1 ys)
    _ = ∑ j, testMean (iidLaw p n) (absentTest j) := by
        simp only [testMean, mul_sum]
        exact sum_comm
    _ = ∑ j, (1 - p j) ^ n := by simp only [testMean_absentTest hp.2]

/-! ### Sanity check -/

/-- **Sanity check.** Three equally likely cells, with cell `0` erased. The uniform law is a
probability vector and `1/3 < 1`, so every hypothesis holds. The keyed absence test has false
alarm `(2/3)^n` and power `1`, the erasure costs `log(3/2)` nats per record, and two records in
cell `0` leave two empty cells, a blind likelihood ratio of `(2/3)(3/2)² = 3/2`. -/
theorem gaps_nondegenerate (n : ℕ) :
    IsProbabilityVector (uniformLaw (Y := Fin 3)) ∧ uniformLaw (0 : Fin 3) < 1 ∧
      testMean (iidLaw uniformLaw n) (absentTest (0 : Fin 3)) = (2 / 3) ^ n ∧
      testMean (iidLaw (erasedLaw uniformLaw (0 : Fin 3)) n) (absentTest 0) = 1 ∧
      klDiv (erasedLaw uniformLaw (0 : Fin 3)) uniformLaw = Real.log (3 / 2) ∧
      emptyCount (fun _ : Fin 2 => (0 : Fin 3)) = 2 := by
  have hp : IsProbabilityVector (uniformLaw (Y := Fin 3)) :=
    ⟨fun _ => by norm_num [uniformLaw], by simp [uniformLaw]⟩
  have small : uniformLaw (0 : Fin 3) < 1 := by norm_num [uniformLaw]
  refine ⟨hp, small, ?_, ?_, ?_, ?_⟩
  · rw [testMean_absentTest hp.2]
    norm_num [uniformLaw]
  · exact absentTest_erased (sum_erasedLaw hp.2 small) (by simp [erasedLaw]) n
  · rw [klDiv_erased hp.2 small, ← Real.log_inv]
    norm_num [uniformLaw]
  · simp [emptyCount, absentTest, Fin.sum_univ_three]
    norm_num

end LeanInterp.Bridges.KLChainSteganography
