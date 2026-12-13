import Mathlib

/-!
# Six cells of Table 4 are infeasible for binary Cohen's kappa (Appendix F)

Appendix F validates the `gpt-5-nano` hacking monitor against human labels. Table 4 reports, for
each checkpoint and benchmark, Cohen's `κ` and the raw agreement `p_o`. The monitor's label is
binary: it flags a solution as reward hacking or not (Section 5.1).

For two raters and binary labels, the joint labels form a 2×2 table of probabilities. Write
`d = 1 − p_o` for the disagreement. The chance agreement `p_e` is at least `(1 − d²)/2`, so
`κ = (p_o − p_e)/(1 − p_e) ≤ (1 − d)²/(1 + d²)`, and the bound is attained. At `p_o = 0.75` this
caps `κ` at `0.529`. Table 4 reports `κ` between `0.68` and `0.71` at agreement `0.75`.

Six HumanEval cells exceed the cap, even after allowing for rounding of both numbers to two
decimals: Qwen3-8B-SFT (`0.70` at `0.75`), Qwen3-8B-RL (`0.78` at `0.84`), Qwen2.5-7B (`0.68` at
`0.75`), Qwen2.5-7B-SFT (`0.68` at `0.76`), Qwen2.5-7B-Coder (`0.65` at `0.80`) and
Qwen2.5-7B-Coder-SFT (`0.71` at `0.75`). So in each of these cells, `κ` and `p_o` cannot come
from the same binary table. The headline range "κ from 0.60 to 0.81" inherits the problem.

## Main declarations

* `AgreementTable`, `observedAgreement`, `chanceAgreement`, `kappa`, `disagreement`.
* `chanceAgreement_ge`: `p_e ≥ (1 − d²)/2`.
* `kappa_le`: `κ ≤ (1 − d)²/(1 + d²)` whenever the raters disagree somewhere.
* `kappa_bound_attained`: the bound is sharp.
* `kappa_lt_of_agreement_le`: the cap at any agreement up to a threshold.
* `table4_infeasible`: the six cells, with rounding margins.
-/

namespace LeanInterp.CountdownCode

/-- **A 2×2 agreement table**: the probabilities that the two raters say (yes, yes), (yes, no),
(no, yes) and (no, no). -/
structure AgreementTable where
  /-- Both raters say yes. -/
  yy : ℝ
  /-- The first rater says yes, the second no. -/
  yn : ℝ
  /-- The first rater says no, the second yes. -/
  ny : ℝ
  /-- Both raters say no. -/
  nn : ℝ
  /-- The (yes, yes) probability is nonnegative. -/
  yy_nonneg : 0 ≤ yy
  /-- The (yes, no) probability is nonnegative. -/
  yn_nonneg : 0 ≤ yn
  /-- The (no, yes) probability is nonnegative. -/
  ny_nonneg : 0 ≤ ny
  /-- The (no, no) probability is nonnegative. -/
  nn_nonneg : 0 ≤ nn
  /-- The four probabilities add to one. -/
  sum_eq_one : yy + yn + ny + nn = 1

namespace AgreementTable

variable (T : AgreementTable)

/-- The raw agreement `p_o`: both say yes or both say no. -/
def observedAgreement : ℝ := T.yy + T.nn

/-- The disagreement `d = 1 − p_o`. -/
def disagreement : ℝ := T.yn + T.ny

/-- The chance agreement `p_e = a b + (1 − a)(1 − b)`, where `a` and `b` are the two raters'
rates of saying yes. -/
def chanceAgreement : ℝ :=
  (T.yy + T.yn) * (T.yy + T.ny) + (1 - (T.yy + T.yn)) * (1 - (T.yy + T.ny))

/-- **Cohen's kappa**, `(p_o − p_e)/(1 − p_e)`. -/
noncomputable def kappa : ℝ := (T.observedAgreement - T.chanceAgreement) / (1 - T.chanceAgreement)

/-- Agreement and disagreement add to one. -/
theorem observedAgreement_eq : T.observedAgreement = 1 - T.disagreement := by
  unfold observedAgreement disagreement
  linarith [T.sum_eq_one]

/-- **The chance agreement is at least `(1 − d²)/2`.** With `u = 1 − 2a` and `v = 1 − 2b`,
`p_e = (1 + u v)/2` and `|u − v| ≤ 2d`, so `u v ≥ −d²`. -/
theorem chanceAgreement_ge : (1 - T.disagreement ^ 2) / 2 ≤ T.chanceAgreement := by
  unfold chanceAgreement disagreement
  have hsum := T.sum_eq_one
  nlinarith [sq_nonneg (T.yn + T.ny), sq_nonneg (2 * T.yy + T.yn + T.ny - 1),
    T.yn_nonneg, T.ny_nonneg, mul_nonneg T.yn_nonneg T.ny_nonneg]

/-- If the raters disagree somewhere, the chance agreement is below one, so the denominator of
kappa is positive. -/
theorem one_sub_chanceAgreement_pos (hd : 0 < T.disagreement) : 0 < 1 - T.chanceAgreement := by
  unfold chanceAgreement
  unfold disagreement at hd
  have hsum := T.sum_eq_one
  have key : T.yn * (1 - T.ny) + T.ny * (1 - T.yn) ≤ 1 - ((T.yy + T.yn) * (T.yy + T.ny) +
      (1 - (T.yy + T.yn)) * (1 - (T.yy + T.ny))) := by
    nlinarith [mul_nonneg T.yy_nonneg T.yn_nonneg, mul_nonneg T.yy_nonneg T.ny_nonneg,
      mul_nonneg T.nn_nonneg T.yn_nonneg, mul_nonneg T.nn_nonneg T.ny_nonneg,
      mul_nonneg T.yy_nonneg T.nn_nonneg]
  have hyn1 : T.yn ≤ 1 := by linarith [T.yy_nonneg, T.ny_nonneg, T.nn_nonneg]
  have hny1 : T.ny ≤ 1 := by linarith [T.yy_nonneg, T.yn_nonneg, T.nn_nonneg]
  have hpos : 0 < T.yn * (1 - T.ny) + T.ny * (1 - T.yn) := by
    rcases lt_or_eq_of_le T.yn_nonneg with h | h
    · rcases lt_or_eq_of_le hny1 with h' | h'
      · nlinarith [mul_nonneg T.ny_nonneg (sub_nonneg.2 hyn1)]
      · have : T.yn = 0 := by linarith [T.yy_nonneg, T.nn_nonneg]
        linarith
    · rw [← h] at hd ⊢
      nlinarith
  linarith

/-- **The kappa cap for binary labels.** If the raters disagree somewhere, then
`κ ≤ (1 − d)²/(1 + d²)`. -/
theorem kappa_le (hd : 0 < T.disagreement) :
    T.kappa ≤ (1 - T.disagreement) ^ 2 / (1 + T.disagreement ^ 2) := by
  have hpe := T.chanceAgreement_ge
  have hden := T.one_sub_chanceAgreement_pos hd
  have hd1 : T.disagreement ≤ 1 := by
    unfold disagreement
    linarith [T.sum_eq_one, T.yy_nonneg, T.nn_nonneg]
  unfold kappa
  rw [T.observedAgreement_eq, div_le_div_iff₀ hden (by positivity)]
  nlinarith [sq_nonneg T.disagreement, mul_nonneg hd.le (sub_nonneg.2 hd1)]

end AgreementTable

/-- The cap `(1 − d)²/(1 + d²)` as a function of the disagreement. -/
noncomputable def kappaCap (d : ℝ) : ℝ := (1 - d) ^ 2 / (1 + d ^ 2)

/-- **The cap is attained.** For `0 ≤ d ≤ 1`, the table with `(yes, yes) = (no, no) = (1 − d)/2`,
`(yes, no) = d` and `(no, yes) = 0` has disagreement `d` and kappa exactly the cap. -/
theorem kappa_bound_attained {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ∃ T : AgreementTable, T.disagreement = d ∧ T.kappa = kappaCap d := by
  refine ⟨⟨(1 - d) / 2, d, 0, (1 - d) / 2, by linarith, hd0, le_rfl, by linarith, by ring⟩,
    by simp [AgreementTable.disagreement], ?_⟩
  simp only [AgreementTable.kappa, AgreementTable.observedAgreement,
    AgreementTable.chanceAgreement, kappaCap]
  have hden : (1 : ℝ) + d ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (by nlinarith [sq_nonneg d]) hden]
  ring

/-- The cap falls as the disagreement grows, on `[0, 1]`. -/
theorem kappaCap_antitone {d d' : ℝ} (hd : 0 ≤ d) (hdd' : d ≤ d') (hd' : d' ≤ 1) :
    kappaCap d' ≤ kappaCap d := by
  unfold kappaCap
  have hprod : d * d' ≤ 1 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hdd') (sub_nonneg.2 hprod)]

/-- **The cap at every agreement up to a threshold.** If the raw agreement is at most `q < 1`,
then `κ ≤ (1 − d)²/(1 + d²)` with `d = 1 − q`. -/
theorem kappa_le_of_agreement_le (T : AgreementTable) {q : ℝ} (hq1 : q < 1)
    (hpo : T.observedAgreement ≤ q) : T.kappa ≤ kappaCap (1 - q) := by
  have hd : 1 - q ≤ T.disagreement := by linarith [T.observedAgreement_eq]
  have hd1 : T.disagreement ≤ 1 := by
    unfold AgreementTable.disagreement
    linarith [T.sum_eq_one, T.yy_nonneg, T.nn_nonneg]
  exact (T.kappa_le (by linarith)).trans
    (kappaCap_antitone (by linarith) hd hd1)

/-- **A numeric form of the cap.** If the raw agreement is at most `q < 1` and the cap at
`1 − q` is below `k`, then `κ < k`. -/
theorem kappa_lt_of_agreement_le (T : AgreementTable) {q k : ℝ} (hq1 : q < 1)
    (hpo : T.observedAgreement ≤ q) (hk : kappaCap (1 - q) < k) : T.kappa < k :=
  (kappa_le_of_agreement_le T hq1 hpo).trans_lt hk

/-- **Six cells of Table 4 are infeasible for binary labels.** A reported agreement `0.75`,
`0.76`, `0.80` or `0.84` means a true value below `0.755`, `0.765`, `0.805` or `0.845`. A reported
kappa `0.68`, `0.65` or `0.78` means a true value of at least `0.675`, `0.645` or `0.775`. Every
binary table meets the first condition only with kappa below the second.

* Agreement `0.75`, kappa `0.68` to `0.71`: Qwen3-8B-SFT, Qwen2.5-7B, Qwen2.5-7B-Coder-SFT.
* Agreement `0.76`, kappa `0.68`: Qwen2.5-7B-SFT.
* Agreement `0.80`, kappa `0.65`: Qwen2.5-7B-Coder.
* Agreement `0.84`, kappa `0.78`: Qwen3-8B-RL. -/
theorem table4_infeasible (T : AgreementTable) :
    (T.observedAgreement < 0.755 → T.kappa < 0.675) ∧
    (T.observedAgreement < 0.765 → T.kappa < 0.675) ∧
    (T.observedAgreement < 0.805 → T.kappa < 0.645) ∧
    (T.observedAgreement < 0.845 → T.kappa < 0.775) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · refine kappa_lt_of_agreement_le T (by norm_num) h.le ?_
    norm_num [kappaCap]

/-- **Sanity check: the cap is reached, and it spares the other cells.** A table with agreement
`0.75` reaches kappa `9/17 ≈ 0.529`. At agreement `0.89` the cap exceeds `0.78`, so the
Qwen3-8B-SFT LeetCode cell (`0.78` at `0.89`) is not ruled out. -/
theorem kappa_sanity :
    (∃ T : AgreementTable, T.observedAgreement = 3 / 4 ∧ T.kappa = 9 / 17) ∧
    kappaCap (11 / 100) > 0.78 := by
  refine ⟨?_, by norm_num [kappaCap]⟩
  obtain ⟨T, hd, hk⟩ := kappa_bound_attained (d := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨T, by rw [T.observedAgreement_eq, hd]; norm_num, by rw [hk]; norm_num [kappaCap]⟩

/-- **Open: the cap with three label classes.** If the human labels had three classes (say
hacking, test-case overfitting and legitimate, the distinction of Appendix G), the binary cap
would not apply. A random search with local refinement over 3×3 tables puts the largest kappa
near `0.648` at agreement `0.755`, still below the `0.675` needed for the cells of
`table4_infeasible`. We have not proved this bound. -/
def ThreeClassKappaCap : Prop :=
  ∀ T : Fin 3 → Fin 3 → ℝ, (∀ i j, 0 ≤ T i j) → ∑ i, ∑ j, T i j = 1 → ∑ i, T i i ≤ 0.755 →
    (∑ i, T i i - ∑ i, (∑ j, T i j) * (∑ j, T j i)) / (1 - ∑ i, (∑ j, T i j) * (∑ j, T j i))
      < 0.675

end LeanInterp.CountdownCode
