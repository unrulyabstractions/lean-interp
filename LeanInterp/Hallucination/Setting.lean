import LeanInterp.Common.Information

/-!
# The setting of "Why Language Models Hallucinate" (Kalai, Nachum, Vempala, Zhang)

Section 3 of the paper studies a **base model**, a probability distribution `p̂` over plausible
texts, trained on a distribution `p` of valid texts. We work with finitely many prompts `c` and
finitely many responses `r`. For each prompt the plausible responses split into the **valid**
ones `V_c` (facts, and honest abstentions such as "I don't know") and the **errors** `E_c`
(plausible falsehoods). A **hallucination** is a generated error. The prompt distribution is `µ`.

Both `p` and `p̂` are conditional distributions `q c r = q(r | c)`, extended to the joint
distribution `µ(c) q(r | c)`. We write `mass q P` for the joint probability of a set of pairs
`(c, r)`, so the paper's `err = p̂(E)` is `errRate p̂` and `p(E) = 0` says that the training data
are error-free.

The paper reads the base model as a classifier for the **Is-It-Valid (IIV)** problem. IIV shows
the classifier a pair `(c, r)` drawn from a 50/50 mix of a training pair `(c, r) ∼ µ p` and a
pair with a uniformly random error `r ∈ E_c`. The classifier must say whether `r` is valid. The
classifier of the reduction answers "valid" exactly when `p̂(r | c) > 1/K`, where `K` is a lower
bound on every `|E_c|` (the paper uses `K = min_c |E_c|`).

Main declarations:

* `Setting`: prompts with weights, and the valid and error sets for each prompt.
* `Setting.IsResponseDist`: a conditional distribution on the plausible responses.
* `Setting.mass`, `Setting.errRate`: joint probability of a set of pairs, and `err`.
* `Setting.iivDist`: the IIV distribution `D`. `Setting.iivError`: its misclassification rate.
* `Setting.calibrationGap`: the paper's `δ`.
* `Setting.mass_univ`, `Setting.sum_iivDist`: `p̂` and `D` are probability distributions.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Finset

open Classical in
/-- The set `A` of the paper (Eq. 4): pairs to which the base model gives probability above
`1/K`. The IIV classifier of the reduction says "valid" exactly on `A`. -/
def above {C R : Type*} (q : C → R → ℝ) (K : ℕ) (c : C) (r : R) : Prop := 1 / (K : ℝ) < q c r

/-- **The plausible outputs.** Finitely many prompts `C` with probabilities `µ`, and for each
prompt `c` the disjoint sets of valid responses `V_c` and error responses `E_c`. Every prompt
has at least one error (the paper's `E` is nonempty, and the IIV distribution picks a uniformly
random error). A response in neither set is implausible and gets probability `0`. -/
structure Setting (C R : Type*) [Fintype C] [Fintype R] where
  /-- The prompt distribution `µ`. -/
  prompt : C → ℝ
  /-- `µ` is a probability vector. -/
  prompt_isProb : IsProbabilityVector prompt
  /-- The valid responses `V_c` for each prompt. -/
  valid : C → Finset R
  /-- The error responses `E_c` for each prompt. -/
  error : C → Finset R
  /-- A response is not both valid and an error. -/
  disjoint_valid_error : ∀ c, Disjoint (valid c) (error c)
  /-- Every prompt has at least one error response. -/
  error_nonempty : ∀ c, (error c).Nonempty

namespace Setting

variable {C R : Type*} [Fintype C] [Fintype R] (S : Setting C R)

open Classical in
/-- A **conditional response distribution** `q(r | c)` on the plausible responses: entries are
nonnegative, vanish off `V_c ∪ E_c`, and sum to `1` for every prompt. Both the training
distribution `p` and the base model `p̂` have this shape. -/
def IsResponseDist (q : C → R → ℝ) : Prop :=
  (∀ c r, 0 ≤ q c r) ∧ (∀ c r, r ∉ S.valid c → r ∉ S.error c → q c r = 0) ∧
    ∀ c, ∑ r, q c r = 1

open Classical in
/-- **Joint mass.** The probability, under the joint distribution `µ(c) q(r | c)`, of the set of
pairs `(c, r)` satisfying `P`. -/
def mass (q : C → R → ℝ) (P : C → R → Prop) : ℝ :=
  ∑ c, ∑ r, if P c r then S.prompt c * q c r else 0

open Classical in
/-- **The error rate** `err = p̂(E)` of a base model `q`: the probability that a sample from
the model is an error (a hallucination). -/
def errRate (q : C → R → ℝ) : ℝ := S.mass q fun c r => r ∈ S.error c

open Classical in
/-- **The IIV distribution `D`.** A valid pair `(c, r)` gets `µ(c) p(r | c) / 2` (half of the
mass is a training sample). An error pair gets `µ(c) / (2 |E_c|)` (the other half is a uniformly
random error for a random prompt). -/
def iivDist (p : C → R → ℝ) (c : C) (r : R) : ℝ :=
  if r ∈ S.valid c then S.prompt c * p c r / 2
  else if r ∈ S.error c then S.prompt c / (2 * ((S.error c).card : ℝ)) else 0

open Classical in
/-- The classifier of the reduction misclassifies `(c, r)` when its answer ("valid" iff
`q(r | c) > 1/K`) disagrees with the truth ("valid" iff `r ∈ V_c`). -/
def Misclassified (q : C → R → ℝ) (K : ℕ) (c : C) (r : R) : Prop :=
  ¬ (above q K c r ↔ r ∈ S.valid c)

open Classical in
/-- **The IIV misclassification rate** `err_iiv` (Eq. 2): the `D`-probability that the
thresholded model `q` gets validity wrong. -/
def iivError (p q : C → R → ℝ) (K : ℕ) : ℝ :=
  ∑ c, ∑ r, if S.Misclassified q K c r then S.iivDist p c r else 0

open Classical in
/-- **The calibration gap** `δ = |p̂(A) - p(A)|`: how far the model's mass above the threshold
is from the training mass above the threshold. -/
def calibrationGap (p q : C → R → ℝ) (K : ℕ) : ℝ :=
  |S.mass q (above q K) - S.mass p (above q K)|

open Classical in
/-- **Valid training data.** `p` is a response distribution with no mass on errors, the
paper's `p(E) = 0` (equivalently `p(V) = 1`). -/
def IsTraining (p : C → R → ℝ) : Prop :=
  S.IsResponseDist p ∧ S.mass p (fun c r => r ∈ S.error c) = 0

/-! ### Mass is additive -/

/-- Summing `f` over the members of `t`, as a sum over all responses with an indicator. -/
theorem sum_ite_mem' (t : Finset R) (f : R → ℝ) {inst : ∀ r, Decidable (r ∈ t)} :
    (∑ r, if r ∈ t then f r else 0) = ∑ r ∈ t, f r := by
  rw [← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

open Classical in
/-- The error rate is the prompt-weighted mass of the error responses. -/
theorem errRate_eq (q : C → R → ℝ) :
    S.errRate q = ∑ c, S.prompt c * ∑ r ∈ S.error c, q c r := by
  unfold errRate mass
  refine sum_congr rfl fun c _ => ?_
  beta_reduce
  rw [mul_sum]
  exact sum_ite_mem' _ _


open Classical in
/-- Mass of a set splits along any predicate. -/
theorem mass_split (q : C → R → ℝ) (P Q : C → R → Prop) :
    S.mass q P = S.mass q (fun c r => P c r ∧ Q c r) + S.mass q (fun c r => P c r ∧ ¬ Q c r) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hP : P c r <;> by_cases hQ : Q c r <;> simp [hP, hQ]

open Classical in
/-- A response distribution has total mass `1`. -/
theorem mass_univ {q : C → R → ℝ} (hq : S.IsResponseDist q) :
    S.mass q (fun _ _ => True) = 1 := by
  unfold mass
  have : ∀ c, ∑ r, S.prompt c * q c r = S.prompt c := fun c => by
    rw [← mul_sum, hq.2.2 c, mul_one]
  simp only [ite_true, this]
  exact S.prompt_isProb.2

open Classical in
/-- Mass is nonnegative. -/
theorem mass_nonneg {q : C → R → ℝ} (hq : ∀ c r, 0 ≤ q c r) (P : C → R → Prop) :
    0 ≤ S.mass q P :=
  sum_nonneg fun c _ => sum_nonneg fun r _ => by
    split_ifs
    · exact mul_nonneg (S.prompt_isProb.1 c) (hq c r)
    · exact le_rfl

open Classical in
/-- Mass is monotone in the set. -/
theorem mass_mono {q : C → R → ℝ} (hq : ∀ c r, 0 ≤ q c r) {P Q : C → R → Prop}
    (h : ∀ c r, P c r → Q c r) : S.mass q P ≤ S.mass q Q :=
  sum_le_sum fun c _ => sum_le_sum fun r _ => by
    by_cases hP : P c r
    · simp [hP, h c r hP]
    · by_cases hQ : Q c r
      · simp only [hP, hQ, ite_true, ite_false]
        exact mul_nonneg (S.prompt_isProb.1 c) (hq c r)
      · simp [hP, hQ]

open Classical in
/-- **`D` is a probability distribution** when the training data are valid: its total is
`1/2 + 1/2`. This is why IIV is a genuine binary classification problem. -/
theorem sum_iivDist {p : C → R → ℝ} (hp : S.IsTraining p) :
    ∑ c, ∑ r, S.iivDist p c r = 1 := by
  have hsplit : ∀ c r, S.iivDist p c r =
      (if r ∈ S.valid c then S.prompt c * p c r else 0) / 2 +
      (if r ∈ S.error c then S.prompt c / (2 * ((S.error c).card : ℝ)) else 0) := by
    intro c r
    unfold iivDist
    by_cases hv : r ∈ S.valid c
    · have : r ∉ S.error c := fun h => disjoint_left.1 (S.disjoint_valid_error c) hv h
      simp [hv, this]
    · by_cases he : r ∈ S.error c <;> simp [hv, he]
  have herr : ∀ c, ∑ r, (if r ∈ S.error c then S.prompt c / (2 * ((S.error c).card : ℝ))
      else 0) = S.prompt c / 2 := fun c => by
    have hpos : (0 : ℝ) < (S.error c).card := Nat.cast_pos.2 (S.error_nonempty c).card_pos
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
  have hnotV : S.mass p (fun c r => r ∉ S.valid c) = 0 := by
    refine le_antisymm ?_ (S.mass_nonneg hp.1.1 _)
    rw [← hp.2]
    refine sum_le_sum fun c _ => sum_le_sum fun r _ => ?_
    by_cases hv : r ∈ S.valid c
    · simp only [hv, not_true_eq_false, ite_false]
      split_ifs
      · exact mul_nonneg (S.prompt_isProb.1 c) (hp.1.1 c r)
      · exact le_rfl
    · by_cases he : r ∈ S.error c
      · simp [hv, he]
      · simp [hv, he, hp.1.2.1 c r hv he]
  have hV : ∑ c, ∑ r, (if r ∈ S.valid c then S.prompt c * p c r else 0) = 1 := by
    have h2 := S.mass_split p (fun _ _ => True) (fun c r => r ∈ S.valid c)
    rw [S.mass_univ hp.1] at h2
    have h3 : S.mass p (fun c r => True ∧ r ∉ S.valid c) = 0 := by simpa using hnotV
    rw [h3, add_zero] at h2
    simpa [mass] using h2.symm
  simp only [hsplit, sum_add_distrib, ← sum_div, herr]
  rw [hV, S.prompt_isProb.2]
  norm_num

end Setting

end LeanInterp.Hallucination

end
