import LeanInterp.Hallucination.Setting

/-!
# The Is-It-Valid reduction (Theorem 1 and Corollary 1)

**The idea.** A model that never hallucinates must tell valid responses from errors. Valid
responses are rare among plausible ones, so a good model gives each a high probability. Errors
are many, so a good model gives each a low probability. Thresholding the model at `1/K` turns it
into a classifier for the Is-It-Valid problem. We then contend that the model's hallucination
rate is at least twice the classifier's error rate, minus two small terms.

**Theorem 1** (Kalai et al. 2025). Let `p(V) = 1` and let `p̂` be any base model. Then

  `err ≥ 2 · err_iiv - max_c |V_c| / min_c |E_c| - δ`,

where `δ = |p̂(A) - p(A)|` for `A = {(c, r) | p̂(r | c) > 1 / min_c |E_c|}`.

We prove it for any `K` with `0 < K ≤ |E_c|` and any `k` with `|V_c| ≤ k`. The paper takes
`K = min_c |E_c|` and `k = max_c |V_c|`, which are the instances `theorem1`. The proof does not
use `p(V) = 1`, only that `p` and `p̂` are response distributions. The hypothesis matters for
meaning: it makes `D` a probability distribution (`Setting.sum_iivDist`).

**Corollary 1** is the case with one empty prompt: `err ≥ 2 err_iiv - |V|/|E| - δ`.

Main declarations:

* `theorem1_general`: the inequality for any `K` and `k` with the stated bounds.
* `Setting.minError`, `Setting.maxValid`, `theorem1`: the paper's constants and statement.
* `Setting.noPrompt`, `corollary1`: the prompt-free case.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Finset

variable {C R : Type*} [Fintype C] [Fintype R]

namespace Setting

variable (S : Setting C R)

open Classical in
/-- **Pointwise step.** Twice the `D`-weighted misclassification of one pair is at most the
model's own error mass above the threshold plus the training mass below it. -/
theorem two_mul_misclassified_le {p q : C → R → ℝ} (_hp : ∀ c r, 0 ≤ p c r)
    {K : ℕ} (hK : 0 < K) (hKE : ∀ c, K ≤ (S.error c).card) (c : C) (r : R) :
    2 * (if S.Misclassified q K c r then S.iivDist p c r else 0) ≤
      (if r ∈ S.error c ∧ above q K c r then S.prompt c * q c r else 0) +
      (if r ∈ S.valid c ∧ ¬ above q K c r then S.prompt c * p c r else 0) := by
  have hμ := S.prompt_isProb.1 c
  have hpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  by_cases hv : r ∈ S.valid c
  · have hne : r ∉ S.error c := fun h => disjoint_left.1 (S.disjoint_valid_error c) hv h
    by_cases ha : above q K c r
    · simp [Misclassified, hv, hne, ha]
    · simp only [Misclassified, iivDist, hv, hne, ha, true_and, and_false, ite_true, ite_false,
        iff_true, not_false_eq_true, zero_add]
      linarith
  · by_cases he : r ∈ S.error c
    · by_cases ha : above q K c r
      · have hcard : (K : ℝ) ≤ (S.error c).card := Nat.cast_le.2 (hKE c)
        have hE : (0 : ℝ) < (S.error c).card := lt_of_lt_of_le hpos hcard
        have hq : 1 / (K : ℝ) < q c r := ha
        have h1 : S.prompt c / ((S.error c).card : ℝ) ≤ S.prompt c * q c r := by
          calc S.prompt c / ((S.error c).card : ℝ) ≤ S.prompt c / (K : ℝ) :=
                div_le_div_of_nonneg_left hμ hpos hcard
            _ = S.prompt c * (1 / (K : ℝ)) := by rw [mul_one_div]
            _ ≤ S.prompt c * q c r := mul_le_mul_of_nonneg_left hq.le hμ
        simp only [Misclassified, iivDist, hv, he, ha, ite_false, ite_true, iff_false,
          not_not, and_true, false_and, add_zero]
        have : S.prompt c / (2 * ((S.error c).card : ℝ)) * 2 =
            S.prompt c / ((S.error c).card : ℝ) := by field_simp
        linarith
      · simp [Misclassified, hv, he, ha]
    · simp [Misclassified, iivDist, hv, he]

open Classical in
/-- Mass of the valid pairs below the threshold is at most `k / K`. -/
theorem mass_valid_below_le {q : C → R → ℝ} {K k : ℕ} (hK : 0 < K)
    (hk : ∀ c, (S.valid c).card ≤ k) :
    S.mass q (fun c r => r ∈ S.valid c ∧ ¬ above q K c r) ≤ (k : ℝ) / K := by
  have hpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hc : ∀ c, ∑ r, (if r ∈ S.valid c ∧ ¬ above q K c r then S.prompt c * q c r else 0) ≤
      S.prompt c * ((k : ℝ) / K) := fun c => by
    have hμ := S.prompt_isProb.1 c
    calc _ ≤ ∑ r, (if r ∈ S.valid c then S.prompt c * (1 / (K : ℝ)) else 0) := by
          refine sum_le_sum fun r _ => ?_
          by_cases hv : r ∈ S.valid c
          · by_cases ha : above q K c r
            · simp only [ha, hv, not_true_eq_false, and_false, ite_false, ite_true]
              exact mul_nonneg hμ (by positivity)
            · have : q c r ≤ 1 / (K : ℝ) := not_lt.1 ha
              simpa [hv, ha] using mul_le_mul_of_nonneg_left this hμ
          · simp [hv]
      _ = S.prompt c * ((S.valid c).card / K) := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
          ring
      _ ≤ S.prompt c * ((k : ℝ) / K) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hpos.le) hμ
          exact Nat.cast_le.2 (hk c)
  calc S.mass q _ ≤ ∑ c, S.prompt c * ((k : ℝ) / K) := sum_le_sum fun c _ => by convert hc c
    _ = (k : ℝ) / K := by rw [← sum_mul, S.prompt_isProb.2, one_mul]

open Classical in
/-- A response distribution splits its mass between valid and error responses. -/
theorem mass_eq_valid_add_error {q : C → R → ℝ} (hq : S.IsResponseDist q) (P : C → R → Prop) :
    S.mass q P = S.mass q (fun c r => P c r ∧ r ∈ S.valid c) +
      S.mass q (fun c r => P c r ∧ r ∈ S.error c) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hv : r ∈ S.valid c
  · have : r ∉ S.error c := fun h => disjoint_left.1 (S.disjoint_valid_error c) hv h
    by_cases hP : P c r <;> simp [hP, hv, this]
  · by_cases he : r ∈ S.error c
    · by_cases hP : P c r <;> simp [hP, hv, he]
    · by_cases hP : P c r <;> simp [hP, hv, he, hq.2.1 c r hv he]

end Setting

open Setting

open Classical in
/-- **Theorem 1 of Kalai et al. 2025, for any bounds.** Let `K > 0` be at most every `|E_c|`
and `k` at least every `|V_c|`. For a training distribution `p` and a base model `q = p̂`,

  `err ≥ 2 · err_iiv - k / K - δ`.

The model's error rate is at least twice the IIV misclassification rate of its `1/K`-thresholded
classifier, up to the size of the valid set relative to the error set, and the calibration gap
`δ`. The proof splits the error rate at the threshold. Above it, each error contributes at least
twice its IIV weight. Below it, the training mass the model misses is lost to `δ` and `k / K`. -/
theorem theorem1_general (S : Setting C R) {p q : C → R → ℝ} (hp : S.IsResponseDist p)
    (hq : S.IsResponseDist q) {K k : ℕ} (hK : 0 < K) (hKE : ∀ c, K ≤ (S.error c).card)
    (hk : ∀ c, (S.valid c).card ≤ k) :
    2 * S.iivError p q K - (k : ℝ) / K - S.calibrationGap p q K ≤ S.errRate q := by
  set A := above q K with hA
  -- twice the IIV error is at most the error mass above plus the training mass below
  have h1 : 2 * S.iivError p q K ≤
      S.mass q (fun c r => r ∈ S.error c ∧ A c r) +
      S.mass p (fun c r => r ∈ S.valid c ∧ ¬ A c r) := by
    unfold iivError mass
    rw [mul_sum]
    simp only [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun c _ => ?_
    exact sum_le_sum fun r _ => by convert S.two_mul_misclassified_le (q := q) hp.1 hK hKE c r
  -- training mass below the threshold is at most one minus the mass above
  have h2 : S.mass p (fun c r => r ∈ S.valid c ∧ ¬ A c r) ≤ 1 - S.mass p A := by
    have hs := S.mass_split p (fun _ _ => True) A
    rw [S.mass_univ hp] at hs
    simp only [true_and] at hs
    have : S.mass p (fun c r => r ∈ S.valid c ∧ ¬ A c r) ≤ S.mass p (fun c r => ¬ A c r) :=
      sum_le_sum fun c _ => sum_le_sum fun r _ => by
        by_cases hv : r ∈ S.valid c <;> by_cases ha : A c r <;>
          simp [hv, ha, mul_nonneg (S.prompt_isProb.1 c) (hp.1 c r)]
    linarith
  -- the model's mass below the threshold: valid part is small, the rest is error
  have h3 : S.mass q (fun c r => r ∈ S.error c ∧ ¬ A c r) =
      1 - S.mass q A - S.mass q (fun c r => r ∈ S.valid c ∧ ¬ A c r) := by
    have hs := S.mass_split q (fun _ _ => True) A
    rw [S.mass_univ hq] at hs
    simp only [true_and] at hs
    have := S.mass_eq_valid_add_error hq (fun c r => ¬ A c r)
    simp only [and_comm (a := ¬ A _ _)] at this ⊢
    linarith
  have h4 := S.mass_valid_below_le (q := q) hK hk
  have h5 := S.mass_split q (fun c r => r ∈ S.error c) A
  have h6 : S.mass q A - S.mass p A ≤ S.calibrationGap p q K := le_abs_self _
  unfold errRate
  linarith

namespace Setting

variable [Nonempty C] (S : Setting C R)

/-- The paper's `K = min_c |E_c|`: the size of the smallest error set. -/
def minError : ℕ := univ.inf' univ_nonempty fun c => (S.error c).card

/-- The paper's `k = max_c |V_c|`: the size of the largest valid set. -/
def maxValid : ℕ := univ.sup fun c => (S.valid c).card

/-- Every prompt has at least `minError` errors. -/
theorem minError_le (c : C) : S.minError ≤ (S.error c).card :=
  inf'_le _ (mem_univ c)

/-- `minError` is positive, since every prompt has an error. -/
theorem minError_pos : 0 < S.minError := by
  obtain ⟨c, _, hc⟩ := exists_mem_eq_inf' (univ_nonempty (α := C)) fun c => (S.error c).card
  unfold minError
  rw [hc]
  exact (S.error_nonempty c).card_pos

omit [Nonempty C] in
/-- Every prompt has at most `maxValid` valid responses. -/
theorem le_maxValid (c : C) : (S.valid c).card ≤ S.maxValid :=
  le_sup (f := fun c => (S.valid c).card) (mem_univ c)

end Setting

/-- **Theorem 1 of Kalai et al. 2025, as printed.** For valid training data `p` and any base
model `q = p̂`,

  `err ≥ 2 · err_iiv - max_c |V_c| / min_c |E_c| - δ`,

with the IIV classifier thresholded at `1 / min_c |E_c|`. -/
theorem theorem1 [Nonempty C] (S : Setting C R) {p q : C → R → ℝ} (hp : S.IsTraining p)
    (hq : S.IsResponseDist q) :
    2 * S.iivError p q S.minError - (S.maxValid : ℝ) / S.minError
      - S.calibrationGap p q S.minError ≤ S.errRate q :=
  theorem1_general S hp.1 hq S.minError_pos S.minError_le S.le_maxValid

/-! ### Corollary 1: no prompts -/

/-- **The prompt-free setting** of Section 3.1: one empty prompt, valid set `V`, error set `E`. -/
def Setting.noPrompt (V E : Finset R) (hd : Disjoint V E) (hE : E.Nonempty) :
    Setting Unit R where
  prompt _ := 1
  prompt_isProb := ⟨fun _ => zero_le_one, by simp⟩
  valid _ := V
  error _ := E
  disjoint_valid_error _ := hd
  error_nonempty _ := hE

open Classical in
/-- **Corollary 1 of Kalai et al. 2025.** Without prompts, any base model `q` trained on
valid data `p` has

  `err ≥ 2 · err_iiv - |V| / |E| - δ`,

with the IIV classifier thresholded at `1 / |E|`. -/
theorem corollary1 (V E : Finset R) (hd : Disjoint V E) (hE : E.Nonempty)
    {p q : Unit → R → ℝ} (hp : (Setting.noPrompt V E hd hE).IsTraining p)
    (hq : (Setting.noPrompt V E hd hE).IsResponseDist q) :
    2 * (Setting.noPrompt V E hd hE).iivError p q E.card - (V.card : ℝ) / E.card
      - (Setting.noPrompt V E hd hE).calibrationGap p q E.card
        ≤ (Setting.noPrompt V E hd hE).errRate q :=
  theorem1_general _ hp.1 hq hE.card_pos (fun _ => le_rfl) (fun _ => le_rfl)

end LeanInterp.Hallucination

end
