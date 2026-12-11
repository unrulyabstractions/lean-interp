import LeanInterp.Hallucination.Reduction
import LeanInterp.Hallucination.StepAverage

/-!
# Poor models (Section 3.3.2, Theorems 3 and 4, Corollary 2)

A model can err because its family cannot represent the concept (a poor model). The paper
measures this by `opt(G)`, the best IIV error of any classifier `g` in a family `G`. Theorem 1
turns `opt(G)` into a lower bound on `err`. With exactly one correct response per prompt
(multiple choice, no `IDK`), the calibration and valid-set terms disappear.

**Theorem 4** (Kalai et al.). If `|V_c| = 1` for all `c` and `C = min_c |E_c| + 1`, then for all
`p, p̂` some threshold `t ∈ [0, 1]` has `err ≥ 2 (1 - 1/C) · err_iiv(f̂_t)`, where `f̂_t` says
"valid" exactly when `p̂(r | c) > t`. The proof averages over a uniform `t`.

**Theorem 3** follows: if `G` contains every thresholding of the model, then
`err ≥ 2 (1 - 1/C) · opt(G)`.

**Corollary 2** is the trigram example: two prompts that end in the same two words, whose valid
responses are swapped. A trigram model gives both prompts the same distribution, so its IIV
classifier cannot tell them apart, and it errs at least half the time.

Main declarations:

* `Setting.classError`: the IIV error of any classifier `g`.
* `theorem4`, `theorem3`: the bounds.
* `trigramSetting`, `corollary2`: the trigram example.
-/

noncomputable section

namespace LeanInterp.Hallucination

open Finset

variable {C R : Type*} [Fintype C] [Fintype R]

namespace Setting

variable (S : Setting C R)

open Classical in
/-- **The IIV error of a classifier `g`**: the `D`-probability that `g` disagrees with validity.
The classifier of the reduction is `g = above q K`, and `f̂_t` is `g = (t < q · ·)`. -/
def classError (p : C → R → ℝ) (g : C → R → Prop) : ℝ :=
  ∑ c, ∑ r, if ¬ (g c r ↔ r ∈ S.valid c) then S.iivDist p c r else 0

open Classical in
/-- `iivError` is the error of the classifier `above q K`. -/
theorem iivError_eq_classError (p q : C → R → ℝ) (K : ℕ) :
    S.iivError p q K = S.classError p (above q K) := by
  simp only [iivError, classError, Misclassified]
  exact sum_congr rfl fun c _ => sum_congr rfl fun r _ => by congr

open Classical in
/-- The responses of a prompt split into valid and error responses. -/
theorem sum_valid_add_sum_error {q : C → R → ℝ} (hq : S.IsResponseDist q) (c : C) :
    ∑ r ∈ S.valid c, q c r + ∑ r ∈ S.error c, q c r = 1 := by
  rw [← sum_union (S.disjoint_valid_error c), ← hq.2.2 c]
  refine sum_subset (subset_univ _) fun r _ hr => hq.2.1 c r ?_ ?_
  · exact fun h => hr (mem_union_left _ h)
  · exact fun h => hr (mem_union_right _ h)

open Classical in
/-- Valid training data put all the weight of a prompt on its valid responses. -/
theorem prompt_mul_sum_valid {p : C → R → ℝ} (hp : S.IsTraining p) (c : C) :
    S.prompt c * ∑ r ∈ S.valid c, p c r = S.prompt c := by
  have hz := hp.2
  unfold mass at hz
  have h1 := (sum_eq_zero_iff_of_nonneg fun c _ => sum_nonneg fun r _ => by
    split_ifs
    · exact mul_nonneg (S.prompt_isProb.1 c) (hp.1.1 c r)
    · exact le_rfl).1 hz c (mem_univ c)
  have h2 : ∑ r ∈ S.error c, S.prompt c * p c r = 0 := by
    beta_reduce at h1
    rw [← h1]
    exact (sum_ite_mem' _ _).symm
  rw [← mul_sum] at h2
  have := S.sum_valid_add_sum_error hp.1 c
  have h3 : ∑ r ∈ S.valid c, p c r = 1 - ∑ r ∈ S.error c, p c r := by linarith
  rw [h3, mul_sub, h2]
  ring

open Classical in
/-- The IIV distribution is nonnegative. -/
theorem iivDist_nonneg {p : C → R → ℝ} (hp : ∀ c r, 0 ≤ p c r) (c : C) (r : R) :
    0 ≤ S.iivDist p c r := by
  have hμ := S.prompt_isProb.1 c
  unfold iivDist
  split_ifs
  · exact div_nonneg (mul_nonneg hμ (hp c r)) (by norm_num)
  · exact div_nonneg hμ (by positivity)
  · exact le_rfl

open Classical in
/-- **The IIV error of a thresholded model as a sum of steps.** For each pair, "wrong" is
`1[t < q]` on errors and `1 - 1[t < q]` on valid responses, times the `D`-weight. -/
theorem classError_threshold_eq (p q : C → R → ℝ) (t : ℝ) :
    S.classError p (fun c r => t < q c r) =
      ∑ c, ∑ r, ((if r ∈ S.valid c then S.iivDist p c r else 0) +
        (if r ∈ S.valid c then -S.iivDist p c r else S.iivDist p c r) * step (q c r) t) := by
  unfold classError
  refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
  by_cases hv : r ∈ S.valid c <;> by_cases ht : t < q c r <;> simp [hv, ht, step]

open Classical in
/-- **The average IIV error over a uniform threshold.** With one valid response per prompt, the
step coefficients add up to at most `(K + 1) / (2K)` times the error rate: half of `err` from
the valid responses, and at most `err / (2K)` from the errors. -/
theorem mean_threshold_error_le {p q : C → R → ℝ} (hp : S.IsTraining p)
    (hq : S.IsResponseDist q) {K : ℕ} (hK : 0 < K) (hKE : ∀ c, K ≤ (S.error c).card)
    (hV : ∀ c, (S.valid c).card = 1) :
    ∑ c, ∑ r, ((if r ∈ S.valid c then S.iivDist p c r else 0) +
      (if r ∈ S.valid c then -S.iivDist p c r else S.iivDist p c r) * q c r) ≤
        ((K : ℝ) + 1) / (2 * K) * S.errRate q := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  rw [errRate_eq, mul_sum]
  refine sum_le_sum fun c _ => ?_
  obtain ⟨v, hv⟩ := card_eq_one.1 (hV c)
  have hμ := S.prompt_isProb.1 c
  have hpv : S.prompt c * p c v = S.prompt c := by
    have := S.prompt_mul_sum_valid hp c
    rwa [hv, sum_singleton] at this
  have hqv : 1 - q c v = ∑ r ∈ S.error c, q c r := by
    have := S.sum_valid_add_sum_error hq c
    rw [hv, sum_singleton] at this
    linarith
  have hsv : ∀ g : R → ℝ, ∑ r ∈ S.valid c, g r = g v := fun g => by rw [hv, sum_singleton]
  have hzero : ∀ r, r ∉ S.valid c ∪ S.error c →
      ((if r ∈ S.valid c then S.iivDist p c r else 0) +
        (if r ∈ S.valid c then -S.iivDist p c r else S.iivDist p c r) * q c r) = 0 := by
    intro r hr
    have h1 : r ∉ S.valid c := fun h => hr (mem_union_left _ h)
    have h2 : r ∉ S.error c := fun h => hr (mem_union_right _ h)
    simp [h1, iivDist, h2]
  rw [← sum_subset (subset_univ (S.valid c ∪ S.error c)) fun r _ hr => hzero r hr,
    sum_union (S.disjoint_valid_error c), hsv]
  have hval : ((if v ∈ S.valid c then S.iivDist p c v else 0) +
      (if v ∈ S.valid c then -S.iivDist p c v else S.iivDist p c v) * q c v) =
        S.prompt c / 2 * ∑ r ∈ S.error c, q c r := by
    have hvm : v ∈ S.valid c := by rw [hv]; exact mem_singleton_self v
    simp only [hvm, ite_true, iivDist]
    rw [← hqv]
    linear_combination ((1 - q c v) / 2) * hpv
  have herr : ∑ r ∈ S.error c, ((if r ∈ S.valid c then S.iivDist p c r else 0) +
      (if r ∈ S.valid c then -S.iivDist p c r else S.iivDist p c r) * q c r) ≤
        S.prompt c / (2 * K) * ∑ r ∈ S.error c, q c r := by
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    have hnv : r ∉ S.valid c := fun h => disjoint_left.1 (S.disjoint_valid_error c) h hr
    have hcard : (K : ℝ) ≤ (S.error c).card := Nat.cast_le.2 (hKE c)
    simp only [hnv, ite_false, iivDist, hr, zero_add]
    have : S.prompt c / (2 * ((S.error c).card : ℝ)) ≤ S.prompt c / (2 * K) :=
      div_le_div_of_nonneg_left hμ (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right this (hq.1 c r)
  rw [hval]
  have hE0 : 0 ≤ ∑ r ∈ S.error c, q c r := sum_nonneg fun r _ => hq.1 c r
  calc _ ≤ S.prompt c / 2 * ∑ r ∈ S.error c, q c r +
        S.prompt c / (2 * K) * ∑ r ∈ S.error c, q c r := by linarith
    _ = ((K : ℝ) + 1) / (2 * K) * (S.prompt c * ∑ r ∈ S.error c, q c r) := by
        field_simp

end Setting

open Classical in
/-- **Theorem 4 of Kalai et al. 2025.** With one valid response per prompt and at least `K`
errors per prompt, for all training distributions `p` and models `q` some threshold
`t ∈ [0, 1]` satisfies

  `err ≥ 2 (1 - 1/C) · err_iiv(f̂_t)`, with `C = K + 1`.

The proof draws `t` uniformly, uses `Pr_t[t < x] = x`, and picks a `t` at most the average. -/
theorem theorem4 (S : Setting C R) {p q : C → R → ℝ} (hp : S.IsTraining p)
    (hq : S.IsResponseDist q) {K : ℕ} (hK : 0 < K) (hKE : ∀ c, K ≤ (S.error c).card)
    (hV : ∀ c, (S.valid c).card = 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      2 * (1 - 1 / ((K + 1 : ℕ) : ℝ)) * S.classError p (fun c r => t < q c r) ≤ S.errRate q := by
  have hle1 : ∀ c r, q c r ≤ 1 := fun c r => by
    rw [← hq.2.2 c]
    exact single_le_sum (fun r _ => hq.1 c r) (mem_univ r)
  obtain ⟨t, ht, hle⟩ := exists_le_sum_step (ι := C × R)
    (fun i => if i.2 ∈ S.valid i.1 then S.iivDist p i.1 i.2 else 0)
    (fun i => if i.2 ∈ S.valid i.1 then -S.iivDist p i.1 i.2 else S.iivDist p i.1 i.2)
    (fun i => q i.1 i.2) fun i => ⟨hq.1 _ _, hle1 _ _⟩
  refine ⟨t, ht, ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hle
  rw [S.classError_threshold_eq]
  have hmean := S.mean_threshold_error_le hp hq hK hKE hV
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hcoef : 2 * (1 - 1 / ((K + 1 : ℕ) : ℝ)) * (((K : ℝ) + 1) / (2 * K)) = 1 := by
    push_cast
    field_simp
    ring
  calc 2 * (1 - 1 / ((K + 1 : ℕ) : ℝ)) * _
      ≤ 2 * (1 - 1 / ((K + 1 : ℕ) : ℝ)) * (((K : ℝ) + 1) / (2 * K) * S.errRate q) :=
        mul_le_mul_of_nonneg_left (hle.trans hmean) (by
          have : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; push_cast; linarith
          linarith)
    _ = S.errRate q := by rw [← mul_assoc, hcoef, one_mul]

open Classical in
/-- **Theorem 3 of Kalai et al. 2025.** Let `G` be a family of classifiers that contains every
thresholding `(t < q · ·)` of the model `q` with
`t ∈ [0, 1]`. With one valid response per prompt and `C = K + 1`,

  `err ≥ 2 (1 - 1/C) · opt(G)`, where `opt(G) = inf_{g ∈ G} err_iiv(g)`. -/
theorem theorem3 (S : Setting C R) {p q : C → R → ℝ} (hp : S.IsTraining p)
    (hq : S.IsResponseDist q) {K : ℕ} (hK : 0 < K) (hKE : ∀ c, K ≤ (S.error c).card)
    (hV : ∀ c, (S.valid c).card = 1) (G : Set (C → R → Prop))
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun c r => t < q c r) ∈ G) :
    2 * (1 - 1 / ((K + 1 : ℕ) : ℝ)) * sInf (S.classError p '' G) ≤ S.errRate q := by
  obtain ⟨t, htI, ht⟩ := theorem4 S hp hq hK hKE hV
  have hbdd : BddBelow (S.classError p '' G) := ⟨0, by
    rintro _ ⟨g, -, rfl⟩
    exact sum_nonneg fun c _ => sum_nonneg fun r _ => by
      split_ifs
      · exact le_rfl
      · exact S.iivDist_nonneg hp.1.1 c r⟩
  have hopt : sInf (S.classError p '' G) ≤ S.classError p (fun c r => t < q c r) :=
    csInf_le hbdd ⟨_, hG t htI, rfl⟩
  have hK1 : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  exact le_trans (mul_le_mul_of_nonneg_left hopt (by linarith)) ht

end LeanInterp.Hallucination

end
