import LeanInterp.DifferentialTreatment.UniformDiscoveryTV
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Finite-sample discovery V: infinitely many axes (our addition)

The union bound of `UniformDiscovery.lean` needs a finite search family. A search over all
characterizations is infinite. This file gives what we can prove for such families, and states the
sharper classical bound as an open statement.

* **Every axis at once** (`uniform_allScores_bound`, `uniform_allCharacterizations_bound`). The
  gap of any `[0, 1]` score deviates by at most the largest deviation of a yes/no question about the
  reply. There are `2^|Y|` questions. So with probability at least `1 - δ`, the plug-in gaps of all
  characterizations are accurate to `√((|Y| log 2 + log(|F| / δ)) / n)`, where `F` is now only the
  finite family of groupings and groups. The price is the dimension price of total variation.
* **Yes/no axes of finite VC dimension** (`uniform_vc_bound`). A yes/no axis is the set of replies
  it accepts. The **VC dimension** `d` of a family of such sets is the size of the largest set of
  replies on which the family realizes every pattern of answers. By the Sauer-Shelah lemma the
  family has at most `(|Y| + 1)^d` members, so the radius is
  `√((d log(|Y| + 1) + log(2 / δ)) / n)`. The price falls from `|Y|` to `d log |Y|`. This is the
  union bound for one grouping and one group. The reply set is finite, so the family is finite, and
  we count its members. The classical proofs count patterns on the sample instead, and need no
  finite reply set.
* **Open** (`VCUniformGapBound`). The same bound without the factor `log(|Y| + 1)`, at the cost of
  a universal constant. For one sample of identically distributed replies, such bounds are known
  (Talagrand, 1994; also by chaining from the packing bound of Haussler, 1995). Versions with a
  factor `log n` go back to Vapnik and Chervonenkis (1971). Their proofs need symmetrization and
  chaining, which we do not formalize. We state the bound for gaps and do not use it.

## Main declarations

* `Split.exists_question_of_score`: every score deviates at most as much as some question.
* `uniform_allScores_bound`, `uniform_allCharacterizations_bound`.
* `card_le_pow_vcDim`, `uniform_vc_bound`.
* `VCUniformGapBound`: the open statement.
* `thresholds_vcDim`: an example. Threshold questions on `N` ordered replies have VC dimension at
  most `1`.
-/

namespace LeanInterp.DifferentialTreatment.UniformDiscovery

open Finset Real

variable {B Y : Type*} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] {K : ℕ}

/-! ### Every axis at once -/

omit [Fintype B] in
/-- **Every score deviates at most as much as some yes/no question.** Take two families of reply
laws and a score `g` with values in `[0, 1]`. The gap of `g` changes between the families by at most
the change of the gap of one question about the reply: accept the replies whose probability
difference grew. -/
theorem Split.exists_question_of_score (S : Split B) {law law' : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) (hlaw' : ∀ b, IsProbabilityVector (law' b))
    {g : Y → ℝ} (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : Finset Y, |S.gap g law' - S.gap g law| ≤
      S.gap (viewScore id A) law' - S.gap (viewScore id A) law := by
  -- The growth of the probability difference between the group and its rest.
  set e : Y → ℝ := fun y => law' S.group y - equalRest S.grouping S.group law' y -
    (law S.group y - equalRest S.grouping S.group law y)
  have growth : ∀ h : Y → ℝ, S.gap h law' - S.gap h law = ∑ y, e y * h y := fun h => by
    simp only [Split.gap, testMean, e, sub_mul, sum_sub_distrib]
  have balanced : ∑ y, e y = 0 := by
    simp only [e, sum_sub_distrib, (hlaw _).2, (hlaw' _).2,
      (S.equalRest_isProbabilityVector hlaw).2, (S.equalRest_isProbabilityVector hlaw').2]
    ring
  refine ⟨({y | 0 < e y} : Finset Y), ?_⟩
  rw [growth, growth]
  -- No `[0, 1]` score collects more than the question that accepts exactly the positive terms.
  have most : ∀ h : Y → ℝ, (∀ y, h y ∈ Set.Icc (0 : ℝ) 1) →
      ∑ y, e y * h y ≤ ∑ y, e y * viewScore id ({y | 0 < e y} : Finset Y) y := fun h hh =>
    sum_le_sum fun y _ => by
      simp only [viewScore, id, mem_filter, mem_univ, true_and]
      split_ifs with pos
      · exact mul_le_mul_of_nonneg_left (hh y).2 pos.le
      · rw [mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 pos) (hh y).1
  refine abs_le'.2 ⟨most g hg, ?_⟩
  have flipped := most (fun y => 1 - g y) fun y =>
    ⟨by linarith [(hg y).2], by linarith [(hg y).1]⟩
  simpa only [mul_sub, mul_one, sum_sub_distrib, balanced, zero_sub] using flipped

open scoped Classical in
/-- **Uniform bound over all scores.** Take a finite family `F` of splits. With probability at least
`1 - δ`, the plug-in gap of every split of the family on every `[0, 1]` score, infinitely many,
lies within `√((|Y| log 2 + log(|F| / δ)) / n)` of its population gap. -/
theorem uniform_allScores_bound {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b))
    {n : ℕ} (hn : 0 < n) {F : Type*} [Fintype F] (S : F → Split B) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t, ∀ g : Y → ℝ,
      (∀ y, g y ∈ Set.Icc (0 : ℝ) 1) → |(S t).gap g (empiricalLaw ω) - (S t).gap g law| ≤
        tvRadius n (Fintype.card F) (Fintype.card Y) δ) := by
  refine uniform_question_bound hlaw hn S (fun _ => (id : Y → Y)) (m := Fintype.card Y)
    (fun _ => by rw [image_id, card_univ]) hδ fun ω close t g hg => ?_
  obtain ⟨A, dominated⟩ := (S t).exists_question_of_score hlaw
    (empiricalLaw_isProbabilityVector hn ω) hg
  exact dominated.trans (close t A (by simp))

open scoped Classical in
/-- **Uniform bound over all characterizations.** The search may range over every characterization
and every axis. With probability at least `1 - δ`, every plug-in gap lies within
`√((|Y| log 2 + log(|F| / δ)) / n)` of its population gap, where `F` is the finite family of
splits. -/
theorem uniform_allCharacterizations_bound {law : B → Y → ℝ}
    (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ} (hn : 0 < n) {F : Type*} [Fintype F]
    (S : F → Split B) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ t, ∀ (Λ : Characterization Y K) (j : Fin K),
      |Candidate.gap ⟨S t, Λ, j⟩ (empiricalLaw ω) - Candidate.gap ⟨S t, Λ, j⟩ law| ≤
        tvRadius n (Fintype.card F) (Fintype.card Y) δ) :=
  (uniform_allScores_bound hlaw hn S hδ).trans
    (probOf_mono (replyPoolLaw_isProbabilityVector hlaw n).1 fun _ close t Λ j =>
      close t (fun y => Λ.score y j) fun y => Λ.score_mem y j)

/-! ### Yes/no axes of finite VC dimension -/

omit [DecidableEq Y] in
/-- The first `d + 1` binomial coefficients of `N` sum to at most `(N + 1)^d`. -/
private theorem sum_choose_le_pow (N d : ℕ) : ∑ k ∈ Iic d, N.choose k ≤ (N + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step : Iic (d + 1) = insert (d + 1) (Iic d) := by
      ext k
      simp only [mem_Iic, mem_insert]
      omega
    rw [step, sum_insert (by simp), pow_succ']
    calc N.choose (d + 1) + ∑ k ∈ Iic d, N.choose k
        ≤ N * N ^ d + (N + 1) ^ d := by
          rw [← pow_succ']
          exact add_le_add (Nat.choose_le_pow N (d + 1)) ih
      _ ≤ N * (N + 1) ^ d + (N + 1) ^ d :=
          Nat.add_le_add_right (Nat.mul_le_mul_left N (Nat.pow_le_pow_left (Nat.le_succ N) d)) _
      _ = (N + 1) * (N + 1) ^ d := by ring

/-- **A family of VC dimension `d` has at most `(|Y| + 1)^d` members** (Sauer, 1972; Shelah, 1972).
Mathlib proves the lemma with a sum of binomial coefficients. -/
theorem card_le_pow_vcDim (𝒜 : Finset (Finset Y)) : #𝒜 ≤ (Fintype.card Y + 1) ^ 𝒜.vcDim :=
  (card_le_card_shatterer 𝒜).trans (card_shatterer_le_sum_vcDim.trans (sum_choose_le_pow _ _))

/-- **Uniform bound for yes/no axes of VC dimension `d`.** Take one split and a family `𝒜` of yes/no
axes, each given by the set of replies it accepts. With probability at least `1 - δ`, every plug-in
gap lies within `√((d log(|Y| + 1) + log(2 / δ)) / n)` of its population gap. -/
theorem uniform_vc_bound {law : B → Y → ℝ} (hlaw : ∀ b, IsProbabilityVector (law b)) {n : ℕ}
    (hn : 0 < n) (S : Split B) (𝒜 : Finset (Finset Y)) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ A ∈ 𝒜,
      |S.gap (viewScore id A) (empiricalLaw ω) - S.gap (viewScore id A) law| ≤
        √((𝒜.vcDim * Real.log (Fintype.card Y + 1) + Real.log (2 / δ)) / n)) := by
  have bound := uniform_weightedRate_bound hlaw hn (F := 𝒜) (fun _ => S.weight)
    (fun A y => viewScore_mem id A.val y) two_pos (fun _ => S.sum_weight_sq_le_two) hδ
  refine bound.trans (probOf_mono (replyPoolLaw_isProbabilityVector hlaw n).1
    fun ω close A hA => ?_)
  have near := close ⟨A, hA⟩
  rw [← S.gap_eq_weightedRate, ← S.gap_eq_weightedRate] at near
  refine near.trans (Real.sqrt_le_sqrt ?_)
  rw [mul_div_mul_left _ _ (two_ne_zero' ℝ)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  -- `log(2 |𝒜| / δ) ≤ d log(|Y| + 1) + log(2 / δ)` by the Sauer-Shelah lemma.
  have members : (0 : ℝ) < #𝒜 := Nat.cast_pos.2 (card_pos.2 ⟨A, hA⟩)
  have sauer : (#𝒜 : ℝ) ≤ ((Fintype.card Y : ℝ) + 1) ^ 𝒜.vcDim := by
    exact_mod_cast card_le_pow_vcDim 𝒜
  rw [Fintype.card_coe, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  calc 2 * (#𝒜 : ℝ) / δ = #𝒜 * (2 / δ) := by ring
    _ ≤ ((Fintype.card Y : ℝ) + 1) ^ 𝒜.vcDim * (2 / δ) :=
        mul_le_mul_of_nonneg_right sauer (by positivity)

/-- **Open here: the uniform bound without the logarithm of the alphabet.** There is one constant
`C` that works for all finite reply sets, all groupings, all reply laws and all families `𝒜` of
yes/no axes. With probability at least `1 - δ`, every plug-in gap of the family lies within
`C √((d + log(2 / δ)) / n)` of its population gap, where `d` is the VC dimension of `𝒜`.

The radius depends on the number `n` of sampled replies per group, but not on the number `|Y|` of
possible replies or on the number of axes. So the statement is the finite form of a bound for
infinite families. On a finite reply set an infinite family of yes/no axes has only finitely many
distinct members, and `𝒜` lists them. For the sample of one group the bound is known (Talagrand,
1994; also by chaining from the packing bound of Haussler, 1995). We expect the version for gaps to
follow from the same chaining argument, applied to the weighted sum over all replies that defines
the plug-in gap. A union bound over the `N` groups would not be enough, because it would add `log N`
to the radius. We have formalized neither proof. Nothing uses this statement. `uniform_vc_bound`
proves the version with an extra factor `log(|Y| + 1)` on `d`. -/
def VCUniformGapBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (B Y : Type) [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
    (law : B → Y → ℝ), (∀ b, IsProbabilityVector (law b)) →
      ∀ (S : Split B) (𝒜 : Finset (Finset Y)) (n : ℕ), 0 < n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        1 - δ ≤ probOf (replyPoolLaw law n) (fun ω => ∀ A ∈ 𝒜,
          |S.gap (viewScore id A) (empiricalLaw ω) - S.gap (viewScore id A) law| ≤
            C * √((𝒜.vcDim + Real.log (2 / δ)) / n))

/-! ### Example: thresholds -/

/-- **Threshold questions have VC dimension at most `1`.** On `N` ordered replies, ask whether the
reply is at most `k`, for each `k`. The family has `N` members, but no two replies receive every
pattern of answers: a threshold that accepts the larger reply accepts the smaller one. So
`uniform_vc_bound` pays `log(N + 1)` where the bound over all questions pays `N log 2`. -/
theorem thresholds_vcDim (N : ℕ) :
    #(univ.image fun k : Fin N => Iic k) = N ∧ (univ.image fun k : Fin N => Iic k).vcDim ≤ 1 := by
  refine ⟨?_, Finset.sup_le fun s shattered => ?_⟩
  · have distinct : Function.Injective fun k : Fin N => Iic k := fun k l same => by
      have members : ∀ i, i ≤ k ↔ i ≤ l := fun i => by
        simpa only [mem_Iic] using Finset.ext_iff.1 same i
      exact le_antisymm ((members k).1 le_rfl) ((members l).2 le_rfl)
    rw [card_image_of_injective _ distinct, card_univ, Fintype.card_fin]
  by_contra two
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.1 (not_le.1 two)
  wlog lt : a < b generalizing a b
  · exact this b hb a ha ne.symm (lt_of_le_of_ne (not_lt.1 lt) ne.symm)
  -- A threshold that accepts `b` alone in `s` would also accept `a`.
  obtain ⟨A, hA, only⟩ := mem_shatterer.1 shattered (singleton_subset_iff.2 hb)
  obtain ⟨k, -, rfl⟩ := mem_image.1 hA
  have accepts : b ∈ s ∩ Iic k := only ▸ mem_singleton_self b
  have also : a ∈ s ∩ Iic k :=
    mem_inter.2 ⟨ha, mem_Iic.2 (lt.le.trans (mem_Iic.1 (mem_inter.1 accepts).2))⟩
  rw [only, mem_singleton] at also
  exact ne also

end LeanInterp.DifferentialTreatment.UniformDiscovery
