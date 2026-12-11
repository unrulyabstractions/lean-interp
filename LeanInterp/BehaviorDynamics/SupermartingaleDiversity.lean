import LeanInterp.BehaviorDynamics.Supermartingale
import LeanInterp.Homogenization.PopulationsBudgets

/-!
# The diversity of the default behavior falls along a text

`Supermartingale.lean` proves that a concave function of a vector martingale is a
supermartingale. Here we apply it to the pull of the Homogenization paper (Rios-Sialer,
Appendix B.7). A **behavior characterization** `B` scores each text on `n` axes, each score in
`[0, 1]`. Its **default behavior** is the mean score vector. The **pull** at time `t` on the text
`y` (`pullProcess`) is the mean score vector over the texts that share `y`'s prefix of length
`t`. Each axis of the pull is a martingale. A characterization is **one-hot** when every text
scores `1` on one axis and `0` on the others. The **behavior profile** of a vector `v` is
`v / ∑ᵢ vᵢ`. We take three diversities.

* **Shannon entropy** `H(q) = -∑ᵢ qᵢ ln qᵢ`, concave on nonnegative vectors
  (`concaveOn_shannonEntropy`). Under a one-hot characterization the pull is a probability
  vector, so this is the entropy of the behavior profile (`pull_profileEntropy_isSupermartingale`).
* **The Gini-Simpson index** `1 - ∑ᵢ qᵢ²` (`giniSimpson`, Eq. B.30).
* **The binary deviance of one axis** `2q(1 - q)` (`binaryAxisDeviance`), concave in `q`.

Each is a supermartingale along the text: the expected diversity of what can still happen never
rises. We also measure the fall. For Gini-Simpson the conditional expected fall at a step is the
conditional expected squared step of the pull (`condExp_giniSimpson_step`). For Shannon it is the
conditional expected KL divergence (`condExp_shannonEntropy_step`). Each fall is zero exactly
when the pull does not move at that step (`giniSimpson_fall_eq_zero_iff`,
`shannon_fall_eq_zero_iff`). Summed along the text the falls recover the budgets of Appendix
B.9.2. A **budget** writes a quantity at the prompt as a sum of expected steps along the text.
`giniSimpson_fall_budget` equates the summed Gini-Simpson falls with the deviance budget
`deviance_budget`, and `shannon_fall_budget` equates the summed Shannon falls with
`entropy_budget`.

Standing hypotheses of the budgets, as in `deviance_budget`: `hP`, full support; `hP1`, total
mass `1`; `hroot`, all texts share the prompt at time `0`; `hB`, the prefix of length `N` fixes
every score.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real PrefixFiltration LeanInterp.Homogenization

variable {Ω S : Type*} [Fintype Ω] {n : ℕ} {F : PrefixFiltration Ω S} {P : Ω → ℝ}

/-! ### Three concave diversities -/

section Concave

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The vectors with nonnegative entries form a convex set. -/
theorem convex_nonneg_vectors : Convex ℝ {q : ι → ℝ | ∀ i, 0 ≤ q i} :=
  fun x hx y hy a b ha hb _ i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- **Shannon entropy is concave on nonnegative vectors.** Each term `negMulLog qᵢ` is concave
(Mathlib's `concaveOn_negMulLog`), and a sum of concave terms is concave. -/
theorem concaveOn_shannonEntropy :
    ConcaveOn ℝ {q : ι → ℝ | ∀ i, 0 ≤ q i} (shannonEntropy (A := ι)) := by
  refine ⟨convex_nonneg_vectors, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [shannonEntropy, smul_eq_mul, mul_sum, ← sum_add_distrib, Pi.add_apply,
    Pi.smul_apply]
  exact sum_le_sum fun i _ => by
    simpa only [smul_eq_mul] using
      concaveOn_negMulLog.2 (Set.mem_Ici.2 (hx i)) (Set.mem_Ici.2 (hy i)) ha hb hab

/-- **The binary deviance** `2q(1 - q)` of a share `q`. A binary axis with mean `q` has this
expected squared distance between two independent draws. -/
def binaryAxisDeviance (q : ℝ) : ℝ := 2 * q * (1 - q)

omit [Fintype ι] in
/-- **The binary deviance of one axis is concave** on all vectors. Mixing two vectors with
weights `a` and `b` gains exactly `2ab(xᵢ - yᵢ)²`. -/
theorem concaveOn_binaryAxisDeviance (i : ι) :
    ConcaveOn ℝ Set.univ fun q : ι → ℝ => binaryAxisDeviance (q i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [binaryAxisDeviance, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]

end Concave

/-! ### Result 2 for any vector martingale -/

section VectorMartingale

variable {ι : Type*} [Fintype ι] {M : ℕ → Ω → ι → ℝ}

/-- **Shannon entropy of a nonnegative vector martingale is a supermartingale.** This is
`concave_isSupermartingale` with `concaveOn_shannonEntropy`. -/
theorem shannon_isSupermartingale (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (hM0 : ∀ t y i, 0 ≤ M t y i) :
    IsSupermartingale F P fun t y => shannonEntropy (M t y) :=
  concave_isSupermartingale hM hP concaveOn_shannonEntropy fun t y => hM0 t y

omit [Fintype ι] in
/-- **The binary deviance of each axis of a vector martingale is a supermartingale.** -/
theorem binaryAxisDeviance_isSupermartingale (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (i : ι) :
    IsSupermartingale F P fun t y => binaryAxisDeviance (M t y i) :=
  concave_isSupermartingale hM hP (concaveOn_binaryAxisDeviance i) fun _ _ => Set.mem_univ _

/-- **Result 3 for the binary deviance.** The conditional expected binary deviance one step
ahead is the current one minus twice the conditional expected squared step of the axis. -/
theorem condExp_binaryAxisDeviance_step {X : ℕ → Ω → ℝ} (hX : IsMartingale F P X)
    (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => binaryAxisDeviance (X (t + 1) z)) t y
      = binaryAxisDeviance (X t y) - 2 * F.condExp P (fun z => (X (t + 1) z - X t z) ^ 2) t y := by
  have hexpand : (fun z => binaryAxisDeviance (X (t + 1) z))
      = fun z => 2 * X (t + 1) z - 2 * X (t + 1) z ^ 2 :=
    funext fun z => by rw [binaryAxisDeviance]; ring
  rw [hexpand, condExp_sub, condExp_const_mul, condExp_const_mul (f := fun z => X (t + 1) z ^ 2),
    hX.condExp_sq_step hP]
  change 2 * F.condExp P (X (t + 1)) t y - _ = _
  rw [hX.condExp_succ hP, binaryAxisDeviance]
  ring

end VectorMartingale

/-! ### Gini-Simpson: the fall is the squared step -/

section GiniSimpson

variable {M : ℕ → Ω → Fin n → ℝ}

/-- **Result 3 for Gini-Simpson, conditional form.** The conditional expected Gini-Simpson index
one step ahead is the current index minus the conditional expected squared step:
`E[GS(M_{t+1}) | F_t] = GS(M_t) - E[‖M_{t+1} - M_t‖² | F_t]`. -/
theorem condExp_giniSimpson_step (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) :
    F.condExp P (fun z => giniSimpson (M (t + 1) z)) t y
      = giniSimpson (M t y) - F.condExp P (fun z => ∑ i, (M (t + 1) z i - M t z i) ^ 2) t y := by
  simp only [giniSimpson]
  rw [condExp_sub, condExp_of_known hP (known_const t 1), condExp_sum_sq_step hM hP]
  ring

/-- **Result 2 for Gini-Simpson.** The Gini-Simpson index of a vector martingale is a
supermartingale: its fall is an expected square. No convexity argument is needed. -/
theorem giniSimpson_isSupermartingale (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) : IsSupermartingale F P fun t y => giniSimpson (M t y) where
  adapted t y z h := by simp only [vector_eq_of_pre_eq hM h]
  condExp_le t y := by
    rw [condExp_giniSimpson_step hM hP]
    exact sub_le_self _ (condExp_nonneg (fun z => (hP z).le)
      (fun z => sum_nonneg fun i _ => sq_nonneg _) t y)

/-- **Result 4 for Gini-Simpson: no expected fall means no step.** The conditional expected fall
of the Gini-Simpson index at time `t` is zero exactly when `M_{t+1} = M_t` on every text that
shares the prefix. Under full support this is "almost surely given `F_t`": the step does not
fork. -/
theorem giniSimpson_fall_eq_zero_iff (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) :
    giniSimpson (M t y) - F.condExp P (fun z => giniSimpson (M (t + 1) z)) t y = 0
      ↔ ∀ z, F.pre t z = F.pre t y → M (t + 1) z = M t z := by
  rw [condExp_giniSimpson_step hM hP, sub_sub_cancel]
  exact condExp_sum_sq_step_eq_zero_iff hP t y

/-- **Result 3 for Gini-Simpson, unconditional form.** The expected fall of the Gini-Simpson
index at step `t` is the expected squared step: `E[GS(M_t)] - E[GS(M_{t+1})] = E‖M_{t+1} - M_t‖²`.
-/
theorem expected_giniSimpson_fall (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) (t : ℕ) :
    ∑ y, P y * giniSimpson (M t y) - ∑ y, P y * giniSimpson (M (t + 1) y)
      = ∑ y, P y * ∑ i, (M (t + 1) y i - M t y i) ^ 2 := by
  have hP0 : ∀ y, 0 ≤ P y := fun y => (hP y).le
  rw [← expect_condExp (F := F) hP0 (fun z => giniSimpson (M (t + 1) z)) t,
    ← expect_condExp (F := F) hP0 (fun z => ∑ i, (M (t + 1) z i - M t z i) ^ 2) t,
    ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [condExp_giniSimpson_step hM hP]
  ring

end GiniSimpson

/-! ### Result 2 on the pull of a behavior characterization -/

section Pull

variable {B : BehaviorCharacterization Ω n}

/-- Every axis of the pull is a martingale (Eq. B.31), restated under full support to match the
hypothesis `hM` of `concave_isSupermartingale`. -/
theorem pull_axes_isMartingale (hP : ∀ y, 0 < P y) :
    ∀ i, IsMartingale F P fun t y => pullProcess F P B t y i :=
  pullProcess_isMartingale fun y => (hP y).le

/-- The pull has nonnegative entries: it averages scores in `[0, 1]`. -/
theorem pullProcess_nonneg (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) (i : Fin n) :
    0 ≤ pullProcess F P B t y i :=
  condExp_nonneg (fun z => (hP z).le) (fun z => (B.score_mem z i).1) t y

/-- **The entropy of the pull is a supermartingale.** Along a text, the expected Shannon entropy
of the default behavior of the continuations never rises. -/
theorem pull_shannon_isSupermartingale (hP : ∀ y, 0 < P y) :
    IsSupermartingale F P fun t y => shannonEntropy (pullProcess F P B t y) :=
  shannon_isSupermartingale (pull_axes_isMartingale hP) hP fun t y i => pullProcess_nonneg hP t y i

/-- **Under a one-hot characterization, the entropy of the behavior profile is a
supermartingale.** The pull adds up to `1` (`pullProcess_sum_one`), so it is its own profile.
`profileEntropy_not_supermartingale` shows that the one-hot hypothesis cannot be dropped. -/
theorem pull_profileEntropy_isSupermartingale (hP : ∀ y, 0 < P y) (hone : IsOneHot B) :
    IsSupermartingale F P fun t y => profileEntropy (pullProcess F P B t y) := by
  have hprofile : ∀ t y, profileEntropy (pullProcess F P B t y)
      = shannonEntropy (pullProcess F P B t y) := fun t y => by
    have hself : profile (pullProcess F P B t y) = pullProcess F P B t y := funext fun i => by
      rw [Homogenization.profile, pullProcess_sum_one hP hone t y, div_one]
    rw [profileEntropy, hself]
  simp only [hprofile]
  exact pull_shannon_isSupermartingale hP

/-- **The Gini-Simpson index of the pull is a supermartingale.** -/
theorem pull_giniSimpson_isSupermartingale (hP : ∀ y, 0 < P y) :
    IsSupermartingale F P fun t y => giniSimpson (pullProcess F P B t y) :=
  giniSimpson_isSupermartingale (pull_axes_isMartingale hP) hP

/-- **The binary deviance of each axis of the pull is a supermartingale.** -/
theorem pull_binaryAxisDeviance_isSupermartingale (hP : ∀ y, 0 < P y) (i : Fin n) :
    IsSupermartingale F P fun t y => binaryAxisDeviance (pullProcess F P B t y i) :=
  binaryAxisDeviance_isSupermartingale (pull_axes_isMartingale hP) hP i

end Pull

/-! ### Result 3 summed: the falls recover the budgets of Appendix B.9.2 -/

section Budgets

variable {B : BehaviorCharacterization Ω n}

/-- **The Gini-Simpson falls add up to the deviance budget.** Under the standing hypotheses of
`deviance_budget` (Eq. B.32), the expected falls of the Gini-Simpson index of the pull along the
text sum to `n` times the mean squared deviance `E[∂(y | x_0)²]` at the prompt `x_0`. The
deviance `∂` is a root mean square over the `n` axes, which explains the factor `n`. Each fall
is an expected squared step, and `deviance_budget` sums the squared steps. -/
theorem giniSimpson_fall_budget (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i)
    (hn : 0 < n) :
    ∑ t ∈ range N, (∑ y, P y * giniSimpson (pullProcess F P B t y)
        - ∑ y, P y * giniSimpson (pullProcess F P B (t + 1) y))
      = n * ∑ y, P y * deviance B (promptDefault P B) y ^ 2 := by
  rw [deviance_budget hP hP1 hroot hB hn, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [expected_giniSimpson_fall (pull_axes_isMartingale hP) hP t, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [rms_sq hn]
  simp only [Pi.sub_apply]
  field_simp

/-- **Under a one-hot characterization the Gini-Simpson falls add up to the Gini-Simpson index
of the prompt's default.** At the end the pull is one-hot, with index `0`. -/
theorem giniSimpson_fall_budget_oneHot (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i)
    (hone : IsOneHot B) :
    ∑ t ∈ range N, (∑ y, P y * giniSimpson (pullProcess F P B t y)
        - ∑ y, P y * giniSimpson (pullProcess F P B (t + 1) y))
      = giniSimpson (promptDefault P B) := by
  rw [sum_range_sub' (fun t => ∑ y, P y * giniSimpson (pullProcess F P B t y))]
  have hstart : ∑ y, P y * giniSimpson (pullProcess F P B 0 y)
      = giniSimpson (promptDefault P B) := by
    simp only [pullProcess_zero hroot hP1, ← sum_mul, hP1, one_mul]
  have hend : ∑ y, P y * giniSimpson (pullProcess F P B N y) = 0 := by
    refine sum_eq_zero fun y _ => ?_
    rw [pullProcess_terminal hP hB y, giniSimpson]
    simp only [hone.score_sq, hone.sum_score, sub_self, mul_zero]
  rw [hstart, hend, sub_zero]

/-- **The Shannon falls add up to the entropy budget** (Eq. B.33). Under a one-hot
characterization and the standing hypotheses, the expected falls of the entropy of the pull sum
to the entropy of the prompt's default. Each fall is an expected KL divergence
(`expected_shannon_fall`), and `entropy_budget` sums those. -/
theorem shannon_fall_budget (hP : ∀ y, 0 < P y) (hP1 : ∑ y, P y = 1)
    (hroot : ∀ y z, F.pre 0 y = F.pre 0 z) {N : ℕ} (hB : ∀ i, F.Known N fun z => B.score z i)
    (hone : IsOneHot B) :
    ∑ t ∈ range N, (∑ y, P y * shannonEntropy (pullProcess F P B t y)
        - ∑ y, P y * shannonEntropy (pullProcess F P B (t + 1) y))
      = shannonEntropy (promptDefault P B) := by
  rw [entropy_budget hP hP1 hroot hB hone]
  exact sum_congr rfl fun t _ => expected_shannon_fall (pull_axes_isMartingale hP) hP
    (fun t y i => pullProcess_nonneg hP t y i) t

end Budgets

end LeanInterp.BehaviorDynamics
