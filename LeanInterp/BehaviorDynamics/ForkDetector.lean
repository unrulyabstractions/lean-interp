import LeanInterp.BehaviorDynamics.ForkLocalization

/-!
# Locating forking steps at decoding time (Result 3)

`ForkLocalization.lean` shows that a few forking steps carry the Gini-Simpson loss of one
generation. Here we show how to find them while decoding. At each prefix, the expected loss of the
next step depends only on the next-token distribution and on the defaults of the children. Given
the children's defaults, the detector needs no further lookahead. Estimating those defaults still
requires sampling continuations of each child.

The **cell** of a text `y` at time `t` is the set of texts that share `y`'s prefix of length `t`.
The **forking magnitude** `Δ(b)` of Eq. B.26 (Appendix B.7) is the KL divergence of the default
after branch `b` from the default before it.

* `giniSimpson_sub_sum_eq`, `giniSimpson_jensen_gap`, `nextStepLoss`: at a fork with weights `w`
  and children's defaults `c`, the fall of the Gini-Simpson index is
  `∑_b w_b ‖c_b - m‖²`, where `m = ∑_b w_b c_b` is the default before the fork.
* `nextStepLoss_le_two_mul_forkingMagnitude`, `nextStepLoss_le_two_mul_entropy`: the local loss is
  at most twice the expected forking magnitude, and so at most twice the entropy of the next token.
* `children`, `childProb`: the one-token extensions of a prefix and their next-token
  probabilities, read off a prefix filtration.
* `eq_sum_childProb_smul`, `condExp_stepSq_eq_children`, `local_giniSimpson_loss`: **the local
  formula.** On a prefix filtration, a vector martingale at a prefix is the `childProb`-weighted
  mean of its children. The conditional expected squared jump at the prefix is
  `∑_children p(child) ‖M_child - M_prefix‖²`, and it equals the fall of the Gini-Simpson index.
* `expected_stepSq_eq_condExp`: the expected squared jump of step `t` is the average of the local
  losses over the prefixes of length `t`.
-/

namespace LeanInterp.BehaviorDynamics

open Finset Real LeanInterp.Homogenization

variable {n : ℕ}

/-! ### The loss at one fork -/

section Fork

variable {β : Type*}

/-- **The Gini-Simpson loss at a fork.** Let the branches `b ∈ s` have weights `w b` that add up
to `1`, defaults `c b` after them, and `m = ∑_b w_b c_b` the default before them. Then
`GS(m) - ∑_b w_b GS(c_b) = ∑_b w_b ‖c_b - m‖²`. The fall of the index is the weighted spread of
the children around the parent. -/
theorem giniSimpson_sub_sum_eq (s : Finset β) (w : β → ℝ) (c : β → Fin n → ℝ) (m : Fin n → ℝ)
    (hw : ∑ b ∈ s, w b = 1) (hm : m = ∑ b ∈ s, w b • c b) :
    giniSimpson m - ∑ b ∈ s, w b * giniSimpson (c b) =
      ∑ b ∈ s, w b * ∑ i, (c b i - m i) ^ 2 := by
  have hmi : ∀ i, ∑ b ∈ s, w b * c b i = m i := fun i => by
    rw [hm, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  have hexpand : ∀ b, w b * ∑ i, (c b i - m i) ^ 2 =
      w b * ∑ i, c b i ^ 2 - 2 * ∑ i, m i * (w b * c b i) + w b * ∑ i, m i ^ 2 := fun b => by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hcross : ∑ b ∈ s, ∑ i, m i * (w b * c b i) = ∑ i, m i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, hmi, sq]
  rw [sum_congr rfl fun b _ => hexpand b, sum_add_distrib, sum_sub_distrib, ← mul_sum, hcross,
    ← sum_mul, hw]
  simp only [giniSimpson, mul_sub, mul_one, sum_sub_distrib, hw]
  ring

/-- **The local loss at a fork**: `∑_b w_b ‖c_b - m‖²`, where `m = forkDefault w c` is the default
before the fork. It needs only the next-token distribution `w` and the children's defaults `c`. -/
noncomputable def nextStepLoss [Fintype β] (w : β → ℝ) (c : β → Fin n → ℝ) : ℝ :=
  ∑ b, w b * ∑ i, (c b i - forkDefault w c i) ^ 2

/-- **The local loss is the Jensen gap of the Gini-Simpson index.** When the weights add up to
`1`, `GS(forkDefault w c) - ∑_b w_b GS(c_b) = nextStepLoss w c`. -/
theorem giniSimpson_jensen_gap [Fintype β] {w : β → ℝ} (hw : ∑ b, w b = 1)
    (c : β → Fin n → ℝ) :
    giniSimpson (forkDefault w c) - ∑ b, w b * giniSimpson (c b) = nextStepLoss w c :=
  giniSimpson_sub_sum_eq univ w c _ hw rfl

/-- **Squared distance is at most twice the KL divergence** for probability vectors `p` and `q`,
when `p` has full support. Pinsker's inequality (`pinsker_finite`) and `‖x‖₂ ≤ ‖x‖₁`. -/
theorem sum_sq_sub_le_two_mul_klDiv {p q : Fin n → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hpos : ∀ i, 0 < p i) :
    ∑ i, (q i - p i) ^ 2 ≤ 2 * klDiv q p := by
  have hpin := pinsker_finite hp hq hpos
  have hl1 : ∑ i, (q i - p i) ^ 2 ≤ (∑ i, |q i - p i|) ^ 2 := by
    have h := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => |q i - p i|)
      fun i _ => abs_nonneg _
    simpa only [sq_abs] using h
  rw [totalVariationDist] at hpin
  nlinarith

variable [Fintype β] {w : β → ℝ} {c : β → Fin n → ℝ}

/-- **The local loss is at most twice the expected forking magnitude** (Eq. B.26). Let the
next-token distribution `w` and the children's defaults `c b` be probability vectors, as under a
one-hot characterization, and let the parent default have full support. Then
`nextStepLoss w c ≤ 2 ∑_b w_b Δ(b)`. The paper's forking magnitude is a KL divergence. Our local
loss is a squared distance. A large local loss still forces a large expected magnitude. -/
theorem nextStepLoss_le_two_mul_forkingMagnitude (hw : IsProbabilityVector w)
    (hc : ∀ b, IsProbabilityVector (c b)) (hpos : ∀ i, 0 < forkDefault w c i) :
    nextStepLoss w c ≤ 2 * ∑ b, w b * forkingMagnitude (forkDefault w c) (c b) := by
  have hm : IsProbabilityVector (forkDefault w c) :=
    ⟨fun i => (hpos i).le, forkDefault_sum hw hc⟩
  rw [nextStepLoss, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [forkingMagnitude_of_sum_one hm.2 (hc b).2]
  have h := mul_le_mul_of_nonneg_left (sum_sq_sub_le_two_mul_klDiv hm (hc b) hpos) (hw.1 b)
  linarith

/-- **A low-entropy next token cannot fork much.** Under the hypotheses of
`nextStepLoss_le_two_mul_forkingMagnitude`, the local loss is at most twice the Shannon entropy
of the next-token distribution. Each branch obeys `Δ(b) ≤ -ln w_b` (Appendix B.8,
`forkingMagnitude_le_neg_log`). -/
theorem nextStepLoss_le_two_mul_entropy (hw : IsProbabilityVector w)
    (hc : ∀ b, IsProbabilityVector (c b)) (hpos : ∀ i, 0 < forkDefault w c i) :
    nextStepLoss w c ≤ 2 * shannonEntropy w := by
  refine (nextStepLoss_le_two_mul_forkingMagnitude hw hc hpos).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) zero_le_two
  rcases (hw.1 b).lt_or_eq with hb | hb
  · have h := mul_le_mul_of_nonneg_left (forkingMagnitude_le_neg_log hw hc hb) hb.le
    rw [negMulLog]
    linarith
  · rw [← hb, zero_mul, negMulLog_zero]

end Fork

/-! ### The local formula on a prefix filtration -/

section Tree

variable {Ω S : Type*} [Fintype Ω] {F : PrefixFiltration Ω S} {P : Ω → ℝ}

/-- Under full support the cell of a prefix has positive mass. -/
theorem cell_mass_pos (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) : 0 < ∑ z ∈ F.cell t y, P z :=
  sum_pos (fun z _ => hP z) ⟨y, F.mem_cell_self t y⟩

variable {M : ℕ → Ω → Fin n → ℝ}

/-- A vector martingale is constant on each cell. -/
theorem eq_of_mem_cell (hM : ∀ i, IsMartingale F P fun t y => M t y i) {t : ℕ} {y z : Ω}
    (hz : z ∈ F.cell t y) : M t z = M t y := by
  classical
  have h : F.pre t z = F.pre t y := by
    simpa only [PrefixFiltration.cell, mem_filter, mem_univ, true_and] using hz
  exact funext fun i => (hM i).adapted t z y h

/-- **The expected loss of a step is the average local loss.** The expected squared jump of step
`t` is the `P`-average over texts of the local loss at their prefix of length `t`. So the steps
that carry the loss (Result 1) are the prefixes with a large local loss. -/
theorem expected_stepSq_eq_condExp (hP : ∀ y, 0 ≤ P y) (t : ℕ) :
    ∑ y, P y * stepSq M t y = ∑ y, P y * F.condExp P (stepSq M t) t y := by
  have h := F.condExp_mul hP (stepSq M t) (PrefixFiltration.known_const t 1)
  simp only [mul_one] at h
  exact h.symm

variable [DecidableEq S]

/-- **The children of a prefix**: the prefixes of length `t + 1` of the texts that extend the
prefix of `y` of length `t`. Each child is one possible next token. -/
noncomputable def children (F : PrefixFiltration Ω S) (t : ℕ) (y : Ω) : Finset S :=
  (F.cell t y).image (F.pre (t + 1))

/-- **The next-token probability of a child** `s` of the prefix of `y` of length `t`: the mass of
the texts through `s`, divided by the mass of the texts through the prefix. -/
noncomputable def childProb (F : PrefixFiltration Ω S) (P : Ω → ℝ) (t : ℕ) (y : Ω) (s : S) :
    ℝ :=
  (∑ z ∈ F.cell t y with F.pre (t + 1) z = s, P z) / ∑ z ∈ F.cell t y, P z

/-- **Grouping a sum over a prefix by its children.** If `f z` depends only on the child that `z`
passes through, the weighted sum of `f` over the prefix is a sum over the children. -/
theorem sum_cell_eq_sum_children {t : ℕ} {y : Ω} (f : Ω → ℝ) (g : S → ℝ)
    (hfg : ∀ z ∈ F.cell t y, f z = g (F.pre (t + 1) z)) :
    ∑ z ∈ F.cell t y, P z * f z =
      ∑ s ∈ children F t y, (∑ z ∈ F.cell t y with F.pre (t + 1) z = s, P z) * g s := by
  rw [← sum_fiberwise_of_maps_to fun z hz => mem_image_of_mem (F.pre (t + 1)) hz]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [mem_filter] at hz
  rw [hfg z hz.1, hz.2]

/-- **The next-token probabilities add up to `1`** under full support. -/
theorem sum_childProb (hP : ∀ y, 0 < P y) (t : ℕ) (y : Ω) :
    ∑ s ∈ children F t y, childProb F P t y s = 1 := by
  have h := sum_cell_eq_sum_children (F := F) (P := P) (t := t) (y := y) (fun _ => 1)
    (fun _ : S => (1 : ℝ)) fun _ _ => rfl
  simp only [mul_one] at h
  simp only [childProb, ← sum_div, ← h]
  exact div_self (cell_mass_pos hP t y).ne'

/-- **The default at a prefix is the mean of its children** (Appendix B.8, `forkDefault`, on a
prefix filtration). Let every axis of `M` be a martingale, `P` have full support, and let `c s` be
the value of `M` at time `t + 1` on the texts through the child `s`. Then
`M_t(y) = ∑_children p(child) c(child)`. -/
theorem eq_sum_childProb_smul (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) {t : ℕ} (y : Ω) (c : S → Fin n → ℝ)
    (hc : ∀ z, M (t + 1) z = c (F.pre (t + 1) z)) :
    M t y = ∑ s ∈ children F t y, childProb F P t y s • c s := by
  classical
  funext i
  -- The indicator of the cell of `y` is known at time `t`.
  have hind : F.Known t fun z => if F.pre t z = F.pre t y then (1 : ℝ) else 0 :=
    PrefixFiltration.known_indicator _ fun a b h => by rw [h]
  -- So the martingale step, summed over the cell, is `0`.
  have hstep := (hM i).step t _ hind
  have hcell : ∑ z ∈ F.cell t y, P z * (M (t + 1) z i - M t z i) = 0 := by
    rw [← hstep]
    simp only [PrefixFiltration.cell, sum_filter, mul_ite, mul_one, mul_zero]
    convert rfl
  have hnow : ∑ z ∈ F.cell t y, P z * M t z i = (∑ z ∈ F.cell t y, P z) * M t y i := by
    rw [sum_mul]
    exact sum_congr rfl fun z hz => by rw [eq_of_mem_cell hM hz]
  have hnext := sum_cell_eq_sum_children (P := P) (t := t) (y := y) (fun z => M (t + 1) z i)
    (fun s => c s i) fun z _ => by rw [hc z]
  simp only [mul_sub, sum_sub_distrib, sub_eq_zero, hnow, hnext] at hcell
  -- Divide by the mass of the cell.
  have hden := (cell_mass_pos (F := F) hP t y).ne'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, childProb, div_mul_eq_mul_div,
    ← sum_div, hcell]
  field_simp

/-- **The local formula for the expected squared jump.** Let every axis of `M` be a martingale
(only its adaptedness is used), and let `c s` be its value at time `t + 1` on the texts through
the child `s`. Then the conditional expected squared jump at the prefix of `y` is
`∑_children p(child) ‖c(child) - M_t(y)‖²`. -/
theorem condExp_stepSq_eq_children (hM : ∀ i, IsMartingale F P fun t y => M t y i) {t : ℕ}
    (y : Ω) (c : S → Fin n → ℝ) (hc : ∀ z, M (t + 1) z = c (F.pre (t + 1) z)) :
    F.condExp P (stepSq M t) t y =
      ∑ s ∈ children F t y, childProb F P t y s * ∑ i, (c s i - M t y i) ^ 2 := by
  rw [PrefixFiltration.condExp, sum_cell_eq_sum_children (stepSq M t)
    (fun s => ∑ i, (c s i - M t y i) ^ 2) fun z hz => by
      rw [stepSq, hc z, eq_of_mem_cell hM hz], sum_div]
  exact sum_congr rfl fun s _ => by rw [childProb, div_mul_eq_mul_div]

/-- **Result 3: the local loss is computable at decoding time.** Under full support, the
conditional expected squared jump at the prefix of `y` equals the fall of the Gini-Simpson index
from the prefix to its children:
`GS(M_t(y)) - ∑_children p(child) GS(c(child)) = E[‖M_{t+1} - M_t‖² | prefix]`. Both sides use
only the next-token probabilities and the children's values. -/
theorem local_giniSimpson_loss (hM : ∀ i, IsMartingale F P fun t y => M t y i)
    (hP : ∀ y, 0 < P y) {t : ℕ} (y : Ω) (c : S → Fin n → ℝ)
    (hc : ∀ z, M (t + 1) z = c (F.pre (t + 1) z)) :
    giniSimpson (M t y) - ∑ s ∈ children F t y, childProb F P t y s * giniSimpson (c s) =
      F.condExp P (stepSq M t) t y := by
  rw [condExp_stepSq_eq_children hM y c hc]
  exact giniSimpson_sub_sum_eq _ _ c _ (sum_childProb hP t y) (eq_sum_childProb_smul hM hP y c hc)

end Tree

end LeanInterp.BehaviorDynamics
