import LeanInterp.DifferentialTreatment.Discovery
import LeanInterp.DifferentialTreatment.LawBasics
import LeanInterp.DifferentialTreatment.Selection

/-!
# Searching over groups of prompts: the setting (CDT paper, Section 3, our addition)

A **reply law** gives the probability of each reply. A **behavior characterization** `Λ` scores
each reply from `0` to `1` on a list of questions, called **axes**. The **rate** of an axis is its
mean score. The **behavior law** `β^Λ` is the distribution of the scores.

The paper searches for a user group and a behavior characterization together:

  `(U*, Λ*) = argmax D(β^Λ_{X^U}, β^Λ_{X^¬U})`, over groups `U` and characterizations `Λ`.

Here `X^U` is the prompt distribution of the group `U`, and `X^¬U` is that of the rest. `D` is a
divergence between behavior laws, for example the total variation.

`Discovery.lean` fixes the group and searches over `Λ`. The `GroupSearch*` files study the other
half: how hard is it to find the group? We take the widest case. A **group** is any set `S` of
prompts, and the rest is every other prompt. Each prompt `x` has a weight `w x > 0`, its share of
the traffic, and its own reply law `llm x`.

This file fixes the vocabulary and proves two facts that the other files use.

* **The gap is a difference of weighted averages** (`axisMean_subsetReplyLaw_sub`). The rate of an
  axis under a group's reply law is the weighted average of the rates of the group's prompts.
* **One formula for the gap** (`splitGap_eq`). Let `d x` be how far prompt `x`'s rate lies above
  the average of all prompts. Then the gap of `S` is `(∑_{x ∈ S} w x * d x) * T / (W * W')`, with
  `W`, `W'` and `T` the weights of the group, of the rest and of all prompts.

Searching for a subset with an unusual behavior is **subgroup discovery** (Klösgen 1996,
Wrobel 1997). The definitions here are the special case where every subset is allowed.

## Main declarations

* `mass`, `groupMean`, `splitGap`: weight, weighted average, and one-versus-rest gap.
* `subsetPrompts`, `subsetReplyLaw`, `splitTV`: the reply law of a group and the total variation
  between a group and the rest.
* `IsSplit`, `IsBestGroup`, `IsLocalBest`, `exists_isBestGroup`: the search problem.
* `axisMean_subsetReplyLaw_sub`, `splitGap_eq`, `splitTV_eq_sum`, `splitTV_coin`.
-/

namespace LeanInterp.DifferentialTreatment.GroupSearch

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

/-! ### Weighted averages over a group of prompts -/

/-- The **mass** of a set of prompts: the sum of the weights of its members. This is `groupMass` of
`LawBasics.lean`. -/
abbrev mass (w : X → ℝ) (S : Finset X) : ℝ := groupMass w S

/-- The **group average** of a rate `r`: the average of `r` over the prompts of `S`, weighted by
`w`. It is `0` on the empty set. -/
noncomputable def groupMean (w r : X → ℝ) (S : Finset X) : ℝ := (∑ x ∈ S, w x * r x) / mass w S

/-- The **one-versus-rest gap** of a rate `r` on the group `S`: the average over `S` minus the
average over every other prompt. -/
noncomputable def splitGap (w r : X → ℝ) (S : Finset X) : ℝ :=
  groupMean w r S - groupMean w r Sᶜ

omit [Fintype X] [DecidableEq X] in
/-- A nonempty set of prompts has positive weight. -/
theorem mass_pos {w : X → ℝ} (hw : ∀ x, 0 < w x) {S : Finset X} (hS : S.Nonempty) :
    0 < mass w S :=
  sum_pos (fun x _ => hw x) hS

/-- The weights of a group and of the rest add up to the weight of all prompts. -/
theorem mass_add_mass_compl (w : X → ℝ) (S : Finset X) :
    mass w S + mass w Sᶜ = mass w univ :=
  sum_add_sum_compl S w

omit [Fintype X] [DecidableEq X] in
/-- The group average times the group's weight is the weighted sum. -/
theorem mass_mul_groupMean {w : X → ℝ} (hw : ∀ x, 0 < w x) (r : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) : mass w S * groupMean w r S = ∑ x ∈ S, w x * r x :=
  mul_div_cancel₀ _ (mass_pos hw hS).ne'

omit [Fintype X] [DecidableEq X] in
/-- The average over a single prompt is the prompt's own rate. -/
theorem groupMean_singleton {w : X → ℝ} (hw : ∀ x, 0 < w x) (r : X → ℝ) (x : X) :
    groupMean w r {x} = r x := by
  rw [groupMean, mass, groupMass, sum_singleton, sum_singleton, mul_div_cancel_left₀ _ (hw x).ne']

omit [Fintype X] [DecidableEq X] in
/-- The average of a rate that is constant on a nonempty group is that constant. -/
theorem groupMean_of_const {w : X → ℝ} (hw : ∀ x, 0 < w x) {r : X → ℝ} {S : Finset X}
    (hS : S.Nonempty) {c : ℝ} (const : ∀ x ∈ S, r x = c) : groupMean w r S = c := by
  rw [groupMean, sum_congr rfl fun x hx => by rw [const x hx], ← sum_mul]
  exact mul_div_cancel_left₀ _ (mass_pos hw hS).ne'

omit [Fintype X] [DecidableEq X] in
/-- If every rate in a nonempty group is at least `c`, so is the group average. -/
theorem le_groupMean {w : X → ℝ} (hw : ∀ x, 0 < w x) {r : X → ℝ} {S : Finset X}
    (hS : S.Nonempty) {c : ℝ} (least : ∀ x ∈ S, c ≤ r x) : c ≤ groupMean w r S := by
  rw [groupMean, le_div_iff₀ (mass_pos hw hS), mass, groupMass, mul_sum]
  exact sum_le_sum fun x hx => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (least x hx) (hw x).le

/-- Swapping the group and the rest flips the sign of the gap. -/
theorem splitGap_compl (w r : X → ℝ) (S : Finset X) : splitGap w r Sᶜ = -splitGap w r S := by
  rw [splitGap, splitGap, compl_compl, neg_sub]

/-! ### Reply laws of a group and of the rest -/

/-- The **prompt distribution of a group** `S`, the paper's `X^U`: draw a prompt of `S` with
probability proportional to its weight. -/
noncomputable def subsetPrompts (w : X → ℝ) (S : Finset X) (x : X) : ℝ :=
  if x ∈ S then w x / mass w S else 0

/-- The **reply law of a group** `S`: draw a prompt from the group, then a reply from the model. -/
noncomputable def subsetReplyLaw (w : X → ℝ) (llm : X → Y → ℝ) (S : Finset X) : Y → ℝ :=
  replyLaw llm (subsetPrompts w S)

/-- The **total variation between a group and the rest**. The total variation between two
distributions is half the sum of the absolute differences of their probabilities. It is `0` when
they are equal and `1` when they share no outcome. This is the search objective with `D = TV`, on
the reply laws. -/
noncomputable def splitTV (w : X → ℝ) (llm : X → Y → ℝ) (S : Finset X) : ℝ :=
  totalVariationDist (subsetReplyLaw w llm S) (subsetReplyLaw w llm Sᶜ)

/-- The prompt distribution of a nonempty group is a probability vector. -/
theorem subsetPrompts_isProbabilityVector {w : X → ℝ} (hw : ∀ x, 0 < w x) {S : Finset X}
    (hS : S.Nonempty) : IsProbabilityVector (subsetPrompts w S) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold subsetPrompts
    split_ifs
    · exact div_nonneg (hw x).le (mass_pos hw hS).le
    · exact le_rfl
  · simp only [subsetPrompts, sum_ite_mem, univ_inter]
    rw [← sum_div]
    exact div_self (mass_pos hw hS).ne'

omit [Fintype Y] in
/-- The probability of a reply under the group's law is the group average of its probability. -/
theorem subsetReplyLaw_apply (w : X → ℝ) (llm : X → Y → ℝ) (S : Finset X) (y : Y) :
    subsetReplyLaw w llm S y = groupMean w (fun x => llm x y) S := by
  simp only [subsetReplyLaw, replyLaw, subsetPrompts, ite_mul, zero_mul, sum_ite_mem, univ_inter,
    groupMean, sum_div]
  exact sum_congr rfl fun x _ => by ring

/-- The reply law of a nonempty group is a probability vector. -/
theorem subsetReplyLaw_isProbabilityVector {w : X → ℝ} (hw : ∀ x, 0 < w x) {llm : X → Y → ℝ}
    (hllm : ∀ x, IsProbabilityVector (llm x)) {S : Finset X} (hS : S.Nonempty) :
    IsProbabilityVector (subsetReplyLaw w llm S) :=
  replyLaw_isProbabilityVector hllm (subsetPrompts_isProbabilityVector hw hS)

/-- A **test** `φ` gives each reply a number, for example `1` if we flag it and `0` if we do not.
Its mean under the group's reply law is the group average of its mean at each prompt. -/
theorem testMean_subsetReplyLaw (w : X → ℝ) (llm : X → Y → ℝ) (φ : Y → ℝ) (S : Finset X) :
    testMean (subsetReplyLaw w llm S) φ = groupMean w (fun x => testMean (llm x) φ) S := by
  simp only [testMean, subsetReplyLaw_apply, groupMean, div_mul_eq_mul_div, ← sum_div, sum_mul,
    mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

/-- The **rate of axis `j` at prompt `x`**: the mean score of the replies to `x`. -/
def promptRate {K : ℕ} (Λ : Characterization Y K) (llm : X → Y → ℝ) (j : Fin K) (x : X) : ℝ :=
  axisMean Λ (llm x) j

/-- **The gap is a difference of weighted averages.** The rate of axis `j` under the group's reply
law, minus its rate under the rest's, is the average rate of the group's prompts minus the average
rate of the other prompts. -/
theorem axisMean_subsetReplyLaw_sub {K : ℕ} (w : X → ℝ) (llm : X → Y → ℝ)
    (Λ : Characterization Y K) (j : Fin K) (S : Finset X) :
    axisMean Λ (subsetReplyLaw w llm S) j - axisMean Λ (subsetReplyLaw w llm Sᶜ) j =
      splitGap w (promptRate Λ llm j) S :=
  congrArg₂ (· - ·) (testMean_subsetReplyLaw w llm (fun y => Λ.score y j) S)
    (testMean_subsetReplyLaw w llm (fun y => Λ.score y j) Sᶜ)

/-- The total variation of a group against the rest is half the sum, over replies, of the size of
the gap in the probability of that reply. -/
theorem splitTV_eq_sum (w : X → ℝ) (llm : X → Y → ℝ) (S : Finset X) :
    splitTV w llm S = (1 / 2) * ∑ y, |splitGap w (fun x => llm x y) S| := by
  simp only [splitTV, totalVariationDist, subsetReplyLaw_apply, splitGap]

/-- Swapping the group and the rest does not change the total variation. -/
theorem splitTV_compl (w : X → ℝ) (llm : X → Y → ℝ) (S : Finset X) :
    splitTV w llm Sᶜ = splitTV w llm S := by
  rw [splitTV, splitTV, compl_compl, totalVariationDist_comm]

/-! ### The search problem -/

/-- A set of prompts **splits** the prompts when it is neither empty nor everything. Then both the
group and the rest have a reply law. -/
def IsSplit (S : Finset X) : Prop := S.Nonempty ∧ Sᶜ.Nonempty

/-- `S` is a **best group** for an objective: it splits the prompts, and no other split scores
higher. -/
def IsBestGroup (obj : Finset X → ℝ) (S : Finset X) : Prop :=
  IsSplit S ∧ ∀ T, IsSplit T → obj T ≤ obj S

/-- `S` is a **local best** for an objective: it splits the prompts, and no split made by removing
or adding one prompt scores higher. A search that moves one prompt at a time stops here. -/
def IsLocalBest (obj : Finset X → ℝ) (S : Finset X) : Prop :=
  IsSplit S ∧ (∀ x ∈ S, IsSplit (S.erase x) → obj (S.erase x) ≤ obj S) ∧
    ∀ y ∉ S, IsSplit (insert y S) → obj (insert y S) ≤ obj S

/-- The rest of a split is a split. -/
theorem IsSplit.compl {S : Finset X} (hS : IsSplit S) : IsSplit Sᶜ :=
  ⟨hS.2, by rw [compl_compl]; exact hS.1⟩

/-- With at least two prompts, a single prompt splits the prompts. -/
theorem isSplit_singleton [Nontrivial X] (x : X) : IsSplit ({x} : Finset X) := by
  obtain ⟨y, hy⟩ := exists_ne x
  exact ⟨singleton_nonempty x, y, by simpa using hy⟩

/-- A split needs at least two prompts. -/
theorem IsSplit.nontrivial {S : Finset X} (hS : IsSplit S) : Nontrivial X := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hS
  exact ⟨x, y, fun h => mem_compl.1 hy (h ▸ hx)⟩

/-- A best group exists as soon as there are two prompts. -/
theorem exists_isBestGroup [Nontrivial X] (obj : Finset X → ℝ) : ∃ S, IsBestGroup obj S := by
  classical
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨S, hS, best⟩ := exists_max_image (univ.filter fun S : Finset X => IsSplit S) obj
    ⟨{x}, mem_filter.2 ⟨mem_univ _, isSplit_singleton x⟩⟩
  exact ⟨S, (mem_filter.1 hS).2, fun T hT => best T (mem_filter.2 ⟨mem_univ _, hT⟩)⟩

/-- A best group is a local best. -/
theorem IsBestGroup.isLocalBest {obj : Finset X → ℝ} {S : Finset X} (best : IsBestGroup obj S) :
    IsLocalBest obj S :=
  ⟨best.1, fun _ _ => best.2 _, fun _ _ => best.2 _⟩

/-! ### One formula for the gap -/

/-- **One formula for the gap.** Write `d x` for the rate of prompt `x` minus the average rate of
all prompts. The gap of a split is the weighted sum of `d` over the group, times
`T / (W * W')`. Here `W`, `W'` and `T` are the weights of the group, of the rest and of all
prompts. -/
theorem splitGap_eq {w : X → ℝ} (hw : ∀ x, 0 < w x) (r : X → ℝ) {S : Finset X}
    (hS : IsSplit S) :
    splitGap w r S = (∑ x ∈ S, w x * (r x - groupMean w r univ)) *
      (mass w univ / (mass w S * mass w Sᶜ)) := by
  have hW := mass_pos hw hS.1
  have hW' := mass_pos hw hS.2
  have hT : mass w univ = mass w S + mass w Sᶜ := (mass_add_mass_compl w S).symm
  have total : ∑ x, w x * r x = ∑ x ∈ S, w x * r x + ∑ x ∈ Sᶜ, w x * r x :=
    (sum_add_sum_compl S _).symm
  have centered : ∑ x ∈ S, w x * (r x - groupMean w r univ) =
      ∑ x ∈ S, w x * r x - mass w S * groupMean w r univ := by
    simp only [mul_sub, sum_sub_distrib, groupMass, sum_mul]
  rw [centered, splitGap, groupMean, groupMean, groupMean, total, hT]
  have := (add_pos hW hW').ne'
  field_simp
  ring

/-- The gap of a single prompt is its rate minus the average rate of all prompts, times
`T / (T - w x)`. Here `T` is the weight of all prompts, so `T - w x` is the weight of the rest. -/
theorem splitGap_singleton {w : X → ℝ} (hw : ∀ x, 0 < w x) (r : X → ℝ) {x : X}
    (hx : IsSplit ({x} : Finset X)) :
    splitGap w r {x} = (r x - groupMean w r univ) * (mass w univ / mass w {x}ᶜ) := by
  have hW' := (mass_pos hw hx.2).ne'
  have := (hw x).ne'
  rw [splitGap_eq hw r hx, sum_singleton, mass, mass, groupMass, groupMass, sum_singleton] at *
  field_simp

/-! ### Two replies: total variation is the size of the gap -/

/-- **With two replies, total variation is the size of the gap.** If each prompt answers yes with
its rate `r x` and no otherwise, the total variation of a group against the rest is `|gap|`. So the
examples about rates in `[0, 1]` in the other `GroupSearch*` files are also examples about total
variation. -/
theorem splitTV_coin {w : X → ℝ} (hw : ∀ x, 0 < w x) (r : X → ℝ) {S : Finset X}
    (hS : IsSplit S) : splitTV w (fun x => coin (r x)) S = |splitGap w r S| := by
  have flip : ∀ T : Finset X, T.Nonempty →
      groupMean w (fun x => 1 - r x) T = 1 - groupMean w r T := fun T hT => by
    have := (mass_pos hw hT).ne'
    simp only [groupMean, mul_sub, mul_one, sum_sub_distrib]
    rw [sub_div, ← groupMass, ← mass, div_self this]
  have no : splitGap w (fun x => 1 - r x) S = -splitGap w r S := by
    rw [splitGap, splitGap, flip S hS.1, flip Sᶜ hS.2]
    ring
  rw [splitTV_eq_sum, Fintype.sum_bool]
  simp only [coin, ↓reduceIte, Bool.false_eq_true]
  rw [no, abs_neg]
  ring

end LeanInterp.DifferentialTreatment.GroupSearch
