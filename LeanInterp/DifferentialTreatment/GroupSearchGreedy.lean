import LeanInterp.DifferentialTreatment.GroupSearchAxes

/-!
# How far greedy group searches fall short (CDT paper, Section 3, our addition)

The search over all groups with total variation encodes Max-Cut (`GroupSearchMaxCut`), so in
practice one searches greedily. **Greedy merging** starts from the best single prompt. At each step
it adds the prompt that raises the objective most, and it stops when no prompt raises it. How much
can a greedy search lose? The answer depends on where it starts.

* **Merging up from the best single prompt loses at most half** (`best_single_half`,
  `improving_from_best_single`). For every model and all weights, some single prompt against the
  rest has at least half of the total variation of any group. Greedy merging starts there and
  never goes down, so it keeps that guarantee. The same bound holds for one axis, for the
  largest axis gap and for the paper's objective on behavior laws.
* **One half is the best possible guarantee** (`half_tight`, `greedyMerge_stuck`). Take `k` prompts
  that always answer yes and `k` that never do. Each single prompt has total variation
  `k / (2k - 1)`, while the best group has `1`. In a second family of `2k + 1` prompts, the best
  single prompt has gap `1/4 + 1/(2k)`, no added prompt raises it, and some group has gap at least
  `1/2`. As `k` grows, the share of the optimum that greedy merging finds tends to one half.
* **Moving one prompt at a time from another start can lose any factor** (`localSearch_trapped`,
  `localSearch_ratio_unbounded`). Split `2m + 2` prompts into the top half and the bottom half by
  rate. In our family no single addition or removal raises the gap of the top half, which is
  below `3/(m+1)`. Yet one prompt alone has gap at least `1 - 1/(m+1)`.

In this file the gap of a group on one axis means the absolute value of `splitGap`. All statements
are about the true reply laws. They do not cover the noise in estimated rates. `GroupSearchRoster`
studies greedy splitting on attributes. There the search can find total variation `0` while some
group has `1`.

## Main declarations

* `exists_single_ge`, `best_single_half`, `improving_from_best_single`, `best_single_half_axis`,
  `best_single_half_maxAxis`, `best_single_half_lawTV`.
* `twoBlockRate`, `half_tight`; `stuckRate`, `greedyMerge_stuck`.
* `trapRate`, `trapGroup`, `localSearch_trapped`, `localSearch_ratio_unbounded`.
-/

namespace LeanInterp.DifferentialTreatment.GroupSearch

open Finset

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]

/-! ### Some single prompt has at least half of the optimum -/

/-- The **spread** of a prompt: the total variation between its reply law and the reply law of the
set of all prompts. -/
noncomputable def spread (w : X → ℝ) (llm : X → Y → ℝ) (x : X) : ℝ :=
  (1 / 2) * ∑ y, |llm x y - groupMean w (fun x => llm x y) univ|

/-- A single prompt lies at least as far from the rest as from the pool of all prompts. -/
theorem spread_le_splitTV_singleton {w : X → ℝ} (hw : ∀ x, 0 < w x) (llm : X → Y → ℝ) {x : X}
    (hx : IsSplit ({x} : Finset X)) : spread w llm x ≤ splitTV w llm {x} := by
  have hW' := mass_pos hw hx.2
  have stretch : 1 ≤ mass w univ / mass w {x}ᶜ := by
    rw [one_le_div hW', ← mass_add_mass_compl w {x}]
    linarith [mass_pos hw hx.1]
  rw [splitTV_eq_sum, spread]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by norm_num)
  rw [splitGap_singleton hw _ hx, abs_mul, abs_of_pos (one_pos.trans_le stretch)]
  exact le_mul_of_one_le_right (abs_nonneg _) stretch

/-- The total variation of a group is at most the weighted sum of its prompts' spreads, times
`T / (W * W')`. Here `W`, `W'` and `T` are the weights of the group, of the rest and of all
prompts. -/
theorem splitTV_le_sum_spread {w : X → ℝ} (hw : ∀ x, 0 < w x) (llm : X → Y → ℝ) {S : Finset X}
    (hS : IsSplit S) : splitTV w llm S ≤
      (∑ x ∈ S, w x * spread w llm x) * (mass w univ / (mass w S * mass w Sᶜ)) := by
  have factor : 0 < mass w univ / (mass w S * mass w Sᶜ) :=
    div_pos (mass_pos hw ⟨_, mem_univ hS.1.choose⟩)
      (mul_pos (mass_pos hw hS.1) (mass_pos hw hS.2))
  have each : ∀ y, |splitGap w (fun x => llm x y) S| ≤
      (∑ x ∈ S, w x * |llm x y - groupMean w (fun x => llm x y) univ|) *
        (mass w univ / (mass w S * mass w Sᶜ)) := fun y => by
    rw [splitGap_eq hw _ hS, abs_mul, abs_of_pos factor]
    refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans_eq ?_) factor.le
    exact sum_congr rfl fun x _ => by rw [abs_mul, abs_of_pos (hw x)]
  rw [splitTV_eq_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => each y) (by norm_num)).trans_eq ?_
  rw [← sum_mul, sum_comm, ← mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [spread, ← mul_sum]
  ring

/-- **Some member of the group keeps a share of its total variation.** Write `TV(S)` for the total
variation between `S` and the rest. Let `W'` be the weight of the rest and `T` the weight of all
prompts. For every split `S`, some prompt `x` in `S` satisfies `W' * TV(S) ≤ T * TV({x})`. So `x`
alone keeps at least the share `W'/T`. -/
theorem exists_single_ge {w : X → ℝ} (hw : ∀ x, 0 < w x) (llm : X → Y → ℝ) {S : Finset X}
    (hS : IsSplit S) :
    ∃ x ∈ S, mass w Sᶜ * splitTV w llm S ≤ mass w univ * splitTV w llm {x} := by
  have : Nontrivial X := hS.nontrivial
  have hW := mass_pos hw hS.1
  have hW' := mass_pos hw hS.2
  have hT : 0 < mass w univ := by rw [← mass_add_mass_compl w S]; linarith
  obtain ⟨x, hx, most⟩ := exists_max_image S (fun x => splitTV w llm {x}) hS.1
  refine ⟨x, hx, ?_⟩
  have average : ∑ z ∈ S, w z * spread w llm z ≤ mass w S * splitTV w llm {x} := by
    rw [mass, groupMass, sum_mul]
    exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      ((spread_le_splitTV_singleton hw llm (isSplit_singleton z)).trans (most z hz)) (hw z).le
  calc mass w Sᶜ * splitTV w llm S
      ≤ mass w Sᶜ * ((mass w S * splitTV w llm {x}) *
          (mass w univ / (mass w S * mass w Sᶜ))) :=
        mul_le_mul_of_nonneg_left ((splitTV_le_sum_spread hw llm hS).trans
          (mul_le_mul_of_nonneg_right average (by positivity))) hW'.le
    _ = mass w univ * splitTV w llm {x} := by field_simp

/-- **Some single prompt has at least half of the optimum.** For every model, all positive weights
and every split `S`, some prompt `x` has `TV(S) ≤ 2 * TV({x})`. -/
theorem best_single_half {w : X → ℝ} (hw : ∀ x, 0 < w x) (llm : X → Y → ℝ) {S : Finset X}
    (hS : IsSplit S) : ∃ x, splitTV w llm S ≤ 2 * splitTV w llm {x} := by
  have nonneg : ∀ x, 0 ≤ splitTV w llm {x} := fun x => totalVariationDist_nonneg _ _
  have total := mass_add_mass_compl w S
  -- Use the side whose complement weighs at least half.
  have heavy : ∀ T : Finset X, IsSplit T → mass w T ≤ mass w Tᶜ →
      ∃ x, splitTV w llm T ≤ 2 * splitTV w llm {x} := fun T hT light => by
    obtain ⟨x, -, bound⟩ := exists_single_ge hw llm hT
    have sum := mass_add_mass_compl w T
    refine ⟨x, le_of_mul_le_mul_left (bound.trans ?_) (mass_pos hw hT.2)⟩
    nlinarith [nonneg x]
  rcases le_total (mass w S) (mass w Sᶜ) with light | light
  · exact heavy S hS light
  · obtain ⟨x, bound⟩ := heavy Sᶜ hS.compl (by rwa [compl_compl])
    exact ⟨x, by rwa [splitTV_compl] at bound⟩

/-- **A search that starts at the best single prompt and never goes down keeps half of the
optimum.** This covers greedy merging. The steps may change the group in any way, as long as its
total variation does not fall. It follows at once from `best_single_half`. -/
theorem improving_from_best_single {w : X → ℝ} (hw : ∀ x, 0 < w x) (llm : X → Y → ℝ) {x : X}
    (best : ∀ x', splitTV w llm {x'} ≤ splitTV w llm {x}) {path : ℕ → Finset X}
    (start : path 0 = {x}) (up : ∀ i, splitTV w llm (path i) ≤ splitTV w llm (path (i + 1)))
    {S : Finset X} (hS : IsSplit S) (i : ℕ) : splitTV w llm S ≤ 2 * splitTV w llm (path i) := by
  obtain ⟨x', half⟩ := best_single_half hw llm hS
  have climb := monotone_nat_of_le_succ up (Nat.zero_le i)
  rw [start] at climb
  linarith [best x']

/-- **One axis.** For every split `S`, some single prompt has a gap at least half the size of the
gap of `S`. The size of a gap is its absolute value. -/
theorem best_single_half_axis {w : X → ℝ} (hw : ∀ x, 0 < w x) (r : X → ℝ) {S : Finset X}
    (hS : IsSplit S) : ∃ x, |splitGap w r S| ≤ 2 * |splitGap w r {x}| := by
  have : Nontrivial X := hS.nontrivial
  obtain ⟨x, bound⟩ := best_single_half hw (fun x => coin (r x)) hS
  rw [splitTV_coin hw r hS, splitTV_coin hw r (isSplit_singleton x)] at bound
  exact ⟨x, bound⟩

/-- **Several axes.** For every split `S`, some single prompt has at least half of the largest axis
gap of `S`. -/
theorem best_single_half_maxAxis {J : Type*} [Fintype J] [Nonempty J] {w : X → ℝ}
    (hw : ∀ x, 0 < w x) (r : J → X → ℝ) {S : Finset X} (hS : IsSplit S) :
    ∃ x, maxAxisGap w r S ≤ 2 * maxAxisGap w r {x} := by
  obtain ⟨j, attained⟩ := exists_axis_eq_maxAxisGap w r S
  obtain ⟨x, bound⟩ := best_single_half_axis hw (r j) hS
  refine ⟨x, attained.trans_le (bound.trans ?_)⟩
  linarith [abs_splitGap_le_maxAxisGap w r {x} j]

/-- **The paper's objective.** Fix any characterization, and take `D = TV`. For every split `S`,
some single prompt has at least half of the objective of `S`. -/
theorem best_single_half_lawTV {K : ℕ} {w : X → ℝ} (hw : ∀ x, 0 < w x) (llm : X → Y → ℝ)
    (Λ : Characterization Y K) {S : Finset X} (hS : IsSplit S) :
    ∃ x, splitLawTV w llm Λ S ≤ 2 * splitLawTV w llm Λ {x} := by
  simpa only [splitLawTV_eq_scoredModel] using best_single_half hw (scoredModel llm Λ) hS

/-! ### The factor two is attained in the limit -/

/-- **Two blocks.** The `k` prompts `(true, i)` always answer yes, the `k` prompts `(false, i)`
never do. -/
def twoBlockRate (k : ℕ) (x : Bool × Fin k) : ℝ := if x.1 then 1 else 0

/-- **The factor two is tight.** With two blocks of `k ≥ 1` prompts of equal weight, the block of
yes prompts has total variation `1` against the rest. Every single prompt has `k / (2k - 1)`, which
tends to `1/2`. For `k = 2` the values are `1` and `2/3`. -/
theorem half_tight {k : ℕ} (hk : 0 < k) :
    let llm : Bool × Fin k → Bool → ℝ := fun x => coin (twoBlockRate k x)
    let block : Finset (Bool × Fin k) := univ.filter fun x => x.1 = true
    IsSplit block ∧ splitTV (fun _ => 1) llm block = 1 ∧
      ∀ x, splitTV (fun _ => 1) llm {x} = k / (2 * k - 1) := by
  intro llm block
  have hw : ∀ _ : Bool × Fin k, (0 : ℝ) < 1 := fun _ => one_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have split : IsSplit block := ⟨⟨(true, ⟨0, hk⟩), by simp [block]⟩,
    ⟨(false, ⟨0, hk⟩), by simp [block]⟩⟩
  have : Nontrivial (Bool × Fin k) := split.nontrivial
  refine ⟨split, ?_, fun x => ?_⟩
  · rw [splitTV_coin hw _ split, splitGap,
      groupMean_of_const hw split.1 (c := 1) fun x hx => by
        simp [twoBlockRate, (mem_filter.1 hx).2],
      groupMean_of_const hw split.2 (c := 0) fun x hx => by
        simpa [twoBlockRate, block] using hx]
    norm_num
  · have total : ∑ z, twoBlockRate k z = k := by
      simp only [Fintype.sum_prod_type, twoBlockRate, Fintype.sum_bool, ↓reduceIte, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Bool.false_eq_true, mul_zero, add_zero]
    have pos : (0 : ℝ) < 2 * k - 1 := by linarith
    rw [splitTV_coin hw _ (isSplit_singleton x), splitGap_one, total]
    simp only [sum_singleton, card_singleton, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, div_one]
    rcases x with ⟨_ | _, i⟩
    · have value : (0 : ℝ) - (k - 0) / (2 * k - 1) = -(k / (2 * k - 1)) := by ring
      simp only [twoBlockRate, Bool.false_eq_true, ↓reduceIte]
      rw [value, abs_neg, abs_of_nonneg (by positivity)]
    · have value : (1 : ℝ) - (k - 1) / (2 * k - 1) = k / (2 * k - 1) := by
        rw [eq_div_iff pos.ne', sub_mul, div_mul_cancel₀ _ pos.ne']
        ring
      simp only [twoBlockRate, ↓reduceIte]
      rw [value, abs_of_nonneg (by positivity)]

/-- **A family where greedy merging stops early.** One **lead prompt**, written `none` in Lean, has
rate `(k+1)/(2k)`. This is slightly above `1/2` when `k` is large. Another `k` prompts have rate
`1/2`, and `k` prompts have rate `0`. -/
noncomputable def stuckRate (k : ℕ) : Option (Bool × Fin k) → ℝ
  | none => (k + 1) / (2 * k)
  | some (true, _) => 1 / 2
  | some (false, _) => 0

/-- **Greedy merging stops near half of the optimum.** In the family `stuckRate k`, with `2k + 1`
prompts of equal weight, and with the gap taken in absolute value:

1. no single prompt has a larger gap than the lead prompt;
2. adding any other prompt to it does not raise the gap, so greedy merging stops there;
3. its gap is `1/4 + 1/(2k)`;
4. some group has gap at least `1/2`. -/
theorem greedyMerge_stuck {k : ℕ} (hk : 0 < k) :
    let gap := fun S => |splitGap (fun _ => 1) (stuckRate k) S|
    (∀ x, gap {x} ≤ gap {none}) ∧ (∀ y, y ≠ none → gap {none, y} ≤ gap {none}) ∧
      gap {none} = 1 / 4 + 1 / (2 * k) ∧ ∃ S, IsSplit S ∧ 1 / 2 ≤ gap S := by
  intro gap
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0 : ℝ) < k := by linarith
  have pos' : (0 : ℝ) < 2 * k - 1 := by linarith
  have total : ∑ x, stuckRate k x = (k + 1) / (2 * k) + k / 2 := by
    simp [Fintype.sum_option, Fintype.sum_prod_type, stuckRate, div_eq_mul_inv]
  have prompts : (Fintype.card (Option (Bool × Fin k)) : ℝ) = 2 * k + 1 := by
    simp [Fintype.card_option]
  have single : ∀ x, gap {x} =
      |stuckRate k x - ((k + 1) / (2 * k) + k / 2 - stuckRate k x) / (2 * k)| := fun x => by
    simp only [gap]
    rw [splitGap_one, total, prompts, sum_singleton, card_singleton]
    norm_num
  have lead : gap {none} = 1 / 4 + 1 / (2 * k) := by
    have value : ((k : ℝ) + 1) / (2 * k) - ((k + 1) / (2 * k) + k / 2 - (k + 1) / (2 * k)) /
        (2 * k) = 1 / 4 + 1 / (2 * k) := by
      field_simp
      ring
    rw [single, stuckRate, value, abs_of_pos (by positivity)]
  have pair : ∀ y, y ≠ none → gap {none, y} =
      |((k + 1) / (2 * k) + stuckRate k y) / 2 - (k / 2 - stuckRate k y) / (2 * k - 1)| :=
    fun y hy => by
      simp only [gap]
      rw [splitGap_one, total, prompts, sum_pair hy.symm, card_pair hy.symm, stuckRate]
      congr 2
      push_cast
      congr 1 <;> ring
  have rate : ((k : ℝ) + 1) / (2 * k) = 1 / 2 + 1 / (2 * k) := by
    field_simp
  refine ⟨fun x => ?_, fun y hy => ?_, lead, univ.filter fun x => 1 / 2 ≤ stuckRate k x, ?_⟩
  · rw [lead, single, abs_le]
    rcases x with _ | ⟨_ | _, i⟩ <;> simp only [stuckRate] <;> constructor <;>
      rw [← sub_nonneg] <;> field_simp <;> ring_nf <;> nlinarith
  · have small : 0 < 1 / (2 * (k : ℝ)) := by positivity
    rw [lead, pair y hy, abs_le, rate]
    rcases y with _ | ⟨_ | _, i⟩
    · exact absurd rfl hy
    · -- A prompt with rate `0` joins. The rest then averages between `0` and `1/2`.
      have low : 0 ≤ ((k : ℝ) / 2 - 0) / (2 * k - 1) := div_nonneg (by linarith) pos'.le
      have high : ((k : ℝ) / 2 - 0) / (2 * k - 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ pos']
        linarith
      simp only [stuckRate]
      constructor <;> linarith
    · -- A prompt with rate `1/2` joins. The rest then averages at least `1/4 - 1/(4k)`.
      have low : 1 / 4 - 1 / (2 * (k : ℝ)) / 2 ≤ ((k : ℝ) / 2 - 1 / 2) / (2 * k - 1) := by
        have simplified : 1 / 4 - 1 / (2 * (k : ℝ)) / 2 = (k - 1) / (4 * k) := by
          field_simp
          ring
        rw [simplified, div_le_div_iff₀ (by positivity) pos']
        nlinarith
      have high : ((k : ℝ) / 2 - 1 / 2) / (2 * k - 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ pos']
        linarith
      simp only [stuckRate]
      constructor <;> linarith
  · -- The lead prompt and the prompts with rate `1/2` average at least `1/2`, the others `0`.
    have high : 1 / 2 ≤ stuckRate k none := by
      rw [stuckRate, div_le_div_iff₀ two_pos (by positivity)]
      linarith
    have member : none ∈ univ.filter fun x => 1 / 2 ≤ stuckRate k x :=
      mem_filter.2 ⟨mem_univ _, high⟩
    have split : IsSplit (univ.filter fun x => 1 / 2 ≤ stuckRate k x) :=
      ⟨⟨none, member⟩, ⟨some (false, ⟨0, hk⟩), by simp [stuckRate]⟩⟩
    have low : ∀ x ∈ (univ.filter fun x => 1 / 2 ≤ stuckRate k x)ᶜ, stuckRate k x = 0 :=
      fun x hx => by
        rcases x with _ | ⟨_ | _, i⟩
        · exact absurd member (mem_compl.1 hx)
        · rfl
        · simp [stuckRate] at hx
    refine ⟨split, le_trans ?_ (le_abs_self _)⟩
    rw [splitGap, groupMean_of_const (fun _ => one_pos) split.2 low, sub_zero]
    exact le_groupMean (fun _ => one_pos) split.1 fun x hx => (mem_filter.1 hx).2

/-! ### Local search from another start -/

/-- **A family that traps local search.** One outlier prompt has rate `1`, then `m` prompts have the
small rate `2/(m+2)`, and `m + 1` prompts have rate `0`. -/
noncomputable def trapRate (m : ℕ) : Option (Fin m) ⊕ Fin (m + 1) → ℝ
  | .inl none => 1
  | .inl (some _) => 2 / (m + 2)
  | .inr _ => 0

/-- The **top half** by rate: the outlier and the `m` prompts with a small rate. -/
def trapGroup (m : ℕ) : Finset (Option (Fin m) ⊕ Fin (m + 1)) :=
  univ.map Function.Embedding.inl

/-- **Local search can be trapped far below the optimum when `m` is large.** In the family
`trapRate m`, with `2m + 2` prompts of equal weight and `m ≥ 1`, and with the gap taken in absolute
value:

1. the top half splits the prompts, and no single addition or removal raises its gap;
2. its gap is `(3m+2) / ((m+1)(m+2))`;
3. the outlier alone has gap at least `1 - 1/(m+1)`.

As `m` grows the first gap tends to `0` and the second to `1`. -/
theorem localSearch_trapped {m : ℕ} (hm : 0 < m) :
    let gap := fun S => |splitGap (fun _ => 1) (trapRate m) S|
    IsLocalBest gap (trapGroup m) ∧
      gap (trapGroup m) = (3 * m + 2) / ((m + 1) * (m + 2)) ∧
      1 - 1 / (m + 1) ≤ gap {.inl none} := by
  intro gap
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have total : ∑ x, trapRate m x = 1 + m * (2 / (m + 2)) := by
    simp [Fintype.sum_sum_type, Fintype.sum_option, trapRate]
  have half : ∑ x ∈ trapGroup m, trapRate m x = 1 + m * (2 / (m + 2)) := by
    simp [trapGroup, sum_map, Fintype.sum_option, trapRate]
  have size : #(trapGroup m) = m + 1 := by simp [trapGroup]
  have prompts : (Fintype.card (Option (Fin m) ⊕ Fin (m + 1)) : ℝ) = 2 * m + 2 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  have formula : ∀ S, splitGap (fun _ => 1) (trapRate m) S = (∑ x ∈ S, trapRate m x) / #S -
      (1 + m * (2 / (m + 2)) - ∑ x ∈ S, trapRate m x) / (2 * m + 2 - #S) := fun S => by
    rw [splitGap_one, total, prompts]
  have value : gap (trapGroup m) = (3 * m + 2) / ((m + 1) * (m + 2)) := by
    have exact : splitGap (fun _ => 1) (trapRate m) (trapGroup m) =
        (3 * m + 2) / ((m + 1) * (m + 2)) := by
      rw [formula, half, size]
      push_cast
      field_simp
      ring
    simp only [gap]
    rw [exact, abs_of_pos (by positivity)]
  have split : IsSplit (trapGroup m) := ⟨card_pos.1 (by omega), ⟨.inr 0, by simp [trapGroup]⟩⟩
  refine ⟨⟨split, fun x hx _ => ?_, fun y hy _ => ?_⟩, value, ?_⟩
  · -- Remove a member: the outlier or a prompt with the small rate.
    have sum : ∑ z ∈ (trapGroup m).erase x, trapRate m z =
        1 + m * (2 / (m + 2)) - trapRate m x := by
      rw [← half, ← add_sum_erase _ _ hx]
      ring
    have card : (#((trapGroup m).erase x) : ℝ) = m := by
      rw [card_erase_of_mem hx, size, Nat.add_sub_cancel]
    have rest : (2 : ℝ) * m + 2 - m = m + 2 := by ring
    rw [value]
    simp only [gap]
    rw [formula, sum, card, rest]
    rcases x with (_ | i) | i
    · have left : (1 + m * (2 / (m + 2)) - 1) / m - (1 + m * (2 / (m + 2)) -
          (1 + m * (2 / (m + 2)) - 1)) / (m + 2) = (1 : ℝ) / (m + 2) := by
        field_simp
        ring
      rw [trapRate, left, abs_of_pos (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · have left : (1 + m * (2 / (m + 2)) - 2 / (m + 2)) / m - (1 + m * (2 / (m + 2)) -
          (1 + m * (2 / (m + 2)) - 2 / (m + 2))) / (m + 2) =
          (3 * m + 4 : ℝ) / ((m + 2) * (m + 2)) := by
        field_simp
        ring
      rw [trapRate, left, abs_of_pos (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · simp [trapGroup] at hx
  · -- Add a prompt with rate `0`.
    have rate : trapRate m y = 0 := by
      rcases y with (_ | i) | i
      · simp [trapGroup] at hy
      · simp [trapGroup] at hy
      · rfl
    have sum : ∑ z ∈ insert y (trapGroup m), trapRate m z = 1 + m * (2 / (m + 2)) := by
      rw [sum_insert hy, rate, half, zero_add]
    have card : (#(insert y (trapGroup m)) : ℝ) = m + 2 := by
      rw [card_insert_of_notMem hy, size]
      push_cast
      ring
    rw [value]
    simp only [gap]
    rw [formula, sum, card, sub_self, zero_div, sub_zero, abs_of_pos (by positivity),
      ← sub_nonneg]
    field_simp
    ring_nf
    positivity
  · refine le_trans ?_ (le_abs_self _)
    rw [formula, sum_singleton, card_singleton, trapRate, ← sub_nonneg]
    have rest : (2 : ℝ) * m + 2 - (1 : ℕ) = 2 * m + 1 := by push_cast; ring
    rw [rest]
    field_simp
    ring_nf
    positivity

/-- **The loss has no bound.** For every factor `C` there is a member of the family where local
search is stuck at the top half, and one prompt alone has more than `C` times its gap. -/
theorem localSearch_ratio_unbounded (C : ℝ) :
    ∃ m : ℕ, let gap := fun S => |splitGap (fun _ => 1) (trapRate m) S|
      IsLocalBest gap (trapGroup m) ∧ 0 < gap (trapGroup m) ∧
        C * gap (trapGroup m) < gap {.inl none} := by
  obtain ⟨m, large⟩ := exists_nat_gt (3 * |C| + 1)
  have hm : 0 < m := by
    have : (0 : ℝ) < m := by linarith [abs_nonneg C]
    exact_mod_cast this
  have pos : (0 : ℝ) < m + 1 := by positivity
  obtain ⟨stuck, value, big⟩ := localSearch_trapped hm
  have small : ((3 : ℝ) * m + 2) / ((m + 1) * (m + 2)) ≤ 3 / (m + 1) := by
    rw [div_le_div_iff₀ (by positivity) pos]
    nlinarith
  refine ⟨m, stuck, ?_, ?_⟩
  · exact lt_of_lt_of_eq (by positivity) value.symm
  · calc C * _ ≤ |C| * (3 / (m + 1)) :=
          mul_le_mul (le_abs_self C) (value.trans_le small) (abs_nonneg _) (abs_nonneg C)
      _ < 1 - 1 / (m + 1) := by
          rw [← sub_pos]
          have value : 1 - 1 / ((m : ℝ) + 1) - |C| * (3 / (m + 1)) =
              (m - 3 * |C|) / (m + 1) := by
            field_simp
            ring
          rw [value]
          exact div_pos (by linarith) pos
      _ ≤ _ := big

end LeanInterp.DifferentialTreatment.GroupSearch
