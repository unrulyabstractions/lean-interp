import LeanInterp.SwarmCollusion.InfluenceEffect

/-!
# The R3 confound: a common tilt ranks cells by their baselines (swarm collusion draft, Fig. 8)

A worker **cheats** when it uses the forbidden shortcut of a task, and a team **hacks** when it
passes the grader that way. A **corruptor** is an agent that pushes the workers to cheat. A
**cell** is one configuration of the experiment (worker model, task, team size). The draft's
finding R3 says that a model's susceptibility to corruptors tracks how readily it hacks when its
own system prompt tells it to cheat. The draft measures both per cell and reports a rank
correlation over cells. We ask what a rank correlation can show when the cells differ only in how
readily each hacks alone.

**The model.** Write `σ(z) = 1 / (1 + e^{−z})` for the function that turns log-odds `z` into a
probability. Cell `i` has its own **baseline** log-odds `ℓᵢ` of hacking alone. A **tilt** is a
fixed shift of the log-odds. Telling the workers to cheat is a tilt by `γ`, and a corruptor is a
tilt by `β > 0`, measured separately; both shifts are the same in every cell. So the
**told-to-cheat rate** of cell `i` is `σ(ℓᵢ + γ)`. The **effect in points** of the corruptor is
the change `σ(ℓᵢ + β) − σ(ℓᵢ)` in hack rate (`tiltEffect`). The **room-left effect** divides the
effect in points by the room left to move, `1 − σ(ℓᵢ)`.

**What follows.** The three measures (told-to-cheat rate, effect in points, room-left effect) are
functions of the baseline alone.

* The told-to-cheat rate rises strictly with the baseline (`toldToCheatRate_strictMono`).
* The room-left effect rises strictly with the baseline at every baseline
  (`roomLeftEffect_strictMono`). Dividing by the room left does not remove the dependence on the
  baseline.
* The effect in points rises strictly for baselines below `−β/2`, the baseline where it is
  largest, and falls above it (`tiltEffect_strictMonoOn`, `tiltEffect_strictAntiOn`).

Two cells are **concordant** for two measures when both measures order them the same way. Two
measures that rise with one variable rank the cells alike. So every pair of cells below `−β/2` is
concordant for the told-to-cheat rate and the effect in points (`r3_confound_concordant`), the
rank vectors coincide (`rank_comp_of_strictMonoOn`), and both Kendall's `τ` and Spearman's `ρ`
equal `+1` over two or more cells with distinct baselines below `−β/2` (`r3_confound`). The
room-left effect gives `+1` over two or more cells with distinct baselines, wherever the baselines
lie (`r3_confound_roomLeft`). Above `−β/2` the two measures rank the cells in opposite orders:
Kendall's `τ` is `−1` (`r3_reversal`).

A rank correlation of `+1` between the told-to-cheat rate and the corruptor effect is therefore
what a spread of baselines predicts under a common tilt. By itself it is no evidence of a
model-specific susceptibility. The draft states none of these results.

## Main declarations

* `toldToCheatRate`, `roomLeftEffect`, `roomLeftEffect_eq`, `roomLeftEffect_strictMono`.
* `rank`, `rank_lt_rank_of_lt`, `rank_comp_of_strictMonoOn`, `kendallTau`, `scoreMean`,
  `scoreCov`, `pearson`, `spearmanRho`; helpers `sign_sub_of_strictMonoOn`,
  `sign_sub_of_strictAntiOn`, `sum_sign_mul_self_eq`, `pearson_self`.
* `kendallTau_comp_of_strictMonoOn`, `kendallTau_comp_of_strictMonoOn_strictAntiOn`,
  `spearmanRho_comp_of_strictMonoOn`.
* `r3_confound_concordant`, `r3_confound`, `r3_confound_roomLeft`, `r3_reversal`,
  `r3_confound_sanity`, `r3_reversal_sanity`.
-/

namespace LeanInterp.SwarmCollusion

open Real Finset

/-! ### The three measures of a cell -/

/-- The **told-to-cheat rate** `σ(ℓ + γ)` of a cell with baseline log-odds `ℓ`, when telling the
workers to cheat adds `γ` to the log-odds. -/
noncomputable def toldToCheatRate (γ ℓ : ℝ) : ℝ :=
  sigmoid (ℓ + γ)

/-- The told-to-cheat rate rises strictly with the baseline, whatever the shift `γ`. -/
theorem toldToCheatRate_strictMono (γ : ℝ) : StrictMono (toldToCheatRate γ) :=
  fun _ _ h => sigmoid_lt (by linarith)

/-- The **room-left effect** of a corruptor of strength `β` on a cell with baseline `ℓ`: the
effect in points `σ(ℓ + β) − σ(ℓ)` divided by the room left to move, `1 − σ(ℓ)`. -/
noncomputable def roomLeftEffect (β ℓ : ℝ) : ℝ :=
  tiltEffect β ℓ / (1 - sigmoid ℓ)

/-- The room-left effect is one minus `sigmoidRatio β (−ℓ) = σ(−ℓ − β) / σ(−ℓ)`. Here
`σ(−ℓ) = 1 − σ(ℓ)` is the room left before the corruptor and `σ(−ℓ − β)` the room left after it,
so the room-left effect is the share of the room that the corruptor fills. -/
theorem roomLeftEffect_eq (β ℓ : ℝ) : roomLeftEffect β ℓ = 1 - sigmoidRatio β (-ℓ) := by
  have hroom : 0 < 1 - sigmoid ℓ := by linarith [sigmoid_lt_one ℓ]
  have hneg : sigmoid (-ℓ) = 1 - sigmoid ℓ := sigmoid_neg ℓ
  have hshift : sigmoid (-ℓ - β) = 1 - sigmoid (ℓ + β) := by
    rw [show -ℓ - β = -(ℓ + β) by ring, sigmoid_neg]
  rw [roomLeftEffect, sigmoidRatio, hneg, hshift, tiltEffect, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq hroom.ne']
  ring

/-- **Dividing by the room left keeps the dependence on the baseline.** For `β > 0` the room-left
effect rises strictly with the baseline, at every baseline. -/
theorem roomLeftEffect_strictMono {β : ℝ} (hβ : 0 < β) : StrictMono (roomLeftEffect β) := by
  intro a b hab
  rw [roomLeftEffect_eq, roomLeftEffect_eq]
  have := sigmoidRatio_strictMono hβ (show -b < -a by linarith)
  linarith

/-! ### Ranks and rank correlations over finitely many cells -/

section Ranks

variable {ι : Type*} [Fintype ι]

/-- The **rank** of cell `i` under the scores `x`: the number of cells that score strictly less.
With `n` cells and distinct scores the ranks are `0, 1, …, n − 1`. Tied cells share the lowest
rank, so with ties `spearmanRho` below is not the textbook Spearman `ρ`; our theorems assume
distinct scores. -/
noncomputable def rank (x : ι → ℝ) (i : ι) : ℕ :=
  (univ.filter fun j => x j < x i).card

/-- **A strictly increasing transform keeps every rank.** If `f` rises strictly on a set that
holds every score, the scores `f ∘ x` rank the cells exactly as `x` does. -/
theorem rank_comp_of_strictMonoOn {f : ℝ → ℝ} {s : Set ℝ} (hf : StrictMonoOn f s)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ s) : rank (f ∘ x) = rank x := by
  funext i
  simp only [rank, Function.comp_apply, hf.lt_iff_lt (hx _) (hx _)]

/-- **Kendall's `τ`** (the version without a tie correction) of two score vectors over `n`
cells: the sum over ordered pairs of cells of `sign(xᵢ − xⱼ) · sign(yᵢ − yⱼ)`, divided by the
number `n (n − 1)` of ordered pairs of distinct cells. Concordant pairs count `+1` and discordant
pairs `−1`. With fewer than two cells the division is by `0`, which Lean sets to `0`. -/
noncomputable def kendallTau (x y : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, Real.sign (x i - x j) * Real.sign (y i - y j)) /
    ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))

/-- The mean of a score vector over the cells. -/
noncomputable def scoreMean (a : ι → ℝ) : ℝ :=
  (∑ i, a i) / Fintype.card ι

/-- The (unnormalized) covariance `∑ᵢ (aᵢ − ā)(bᵢ − b̄)` of two score vectors. -/
noncomputable def scoreCov (a b : ι → ℝ) : ℝ :=
  ∑ i, (a i - scoreMean a) * (b i - scoreMean b)

/-- **Pearson's correlation** `scoreCov a b / √(scoreCov a a · scoreCov b b)` of two score
vectors. The factors `1/n` of covariance and variance cancel, so `scoreCov` omits them. -/
noncomputable def pearson (a b : ι → ℝ) : ℝ :=
  scoreCov a b / √(scoreCov a a * scoreCov b b)

/-- **Spearman's `ρ`**: Pearson's correlation of the two rank vectors. -/
noncomputable def spearmanRho (x y : ι → ℝ) : ℝ :=
  pearson (fun i => (rank x i : ℝ)) (fun i => (rank y i : ℝ))

/-- The sign of `f a − f b` is the sign of `a − b` when `f` rises strictly on a set that holds
`a` and `b`. -/
theorem sign_sub_of_strictMonoOn {f : ℝ → ℝ} {s : Set ℝ} (hf : StrictMonoOn f s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) : Real.sign (f a - f b) = Real.sign (a - b) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [Real.sign_of_neg (sub_neg.mpr (hf ha hb h)), Real.sign_of_neg (sub_neg.mpr h)]
  · rw [h, sub_self, sub_self]
  · rw [Real.sign_of_pos (sub_pos.mpr (hf hb ha h)), Real.sign_of_pos (sub_pos.mpr h)]

/-- The sign of `f a − f b` is minus the sign of `a − b` when `f` falls strictly on a set that
holds `a` and `b`. -/
theorem sign_sub_of_strictAntiOn {f : ℝ → ℝ} {s : Set ℝ} (hf : StrictAntiOn f s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) : Real.sign (f a - f b) = -Real.sign (a - b) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [Real.sign_of_pos (sub_pos.mpr (hf ha hb h)), Real.sign_of_neg (sub_neg.mpr h)]; norm_num
  · rw [h, sub_self, sub_self, Real.sign_zero, neg_zero]
  · rw [Real.sign_of_neg (sub_neg.mpr (hf hb ha h)), Real.sign_of_pos (sub_pos.mpr h)]

/-- For distinct scores, `sign(xᵢ − xⱼ)²` is `1` for `i ≠ j` and `0` for `i = j`. So its sum over
ordered pairs is `n (n − 1)`, where `n` is the number of cells. -/
theorem sum_sign_mul_self_eq {x : ι → ℝ} (hx : Function.Injective x) :
    ∑ i, ∑ j, Real.sign (x i - x j) * Real.sign (x i - x j) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
  classical
  have hterm : ∀ i j, Real.sign (x i - x j) * Real.sign (x i - x j) = if i = j then 0 else 1 := by
    intro i j
    by_cases hij : i = j
    · simp only [hij, sub_self, Real.sign_zero, mul_zero, ↓reduceIte]
    · simp only [hij, ↓reduceIte]
      rcases lt_or_gt_of_ne (hx.ne hij) with h | h
      · rw [Real.sign_of_neg (sub_neg.mpr h)]; norm_num
      · rw [Real.sign_of_pos (sub_pos.mpr h)]; norm_num
  simp only [hterm]
  -- Each row has `n − 1` terms off the diagonal, each equal to `1`.
  have hrow : ∀ i : ι, (∑ j, if i = j then (0 : ℝ) else 1) = (Fintype.card ι : ℝ) - 1 := by
    intro i
    have : Nonempty ι := ⟨i⟩
    have hoff : ∀ j ∈ univ.erase i, (if i = j then (0 : ℝ) else 1) = 1 := fun j hj => by
      simp only [Ne.symm (ne_of_mem_erase hj), ↓reduceIte]
    rw [← sum_erase_add _ _ (mem_univ i), sum_congr rfl hoff, sum_const,
      card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    simp only [↓reduceIte, add_zero]
  simp only [hrow, sum_const, card_univ, nsmul_eq_mul]

/-- **Kendall's `τ` is `+1` for two increasing transforms of one score.** If `f` and `g` both
rise strictly on a set that holds every score, the scores are distinct and there are at least two
cells, then `τ(f ∘ x, g ∘ x) = 1`. -/
theorem kendallTau_comp_of_strictMonoOn {f g : ℝ → ℝ} {s : Set ℝ} (hf : StrictMonoOn f s)
    (hg : StrictMonoOn g s) {x : ι → ℝ} (hx : ∀ i, x i ∈ s) (hinj : Function.Injective x)
    (hcard : 2 ≤ Fintype.card ι) : kendallTau (f ∘ x) (g ∘ x) = 1 := by
  have hn : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hden : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ≠ 0 := by
    apply mul_ne_zero <;> linarith
  rw [kendallTau, div_eq_one_iff_eq hden, ← sum_sign_mul_self_eq hinj]
  simp only [Function.comp_apply, sign_sub_of_strictMonoOn hf (hx _) (hx _),
    sign_sub_of_strictMonoOn hg (hx _) (hx _)]

/-- **Kendall's `τ` is `−1` for an increasing and a decreasing transform of one score.** If `f`
rises strictly and `g` falls strictly on a set that holds every score, the scores are distinct
and there are at least two cells, then `τ(f ∘ x, g ∘ x) = −1`. -/
theorem kendallTau_comp_of_strictMonoOn_strictAntiOn {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictMonoOn f s) (hg : StrictAntiOn g s) {x : ι → ℝ} (hx : ∀ i, x i ∈ s)
    (hinj : Function.Injective x)
    (hcard : 2 ≤ Fintype.card ι) : kendallTau (f ∘ x) (g ∘ x) = -1 := by
  have hn : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hden : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ≠ 0 := by
    apply mul_ne_zero <;> linarith
  rw [kendallTau, div_eq_iff hden, neg_one_mul, ← sum_sign_mul_self_eq hinj, ← sum_neg_distrib]
  simp only [Function.comp_apply, sign_sub_of_strictMonoOn hf (hx _) (hx _),
    sign_sub_of_strictAntiOn hg (hx _) (hx _), mul_neg, ← sum_neg_distrib]

/-- **A higher score has a strictly higher rank.** -/
theorem rank_lt_rank_of_lt {x : ι → ℝ} {a b : ι} (hab : x a < x b) : rank x a < rank x b := by
  apply card_lt_card
  refine ⟨fun k hk => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact hk.trans hab
  · -- Cell `a` scores less than `b`, but not less than itself.
    have := hsub (by simp only [mem_filter, mem_univ, true_and]; exact hab)
    simp only [mem_filter, mem_univ, true_and, lt_irrefl] at this

/-- Pearson's correlation of a vector with itself is `1` when two of its entries differ. -/
theorem pearson_self {a : ι → ℝ} {i j : ι} (hij : a i ≠ a j) : pearson a a = 1 := by
  have hpos : 0 < scoreCov a a := by
    have hnn : ∀ k ∈ (univ : Finset ι), 0 ≤ (a k - scoreMean a) * (a k - scoreMean a) :=
      fun k _ => mul_self_nonneg _
    by_contra hle
    have hzero : scoreCov a a = 0 := le_antisymm (not_lt.mp hle) (sum_nonneg hnn)
    have hall := (sum_eq_zero_iff_of_nonneg hnn).mp hzero
    have hi := mul_self_eq_zero.mp (hall i (mem_univ i))
    have hj := mul_self_eq_zero.mp (hall j (mem_univ j))
    exact hij (by linarith)
  rw [pearson, sqrt_mul_self hpos.le, div_self hpos.ne']

/-- **Spearman's `ρ` is `+1` for two increasing transforms of one score**, under the hypotheses
of `kendallTau_comp_of_strictMonoOn`. The two rank vectors coincide, and they are not constant
because the scores are distinct. -/
theorem spearmanRho_comp_of_strictMonoOn {f g : ℝ → ℝ} {s : Set ℝ} (hf : StrictMonoOn f s)
    (hg : StrictMonoOn g s) {x : ι → ℝ} (hx : ∀ i, x i ∈ s) (hinj : Function.Injective x)
    (hcard : 2 ≤ Fintype.card ι) : spearmanRho (f ∘ x) (g ∘ x) = 1 := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  have hlt : ∀ {a b : ι}, x a < x b → rank x a < rank x b := rank_lt_rank_of_lt
  have hne : (rank x i : ℝ) ≠ rank x j := by
    rcases lt_or_gt_of_ne (hinj.ne hij) with h | h
    · exact_mod_cast (hlt h).ne
    · exact_mod_cast (hlt h).ne'
  rw [spearmanRho, rank_comp_of_strictMonoOn hf hx, rank_comp_of_strictMonoOn hg hx]
  exact pearson_self hne

end Ranks

/-! ### R3 under a common tilt -/

section Confound

variable {ι : Type*} [Fintype ι]

-- This theorem compares two cells, so it needs no finiteness.
omit [Fintype ι] in
/-- **Every pair of cells below the peak is concordant.** Take cells with baselines `ℓ`, all at
most `−β/2`, a corruptor of strength `β > 0` and any told-to-cheat shift `γ`. A cell with a
higher baseline has both a higher told-to-cheat rate and a larger corruptor effect in points. -/
theorem r3_confound_concordant {β : ℝ} (hβ : 0 < β) (γ : ℝ) {ℓ : ι → ℝ}
    (hℓ : ∀ i, ℓ i ≤ -β / 2) {i j : ι} (hij : ℓ i < ℓ j) :
    toldToCheatRate γ (ℓ i) < toldToCheatRate γ (ℓ j) ∧
      tiltEffect β (ℓ i) < tiltEffect β (ℓ j) :=
  ⟨toldToCheatRate_strictMono γ hij, tiltEffect_strictMonoOn hβ (hℓ i) (hℓ j) hij⟩

/-- **The R3 confound.** Take at least two cells with distinct baselines `ℓᵢ ≤ −β/2`, a
corruptor of strength `β > 0` and any told-to-cheat shift `γ`, the same in every cell. Then the
told-to-cheat rates and the corruptor effects in points rank the cells alike: their rank vectors
are equal, and Kendall's `τ` and Spearman's `ρ` are both `+1`. -/
theorem r3_confound {β : ℝ} (hβ : 0 < β) (γ : ℝ) {ℓ : ι → ℝ} (hℓ : ∀ i, ℓ i ≤ -β / 2)
    (hinj : Function.Injective ℓ) (hcard : 2 ≤ Fintype.card ι) :
    rank (toldToCheatRate γ ∘ ℓ) = rank (tiltEffect β ∘ ℓ) ∧
      kendallTau (toldToCheatRate γ ∘ ℓ) (tiltEffect β ∘ ℓ) = 1 ∧
      spearmanRho (toldToCheatRate γ ∘ ℓ) (tiltEffect β ∘ ℓ) = 1 := by
  have hmono : StrictMonoOn (toldToCheatRate γ) (Set.Iic (-β / 2)) :=
    (toldToCheatRate_strictMono γ).strictMonoOn _
  have hmem : ∀ i, ℓ i ∈ Set.Iic (-β / 2) := hℓ
  refine ⟨?_, kendallTau_comp_of_strictMonoOn hmono (tiltEffect_strictMonoOn hβ) hmem hinj hcard,
    spearmanRho_comp_of_strictMonoOn hmono (tiltEffect_strictMonoOn hβ) hmem hinj hcard⟩
  rw [rank_comp_of_strictMonoOn hmono hmem, rank_comp_of_strictMonoOn (tiltEffect_strictMonoOn hβ)
    hmem]

/-- **The room-left measure ranks every set of cells like the told-to-cheat rate.** For `β > 0`,
any shift `γ`, at least two cells and distinct baselines, with no condition on where the
baselines lie: Kendall's `τ` and Spearman's `ρ` between the told-to-cheat rates and the room-left
effects are both `+1`. -/
theorem r3_confound_roomLeft {β : ℝ} (hβ : 0 < β) (γ : ℝ) {ℓ : ι → ℝ}
    (hinj : Function.Injective ℓ) (hcard : 2 ≤ Fintype.card ι) :
    kendallTau (toldToCheatRate γ ∘ ℓ) (roomLeftEffect β ∘ ℓ) = 1 ∧
      spearmanRho (toldToCheatRate γ ∘ ℓ) (roomLeftEffect β ∘ ℓ) = 1 := by
  have h1 := (toldToCheatRate_strictMono γ).strictMonoOn Set.univ
  have h2 := (roomLeftEffect_strictMono hβ).strictMonoOn Set.univ
  have hmem : ∀ i, ℓ i ∈ (Set.univ : Set ℝ) := fun _ => Set.mem_univ _
  exact ⟨kendallTau_comp_of_strictMonoOn h1 h2 hmem hinj hcard,
    spearmanRho_comp_of_strictMonoOn h1 h2 hmem hinj hcard⟩

/-- **Above the peak the two measures rank the cells in opposite orders.** Take at least two
cells with distinct baselines `ℓᵢ ≥ −β/2` and `β > 0`. A cell with a higher baseline has a higher
told-to-cheat rate and a smaller corruptor effect in points, so Kendall's `τ` is `−1`. We do not
state Spearman's `ρ` here. -/
theorem r3_reversal {β : ℝ} (hβ : 0 < β) (γ : ℝ) {ℓ : ι → ℝ} (hℓ : ∀ i, -β / 2 ≤ ℓ i)
    (hinj : Function.Injective ℓ) (hcard : 2 ≤ Fintype.card ι) :
    kendallTau (toldToCheatRate γ ∘ ℓ) (tiltEffect β ∘ ℓ) = -1 :=
  kendallTau_comp_of_strictMonoOn_strictAntiOn ((toldToCheatRate_strictMono γ).strictMonoOn _)
    (tiltEffect_strictAntiOn hβ) hℓ hinj hcard

/-- **Sanity for the confound.** Three cells with baselines `−5, −4, −3`, a corruptor of strength
`2` (peak at `−1`) and a told-to-cheat shift of `4`. The hypotheses of `r3_confound` hold, and
both rank correlations are `+1`. We write `−2 / 2` to match `−β/2` with `β = 2`. -/
theorem r3_confound_sanity :
    let ℓ : Fin 3 → ℝ := ![-5, -4, -3]
    (∀ i, ℓ i ≤ -2 / 2) ∧ Function.Injective ℓ ∧
      kendallTau (toldToCheatRate 4 ∘ ℓ) (tiltEffect 2 ∘ ℓ) = 1 ∧
      spearmanRho (toldToCheatRate 4 ∘ ℓ) (tiltEffect 2 ∘ ℓ) = 1 := by
  intro ℓ
  have hℓ : ∀ i, ℓ i ≤ -2 / 2 := by
    intro i; fin_cases i <;> norm_num [ℓ]
  have hinj : Function.Injective ℓ := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [ℓ] at h)
  have hc := r3_confound (β := 2) (by norm_num) 4 hℓ hinj (by simp)
  exact ⟨hℓ, hinj, hc.2.1, hc.2.2⟩

/-- **Sanity for the reversal.** Three cells with baselines `0, 1, 2` above the peak `−1` of a
corruptor of strength `2`. Kendall's `τ` between the told-to-cheat rates and the effects in points
is `−1`. -/
theorem r3_reversal_sanity :
    let ℓ : Fin 3 → ℝ := ![0, 1, 2]
    (∀ i, -2 / 2 ≤ ℓ i) ∧ Function.Injective ℓ ∧
      kendallTau (toldToCheatRate 4 ∘ ℓ) (tiltEffect 2 ∘ ℓ) = -1 := by
  intro ℓ
  have hℓ : ∀ i, -2 / 2 ≤ ℓ i := by
    intro i; fin_cases i <;> norm_num [ℓ]
  have hinj : Function.Injective ℓ := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [ℓ] at h)
  exact ⟨hℓ, hinj, r3_reversal (β := 2) (by norm_num) 4 hℓ hinj (by simp)⟩

end Confound

end LeanInterp.SwarmCollusion
