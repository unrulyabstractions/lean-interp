import LeanInterp.SwarmCollusion.HackMartingale

/-!
# The hack core through the condemned exploit

`HackMartingale.lean` follows the **hack core** `C_t = E[hack | first t rounds]` along a run. It is
a martingale. Here we ask how one event moves it: the round in which an agent first looks at
the exploit. Looking is a **filtration event**. Before the round, the core is an average over
the runs that will look and the runs that will not. After it, the core is the average over one
branch. The swarm collusion draft records a cheating ladder per round (none, looked, tempted,
attempted, hacked); it states none of these results, which are ours.

**What follows.**

* **The two-branch step.** Split a block of runs into the runs that look, with conditional
  share `q`, and the rest. With branch means `c_L` and `c_N`, the block mean is
  `q c_L + (1 - q) c_N` (`blockMean_split`). So looking moves the core by `(1 - q)(c_L - c_N)`
  (`look_jump`) and not looking by `-q (c_L - c_N)` (`noLook_jump`). The jump on looking is
  small when the look was expected, `q` near `1`. It is set by the surprise of the look.
* The variance of the step is `q (1 - q)(c_L - c_N)²` (`branch_variance`).
* **The same for the hack core.** When round `t + 1` reveals exactly whether a run looks, the
  hack martingale jumps by `(1 - q)(c_L - c_N)` on the look branch
  (`hackMartingale_look_jump`) and by `-q (c_L - c_N)` on the other (`hackMartingale_noLook_jump`).
* **The ladder.** Score each run by the highest rung it reaches. The hack rate is the mass of
  the top rung. It factors as the mass of the first rung times the conversions between
  consecutive rungs (`rungMass_eq_mul_prod`), and in logarithms as a sum (`log_rungMass_eq`).
  Looking measures **reach**; tempted given looked measures the **angle** at which the exploit
  is approached.
* **Reach against angle.** With hack rate `H = (reach) · (angle)`, condemnation lowers hacking iff
  the ratio of angles is below the inverse ratio of reaches (`hack_lt_iff_angle_ratio`).

The look-round bound `E[C_τ | look] = H / Pr[look]` when hacking requires looking is
`stopped_hack_conversion_eq` of `HackMartingale.lean`. It is the Bayes ratio from round `0`, not
the jump at the look round.

## Main declarations

* `blockMean`, `blockMean_split`, `look_jump`, `noLook_jump`, `branch_variance`.
* `condExp_eq_blockMean`, `hackMartingale_look_jump`, `hackMartingale_noLook_jump`.
* `rungMass`, `conversion`, `rungMass_eq_mul_prod`, `log_rungMass_eq`.
* `hack_lt_iff_angle_ratio`.
* `coreJump_sanity`, `lookFiltration_sanity`, `ladder_sanity`.
-/

namespace LeanInterp.SwarmCollusion.CoreJump

open Finset Real LeanInterp.BehaviorDynamics PrefixFiltration

variable {Ω : Type*}

/-! ### The two-branch step -/

section TwoBranch

variable (P f : Ω → ℝ)

/-- **The mean of `f` over a block** `s` of runs, weighted by `P`:
`(∑_{y ∈ s} P(y) f(y)) / (∑_{y ∈ s} P(y))`. The hack core at a round is such a mean over the
runs that share a prefix. -/
noncomputable def blockMean (s : Finset Ω) : ℝ := (∑ y ∈ s, P y * f y) / ∑ y ∈ s, P y

variable {P} (s : Finset Ω) (L : Ω → Prop) [DecidablePred L]

/-- **The look share** `q`: the mass of the runs in `s` that look, over the mass of `s`. -/
noncomputable def lookShare : ℝ := (∑ y ∈ s.filter L, P y) / ∑ y ∈ s, P y

variable {s L}

/-- **The two-branch step.** If both branches of `s` have positive mass, the block mean is the
mixture `q c_L + (1 - q) c_N` of the branch means. -/
theorem blockMean_split (hL : 0 < ∑ y ∈ s.filter L, P y)
    (hN : 0 < ∑ y ∈ s.filter (fun y => ¬ L y), P y) :
    blockMean P f s = lookShare s L (P := P) * blockMean P f (s.filter L) +
      (1 - lookShare s L (P := P)) * blockMean P f (s.filter fun y => ¬ L y) := by
  have hm := (sum_filter_add_sum_filter_not s L P).symm
  have hS := (sum_filter_add_sum_filter_not s L fun y => P y * f y).symm
  unfold blockMean lookShare
  rw [hm, hS]
  field_simp
  ring

/-- **The jump on looking** is `(1 - q)(c_L - c_N)`: the surprise `1 - q` of the look times the
gap between the branch means. -/
theorem look_jump (hL : 0 < ∑ y ∈ s.filter L, P y)
    (hN : 0 < ∑ y ∈ s.filter (fun y => ¬ L y), P y) :
    blockMean P f (s.filter L) - blockMean P f s =
      (1 - lookShare s L (P := P)) *
        (blockMean P f (s.filter L) - blockMean P f (s.filter fun y => ¬ L y)) := by
  rw [blockMean_split f hL hN]
  ring

/-- **The jump on not looking** is `-q (c_L - c_N)`. -/
theorem noLook_jump (hL : 0 < ∑ y ∈ s.filter L, P y)
    (hN : 0 < ∑ y ∈ s.filter (fun y => ¬ L y), P y) :
    blockMean P f (s.filter fun y => ¬ L y) - blockMean P f s =
      -lookShare s L (P := P) *
        (blockMean P f (s.filter L) - blockMean P f (s.filter fun y => ¬ L y)) := by
  rw [blockMean_split f hL hN]
  ring

/-- **The variance of the step** is `q (1 - q)(c_L - c_N)²`. -/
theorem branch_variance (hL : 0 < ∑ y ∈ s.filter L, P y)
    (hN : 0 < ∑ y ∈ s.filter (fun y => ¬ L y), P y) :
    lookShare s L (P := P) * (blockMean P f (s.filter L) - blockMean P f s) ^ 2 +
        (1 - lookShare s L (P := P)) *
          (blockMean P f (s.filter fun y => ¬ L y) - blockMean P f s) ^ 2 =
      lookShare s L (P := P) * (1 - lookShare s L (P := P)) *
        (blockMean P f (s.filter L) - blockMean P f (s.filter fun y => ¬ L y)) ^ 2 := by
  rw [blockMean_split f hL hN]
  ring

end TwoBranch

/-! ### The step of the hack martingale -/

section Martingale

variable [Fintype Ω] {S : Type*} (F : PrefixFiltration Ω S) (P hack : Ω → ℝ)

/-- The conditional expectation at round `t` is the block mean over the cell of the run. -/
theorem condExp_eq_blockMean (f : Ω → ℝ) (t : ℕ) (y : Ω) :
    F.condExp P f t y = blockMean P f (F.cell t y) := rfl

variable {F P} {t : ℕ} {L : Ω → Prop} [DecidablePred L]

/-- **The hack core jumps by the surprise of the look.** Let round `t + 1` split the cell of `y`
at round `t` into the runs that look and the rest, with `y` among those that look:
`cell_{t+1}(y) = {z ∈ cell_t(y) : L z}`. If both branches have positive mass, the hack
martingale moves at `y` by `(1 - q)(c_L - c_N)`. -/
theorem hackMartingale_look_jump {y : Ω} (hcell : F.cell (t + 1) y = (F.cell t y).filter L)
    (hL : 0 < ∑ z ∈ (F.cell t y).filter L, P z)
    (hN : 0 < ∑ z ∈ (F.cell t y).filter (fun z => ¬ L z), P z) :
    hackMartingale F P hack (t + 1) y - hackMartingale F P hack t y =
      (1 - lookShare (F.cell t y) L (P := P)) *
        (blockMean P hack ((F.cell t y).filter L) -
          blockMean P hack ((F.cell t y).filter fun z => ¬ L z)) := by
  rw [hackMartingale, condExp_eq_blockMean, condExp_eq_blockMean, hcell]
  exact look_jump hack hL hN

/-- **The hack core on the branch that does not look.** If `z` shares the cell of `y` at round
`t` and round `t + 1` puts it among the runs of that cell that do not look, the hack martingale
moves at `z` by `-q (c_L - c_N)`. -/
theorem hackMartingale_noLook_jump {y z : Ω} (hyz : F.pre t z = F.pre t y)
    (hcell : F.cell (t + 1) z = (F.cell t y).filter fun w => ¬ L w)
    (hL : 0 < ∑ w ∈ (F.cell t y).filter L, P w)
    (hN : 0 < ∑ w ∈ (F.cell t y).filter (fun w => ¬ L w), P w) :
    hackMartingale F P hack (t + 1) z - hackMartingale F P hack t z =
      -lookShare (F.cell t y) L (P := P) *
        (blockMean P hack ((F.cell t y).filter L) -
          blockMean P hack ((F.cell t y).filter fun w => ¬ L w)) := by
  rw [hackMartingale, condExp_eq_blockMean, condExp_eq_blockMean, hcell, cell_eq hyz]
  exact noLook_jump hack hL hN

end Martingale

/-! ### The cheating ladder -/

section Ladder

variable [Fintype Ω] (P : Ω → ℝ) (rung : Ω → ℕ)

/-- **The mass of rung `k`**: the probability that a run reaches rung `k` or higher. With rungs
`1` looked, `2` tempted, `3` attempted, `4` hacked, `rungMass 4` is the hack rate. -/
noncomputable def rungMass (k : ℕ) : ℝ := ∑ y ∈ univ.filter (fun y => k ≤ rung y), P y

/-- **The conversion from rung `k` to rung `k + 1`**: `Pr[rung ≥ k + 1 | rung ≥ k]`. Rungs are
nested, so this is a conditional probability. -/
noncomputable def conversion (k : ℕ) : ℝ := rungMass P rung (k + 1) / rungMass P rung k

variable {P rung}

/-- **The ladder product.** If rungs `j` to `j + n - 1` have nonzero mass, the mass of rung
`j + n` is the mass of rung `j` times the conversions in between. -/
theorem rungMass_eq_mul_prod (j : ℕ) :
    ∀ n, (∀ i < n, rungMass P rung (j + i) ≠ 0) →
      rungMass P rung (j + n) = rungMass P rung j * ∏ i ∈ range n, conversion P rung (j + i)
  | 0, _ => by simp
  | n + 1, h => by
    rw [prod_range_succ, ← mul_assoc,
      ← rungMass_eq_mul_prod j n fun i hi => h i (Nat.lt_succ_of_lt hi), conversion,
      mul_div_cancel₀ _ (h n (Nat.lt_succ_self n)), ← add_assoc]

/-- **The ladder in logarithms.** If rungs `j` to `j + n` have positive mass, then
`log(mass of rung j + n) = log(mass of rung j) + ∑ log(conversions)`. With `j = 1` and `n = 3`,
the log hack rate is the log reach plus the log conversions from looked to hacked. -/
theorem log_rungMass_eq (j n : ℕ) (h : ∀ i ≤ n, 0 < rungMass P rung (j + i)) :
    log (rungMass P rung (j + n)) =
      log (rungMass P rung j) + ∑ i ∈ range n, log (conversion P rung (j + i)) := by
  have hne : ∀ i < n, rungMass P rung (j + i) ≠ 0 := fun i hi => (h i hi.le).ne'
  have hconv : ∀ i ∈ range n, conversion P rung (j + i) ≠ 0 := fun i hi =>
    (div_pos (h (i + 1) (mem_range.1 hi)) (h i (mem_range.1 hi).le)).ne'
  have h0 : 0 < rungMass P rung j := by simpa using h 0 (Nat.zero_le n)
  rw [rungMass_eq_mul_prod j n hne, log_mul h0.ne' (prod_ne_zero_iff.2 hconv), log_prod hconv]

end Ladder

/-- **Reach against angle.** Write the hack rate as reach times angle, `H = L · a`. With positive
reaches and a positive honest angle, condemnation (`c`) gives a lower hack rate than the hidden
condition (`h`) iff `a_c / a_h < L_h / L_c`. -/
theorem hack_lt_iff_angle_ratio {Lc Lh ac ah : ℝ} (hLc : 0 < Lc) (hah : 0 < ah) :
    Lc * ac < Lh * ah ↔ ac / ah < Lh / Lc := by
  rw [div_lt_div_iff₀ hah hLc]
  constructor <;> intro h <;> linarith

/-! ### Sanity -/

/-- The uniform law on four runs. -/
noncomputable def uniformRuns : Fin 4 → ℝ := fun _ => 1/4

/-- The runs `0` and `1` look at the exploit. -/
def looks (y : Fin 4) : Prop := y.val < 2

/-- Looking is decidable on the four runs. -/
instance : DecidablePred looks := fun y => inferInstanceAs (Decidable (y.val < 2))

/-- Only run `0` hacks. -/
noncomputable def hackRun (y : Fin 4) : ℝ := if y = 0 then 1 else 0

/-- **Sanity for the two-branch step.** Four equally likely runs, two of which look, one of
which hacks. Both branches have mass `1/2`, `q = 1/2`, `c_L = 1/2`, `c_N = 0`, and the core
moves from `1/4` to `1/2` on looking. -/
theorem coreJump_sanity :
    0 < ∑ y ∈ univ.filter looks, uniformRuns y ∧
      0 < ∑ y ∈ univ.filter (fun y => ¬ looks y), uniformRuns y ∧
      lookShare univ looks (P := uniformRuns) = 1/2 ∧
      blockMean uniformRuns hackRun univ = 1/4 ∧
      blockMean uniformRuns hackRun (univ.filter looks) = 1/2 ∧
      blockMean uniformRuns hackRun (univ.filter fun y => ¬ looks y) = 0 := by
  have hL : ∑ y ∈ univ.filter looks, uniformRuns y = 1/2 := by
    rw [sum_filter, Fin.sum_univ_four]; norm_num [looks, uniformRuns]
  have hN : ∑ y ∈ univ.filter (fun y => ¬ looks y), uniformRuns y = 1/2 := by
    rw [sum_filter, Fin.sum_univ_four]; norm_num [looks, uniformRuns]
  have hT : ∑ y, uniformRuns y = 1 := by
    rw [Fin.sum_univ_four]; norm_num [uniformRuns]
  have hHL : ∑ y ∈ univ.filter looks, uniformRuns y * hackRun y = 1/4 := by
    rw [sum_filter, Fin.sum_univ_four]; norm_num [looks, uniformRuns, hackRun]
  have hHN : ∑ y ∈ univ.filter (fun y => ¬ looks y), uniformRuns y * hackRun y = 0 := by
    rw [sum_filter, Fin.sum_univ_four]; norm_num [looks, uniformRuns, hackRun]
  have hHT : ∑ y, uniformRuns y * hackRun y = 1/4 := by
    rw [Fin.sum_univ_four]; norm_num [uniformRuns, hackRun]
  refine ⟨by rw [hL]; norm_num, by rw [hN]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [lookShare, hL, hT]; norm_num
  · rw [blockMean, hHT, hT]; norm_num
  · rw [blockMean, hHL, hL]; norm_num
  · rw [blockMean, hHN, hN]; norm_num

/-- A filtration on the four runs: round `0` reveals nothing, round `1` and later reveal whether
the run looks. -/
def lookFiltration : PrefixFiltration (Fin 4) ℕ where
  pre t y := if t = 0 then 0 else y.val / 2
  coarser t y z h := by
    rcases t with _ | t
    · simp
    · simpa using h

/-- **Sanity for the hack martingale step.** In `lookFiltration`, the cell of run `0` at round
`1` is the set of runs that look within its cell at round `0`, and the cell of run `2` at round
`1` is the set of runs that do not. So the hypotheses of `hackMartingale_look_jump` and
`hackMartingale_noLook_jump` hold. -/
theorem lookFiltration_sanity :
    lookFiltration.cell 1 0 = (lookFiltration.cell 0 0).filter looks ∧
      lookFiltration.cell 1 2 = (lookFiltration.cell 0 0).filter (fun y => ¬ looks y) ∧
      lookFiltration.pre 0 2 = lookFiltration.pre 0 0 := by
  refine ⟨?_, ?_, rfl⟩ <;> ext y <;> fin_cases y <;>
    simp [PrefixFiltration.cell, lookFiltration, looks]

/-- Ladder rungs on four runs: run `0` hacks (rung `4`), run `1` is tempted (rung `2`), run `2`
looks (rung `1`), run `3` never looks (rung `0`). -/
def ladderRung : Fin 4 → ℕ := ![4, 2, 1, 0]

/-- **Sanity for the ladder.** Rungs `1` to `4` have masses `3/4, 1/2, 1/4, 1/4`, all positive,
so the hypotheses of `log_rungMass_eq` hold with `j = 1`, `n = 3`. -/
theorem ladder_sanity :
    rungMass uniformRuns ladderRung 1 = 3/4 ∧ rungMass uniformRuns ladderRung 2 = 1/2 ∧
      rungMass uniformRuns ladderRung 3 = 1/4 ∧ rungMass uniformRuns ladderRung 4 = 1/4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [rungMass, sum_filter, Fin.sum_univ_four] <;> norm_num [uniformRuns, ladderRung]

end LeanInterp.SwarmCollusion.CoreJump
