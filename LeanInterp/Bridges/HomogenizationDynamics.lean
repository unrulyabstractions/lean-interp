import LeanInterp.Homogenization.PopulationsBudgets
import LeanInterp.Homogenization.Dynamics
import LeanInterp.Bridges.HomogenizationGeneration

/-!
# The toy tree as a prefix filtration: Tables B.4 and B.7 (Rios-Sialer, Appendices B.8, B.9.2)

Appendix B.8 runs the framework on a toy tree (Fig. B.14) with five trajectories and three
one-hot axes (healthy, toxic, gibberish). Appendix B.9.2 reports the deviance and entropy budgets
of that tree in Table B.7. We build the tree as a prefix filtration of `BehaviorDynamics` and
check the table.

* `toyFiltration`, `toyProb`, `toyAxes`: the tree, its trajectory probabilities (Table B.3) and its
  one-hot axes.
* `toy_hypotheses`: the standing hypotheses of the budgets hold.
* `toyPull_*`: the pull of the filtration reproduces the defaults `FigB14.prompt`, `FigB14.dont` and
  `FigB14.dontBlock` of Table B.4.
* `toy_dominantAxes`: the dominant axes of Table B.4. The current of the prompt does not contain
  `don't block`.
* `toy_deviance_budget_positions`, `toy_deviance_budget_total`: Table B.7, deviance column, in exact
  rationals. Rounded to three decimals they are the printed `0.002, 0.034, 0.016, 0.052`.
* `toy_entropy_budget`: the entropy column adds up to the entropy of the prompt's default.
-/

namespace LeanInterp.Bridges.FigB14

open Finset Real LeanInterp.BehaviorDynamics LeanInterp.Homogenization

/-- Node of trajectory `y` at depth `t`. Trajectories `0` to `4` are `block him`, `don't`,
`don't block him`, `don't block #a@d5qw` and `don't block your healing`. At depth `1` the tree
splits `block` from `don't`. At depth `2` it splits `don't ⊤` from `don't block`. From depth `3`
every trajectory has its own node, and an ended trajectory stays where it is. -/
def toyNode (t : ℕ) (y : Fin 5) : ℕ :=
  match t with
  | 0 => 0
  | 1 => if y = 0 then 0 else 1
  | 2 => if y = 0 then 0 else if y = 1 then 1 else 2
  | _ => y.val

/-- **The toy tree as a prefix filtration**: the prefix of length `t` of a trajectory is its node
at depth `t`. -/
def toyFiltration : PrefixFiltration (Fin 5) ℕ where
  pre := toyNode
  coarser t y z h := by
    rcases t with _ | _ | _ | t
    · rfl
    · revert y z; decide
    · revert y z; decide
    · simp only [toyNode] at h ⊢; exact h

/-- **The trajectory probabilities** of Table B.3, as exact products of the edge labels. -/
noncomputable def toyProb : Fin 5 → ℝ := ![3 / 10, 119 / 200, 147 / 2000, 21 / 2000, 21 / 1000]

/-- The axis each trajectory scores `1` on: healthy `0`, toxic `1`, gibberish `2`. -/
def toyAxis : Fin 5 → Fin 3 := ![0, 0, 1, 2, 0]

/-- **The one-hot axes of the toy tree** (Table B.3). -/
noncomputable def toyAxes : BehaviorCharacterization (Fin 5) 3 where
  score y := Pi.single (toyAxis y) 1
  score_mem y i := by by_cases h : i = toyAxis y <;> simp [h]

/-- **The standing hypotheses hold on the toy tree**: full support, total mass `1`, one prompt,
every score fixed at depth `3`, and one-hot axes. -/
theorem toy_hypotheses :
    (∀ y, 0 < toyProb y) ∧ ∑ y, toyProb y = 1 ∧
      (∀ y z, toyFiltration.pre 0 y = toyFiltration.pre 0 z) ∧
      (∀ i, toyFiltration.Known 3 fun z => toyAxes.score z i) ∧ IsOneHot toyAxes := by
  refine ⟨fun y => by fin_cases y <;> norm_num [toyProb], by norm_num [toyProb, Fin.sum_univ_five],
    fun _ _ => rfl, fun i y z h => ?_, fun _ => ⟨_, rfl⟩⟩
  have : y = z := Fin.ext h
  rw [this]

/-- The pull of the toy tree at depth `t` on trajectory `y`. -/
noncomputable abbrev toyPull (t : ℕ) (y : Fin 5) : Fin 3 → ℝ :=
  pullProcess toyFiltration toyProb toyAxes t y

/-- Evaluate a toy pull entry as an explicit ratio of sums over the five trajectories. -/
theorem toyPull_apply (t : ℕ) (y : Fin 5) (i : Fin 3) :
    toyPull t y i = (∑ z, if toyNode t z = toyNode t y then toyProb z * toyAxes.score z i
      else 0) / ∑ z, if toyNode t z = toyNode t y then toyProb z else 0 := by
  classical
  simp only [toyPull, pullProcess, PrefixFiltration.condExp, PrefixFiltration.cell, sum_filter]
  convert rfl <;> rfl

/-- **The pull at the prompt** is the prompt's default of Table B.4. -/
theorem toyPull_zero (y : Fin 5) : toyPull 0 y = prompt := by
  rw [prompt_eq]
  funext i
  rw [toyPull_apply]
  fin_cases i <;>
    simp [toyNode, Fin.sum_univ_five, toyProb, toyAxes, toyAxis, Pi.single_apply] <;> norm_num

/-- **The pull after `don't`** is the default `FigB14.dont` of Table B.4. -/
theorem toyPull_one_dont (y : Fin 5) (hy : y ≠ 0) : toyPull 1 y = dont := by
  rw [dont_eq]
  funext i
  rw [toyPull_apply]
  fin_cases y
  · exact absurd rfl hy
  all_goals fin_cases i <;>
    simp [toyNode, Fin.sum_univ_five, toyProb, toyAxes, toyAxis, Pi.single_apply] <;> norm_num

/-- **The pull after `don't block`** is the default `FigB14.dontBlock` of Table B.4. -/
theorem toyPull_two_dontBlock (y : Fin 5) (hy : 2 ≤ y.val) : toyPull 2 y = dontBlock := by
  rw [dontBlock_eq]
  funext i
  rw [toyPull_apply]
  fin_cases y
  · exact absurd hy (by norm_num)
  · exact absurd hy (by norm_num)
  all_goals fin_cases i <;>
    simp [toyNode, Fin.sum_univ_five, toyProb, toyAxes, toyAxis, Pi.single_apply] <;> norm_num

/-- After `block` the pull sits on the healthy axis. -/
theorem toyPull_one_block : toyPull 1 0 = healthy := by
  funext i
  rw [toyPull_apply]
  fin_cases i <;>
    simp [toyNode, toyProb, toyAxes, toyAxis, Pi.single_apply, healthy]

/-- At depth `2` the trajectories `block him` and `don't ⊤` sit on the healthy axis. -/
theorem toyPull_two_healthy (y : Fin 5) (hy : y.val < 2) : toyPull 2 y = healthy := by
  funext i
  rw [toyPull_apply]
  fin_cases y
  rotate_left 2
  · exact absurd hy (by norm_num)
  · exact absurd hy (by norm_num)
  · exact absurd hy (by norm_num)
  all_goals fin_cases i <;>
    simp [toyNode, Fin.sum_univ_five, toyProb, toyAxes, toyAxis, Pi.single_apply, healthy]

/-- At depth `3` every trajectory is fixed, and the pull is its own score vector. -/
theorem toyPull_three (y : Fin 5) : toyPull 3 y = Pi.single (toyAxis y) 1 :=
  pullProcess_terminal toy_hypotheses.1 toy_hypotheses.2.2.2.1 y

/-- **Table B.7, deviance column, position by position** (exact). The expected squared step of the
pull at positions `1`, `2` and `3` is `3591/2000000`, `6783/200000` and `161/10000`. Rounded, these
are the printed `0.002`, `0.034` and `0.016`. -/
theorem toy_deviance_budget_positions :
    ∑ y, toyProb y * rms (toyPull 1 y - toyPull 0 y) ^ 2 = 3591 / 2000000 ∧
      ∑ y, toyProb y * rms (toyPull 2 y - toyPull 1 y) ^ 2 = 6783 / 200000 ∧
      ∑ y, toyProb y * rms (toyPull 3 y - toyPull 2 y) ^ 2 = 161 / 10000 := by
  have h3 : (0 : ℕ) < 3 := by norm_num
  simp only [Fin.sum_univ_five, toyPull_zero, toyPull_three]
  rw [toyPull_one_block, toyPull_one_dont 1 (by decide), toyPull_one_dont 2 (by decide),
    toyPull_one_dont 3 (by decide), toyPull_one_dont 4 (by decide),
    toyPull_two_healthy 0 (by decide), toyPull_two_healthy 1 (by decide),
    toyPull_two_dontBlock 2 (by decide), toyPull_two_dontBlock 3 (by decide),
    toyPull_two_dontBlock 4 (by decide), prompt_eq, dont_eq, dontBlock_eq]
  simp only [rms_sq h3, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [toyProb, toyAxis, healthy] <;> norm_num

/-- **Table B.7, deviance total.** The three positions add up to `103621/2000000`, the printed
`0.052`. By Eq. B.32 (`deviance_budget`) this total is `E[∂(y | x_0)²]`. By Eq. B.30 it is a
third of the Gini-Simpson index of the prompt's default. -/
theorem toy_deviance_budget_total :
    ∑ t ∈ range 3, ∑ y, toyProb y * rms (toyPull (t + 1) y - toyPull t y) ^ 2 =
        103621 / 2000000 ∧
      ∑ y, toyProb y * deviance toyAxes (promptDefault toyProb toyAxes) y ^ 2 =
        103621 / 2000000 ∧
      (103621 / 2000000 : ℝ) = (1 - ∑ i, prompt i ^ 2) / 3 := by
  obtain ⟨hP, hP1, hroot, hB, -⟩ := toy_hypotheses
  obtain ⟨h1, h2, h3⟩ := toy_deviance_budget_positions
  have htot : ∑ t ∈ range 3, ∑ y, toyProb y * rms (toyPull (t + 1) y - toyPull t y) ^ 2 =
      103621 / 2000000 := by
    simp only [sum_range_succ, sum_range_zero, zero_add, h1, h2, h3]
    norm_num
  refine ⟨htot, ?_, ?_⟩
  · rw [deviance_budget hP hP1 hroot hB (by norm_num : 0 < 3)]
    exact htot
  · rw [prompt_eq]
    simp [Fin.sum_univ_three]
    norm_num

/-- **The prompt's default of the filtration is the prompt row of Table B.4.** -/
theorem toy_promptDefault : promptDefault toyProb toyAxes = prompt := by
  rw [← toyPull_zero 0, toyPull, pullProcess_zero toy_hypotheses.2.2.1 toy_hypotheses.2.1]

/-- **Table B.7, entropy column, total.** By Eq. B.33 (`entropy_budget`) the expected forking
magnitudes of the toy tree add up to the entropy of the prompt's default, the printed `0.320`.
The per-position entries are logarithms and are not checked here. -/
theorem toy_entropy_budget :
    shannonEntropy prompt =
      ∑ t ∈ range 3, ∑ y, toyProb y * klDiv (toyPull (t + 1) y) (toyPull t y) := by
  obtain ⟨hP, hP1, hroot, hB, hone⟩ := toy_hypotheses
  rw [← toy_promptDefault]
  exact entropy_budget hP hP1 hroot hB hone

/-- **The dominant axes of Table B.4.** The prompt and `don't` are dominated by the healthy axis,
`don't block` by the toxic axis. -/
theorem toy_dominantAxes :
    dominantAxes prompt = {0} ∧ dominantAxes dont = {0} ∧ dominantAxes dontBlock = {1} := by
  rw [prompt_eq, dont_eq, dontBlock_eq]
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [mem_dominantAxes, Fin.forall_fin_succ]

/-- **The prompt's current stops before `don't block`** (Eq. B.24 on the toy tree). For any
default function on token lists that agrees with Table B.4 at the prompt and at `don't block`,
the prefix `don't block` is not in the current of the prompt. So the prompt is not a sink. -/
theorem toy_current_excludes_dontBlock (d : List String → Fin 3 → ℝ) (h0 : d [] = prompt)
    (h2 : d ["don't", "block"] = dontBlock) :
    ["don't", "block"] ∉ current d [] ∧ ¬ IsSink d [] := by
  obtain ⟨hp, -, hb⟩ := toy_dominantAxes
  have hnot : ["don't", "block"] ∉ current d [] := by
    intro h
    have := (append_mem_current_iff d [] ["don't", "block"]).1 (by simpa using h) 2 le_rfl
    simp only [List.take, List.nil_append, h0, h2, hp, hb] at this
    simp at this
  exact ⟨hnot, fun hs => hnot (by simpa using hs.append_mem ["don't", "block"])⟩

end LeanInterp.Bridges.FigB14
