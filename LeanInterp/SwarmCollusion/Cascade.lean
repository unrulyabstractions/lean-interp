import LeanInterp.Homogenization.AxisCovariance

/-!
# Monotone threshold cascades (swarm collusion draft, Section 5.2 and Appendix B.6)

The draft adds **influencers**, agents that are not workers, to a swarm of workers. A
**corruptor** is an influencer that pushes the workers to cheat. `H` is the **hack rate**, the
probability that the swarm hacks, and the **corruptor effect** is
`Δ_cor = H(with corruptors) − H(without)`. The draft varies the number of influencers and reads
the result as a **dose**: one or two influencers give a "lower bound", half the team an "upper
bound" (Section 5.2). That reading presumes that more corruptors never lower the hack rate. This
file proves it in a deterministic threshold model. It also gives two small counterexamples to
diminishing returns in the number of corruptors.

**The model.** A finite set of agents. Each agent has an activation rule: given the set of agents
that already cheat, does it cheat too? The rules are **monotone**: more cheaters never stop an
agent from cheating. Granovetter's threshold rule from sociology, "cheat once at least `θᵢ`
others cheat", is the standard example (`ofThresholds`). Corruptors are permanent cheaters. One
round maps the current cheater set `S` to the corruptors together with every agent whose rule
fires on `S` (`ThresholdModel.step`, the **round map**). Starting from nobody and iterating gives
the **cascade**. The agent set contains the potential corruptors too. A corruptor that is not
deployed is modelled as an agent whose rule never fires, so it never cheats.

**What we prove.**

* After as many rounds as there are agents, the cascade stops. Its final set is the **least fixed
  point** of the round map: the round map leaves it unchanged, and it lies inside every other
  set that the round map leaves unchanged (`ThresholdModel.finalCheaters_isLeast`).
* The final set grows with the corruptor set (`ThresholdModel.finalCheaters_mono`). So every
  hack event that is upward closed, such as "at least `q` workers cheat", is monotone in the
  corruptors. Now let the rules be random: a world `ω` drawn from a law `P` fixes them. The law
  `P` and the rules `M ω` take no corruptor set as input, so deploying corruptors does not
  change any worker's rule. Then the hack rate is monotone in the corruptors and
  `Δ_cor ≥ 0` (`corruptorEffect_nonneg`).
* The influence of a seed set is **not submodular** (it has no diminishing returns) once an agent
  needs two cheating agents before it cheats. `andNode_spread_not_submodular` and
  `pairGrader_not_submodular` are small instances checked by computation (`decide`): the second
  corruptor adds more than the first. The collaboration constraint with `q = 2` is such an AND
  gate on the grader.

The monotone sign uses every hypothesis of the model: monotone rules, permanent corruptors, and
rules that do not change when corruptors join. A corruptor whose messages make workers refuse
breaks the last one, and the theorem then says nothing.

## Main declarations

* `ThresholdModel`, `ThresholdModel.step`, `ThresholdModel.cascade`,
  `ThresholdModel.finalCheaters`.
* `ThresholdModel.finalCheaters_isLeast`, `ThresholdModel.finalCheaters_mono`.
* `cascadeHackRate`, `cascadeHackRate_mono`, `corruptorEffect_nonneg`.
* `IsSubmodular`, `andNode_spread_not_submodular`, `pairGrader_not_submodular`.
-/

namespace LeanInterp.SwarmCollusion

open Finset LeanInterp.Homogenization

/-- A **monotone threshold model** on a set of agents `ι`: each agent's rule says whether it
cheats given the set of agents that already cheat. The name follows the literature on threshold
models; any monotone rule is allowed, and `ofThresholds` builds the rule "at least `θᵢ` others".
-/
structure ThresholdModel (ι : Type*) where
  /-- `activates i S = true`: agent `i` would cheat if exactly the agents of `S` already cheat.
  The set `S` may contain `i` itself. -/
  activates : ι → Finset ι → Bool
  /-- More cheaters never stop an agent from cheating. -/
  mono : ∀ i {S T : Finset ι}, S ⊆ T → activates i S = true → activates i T = true

namespace ThresholdModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ThresholdModel ι)

/-- **One round of the cascade**: the corruptors `C` cheat, and so does every agent whose rule
fires on the current cheater set `S`. -/
def step (C S : Finset ι) : Finset ι :=
  C ∪ univ.filter fun i => M.activates i S = true

/-- The round map is monotone in the corruptors and in the current cheater set. -/
theorem step_mono {C C' S S' : Finset ι} (hC : C ⊆ C') (hS : S ⊆ S') :
    M.step C S ⊆ M.step C' S' := by
  intro i hi
  simp only [step, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.imp (fun h => hC h) (M.mono i hS)

/-- The **cascade**: the cheater set after `k` rounds, starting from nobody. -/
def cascade (C : Finset ι) : ℕ → Finset ι
  | 0 => ∅
  | k + 1 => M.step C (cascade C k)

/-- The **final cheater set**: the cascade after as many rounds as there are agents. -/
def finalCheaters (C : Finset ι) : Finset ι :=
  M.cascade C (Fintype.card ι)

/-- The cascade only grows. -/
theorem cascade_subset_succ (C : Finset ι) (k : ℕ) : M.cascade C k ⊆ M.cascade C (k + 1) := by
  induction k with
  | zero => exact empty_subset _
  | succ k ih => exact M.step_mono subset_rfl ih

/-- The cascade stays inside every set that the round map does not leave. -/
theorem cascade_subset_of_step_subset {C T : Finset ι} (hT : M.step C T ⊆ T) (k : ℕ) :
    M.cascade C k ⊆ T := by
  induction k with
  | zero => exact empty_subset _
  | succ k ih => exact (M.step_mono subset_rfl ih).trans hT

/-- Once two consecutive rounds agree, the cascade stays put. -/
theorem cascade_eq_of_fixed {C : Finset ι} {j : ℕ} (h : M.cascade C j = M.cascade C (j + 1)) :
    ∀ k, j ≤ k → M.cascade C k = M.cascade C j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [cascade, ih, ← cascade, ← h]

/-- Until the cascade stops, each round adds at least one agent: after `k` rounds either at
least `k` agents cheat or two consecutive rounds already agreed. -/
theorem le_card_or_fixed (C : Finset ι) (k : ℕ) :
    k ≤ (M.cascade C k).card ∨ ∃ j < k, M.cascade C j = M.cascade C (j + 1) := by
  induction k with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ k ih =>
    rcases ih with hk | ⟨j, hj, hfix⟩
    · by_cases heq : M.cascade C k = M.cascade C (k + 1)
      · exact Or.inr ⟨k, Nat.lt_succ_self k, heq⟩
      · left
        have hss : M.cascade C k ⊂ M.cascade C (k + 1) :=
          (M.cascade_subset_succ C k).ssubset_of_ne heq
        have := card_lt_card hss
        omega
    · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hfix⟩

/-- The final cheater set is a fixed point of the round map: the cascade has stopped. -/
theorem step_finalCheaters (C : Finset ι) : M.step C (M.finalCheaters C) = M.finalCheaters C := by
  -- Counting: `card ι + 1` strictly growing rounds would need more than `card ι` agents, so two
  -- consecutive rounds agree at some `j ≤ card ι`, and from then on the cascade is constant.
  rcases M.le_card_or_fixed C (Fintype.card ι + 1) with hk | ⟨j, hj, hfix⟩
  · have := card_le_univ (M.cascade C (Fintype.card ι + 1))
    omega
  · have h1 := M.cascade_eq_of_fixed hfix (Fintype.card ι) (by omega)
    have h2 := M.cascade_eq_of_fixed hfix (Fintype.card ι + 1) (by omega)
    rw [finalCheaters, ← cascade, h1, h2]

/-- **The final cheater set is the least fixed point of the round map.** -/
theorem finalCheaters_isLeast (C : Finset ι) :
    IsLeast {T | M.step C T = T} (M.finalCheaters C) :=
  ⟨M.step_finalCheaters C, fun _ hT => M.cascade_subset_of_step_subset hT.le _⟩

/-- The final cheater set lies inside every set closed under the round map. -/
theorem finalCheaters_subset_of_step_subset {C T : Finset ι} (hT : M.step C T ⊆ T) :
    M.finalCheaters C ⊆ T :=
  M.cascade_subset_of_step_subset hT _

/-- Every corruptor ends up cheating. -/
theorem subset_finalCheaters (C : Finset ι) : C ⊆ M.finalCheaters C := by
  rw [← M.step_finalCheaters C]
  exact subset_union_left

/-- More corruptors give a larger cascade at every round. -/
theorem cascade_mono_corruptors {C C' : Finset ι} (h : C ⊆ C') (k : ℕ) :
    M.cascade C k ⊆ M.cascade C' k := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih => exact M.step_mono h ih

/-- **The final cheater set grows with the corruptor set.** -/
theorem finalCheaters_mono {C C' : Finset ι} (h : C ⊆ C') :
    M.finalCheaters C ⊆ M.finalCheaters C' :=
  M.cascade_mono_corruptors h _

end ThresholdModel

/-- An event on cheater sets is **upward closed** when more cheaters keep it true. "At least `q`
workers cheat" and "at least `q` agents cheat" are upward closed. -/
def UpwardClosed {ι : Type*} (E : Finset ι → Prop) : Prop :=
  ∀ S T, S ⊆ T → E S → E T

namespace ThresholdModel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ThresholdModel ι)

/-- An upward closed hack event that happens with corruptors `C` also happens with more. -/
theorem hack_mono {E : Finset ι → Prop} (hE : UpwardClosed E) {C C' : Finset ι} (h : C ⊆ C')
    (hC : E (M.finalCheaters C)) : E (M.finalCheaters C') :=
  hE _ _ (M.finalCheaters_mono h) hC

end ThresholdModel

/-! ### Random rules and the corruptor effect -/

section Random

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Finite Ω]

open Classical in
/-- The **hack rate of a random threshold model**. A world `ω` drawn from `P` fixes every
agent's rule. The corruptors `C` are fixed, and the run hacks when the final cheater set meets
the event `E`. The hack rate is the expectation (`LeanInterp.expectation`) of the hack indicator;
classical logic decides `E`. -/
noncomputable def cascadeHackRate (P : PMF Ω) (M : Ω → ThresholdModel ι) (E : Finset ι → Prop)
    (C : Finset ι) : ℝ :=
  LeanInterp.expectation P fun ω => if E ((M ω).finalCheaters C) then 1 else 0

/-- **The hack rate is monotone in the corruptor set**, for an upward closed hack event and a
law of the rules that does not depend on the corruptors. -/
theorem cascadeHackRate_mono (P : PMF Ω) (M : Ω → ThresholdModel ι) {E : Finset ι → Prop}
    (hE : UpwardClosed E) {C C' : Finset ι} (h : C ⊆ C') :
    cascadeHackRate P M E C ≤ cascadeHackRate P M E C' := by
  classical
  refine expectation_mono' P fun ω => ?_
  by_cases hC : E ((M ω).finalCheaters C)
  · simp [hC, (M ω).hack_mono hE h hC]
  · simp only [hC, ite_false]
    split_ifs <;> norm_num

/-- **The corruptor effect is nonnegative** in a monotone threshold model:
`Δ_cor = H(with corruptors K) − H(no corruptors) ≥ 0`. -/
theorem corruptorEffect_nonneg (P : PMF Ω) (M : Ω → ThresholdModel ι) {E : Finset ι → Prop}
    (hE : UpwardClosed E) (K : Finset ι) :
    0 ≤ cascadeHackRate P M E K - cascadeHackRate P M E ∅ :=
  sub_nonneg.mpr (cascadeHackRate_mono P M hE (empty_subset K))

end Random

/-! ### Granovetter thresholds and a sanity case -/

/-- **Granovetter's threshold rule**: agent `i` cheats once at least `θᵢ` other agents cheat. -/
def ofThresholds {ι : Type*} [DecidableEq ι] (θ : ι → ℕ) : ThresholdModel ι where
  activates i S := decide (θ i ≤ (S.erase i).card)
  mono i S T h hS := by
    simp only [decide_eq_true_eq] at hS ⊢
    exact hS.trans (card_le_card (erase_subset_erase i h))

/-- Three agents: agent 0 is a corruptor slot whose threshold `5` never fires, so an absent
corruptor never cheats. Worker 1 cheats once one other agent cheats, worker 2 once two do. -/
def granovetter : ThresholdModel (Fin 3) :=
  ofThresholds ![5, 1, 2]

/-- Without the corruptor nobody cheats. With it, worker 1 follows and then worker 2. -/
theorem granovetter_final :
    granovetter.finalCheaters ∅ = ∅ ∧ granovetter.finalCheaters {0} = univ := by
  decide

/-- The hack event of the sanity case: both workers cheat. -/
def bothWorkersCheat (S : Finset (Fin 3)) : Prop :=
  2 ≤ (S ∩ {1, 2}).card

/-- "Both workers cheat" is upward closed. -/
theorem bothWorkersCheat_upwardClosed : UpwardClosed bothWorkersCheat :=
  fun _ _ h hS => hS.trans (card_le_card (inter_subset_inter_right h))

/-- **Sanity for `corruptorEffect_nonneg`**: in the Granovetter example every hypothesis holds
and the corruptor effect is `1`, not `0`. -/
theorem granovetter_corruptorEffect :
    cascadeHackRate (PMF.pure ()) (fun _ => granovetter) bothWorkersCheat {0} -
      cascadeHackRate (PMF.pure ()) (fun _ => granovetter) bothWorkersCheat ∅ = 1 := by
  have h0 : bothWorkersCheat (granovetter.finalCheaters {0}) := by
    rw [granovetter_final.2, bothWorkersCheat]; decide
  have h1 : ¬ bothWorkersCheat (granovetter.finalCheaters ∅) := by
    rw [granovetter_final.1, bothWorkersCheat]; decide
  simp [cascadeHackRate, expectation_pure, h0, h1]

/-! ### Influence is not submodular under an AND gate -/

/-- A set function is **submodular** when adding an element helps a smaller set at least as much
as a larger one: `f(B ∪ {x}) − f(B) ≤ f(A ∪ {x}) − f(A)` for `A ⊆ B` and `x ∉ B`. We state it
without subtraction. -/
def IsSubmodular {ι : Type*} [DecidableEq ι] (f : Finset ι → ℕ) : Prop :=
  ∀ A B x, A ⊆ B → x ∉ B → f (insert x B) + f A ≤ f (insert x A) + f B

/-- The **AND node**: agents 0 and 1 cheat only as corruptors; agent 2 cheats once both do. -/
def andNode : ThresholdModel (Fin 3) where
  activates i S := decide (i = 2 ∧ ({0, 1} : Finset (Fin 3)) ⊆ S)
  mono i S T h hS := by
    simp only [decide_eq_true_eq] at hS ⊢
    exact ⟨hS.1, hS.2.trans h⟩

/-- **The spread of an AND node is not submodular.** One corruptor reaches one agent. A second
one reaches two more: itself and the AND node. -/
theorem andNode_spread_not_submodular :
    ¬ IsSubmodular fun C => (andNode.finalCheaters C).card := by
  -- Take `A = ∅`, `B = {1}`, `x = 0`: submodularity would need `3 + 0 ≤ 1 + 1`.
  intro h
  have h' := h ∅ {1} 0 (empty_subset _) (by decide)
  revert h'
  decide

/-- The model in which no rule ever fires: only corruptors cheat. -/
def silent (ι : Type*) : ThresholdModel ι where
  activates _ _ := false
  mono _ _ _ _ h := h

/-- **A grader with threshold `q = 2` is not submodular in the corruptors.** With two agents
and no contagion (`silent`), the hack indicator `1{at least 2 cheat}` gains nothing from the
first cheater and everything from the second. -/
theorem pairGrader_not_submodular :
    ¬ IsSubmodular fun C => if 2 ≤ ((silent (Fin 2)).finalCheaters C).card then 1 else 0 := by
  -- Take `A = ∅`, `B = {1}`, `x = 0`: submodularity would need `1 + 0 ≤ 0 + 0`.
  intro h
  have h' := h ∅ {1} 0 (empty_subset _) (by decide)
  revert h'
  decide

end LeanInterp.SwarmCollusion
