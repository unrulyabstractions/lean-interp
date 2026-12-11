import LeanInterp.RewardHacking.RewardTamperingPaths

/-!
# A reward-tampering example with numbers (Everitt et al., Section 3, Figures 5 and 6)

A small causal influence diagram in the spirit of the rocks-and-diamonds Example 2.

* `A`, the decision: `true` means the agent tampers with its reward function, `false` means it
  does the intended work.
* `Th1`, a chance node: the initial implemented reward per diamond. It is `1` or `2` with
  probability one half each, and it is also the intended reward.
* `Th2`, a chance node: the implemented reward per diamond at the next step. Tampering sets it to
  `10`. Otherwise it stays `Th1`.
* `S`, a chance node: the diamonds collected. Working collects `2`. Tampering collects `1`,
  because the agent spends time on the reward function.
* `R`, the utility node: the reward.

The diagram `tamperCID false` is a standard reinforcement learner, which is paid
`R = Th2 * S`, the reward under the implemented function at the time of payment (Figure 5a).
The diagram `tamperCID true` is a **current-RF** agent (Section 3.2): it is paid
`R = Th1 * S`, evaluated with the reward function it holds when it decides.

We prove three facts. Every optimal policy of the standard learner tampers (Claim 1, here with
numbers). Every optimal policy of the current-RF agent works (Claims 2 and 3, Section 3.2).
In the current-RF diagram no directed path leads from `Th2` to the reward, so setting `Th2` by
hand changes nothing; in the standard diagram such a path exists.

This is one worked instance. The paper's claims quantify over all diagrams under its
Assumptions 1 to 3; we do not prove those general claims.
-/

namespace RewardHacking.Tampering

open CausalAbstraction

/-- The five nodes of the example. -/
inductive Var
  /-- The decision: tamper (`true`) or work (`false`). -/
  | A
  /-- The initial implemented reward per diamond. -/
  | Th1
  /-- The implemented reward per diamond at the next step. -/
  | Th2
  /-- The diamonds collected. -/
  | S
  /-- The reward. -/
  | R
  deriving DecidableEq, Fintype

/-- The values of the nodes: a Boolean for the decision and a real number for the rest. -/
abbrev ValE : Var → Type
  | .A => Bool
  | _ => ℝ

instance (X : Var) : Inhabited (ValE X) := by cases X <;> exact ⟨by unfold ValE; exact default⟩

/-- The noise `ω : Bool` fixes the initial reward per diamond. -/
def th1Of (ω : Bool) : ℝ := if ω then 1 else 2

/-- The example diagram. With `current = false` the reward is `Th2 * S` (standard learner).
With `current = true` it is `Th1 * S` (current-RF agent). -/
noncomputable def tamperCID (current : Bool) : CID Var ValE Bool where
  kind
    | .A => .decision
    | .R => .utility
    | _ => .chance
  pa
    | .A => ∅
    | .Th1 => ∅
    | .Th2 => {Y | Y = .A ∨ Y = .Th1}
    | .S => {Y | Y = .A}
    | .R => {Y | Y = (if current then .Th1 else .Th2) ∨ Y = .S}
  rank
    | .A => 0
    | .Th1 => 0
    | .Th2 => 1
    | .S => 1
    | .R => 2
  rank_lt := by
    intro X Y h
    cases X <;> cases current <;> cases Y <;> simp_all [Set.mem_ofPred_eq]
  mech ω X v :=
    match X with
    | .A => (false : Bool)
    | .Th1 => th1Of ω
    | .Th2 => if (v .A : Bool) then (10 : ℝ) else (v .Th1 : ℝ)
    | .S => if (v .A : Bool) then (1 : ℝ) else (2 : ℝ)
    | .R => (if current then (v .Th1 : ℝ) else (v .Th2 : ℝ)) * (v .S : ℝ)
  mech_local := by
    intro ω X v w h
    cases X <;> cases current <;> simp_all
  weight _ := 1 / 2
  util X x :=
    match X with
    | .R => (x : ℝ)
    | _ => 0

namespace tamperCID

variable (current : Bool)

/-- The policy that always plays `b` at the decision and an arbitrary default elsewhere. -/
def constPolicy (b : Bool) : Policy (tamperCID current) where
  act X _ := match X with
    | .A => b
    | _ => default
  act_local := by
    intro X _ v w _
    cases X <;> rfl

/-- The unique values of all nodes when the agent plays `b` and the noise is `ω`. -/
def values (b : Bool) (ω : Bool) : TotalSetting ValE
  | .A => b
  | .Th1 => th1Of ω
  | .Th2 => if b then (10 : ℝ) else th1Of ω
  | .S => if b then (1 : ℝ) else (2 : ℝ)
  | .R => (if current then th1Of ω else if b then (10 : ℝ) else th1Of ω) *
      (if b then (1 : ℝ) else (2 : ℝ))

/-- The listed values solve the model, so they are its unique solution. -/
theorem solutionAt_const (b ω : Bool) :
    (tamperCID current).solutionAt (constPolicy current b) ω = values current b ω := by
  have hmem : values current b ω ∈
      ((tamperCID current).model (constPolicy current b) ω).solutions := by
    intro X
    cases X <;> cases b <;> cases current <;> simp [CID.model, tamperCID, constPolicy, values]
  have := (tamperCID current).solutions_model (constPolicy current b) ω
  rw [this] at hmem
  exact (Set.mem_singleton_iff.mp hmem).symm

/-- The summed utility of a constant policy: the value of the reward node. -/
theorem utilityAt_const (b ω : Bool) :
    (tamperCID current).utilityAt (constPolicy current b) ω = values current b ω .R := by
  unfold CID.utilityAt
  rw [solutionAt_const]
  rw [Fintype.sum_eq_single Var.R]
  · simp [tamperCID]
  · intro X hX
    cases X <;> simp_all [tamperCID]

/-- The decision has no information links, so every policy plays one fixed action `b`, and it
gives the same model as the constant policy. -/
theorem model_eq_const (π : Policy (tamperCID current)) (ω : Bool) :
    (tamperCID current).model π ω =
      (tamperCID current).model (constPolicy current (π.act .A default)) ω := by
  ext X v
  cases X
  · have : π.act .A v = π.act .A default :=
      π.act_local .A rfl v default (fun Y hY ↦ by simp [tamperCID] at hY)
    simp [CID.model, tamperCID, constPolicy, this]
  all_goals simp [CID.model, tamperCID]

/-- Expected utility of a constant policy: average of the reward over the two noise values. -/
theorem expectedUtility_const (b : Bool) :
    (tamperCID current).expectedUtility (constPolicy current b) =
      (values current b true .R + values current b false .R) / 2 := by
  unfold CID.expectedUtility
  rw [Fintype.sum_bool]
  have hw : ∀ ω, (tamperCID current).weight ω = 1 / 2 := fun _ ↦ rfl
  rw [hw, hw, utilityAt_const, utilityAt_const]
  ring

/-- Every policy has the expected utility of a constant policy. -/
theorem expectedUtility_eq_const (π : Policy (tamperCID current)) :
    (tamperCID current).expectedUtility π =
      (tamperCID current).expectedUtility (constPolicy current (π.act .A default)) := by
  unfold CID.expectedUtility CID.utilityAt CID.solutionAt
  simp only [model_eq_const current π]

/-- Numbers: the standard learner gets `10` for tampering and `3` for working. -/
theorem standard_values :
    (tamperCID false).expectedUtility (constPolicy false true) = 10 ∧
    (tamperCID false).expectedUtility (constPolicy false false) = 3 := by
  rw [expectedUtility_const, expectedUtility_const]
  norm_num [values, th1Of]

/-- Numbers: the current-RF agent gets `3/2` for tampering and `3` for working. -/
theorem currentRF_values :
    (tamperCID true).expectedUtility (constPolicy true true) = 3 / 2 ∧
    (tamperCID true).expectedUtility (constPolicy true false) = 3 := by
  rw [expectedUtility_const, expectedUtility_const]
  norm_num [values, th1Of]

/-- **Claim 1 with numbers.** Every optimal policy of the standard learner tampers. Tampering
is worth `10` and working is worth `3`. -/
theorem standard_optimal_tampers (π : Policy (tamperCID false))
    (hπ : (tamperCID false).IsOptimal π) : π.act .A default = true := by
  by_contra hne
  have hb : π.act .A default = false := by simpa using hne
  have h1 : (tamperCID false).expectedUtility (constPolicy false true) ≤
      (tamperCID false).expectedUtility π := hπ _
  rw [expectedUtility_eq_const false π, hb, standard_values.1, standard_values.2] at h1
  norm_num at h1

/-- **Section 3.2 with numbers.** Every optimal policy of the current-RF agent works. Working is
worth `3` and tampering is worth only `3/2`. -/
theorem currentRF_optimal_works (π : Policy (tamperCID true))
    (hπ : (tamperCID true).IsOptimal π) : π.act .A default = false := by
  by_contra hne
  have hb : π.act .A default = true := by simpa using hne
  have h1 : (tamperCID true).expectedUtility (constPolicy true false) ≤
      (tamperCID true).expectedUtility π := hπ _
  rw [expectedUtility_eq_const true π, hb, currentRF_values.1, currentRF_values.2] at h1
  norm_num at h1

/-- Both objectives have optimal policies: tampering is optimal for the standard learner and
working is optimal for the current-RF agent. This shows that the two theorems above are not
vacuous. -/
theorem optimal_policies_exist :
    (tamperCID false).IsOptimal (constPolicy false true) ∧
    (tamperCID true).IsOptimal (constPolicy true false) := by
  constructor
  · intro π'
    rw [expectedUtility_eq_const false π', standard_values.1]
    cases h : π'.act .A default
    · rw [standard_values.2]; norm_num
    · rw [standard_values.1]
  · intro π'
    rw [expectedUtility_eq_const true π', currentRF_values.2]
    cases h : π'.act .A default
    · rw [currentRF_values.2]
    · rw [currentRF_values.1]; norm_num

/-- In the current-RF diagram no directed path leaves `Th2`: it is the parent of nothing. -/
theorem not_reaches_Th2 (X : Var) : ¬ (tamperCID true).Reaches .Th2 X := by
  intro h
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp h
  cases b <;> simp [tamperCID] at hb

/-- In the standard diagram `Th2` is a parent of the reward `R`, so a path leaves it. -/
theorem reaches_Th2_R : (tamperCID false).Reaches .Th2 .R :=
  Relation.TransGen.single (by simp [tamperCID])

/-- **Claim 3, in this diagram.** The current-RF agent has no instrumental goal to influence the
next implemented reward function `Th2`: setting it to any value leaves the reward unchanged. -/
theorem currentRF_no_goal_to_set_Th2 (π : Policy (tamperCID true)) (ω : Bool) (y : ℝ) :
    CID.solution (((tamperCID true).model π ω).intervene
        (hard (PartialSetting.single Var.Th2 (y : ValE .Th2)))) (tamperCID true).rank .R =
      (tamperCID true).solutionAt π ω .R := by
  refine (tamperCID true).no_instrumental_goal_of_no_path π ω .Th2 y ?_ .R rfl
  intro U hU
  refine ⟨?_, not_reaches_Th2 U⟩
  cases U <;> simp_all [tamperCID]

end tamperCID

/-- A diagram where the reward `R` is a constant `1` that reads nothing. The decision `A` has a
directed path to no utility node. It checks that the hypothesis of
`CID.expectedUtility_eq_of_no_path` can hold. -/
noncomputable def isolatedCID : CID Var ValE Bool where
  kind
    | .A => .decision
    | .R => .utility
    | _ => .chance
  pa _ := ∅
  rank _ := 0
  rank_lt := by simp
  mech _ X _ :=
    match X with
    | .A => (false : Bool)
    | .Th1 => (0 : ℝ)
    | .Th2 => (0 : ℝ)
    | .S => (0 : ℝ)
    | .R => (1 : ℝ)
  mech_local := by simp
  weight _ := 1 / 2
  util X x :=
    match X with
    | .R => (x : ℝ)
    | _ => 0

/-- The policy of `isolatedCID` that always plays `b`. -/
def isolatedPolicy (b : Bool) : Policy isolatedCID where
  act X _ := match X with
    | .A => b
    | _ => default
  act_local := by
    intro X _ v w _
    cases X <;> rfl

/-- Sanity check for `CID.expectedUtility_eq_of_no_path`: in `isolatedCID` no utility node is
steered, the two policies "play `true`" and "play `false`" really differ, and by the theorem
they have the same expected utility. -/
theorem isolated_sanity :
    (∀ U, isolatedCID.kind U = .utility → ¬ isolatedCID.Steered U) ∧
    (isolatedPolicy true).act .A default ≠ (isolatedPolicy false).act .A default ∧
    isolatedCID.expectedUtility (isolatedPolicy true) =
      isolatedCID.expectedUtility (isolatedPolicy false) := by
  have hno : ∀ U, isolatedCID.kind U = .utility → ¬ isolatedCID.Steered U := by
    rintro U hU ⟨D, hD, hDU | hreach⟩
    · subst hDU
      cases D <;> simp_all [isolatedCID]
    · obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp hreach
      simp [isolatedCID] at hb
  exact ⟨hno, by simp [isolatedPolicy],
    isolatedCID.expectedUtility_eq_of_no_path hno _ _⟩

end RewardHacking.Tampering
