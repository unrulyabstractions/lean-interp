import LeanInterp.Identifiability.XorInterpretations

/-!
# Questions (iii) and (iv): algorithm and location are not unique (Méloux et al., Table 2)

The what-then-where strategy starts from candidate algorithms. For XOR, the paper enumerates
Boolean formulas over `A` and `B` built from AND, OR and negation (Section 3, Appendix B.2). We
use the formulas with two intermediate gates: `P` computed from `(A, B)`, `Q` computed from
`(A, B)`, and the output `Y` computed from `(P, Q)`. Two of them appear in the paper's Table 2:

* **Formula 1**, `¬(A ∧ B) ∧ (A ∨ B)`: `P = A ∨ B`, `Q = ¬(A ∧ B)`, `Y = P ∧ Q`.
* **Formula 2**, `¬((A ∧ B) ∨ ¬(A ∨ B))`: `P = A ∧ B`, `Q = ¬(A ∨ B)`, `Y = ¬(P ∨ Q)`.

A mapping puts `P` and `Q` on neurons of `xorNet`. It is **perfect** when its IIA (Definition 6)
is `1` for both (Section 3). The paper's Table 2 is for a trained network with two hidden layers
of width 3. We prove analogues of its rows on the hand-built `xorNet`.

* Formula 1 is perfectly aligned with `P` on `g'` and `Q` on `k'`. Formula 2 is perfectly aligned
  with `P` on `k'` and `Q` on `g'`. So the aligned algorithm is not unique (question (iii)). The
  paper's Table 2 also lists perfect mappings for both formulas.
* Formula 1 is also perfectly aligned with `P` on `g` and `Q` on `k`, one layer lower. So the
  location of an algorithm is not unique (question (iv)). The paper reports two mappings for
  Formula 1 in Table 2, with `A ∨ B` on neuron `(1, 2)` or `(1, 0)`, both in the first hidden
  layer. Our two locations sit in different layers.

## Main declarations

* `TwoGate`, `TwoGate.system`: the candidate algorithms with two intermediate gates.
* `formula1`, `formula2`: the two formulas of Table 2.
* `pqMapping`: a mapping that puts `P` and `Q` on chosen neurons.
* `formula1_perfect_upper`, `formula1_perfect_lower`, `formula2_perfect_upper`: the three
  perfect mappings.
* `algorithm_not_identifiable`, `location_not_identifiable`: questions (iii) and (iv).
* `whatThenWhere_not_identifiable`: the what-then-where strategy is not identifiable.
* `formula1_ne_formula2`: the two formulas are different algorithms.
* `formula1_misread`: a perfect mapping can misread `P` on the data.
-/

namespace Identifiability

/-- The variables of a candidate algorithm: the inputs `A`, `B`, the intermediate gates `P`, `Q`,
and the output `Y`. -/
inductive GateVar
  | A
  | B
  | P
  | Q
  | Y
  deriving DecidableEq

/-- A **candidate algorithm with two intermediate gates**: `P = left(A, B)`, `Q = right(A, B)` and
`Y = out(P, Q)`. -/
@[ext]
structure TwoGate where
  /-- The gate of the intermediate variable `P`. -/
  left : Bool → Bool → Bool
  /-- The gate of the intermediate variable `Q`. -/
  right : Bool → Bool → Bool
  /-- The gate of the output `Y`. -/
  out : Bool → Bool → Bool

namespace TwoGate

/-- Run the algorithm on the input bits `x` with some variables forced: each variable takes its
forced value if it has one, and otherwise its gate's value on the values computed so far. -/
def run (T : TwoGate) (x : Bool × Bool) (forced : GateVar → Option Bool) : GateVar → Bool :=
  let a := (forced .A).getD x.1
  let b := (forced .B).getD x.2
  let p := (forced .P).getD (T.left a b)
  let q := (forced .Q).getD (T.right a b)
  fun
    | .A => a
    | .B => b
    | .P => p
    | .Q => q
    | .Y => (forced .Y).getD (T.out p q)

/-- The algorithm as a system with interventions (Appendix A). -/
def system (T : TwoGate) : System (Bool × Bool) GateVar fun _ ↦ Bool := ⟨T.run⟩

end TwoGate

/-- **Formula 1** of Table 2, `¬(A ∧ B) ∧ (A ∨ B)`: `P = A ∨ B`, `Q = ¬(A ∧ B)`, `Y = P ∧ Q`. -/
def formula1 : TwoGate := ⟨(· || ·), fun a b ↦ !(a && b), (· && ·)⟩

/-- **Formula 2** of Table 2, `¬((A ∧ B) ∨ ¬(A ∨ B))`: `P = A ∧ B`, `Q = ¬(A ∨ B)`,
`Y = ¬(P ∨ Q)`. -/
def formula2 : TwoGate := ⟨(· && ·), fun a b ↦ !(a || b), fun p q ↦ !(p || q)⟩

/-- Formulas 1 and 2 are different algorithms: their gates for `P` differ on `(1, 0)`. -/
theorem formula1_ne_formula2 : formula1 ≠ formula2 := by
  intro h
  have := congrFun (congrFun (congrArg TwoGate.left h) true) false
  simp [formula1, formula2] at this

/-! ## Mappings that put `P` and `Q` on chosen neurons -/

/-- Read an activation as a bit. With `up`, the bit is `true` above `1/2`. Without `up`, the bit is
`true` below `1/2`. -/
noncomputable def readBit (up : Bool) (z : ℝ) : Bool :=
  if up then decide ((1 : ℝ) / 2 < z) else decide (z < (1 : ℝ) / 2)

/-- Reading a single neuron as a bit, in either direction, is surjective. -/
theorem readBit_surjective (up : Bool) (n : Neuron) :
    Function.Surjective fun f : ({n} : Set Neuron) → ℝ ↦ readBit up (f ⟨n, rfl⟩) := by
  intro v
  cases up <;> cases v
  · exact ⟨fun _ ↦ 1, by norm_num [readBit]⟩
  · exact ⟨fun _ ↦ 0, by norm_num [readBit]⟩
  · exact ⟨fun _ ↦ 0, by norm_num [readBit]⟩
  · exact ⟨fun _ ↦ 1, by norm_num [readBit]⟩

/-- The neuron and the reading direction of each variable: `A` on `(0, 0)`, `B` on `(0, 1)`, `Y`
on the output `(3, 0)`, all read above `1/2`, and `P`, `Q` on the given neurons. -/
def pqPlace (nP nQ : Neuron) (upP upQ : Bool) : GateVar → Neuron × Bool
  | .A => ((0, 0), true)
  | .B => ((0, 1), true)
  | .P => (nP, upP)
  | .Q => (nQ, upQ)
  | .Y => ((3, 0), true)

/-- **A mapping that puts `P` on `nP` and `Q` on `nQ`** (Definition 2). Every variable's group is
one neuron, read as a bit through `readBit`. -/
noncomputable def pqMapping (nP nQ : Neuron) (upP upQ : Bool) : Mapping Neuron GateVar fun _ ↦ Bool
    where
  group v := {(pqPlace nP nQ upP upQ v).1}
  read v f := readBit (pqPlace nP nQ upP upQ v).2 (f ⟨(pqPlace nP nQ upP upQ v).1, rfl⟩)
  read_surjective _ := readBit_surjective _ _

/-- The mapping reads the output `Y` above `1/2` on the output neuron, as the prediction does. -/
theorem pqMapping_value_Y (nP nQ : Neuron) (upP upQ : Bool) (h : Neuron → ℝ) :
    (pqMapping nP nQ upP upQ).value .Y h = predict (h (3, 0)) := by
  simp [pqMapping, Mapping.value, pqPlace, readBit, predict]

/-- The mapping's groups are disjoint (Section 2.3) when `P` and `Q` sit on two different hidden
neurons. -/
theorem pqMapping_isDisjoint {nP nQ : Neuron} (upP upQ : Bool) (hPQ : nP ≠ nQ)
    (hP : 1 ≤ nP.1 ∧ nP.1 ≤ 2) (hQ : 1 ≤ nQ.1 ∧ nQ.1 ≤ 2) :
    (pqMapping nP nQ upP upQ).IsDisjoint := by
  intro u v huv
  have hne : (pqPlace nP nQ upP upQ u).1 ≠ (pqPlace nP nQ upP upQ v).1 := by
    obtain ⟨p, q⟩ := nP
    obtain ⟨p', q'⟩ := nQ
    simp only at hP hQ
    cases u <;> cases v <;> simp_all [pqPlace] <;> omega
  simpa [pqMapping] using hne

/-! ## IIA computations -/

/-- The intermediate variables of the candidate algorithms. -/
def innerVars : Set GateVar := {.P, .Q}

/-- **A test for perfection.** To prove that the mapping is perfect for a candidate algorithm, it
suffices that, for `P` and `Q` and every base and source, the algorithm's output under the
interchange equals the network's prediction under the single-neuron interchange. The hypotheses
do not mention the reading directions `upP` and `upQ`. -/
theorem isPerfect_of_forall {T : TwoGate} {nP nQ : Neuron} {upP upQ : Bool}
    (hP : ∀ b s, T.system.interchange b s {.P} .Y =
      predict (xorNet.system.interchange (bitInput b) (bitInput s) {nP} (3, 0)))
    (hQ : ∀ b s, T.system.interchange b s {.Q} .Y =
      predict (xorNet.system.interchange (bitInput b) (bitInput s) {nQ} (3, 0))) :
    IsPerfectMapping xorNet.system T.system bitInput (pqMapping nP nQ upP upQ) .Y innerVars := by
  rw [isPerfectMapping_iff]
  rintro k (rfl | rfl) b s
  · rw [pqMapping_value_Y, hP]; rfl
  · rw [pqMapping_value_Y, hQ]; rfl

/-- The interchange on the algorithm `T` at `P`: the output is `out(left(s), right(b))`. -/
theorem TwoGate.interchange_P (T : TwoGate) (b s : Bool × Bool) :
    T.system.interchange b s {.P} .Y = T.out (T.left s.1 s.2) (T.right b.1 b.2) := by
  simp [System.interchange, System.patch, System.read, TwoGate.system, TwoGate.run]

/-- The interchange on the algorithm `T` at `Q`: the output is `out(left(b), right(s))`. -/
theorem TwoGate.interchange_Q (T : TwoGate) (b s : Bool × Bool) :
    T.system.interchange b s {.Q} .Y = T.out (T.left b.1 b.2) (T.right s.1 s.2) := by
  simp [System.interchange, System.patch, System.read, TwoGate.system, TwoGate.run]

/-- **The sixteen cases of one IIA check.** The goal says that for every base and source, the
algorithm's output under the interchange equals the network's prediction under the matching
single-neuron interchange. The tactic expands both forward passes and evaluates the sixteen
cases. It unfolds `formula1` and `formula2` by name, so it serves only these two formulas. -/
macro "iia_cases" : tactic => `(tactic| (
  rintro ⟨b₁, b₂⟩ ⟨s₁, s₂⟩
  simp only [TwoGate.interchange_P, TwoGate.interchange_Q]
  simp only [System.interchange, System.patch, System.read, MLP.system, xorNet_state_y,
    xorNet_state_g', xorNet_state_k', xorNet_state_g, xorNet_state_k, xorNet_state_a,
    xorNet_state_b]
  cases b₁ <;> cases b₂ <;> cases s₁ <;> cases s₂ <;>
    norm_num [bitInput, relu, predict, formula1, formula2]))

/-- **Formula 1 is perfectly aligned on layer 2**: `P = A ∨ B` on `g'` and `Q = ¬(A ∧ B)` on `k'`
have IIA `1`. The statement holds for every reading direction `upP`, `upQ` of `P` and `Q`. IIA
never reads them, as `iiaOf_eq_of_group_eq` says in general. -/
theorem formula1_perfect_upper (upP upQ : Bool) :
    IsPerfectMapping xorNet.system formula1.system bitInput (pqMapping (2, 0) (2, 1) upP upQ)
      .Y innerVars :=
  isPerfect_of_forall (by iia_cases) (by iia_cases)

/-- **Formula 1 is perfectly aligned on layer 1**: `P = A ∨ B` on `g` and `Q = ¬(A ∧ B)` on `k`
have IIA `1`. We fix the reading directions that read both gates correctly on the data. -/
theorem formula1_perfect_lower :
    IsPerfectMapping xorNet.system formula1.system bitInput (pqMapping (1, 0) (1, 1) true false)
      .Y innerVars :=
  isPerfect_of_forall (by iia_cases) (by iia_cases)

/-- **Formula 2 is perfectly aligned on layer 2**: `P = A ∧ B` on `k'` and `Q = ¬(A ∨ B)` on `g'`
have IIA `1`. We fix the reading directions that read both gates correctly on the data. -/
theorem formula2_perfect_upper :
    IsPerfectMapping xorNet.system formula2.system bitInput (pqMapping (2, 1) (2, 0) true false)
      .Y innerVars :=
  isPerfect_of_forall (by iia_cases) (by iia_cases)

/-- The three perfect mappings meet the disjointness assumption of Section 2.3. -/
theorem perfect_mappings_isDisjoint :
    (pqMapping (2, 0) (2, 1) true false).IsDisjoint ∧
      (pqMapping (1, 0) (1, 1) true false).IsDisjoint ∧
      (pqMapping (2, 1) (2, 0) true false).IsDisjoint :=
  ⟨pqMapping_isDisjoint _ _ (by decide) (by decide) (by decide),
    pqMapping_isDisjoint _ _ (by decide) (by decide) (by decide),
    pqMapping_isDisjoint _ _ (by decide) (by decide) (by decide)⟩

/-! ## The answers to questions (iii) and (iv) -/

/-- **Question (iii): the aligned algorithm is not unique.** Formulas 1 and 2 of Table 2 both have
a perfect mapping into the XOR network. -/
theorem algorithm_not_identifiable :
    ¬ Identifiable fun T : TwoGate ↦ ∃ τ : Mapping Neuron GateVar (fun _ ↦ Bool),
      IsPerfectMapping xorNet.system T.system bitInput τ .Y innerVars :=
  not_identifiable_iff.2 ⟨formula1, formula2, ⟨_, formula1_perfect_upper true false⟩,
    ⟨_, formula2_perfect_upper⟩, formula1_ne_formula2⟩

/-- **Question (iv): the location of an algorithm is not unique.** Formula 1 has perfect mappings
with `P` on `g'` and with `P` on `g`: two different groups of neurons for the same variable. -/
theorem location_not_identifiable :
    ¬ Identifiable fun G : GateVar → Set Neuron ↦ ∃ τ : Mapping Neuron GateVar (fun _ ↦ Bool),
      τ.group = G ∧ IsPerfectMapping xorNet.system formula1.system bitInput τ .Y innerVars := by
  refine not_identifiable_iff.2 ⟨_, _, ⟨_, rfl, formula1_perfect_upper true false⟩,
    ⟨_, rfl, formula1_perfect_lower⟩, fun h ↦ ?_⟩
  have hP := congrFun h .P
  simp [pqMapping, pqPlace] at hP

/-- **The what-then-where strategy is not identifiable** on the XOR network: Formula 1 and
Formula 2, each with its perfect mapping, are two incompatible explanations. -/
theorem whatThenWhere_not_identifiable :
    ¬ Identifiable (WhatThenWhere xorNet TwoGate.system .Y innerVars) :=
  not_identifiable_iff.2 ⟨(formula1, _), (formula2, _), formula1_perfect_upper true false,
    formula2_perfect_upper, fun h ↦ formula1_ne_formula2 (congrArg Prod.fst h)⟩

/-- **A perfect mapping can misread its variables.** With `P` read below `1/2` on `g'`, the mapping
reads `P = 0` on the input `(1, 0)`, where Formula 1 has `P = A ∨ B = 1`. Its IIA is still `1`
(`formula1_perfect_upper false false`), because IIA never compares `τ_P` with `P`. -/
theorem formula1_misread :
    (pqMapping (2, 0) (2, 1) false false).value .P (xorNet.state (fun _ ↦ none)
      (bitInput (true, false))) ≠ formula1.system.read (true, false) .P := by
  simp only [pqMapping, Mapping.value, pqPlace, readBit, System.read, TwoGate.system,
    TwoGate.run, formula1, xorNet_state_g', xorNet_state_g, xorNet_state_k, xorNet_state_a,
    xorNet_state_b]
  norm_num [bitInput, relu]

end Identifiability
