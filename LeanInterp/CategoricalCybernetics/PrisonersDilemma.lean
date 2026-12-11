import LeanInterp.CategoricalCybernetics.OpenGames

/-!
# Prisoner's Dilemma as an open game
(Capucci, Gavranović, Hedges and Rischel, Section 6, Figure 8 and Example 15)

Two players each choose to cooperate (`C`) or defect (`D`). The payoffs are `3` each for mutual
cooperation, `1` each for mutual defection, and `5` against `0` for a lone defector.

* `pdGame`: the game with two independent maximisers, the Nash product of two `argmax`
  relations. Its equilibria are the pure Nash equilibria (the instance of Example 15 for these
  payoffs, which are ours, not the paper's). The only one is `(D, D)`
  (`pdGame_equilibria`).
* `pdHicks`: the same payoffs with one agent who makes both decisions and maximises the sum of
  the two payoffs, obtained by reparametrising along the lens `sumLens`. Its only equilibrium is
  `(C, C)` (`pdHicks_equilibria`), which is not a Nash equilibrium.
* `pdHicks_pushforward`: pushing `argmax` forward along `sumLens` gives the same solution.
-/

namespace LeanInterp.CategoricalCybernetics

/-- **The moves of Prisoner's Dilemma**: cooperate or defect. -/
inductive Move
  /-- Cooperate. -/
  | C
  /-- Defect. -/
  | D

namespace Move

/-- A statement holds for every move exactly when it holds for both moves. -/
theorem forall_iff (P : Move → Prop) : (∀ m, P m) ↔ P C ∧ P D :=
  ⟨fun h ↦ ⟨h C, h D⟩, fun h m ↦ by cases m <;> simp [h.1, h.2]⟩

end Move

/-- **The payoff function** of Prisoner's Dilemma: the payoffs of the first and second player. -/
def payoff : Move × Move → ℝ × ℝ
  | (.C, .C) => (3, 3)
  | (.C, .D) => (0, 5)
  | (.D, .C) => (5, 0)
  | (.D, .D) => (1, 1)

/-- **The standard game** (Figure 8a), written directly as the result of two decisions in
parallel closed by the payoff costate (open games are not composed in Lean), with the
parameter port the pair of strategy profiles and the pair of payoffs. The selection
relation is the Nash product of two maximisers. The game has no inputs and no outputs, so it is
a scalar. -/
def pdGame : OpenGame (Move × Move) (ℝ × ℝ) Unit Unit Unit Unit :=
  ⟨SelRel.nash SelRel.argmax SelRel.argmax, ⟨fun _ _ ↦ (), fun ω _ _ ↦ (payoff ω, ())⟩⟩

/-- **The Nash equilibrium of Prisoner's Dilemma** (Section 6): the solution set of the
standard game is `{(D, D)}`. -/
theorem pdGame_equilibria (ω : Move × Move) :
    ω ∈ pdGame.equilibria () (fun _ ↦ ()) ↔ ω = (.D, .D) := by
  obtain ⟨x, y⟩ := ω
  simp only [OpenGame.equilibria, OpenGame.context, pdGame, SelRel.nash, SelRel.argmax,
    Set.mem_ofPred_eq, Move.forall_iff]
  cases x <;> cases y <;> norm_num [payoff]

/-- **The lens that sums the payoffs** (Figure 8b): the forward map is the identity, and the
feedback `(a, b)` becomes the single payoff `a + b`. -/
def sumLens : Lens (Move × Move) ℝ (Move × Move) (ℝ × ℝ) := ⟨fun ω ↦ ω, fun _ ab ↦ ab.1 + ab.2⟩

/-- **The modified game** (Figure 8b): one agent makes both decisions and maximises the sum of
the two payoffs. It is the standard game pulled back along `sumLens` and coupled to `argmax`. -/
def pdHicks : OpenGame (Move × Move) ℝ Unit Unit Unit Unit :=
  pdGame.reparam sumLens SelRel.argmax

/-- **The Hicks-optimal solution** (Section 6): the solution set of the modified game is
`{(C, C)}`. Mutual cooperation is not a Nash equilibrium. -/
theorem pdHicks_equilibria (ω : Move × Move) :
    ω ∈ pdHicks.equilibria () (fun _ ↦ ()) ↔ ω = (.C, .C) := by
  obtain ⟨x, y⟩ := ω
  simp only [OpenGame.equilibria, OpenGame.context, pdHicks, pdGame, OpenGame.reparam,
    ParaLens.reparam, sumLens, SelRel.argmax, Set.mem_ofPred_eq, Prod.forall, Move.forall_iff]
  cases x <;> cases y <;> norm_num [payoff]

/-- **Pushing forward gives the same solution** (Section 6, the second description): the
standard game with `argmax` pushed forward along `sumLens` has the solution `{(C, C)}`. -/
theorem pdHicks_pushforward (ω : Move × Move) :
    ω ∈ (pdGame.withSel (SelRel.map sumLens SelRel.argmax)).equilibria () (fun _ ↦ ()) ↔
      ω = (.C, .C) := by
  rw [show (pdGame.withSel (SelRel.map sumLens SelRel.argmax)).equilibria () (fun _ ↦ ()) =
      sumLens.get '' pdHicks.equilibria () (fun _ ↦ ()) from
    OpenGame.equilibria_withSel_map pdGame sumLens SelRel.argmax () (fun _ ↦ ())]
  constructor
  · rintro ⟨ω', h, rfl⟩
    exact (pdHicks_equilibria ω').1 h
  · rintro rfl
    exact ⟨(.C, .C), (pdHicks_equilibria _).2 rfl, rfl⟩

/-- Mutual cooperation is not a Nash equilibrium: the two games have different solutions. -/
theorem pdHicks_ne_nash : (Move.C, Move.C) ∈ pdHicks.equilibria () (fun _ ↦ ()) ∧
    (Move.C, Move.C) ∉ pdGame.equilibria () (fun _ ↦ ()) := by
  refine ⟨(pdHicks_equilibria _).2 rfl, fun h ↦ ?_⟩
  have := (pdGame_equilibria _).1 h
  simp at this

end LeanInterp.CategoricalCybernetics
