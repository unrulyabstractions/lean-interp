import LeanInterp.ApproximateGames.SelectionMap

/-!
# Approximation and the Nash product (Ghani, Sections 2.3 and 3.1)

The **Nash product** `G ⊗ H` of selection functions runs two games in parallel. A pair of moves
is optimal when each move is optimal against the other, with the other move held fixed. With
`argmax` this is the Nash equilibrium: `Nash = argmax ⊗ argmax`.

The paper's surprise is that approximation commutes with the Nash product: the approximate
equilibria of a product are exactly the product of the approximate equilibria (Lemmas 3.8 and
3.11). The proof of the hard direction builds a joint utility function from two separate
perturbations (Lemma 3.10).

## Main declarations

* `nash`: the Nash product (Definition 2.8).
* `close_fst`, `close_snd`: Lemma 3.7.
* `exists_close_of_close`: Lemma 3.10, with no decidability hypothesis.
* `approx_nash_subset`: Lemma 3.8, `T_ε (G ⊗ H) ⊆ T_ε G ⊗ T_ε H`.
* `nash_approx_subset`: Lemma 3.11, `T_ε G ⊗ T_ε H ⊆ T_ε (G ⊗ H)`.
* `approx_nash_eq`: the two together.
* `laxNash`, `oplaxNash`: the structure maps of Lemma 3.9 (lax monoidality of `T_ε`).
* `nashEquilibria`, `epsNash`, `nash_argmax_eq`, `approx_nash_argmax_eq`: `Nash = argmax ⊗ argmax`
  and `T_ε Nash = 2ε`-Nash.
* `prisonersDilemma` and its theorems: a two-player example.

The paper assumes decidable equality of moves for Lemma 3.11. We use classical logic, so the
statements carry no such hypothesis. Only the lax monoidal structure maps are formalized, not
their coherence diagrams (associativity and unit).
-/

open scoped ENNReal

namespace ApproximateGames

variable {X X' V V' : Type*} [PseudoEMetricSpace V] [PseudoEMetricSpace V']

/-- **The Nash product** (Definition 2.8). A pair `(x, x')` is optimal for a joint utility
function `f` when `x` is optimal for the first component of `f` with `x'` held fixed, and `x'` is
optimal for the second component with `x` held fixed. -/
def nash (s : SelFun X V) (t : SelFun X' V') : SelFun (X × X') (V × V') :=
  fun f => {p | p.1 ∈ s (fun x => (f (x, p.2)).1) ∧ p.2 ∈ t (fun x' => (f (p.1, x')).2)}

omit [PseudoEMetricSpace V] [PseudoEMetricSpace V'] in
theorem mem_nash {s : SelFun X V} {t : SelFun X' V'} {f : X × X' → V × V'} {p : X × X'} :
    p ∈ nash s t f ↔
      p.1 ∈ s (fun x => (f (x, p.2)).1) ∧ p.2 ∈ t (fun x' => (f (p.1, x')).2) :=
  Iff.rfl

/-- **Lemma 3.7, first half.** If two joint utility functions are `ε`-close, their first
components, with the second move fixed, are `ε`-close. -/
theorem close_fst {ε : ℝ≥0∞} {k k' : X × X' → V × V'} (h : Close ε k k') (x' : X') :
    Close ε (fun x => (k (x, x')).1) (fun x => (k' (x, x')).1) := fun x =>
  (le_max_left _ _).trans ((Prod.edist_eq _ _).symm.le.trans (h (x, x')))

/-- **Lemma 3.7, second half.** The same for the second components, with the first move fixed. -/
theorem close_snd {ε : ℝ≥0∞} {k k' : X × X' → V × V'} (h : Close ε k k') (x : X) :
    Close ε (fun x' => (k (x, x')).2) (fun x' => (k' (x, x')).2) := fun x' =>
  (le_max_right _ _).trans ((Prod.edist_eq _ _).symm.le.trans (h (x, x')))

/-- **Lemma 3.10.** Let `g` be `ε`-close to the first component of `k` with the second move
fixed at `x'`, and `h` be `ε`-close to the second component with the first move fixed at `x`.
Then one joint utility function `k'`, `ε`-close to `k`, has exactly `g` and `h` as those two
components. The paper builds `k'` by cases on equality with `x` and `x'`. -/
theorem exists_close_of_close {ε : ℝ≥0∞} (k : X × X' → V × V') (x : X) (x' : X')
    {g : X → V} {h : X' → V'} (hg : Close ε g (fun z => (k (z, x')).1))
    (hh : Close ε h (fun z => (k (x, z)).2)) :
    ∃ k' : X × X' → V × V', Close ε k' k ∧ (fun z => (k' (z, x')).1) = g ∧
      (fun z => (k' (x, z)).2) = h := by
  classical
  refine ⟨fun p => (if p.2 = x' then g p.1 else (k p).1, if p.1 = x then h p.2 else (k p).2),
    fun p => ?_, ?_, ?_⟩
  · rw [Prod.edist_eq]
    refine max_le ?_ ?_
    · by_cases h₁ : p.2 = x'
      · simp only [h₁, ite_true]
        have := hg p.1
        rwa [← h₁] at this
      · simp [h₁]
    · by_cases h₂ : p.1 = x
      · simp only [h₂, ite_true]
        have := hh p.2
        rwa [← h₂] at this
      · simp [h₂]
  · funext z
    simp
  · funext z
    simp

variable {s : SelFun X V} {t : SelFun X' V'}

/-- **Lemma 3.8.** `T_ε (G ⊗ H) ⊆ T_ε G ⊗ T_ε H`. -/
theorem approx_nash_subset (ε : ℝ≥0∞) (f : X × X' → V × V') :
    SelFun.approx ε (nash s t) f ⊆ nash (SelFun.approx ε s) (SelFun.approx ε t) f := by
  rintro p ⟨k, hk, h₁, h₂⟩
  exact ⟨⟨_, close_fst hk p.2, h₁⟩, ⟨_, close_snd hk p.1, h₂⟩⟩

/-- **Lemma 3.11.** `T_ε G ⊗ T_ε H ⊆ T_ε (G ⊗ H)`. -/
theorem nash_approx_subset (ε : ℝ≥0∞) (f : X × X' → V × V') :
    nash (SelFun.approx ε s) (SelFun.approx ε t) f ⊆ SelFun.approx ε (nash s t) f := by
  rintro p ⟨⟨g, hg, hx⟩, ⟨h, hh, hx'⟩⟩
  obtain ⟨k', hk', rfl, rfl⟩ := exists_close_of_close f p.1 p.2 hg hh
  exact ⟨k', hk', hx, hx'⟩

/-- **Approximation commutes with the Nash product.** Lemmas 3.8 and 3.11 together:
`T_ε (G ⊗ H) = T_ε G ⊗ T_ε H`. -/
theorem approx_nash_eq (ε : ℝ≥0∞) (s : SelFun X V) (t : SelFun X' V') :
    SelFun.approx ε (nash s t) = nash (SelFun.approx ε s) (SelFun.approx ε t) :=
  funext fun f => (approx_nash_subset ε f).antisymm (nash_approx_subset ε f)

/-- **Lemma 3.9 (structure map).** The identity lens is a map of selection functions
`T_ε G ⊗ T_ε H → T_ε (G ⊗ H)`. This is the structure map of a lax monoidal functor. -/
def laxNash (ε : ℝ≥0∞) (s : SelFun X V) (t : SelFun X' V') :
    SelMap (nash (SelFun.approx ε s) (SelFun.approx ε t)) (SelFun.approx ε (nash s t)) where
  lens := ShortLens.id _ _
  cond k p h := by
    rw [ShortLens.pull_id]
    exact approx_nash_subset ε k h

/-- **Lemma 3.9 (inverse structure map).** The identity lens is also a map
`T_ε (G ⊗ H) → T_ε G ⊗ T_ε H`, so `T_ε` is strong monoidal, as Lemma 3.11 says. -/
def oplaxNash (ε : ℝ≥0∞) (s : SelFun X V) (t : SelFun X' V') :
    SelMap (SelFun.approx ε (nash s t)) (nash (SelFun.approx ε s) (SelFun.approx ε t)) where
  lens := ShortLens.id _ _
  cond k p h := by
    rw [ShortLens.pull_id]
    exact nash_approx_subset ε k h

/-! ### Nash equilibria -/

/-- The **Nash equilibria** of a two-player game with payoff `f : X × X' → ℝ × ℝ`: no player
gains by changing only their own move. -/
def nashEquilibria : SelFun (X × X') (ℝ × ℝ) := fun f =>
  {p | (∀ x, (f (x, p.2)).1 ≤ (f p).1) ∧ ∀ x', (f (p.1, x')).2 ≤ (f p).2}

/-- The **`ε`-Nash equilibria**: no player gains more than `ε` by changing only their own move. -/
def epsNash (ε : ℝ) : SelFun (X × X') (ℝ × ℝ) := fun f =>
  {p | (∀ x, (f (x, p.2)).1 - ε ≤ (f p).1) ∧ ∀ x', (f (p.1, x')).2 - ε ≤ (f p).2}

/-- **`Nash = argmax ⊗ argmax`** (Section 2.3). -/
theorem nash_argmax_eq :
    nash (argmax : SelFun X ℝ) (argmax : SelFun X' ℝ) = nashEquilibria := rfl

/-- The product of two `ε`-argmax functions is the `ε`-Nash equilibrium. -/
theorem nash_epsArgmax_eq (ε : ℝ) :
    nash (epsArgmax ε : SelFun X ℝ) (epsArgmax ε : SelFun X' ℝ) = epsNash ε := rfl

/-- **Approximate Nash equilibria.** On the reals, `T_ε Nash = 2ε`-Nash. This follows from
Lemmas 3.8, 3.11 and the sharpening of Lemma 3.2. -/
theorem approx_nash_argmax_eq {ε : ℝ} (hε : 0 ≤ ε) :
    SelFun.approx (ENNReal.ofReal ε) (nashEquilibria : SelFun (X × X') (ℝ × ℝ)) =
      epsNash (2 * ε) := by
  rw [← nash_argmax_eq, approx_nash_eq, approx_argmax_eq_epsArgmax hε,
    approx_argmax_eq_epsArgmax hε, nash_epsArgmax_eq]

/-! ### Example: the prisoner's dilemma -/

/-- **The prisoner's dilemma.** Moves are `true` (cooperate) and `false` (defect). Mutual
cooperation pays `-1` each, mutual defection `-2` each, and a lone defector gets `0` while the
cooperator gets `-3`. -/
def prisonersDilemma : Bool × Bool → ℝ × ℝ
  | (true, true) => (-1, -1)
  | (true, false) => (-3, 0)
  | (false, true) => (0, -3)
  | (false, false) => (-2, -2)

/-- **Example for Lemmas 3.8 and 3.11.** Mutual defection is the Nash equilibrium. Mutual
cooperation is not: each player gains `1` by defecting. It is a `ε`-Nash equilibrium for
`ε = 1/2`, so it lies in `T_{1/2}` of the equilibria, and equivalently in the product of the
approximations of each player's best response. It does not lie in `T_{1/4}`. -/
theorem prisonersDilemma_example :
    ((false, false) : Bool × Bool) ∈ nashEquilibria prisonersDilemma ∧
    ((true, true) : Bool × Bool) ∉ nashEquilibria prisonersDilemma ∧
    ((true, true) : Bool × Bool) ∈ SelFun.approx (ENNReal.ofReal (1 / 2)) nashEquilibria
      prisonersDilemma ∧
    ((true, true) : Bool × Bool) ∈ nash (SelFun.approx (ENNReal.ofReal (1 / 2)) argmax)
      (SelFun.approx (ENNReal.ofReal (1 / 2)) argmax) prisonersDilemma ∧
    ((true, true) : Bool × Bool) ∉ SelFun.approx (ENNReal.ofReal (1 / 4)) nashEquilibria
      prisonersDilemma := by
  have h₃ : ((true, true) : Bool × Bool) ∈ SelFun.approx (ENNReal.ofReal (1 / 2))
      nashEquilibria prisonersDilemma := by
    rw [approx_nash_argmax_eq (by norm_num)]
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> cases x <;> simp [prisonersDilemma]
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun h => ?_, h₃, ?_, fun h => ?_⟩
  · cases x <;> simp [prisonersDilemma]; norm_num
  · cases x <;> simp [prisonersDilemma]; norm_num
  · have := h.1 false
    simp [prisonersDilemma] at this
    norm_num at this
  · rw [← approx_nash_eq, nash_argmax_eq]
    exact h₃
  · rw [approx_nash_argmax_eq (by norm_num)] at h
    have := h.1 false
    simp [prisonersDilemma] at this
    norm_num at this

end ApproximateGames
