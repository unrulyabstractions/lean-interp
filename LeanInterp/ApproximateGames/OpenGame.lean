import LeanInterp.ApproximateGames.Nash

/-!
# Approximation of open games (Ghani, Section 4)

An **open game** has a set of strategy profiles. Each profile gives a play function (moves from
states), a coutility function (utilities passed back to the previous player) and an equilibrium
predicate (which strategies are optimal in a state for a utility function). Open games compose
sequentially and in parallel (the Nash tensor).

Approximation `T_ε` loosens the equilibrium predicate exactly as for selection functions: a
strategy is `ε`-optimal if it is optimal for some `ε`-close utility function. We prove that `T_ε`
is a functor on open games (Lemma 4.5), that it commutes with the Nash tensor (Lemma 4.6), and
that it only half commutes with sequential composition (Lemma 4.8). We prove that the missing
inclusion is false, with a concrete counterexample.

## Main declarations

* `OpenGame`, `OpenGame.approx`: Definitions 4.1 and 4.3.
* `OpenGame.Hom`, `OpenGame.Hom.approx`: Definition 4.4 and Lemma 4.5.
* `OpenGame.tensor`, `approx_tensor_equil_iff`, `laxTensor`: the Nash tensor and Lemma 4.6.
* `OpenGame.seq`, `seq_equil_of_approx_seq`: Definition 4.7 and Lemma 4.8.
* `seq_approx_converse_fails`: the reverse of Lemma 4.8 is false.
* `argmaxPlayer` and `twoMoveGame_example`: a sequential game with two `argmax` players.

The paper cites Ghani, Hedges, Winschel and Zahn for the Nash tensor and does not define it. We
use the standard definition: each player is optimal against the other's play. Lemma 4.6 in the
paper needs decidable equality of moves for the reverse inclusion; we do not.
-/

open scoped ENNReal

namespace ApproximateGames

variable {X S Y R Z T : Type*} [PseudoEMetricSpace S] [PseudoEMetricSpace R]
  [PseudoEMetricSpace T]

/-- **An open game** `(X, S) → (Y, R)` (Definition 4.1). `X` holds states, `Y` moves, `R`
utilities and `S` coutilities. The paper writes the equilibrium function as
`E : X × (Y → R) → P(Σ)`. We write it as the predicate `equil σ x k`, following Lemma 4.2, and
require the coutility to be short, as Section 4.1 says. -/
structure OpenGame (X S Y R : Type*) [PseudoEMetricSpace S] [PseudoEMetricSpace R] where
  /-- The strategy profiles `Σ`. -/
  Strat : Type
  /-- The play function: the move chosen in a state by a strategy. -/
  play : Strat → X → Y
  /-- The coutility function: the utility passed back for a state and an incoming utility. -/
  coplay : Strat → X → R → S
  /-- The coutility function does not expand distances (Section 4.1). -/
  coplay_short : ∀ σ x r r', edist (coplay σ x r) (coplay σ x r') ≤ edist r r'
  /-- `equil σ x k` says that `σ` is optimal in state `x` for the utility function `k`. -/
  equil : Strat → X → (Y → R) → Prop

namespace OpenGame

/-- **Approximation of an open game** (Definition 4.3). Same strategies and lens; the strategy
`σ` is `ε`-optimal for `k` when it is optimal for some `k'` with `k' ∼ε k`. -/
def approx (ε : ℝ≥0∞) (G : OpenGame X S Y R) : OpenGame X S Y R where
  Strat := G.Strat
  play := G.play
  coplay := G.coplay
  coplay_short := G.coplay_short
  equil σ x k := ∃ k', Close ε k' k ∧ G.equil σ x k'

/-- **Analogue of Lemma 3.6 for open games, third item.** `T_ε (T_δ G)` is contained in
`T_{ε + δ} G`. -/
theorem approx_approx_le (ε δ : ℝ≥0∞) (G : OpenGame X S Y R) (σ : G.Strat) (x : X)
    (k : Y → R) : (approx ε (approx δ G)).equil σ x k → (approx (ε + δ) G).equil σ x k := by
  rintro ⟨k₁, h₁, k₂, h₂, hx⟩
  exact ⟨k₂, h₂.trans h₁ |>.mono (le_of_eq (add_comm _ _)), hx⟩

/-- **Analogue of Lemma 3.6 for open games, second item.** `T_ε G ⊆ T_ε' G` when `ε ≤ ε'`. -/
theorem approx_mono {ε ε' : ℝ≥0∞} (h : ε ≤ ε') (G : OpenGame X S Y R) (σ : G.Strat) (x : X)
    (k : Y → R) : (approx ε G).equil σ x k → (approx ε' G).equil σ x k :=
  fun ⟨k', hk', hx⟩ => ⟨k', hk'.mono h, hx⟩

/-- The **pullback** of a utility function `k : Z → T` through the second game of a sequence,
`k.Hτ : Y → R`. It sends a move `y` to the utility `H` passes back for `k` after playing `τ`. -/
def pullback (H : OpenGame Y R Z T) (τ : H.Strat) (k : Z → T) : Y → R :=
  fun y => H.coplay τ y (k (H.play τ y))

theorem close_pullback (H : OpenGame Y R Z T) (τ : H.Strat) {ε : ℝ≥0∞} {k k' : Z → T}
    (h : Close ε k k') : Close ε (H.pullback τ k) (H.pullback τ k') :=
  fun y => (H.coplay_short τ y _ _).trans (h (H.play τ y))

/-- A **map of open games** (Definition 4.4): a map of strategies and two short lenses. The
condition runs backwards: if the strategy `f σ` is in equilibrium at the state `α x` for `k`,
then `σ` is in equilibrium at `x` for the pulled-back utility function `k β`. The lenses and
`pull` are in `SelectionMap.lean`. -/
structure Hom {X' S' Y' R' : Type*} [PseudoEMetricSpace S'] [PseudoEMetricSpace R']
    (G : OpenGame X S Y R) (G' : OpenGame X' S' Y' R') where
  /-- The map of strategies `f : Σ → Σ'`. -/
  onStrat : G.Strat → G'.Strat
  /-- The lens on states and coutilities, `α`. -/
  α : ShortLens X S X' S'
  /-- The lens on moves and utilities, `β`. -/
  β : ShortLens Y R Y' R'
  /-- `α x ∈ E'_{fσ} k` implies `x ∈ E_σ (k β)`. -/
  cond : ∀ σ x (k : Y' → R'), G'.equil (onStrat σ) (α.fwd x) k → G.equil σ x (β.pull k)

/-- **Lemma 4.5.** A map `G → G'` of open games is also a map `T_ε G → T_ε G'`, with the same
data. Functoriality is `rfl`, since `T_ε` leaves the data of the map unchanged. -/
def Hom.approx {X' S' Y' R' : Type*} [PseudoEMetricSpace S'] [PseudoEMetricSpace R']
    {G : OpenGame X S Y R} {G' : OpenGame X' S' Y' R'} (ε : ℝ≥0∞) (f : Hom G G') :
    Hom (OpenGame.approx ε G) (OpenGame.approx ε G') where
  onStrat := f.onStrat
  α := f.α
  β := f.β
  cond σ x _ := fun ⟨k₁, hk₁, hx⟩ => ⟨f.β.pull k₁, f.β.close_pull hk₁, f.cond σ x k₁ hx⟩

/-- The identity map of an open game. -/
def Hom.id (G : OpenGame X S Y R) : Hom G G where
  onStrat := _root_.id
  α := ShortLens.id X S
  β := ShortLens.id Y R
  cond _ _ _ h := h

/-- Composition of maps of open games. -/
def Hom.comp {X' S' Y' R' X'' S'' Y'' R'' : Type*} [PseudoEMetricSpace S']
    [PseudoEMetricSpace R'] [PseudoEMetricSpace S''] [PseudoEMetricSpace R'']
    {G : OpenGame X S Y R} {G' : OpenGame X' S' Y' R'} {G'' : OpenGame X'' S'' Y'' R''}
    (g : Hom G' G'') (f : Hom G G') : Hom G G'' where
  onStrat := g.onStrat ∘ f.onStrat
  α := g.α.comp f.α
  β := g.β.comp f.β
  cond σ x k h := f.cond σ x (g.β.pull k) (g.cond (f.onStrat σ) (f.α.fwd x) k h)

theorem Hom.approx_id (ε : ℝ≥0∞) (G : OpenGame X S Y R) :
    (Hom.id G).approx ε = Hom.id (OpenGame.approx ε G) := rfl

theorem Hom.approx_comp {X' S' Y' R' X'' S'' Y'' R'' : Type*} [PseudoEMetricSpace S']
    [PseudoEMetricSpace R'] [PseudoEMetricSpace S''] [PseudoEMetricSpace R'']
    {G : OpenGame X S Y R} {G' : OpenGame X' S' Y' R'} {G'' : OpenGame X'' S'' Y'' R''}
    (ε : ℝ≥0∞) (g : Hom G' G'') (f : Hom G G') :
    (g.comp f).approx ε = (g.approx ε).comp (f.approx ε) := rfl

/-! ### The Nash tensor -/

/-- **The Nash tensor** `G ⊗ H` of open games: play both games in parallel. A pair of
strategies is in equilibrium at a pair of states when each strategy is in equilibrium against the
move the other strategy plays. The paper defers this definition to Ghani et al. (2018). -/
def tensor {X' S' Y' R' : Type*} [PseudoEMetricSpace S'] [PseudoEMetricSpace R']
    (G : OpenGame X S Y R) (H : OpenGame X' S' Y' R') :
    OpenGame (X × X') (S × S') (Y × Y') (R × R') where
  Strat := G.Strat × H.Strat
  play σ x := (G.play σ.1 x.1, H.play σ.2 x.2)
  coplay σ x r := (G.coplay σ.1 x.1 r.1, H.coplay σ.2 x.2 r.2)
  coplay_short σ x r r' := by
    rw [Prod.edist_eq, Prod.edist_eq]
    exact max_le_max (G.coplay_short _ _ _ _) (H.coplay_short _ _ _ _)
  equil σ x k := G.equil σ.1 x.1 (fun y => (k (y, H.play σ.2 x.2)).1) ∧
    H.equil σ.2 x.2 (fun y' => (k (G.play σ.1 x.1, y')).2)

/-- **Lemma 4.6.** Approximation commutes with the Nash tensor: a pair of strategies is an
`ε`-equilibrium of `G ⊗ H` exactly when it is an equilibrium of `T_ε G ⊗ T_ε H`. -/
theorem approx_tensor_equil_iff {X' S' Y' R' : Type*} [PseudoEMetricSpace S']
    [PseudoEMetricSpace R'] (ε : ℝ≥0∞) (G : OpenGame X S Y R) (H : OpenGame X' S' Y' R')
    (σ : (tensor G H).Strat) (x : X × X') (k : Y × Y' → R × R') :
    (approx ε (tensor G H)).equil σ x k ↔
      (tensor (approx ε G) (approx ε H)).equil σ x k := by
  constructor
  · rintro ⟨k', hk', h₁, h₂⟩
    exact ⟨⟨_, close_fst hk' _, h₁⟩, ⟨_, close_snd hk' _, h₂⟩⟩
  · rintro ⟨⟨g, hg, hx⟩, ⟨h, hh, hx'⟩⟩
    obtain ⟨k', hk', rfl, rfl⟩ := exists_close_of_close k _ _ hg hh
    exact ⟨k', hk', hx, hx'⟩

/-- **Lemma 4.6 as a map of open games.** The identity data is a map
`T_ε G ⊗ T_ε H → T_ε (G ⊗ H)`, the structure map of a lax monoidal functor. -/
def laxTensor {X' S' Y' R' : Type*} [PseudoEMetricSpace S'] [PseudoEMetricSpace R']
    (ε : ℝ≥0∞) (G : OpenGame X S Y R) (H : OpenGame X' S' Y' R') :
    Hom (tensor (approx ε G) (approx ε H)) (approx ε (tensor G H)) where
  onStrat := _root_.id
  α := ShortLens.id _ _
  β := ShortLens.id _ _
  cond σ x k h := (approx_tensor_equil_iff ε G H σ x k).1 h

/-! ### Sequential composition -/

/-- **Sequential composition** (Definition 4.7). `seq G H` is the paper's `H ∘ G`: `G` plays
first. Play `G`, then `H` in the state `G`
reached. The first game is optimal against the utility `k.Hτ` that the second game passes back. -/
def seq (G : OpenGame X S Y R) (H : OpenGame Y R Z T) : OpenGame X S Z T where
  Strat := G.Strat × H.Strat
  play σ x := H.play σ.2 (G.play σ.1 x)
  coplay σ x t := G.coplay σ.1 x (H.coplay σ.2 (G.play σ.1 x) t)
  coplay_short _ _ _ _ := (G.coplay_short _ _ _ _).trans (H.coplay_short _ _ _ _)
  equil σ x k := G.equil σ.1 x (H.pullback σ.2 k) ∧ H.equil σ.2 (G.play σ.1 x) k

/-- **Lemma 4.8.** `T_ε (H ∘ G) ⊆ T_ε H ∘ T_ε G`. The proof moves the witness `k'` through the
short lens of `H`. -/
theorem seq_equil_of_approx_seq (ε : ℝ≥0∞) (G : OpenGame X S Y R) (H : OpenGame Y R Z T)
    (σ : (seq G H).Strat) (x : X) (k : Z → T) :
    (approx ε (seq G H)).equil σ x k → (seq (approx ε G) (approx ε H)).equil σ x k := by
  rintro ⟨k', hk', h₁, h₂⟩
  exact ⟨⟨_, H.close_pullback σ.2 hk', h₁⟩, ⟨k', hk', h₂⟩⟩

end OpenGame

/-! ### The reverse of Lemma 4.8 fails -/

/-- A one-state, one-move, one-strategy open game on the reals whose equilibrium predicate is
`P` applied to the single utility value. It is the smallest game that lets us test equilibria. -/
def predicateGame (P : ℝ → Prop) : OpenGame Unit ℝ Unit ℝ where
  Strat := Unit
  play _ _ := ()
  coplay _ _ r := r
  coplay_short _ _ _ _ := le_rfl
  equil _ _ k := P (k ())

/-- **The reverse of Lemma 4.8 is false.** Let `G` be in equilibrium exactly when the utility is
`0`, and `H` exactly when it is `1`. For the utility function with constant value `1/2` and
`ε = 1/2`, the sequence `T_ε H ∘ T_ε G` is in equilibrium: `G` uses the nearby utility `0` and
`H` uses the nearby utility `1`. But `T_ε (H ∘ G)` is not, because no single utility function
within `1/2` of `1/2` has value both `0` and `1`. The paper says only that the reverse is
"unlikely"; this proves it for the general definition of open games. The composite `H ∘ G` has no
exact equilibrium here, so the example does not cover argmax-style players. -/
theorem seq_approx_converse_fails :
    let ε : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
    let G := predicateGame (· = 0)
    let H := predicateGame (· = 1)
    let k : Unit → ℝ := fun _ => 1 / 2
    (OpenGame.seq (OpenGame.approx ε G) (OpenGame.approx ε H)).equil ((), ()) () k ∧
      ¬ (OpenGame.approx ε (OpenGame.seq G H)).equil ((), ()) () k := by
  intro ε G H k
  have hε : (0 : ℝ) ≤ 1 / 2 := by norm_num
  constructor
  · refine ⟨⟨fun _ => 0, ?_, rfl⟩, ⟨fun _ => 1, ?_, rfl⟩⟩
    · change Close (ENNReal.ofReal (1 / 2)) (fun _ => (0 : ℝ)) (fun _ => (1 / 2 : ℝ))
      rw [close_ofReal_iff hε]
      intro _
      norm_num [abs_of_nonneg]
    · change Close (ENNReal.ofReal (1 / 2)) (fun _ => (1 : ℝ)) (fun _ => (1 / 2 : ℝ))
      rw [close_ofReal_iff hε]
      intro _
      norm_num [abs_of_nonneg]
  · rintro ⟨k', _, h₀, h₁⟩
    have h₀' : k' () = 0 := h₀
    have h₁' : k' () = 1 := h₁
    rw [h₀'] at h₁'
    exact zero_ne_one h₁'

/-! ### A two-move sequential game -/

/-- A player who observes a state `x` and plays the move `σ x`. A strategy is a function from
states to moves, and it is in equilibrium when the move it picks maximizes the utility. Utilities
pass through unchanged. -/
def argmaxPlayer (X Y : Type) : OpenGame X ℝ Y ℝ where
  Strat := X → Y
  play σ x := σ x
  coplay _ _ r := r
  coplay_short _ _ _ _ := le_rfl
  equil σ x k := σ x ∈ argmax k

/-- **Example for Lemma 4.8.** Player one picks a move `y` in `Bool` and player two
sees it and picks `z`. Both share the utility `k false = 0`, `k true = 1`. The pair
`(σ = false, τ = id)` has player two copying player one. Player one choosing `false` is not an
equilibrium: it earns `0` where `true` earns `1`. It is an `ε`-equilibrium for `ε = 1/2`, and
that is also an equilibrium of `T_ε H ∘ T_ε G`, as Lemma 4.8 says. It is not an
`ε`-equilibrium for `ε = 1/4`. -/
theorem twoMoveGame_example :
    let G := argmaxPlayer Unit Bool
    let H := argmaxPlayer Bool Bool
    let k : Bool → ℝ := fun z => if z then 1 else 0
    let σ : G.Strat × H.Strat := (fun _ => false, id)
    ¬ (OpenGame.seq G H).equil σ () k ∧
    (OpenGame.approx (ENNReal.ofReal (1 / 2)) (OpenGame.seq G H)).equil σ () k ∧
    (OpenGame.seq (OpenGame.approx (ENNReal.ofReal (1 / 2)) G)
      (OpenGame.approx (ENNReal.ofReal (1 / 2)) H)).equil σ () k ∧
    ¬ (OpenGame.approx (ENNReal.ofReal (1 / 4)) (OpenGame.seq G H)).equil σ () k := by
  intro G H k σ
  have hs : ∀ k' : Bool → ℝ, (OpenGame.seq G H).equil σ () k' ↔
      false ∈ argmax k' := by
    intro k'
    exact ⟨fun h => h.2, fun h => ⟨h, h⟩⟩
  have h1 : ¬ (OpenGame.seq G H).equil σ () k := by
    rw [hs]
    intro h
    have := h true
    simp [k] at this
    norm_num at this
  have h2 : (OpenGame.approx (ENNReal.ofReal (1 / 2)) (OpenGame.seq G H)).equil σ () k := by
    refine ⟨fun _ => 1 / 2, ?_, (hs _).2 fun x' => le_rfl⟩
    rw [close_ofReal_iff (by norm_num)]
    intro z
    cases z <;> norm_num [k, abs_of_nonneg]
  refine ⟨h1, h2, OpenGame.seq_equil_of_approx_seq _ G H σ () k h2, ?_⟩
  rintro ⟨k', hk', h⟩
  rw [hs] at h
  rw [close_ofReal_iff (by norm_num)] at hk'
  have a := abs_le.1 (hk' true)
  have b := abs_le.1 (hk' false)
  have c := h true
  simp only [k] at a b
  simp at a b
  linarith [a.1, b.2]

end ApproximateGames
