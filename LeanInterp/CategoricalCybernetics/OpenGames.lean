import LeanInterp.CategoricalCybernetics.ParaLens

/-!
# Selection relations and open games
(Capucci, Gavranović, Hedges and Rischel, Sections 5 and 6, Definitions 12 and 16, Proposition 14)

An agent in a game is described by a **selection relation**: a set of pairs `(x, k)`, where `x`
is a move and `k` assigns an outcome to every move. The pair is in the relation when the agent
is happy with `x` in the context `k`. The agent that maximises is `argmax`.

A parametrised lens whose parameters carry a selection relation is an **open game**. The
parameters are the strategy profiles. The relation says which profiles the agents accept. Given
a history `h` and a continuation `k`, the **equilibria** are the strategy profiles accepted in
the context the game builds from `h` and `k` (Section 6).

For sets, a state of the object `(X, R)` of `Lens(Set)` is an element of `X`, and a costate is a
function `X → R`. We work with these directly.

* `SelRel X R`, `SelRel.argmax`: selection relations and the maximiser (Example 13).
* `SelRel.map`: the functor `S` on a lens (Definition 12).
* `SelRel.nash`: the Nash product (Proposition 14).
* `OpenGame`: a parametrised lens with a selection relation (Section 6).
* `OpenGame.equilibria`: the set `{ω | ε(ω, K_{h,k})}` of the paper.
* `OpenGame.equilibria_withSel_map`: pulling back along a lens of parameters or pushing the
  selection relation forward give the same equilibria, up to the image of the lens.
* `decision`, `decision_equilibria`: one player who maximises (Section 6).
-/

universe u

namespace LeanInterp.CategoricalCybernetics

/-- **A selection relation** on moves `X` with outcomes `R` (Definition 12, item 1): a set of
pairs `(x, k)` of a move and a context. The pair is in the relation when the agent considers `x`
good in the context `k`. -/
abbrev SelRel (X R : Type u) : Type u := Set (X × (X → R))

namespace SelRel

variable {X R : Type u}

/-- **The maximiser** (Example 13): `x` is good in the context `k` when `k x ≥ k x'` for every
move `x'`. -/
def argmax [LE R] : SelRel X R := {p | ∀ x', p.2 x' ≤ p.2 p.1}

/-- **The functor `S` on a lens** (Definition 12, item 2). A move `y` of the target is good in
the context `k` when some move `x` of the source has `get x = y` and is good in the context that
`k` induces on the source, which is `ℓ.costate k`. -/
def map {X' Y Y' : Type u} (ℓ : Lens X X' Y Y') (ε : SelRel X X') : SelRel Y Y' :=
  {p | ∃ x, ℓ.get x = p.1 ∧ (x, ℓ.costate p.2) ∈ ε}

/-- **The Nash product** of two selection relations (Proposition 14): a pair of moves is good in
a joint context `k` when each move is good in the context obtained by fixing the other move. The
players do not communicate. -/
def nash {Y S : Type u} (ε : SelRel X R) (δ : SelRel Y S) : SelRel (X × Y) (R × S) :=
  {p | (p.1.1, fun x ↦ (p.2 (x, p.1.2)).1) ∈ ε ∧ (p.1.2, fun y ↦ (p.2 (p.1.1, y)).2) ∈ δ}

/-- **`S` preserves composition** (Definition 12): pushing forward along a composite is pushing
forward along the first lens, then the second. -/
theorem map_comp {X' Y Y' Z Z' : Type u} (ℓ : Lens X X' Y Y') (m : Lens Y Y' Z Z')
    (ε : SelRel X X') : map (ℓ.comp m) ε = map m (map ℓ ε) := by
  ext p
  constructor
  · rintro ⟨x, hx, hmem⟩
    exact ⟨ℓ.get x, hx, x, rfl, hmem⟩
  · rintro ⟨y, hy, x, hxy, hmem⟩
    subst hxy
    exact ⟨x, hy, hmem⟩

/-- **`S` preserves identities** (Definition 12). -/
theorem map_id {X' : Type u} (ε : SelRel X X') : map (Lens.id : Lens X X' X X') ε = ε := by
  ext p
  constructor
  · rintro ⟨x, hx, hmem⟩
    obtain ⟨x₀, k⟩ := p
    obtain rfl : x = x₀ := hx
    exact hmem
  · intro hp
    exact ⟨p.1, rfl, hp⟩

/-- **The Nash product is natural** (Proposition 14, the "nontrivial step"): pushing forward two
selection relations along two lenses and taking the Nash product is the same as taking the Nash
product and pushing forward along the tensor of the lenses. The paper's proof says that
existential quantifiers commute. -/
theorem nash_map {X' Y Y' W W' V V' : Type u} (ℓ : Lens X X' Y Y') (m : Lens W W' V V')
    (ε : SelRel X X') (δ : SelRel W W') :
    map (ℓ.tensor m) (nash ε δ) = nash (map ℓ ε) (map m δ) := by
  ext ⟨⟨y, v⟩, k⟩
  constructor
  · rintro ⟨⟨x, w⟩, hxw, hε, hδ⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxw
    exact ⟨⟨x, rfl, hε⟩, ⟨w, rfl, hδ⟩⟩
  · rintro ⟨⟨x, hx, hε⟩, ⟨w, hw, hδ⟩⟩
    subst hx
    subst hw
    exact ⟨(x, w), rfl, hε, hδ⟩

end SelRel

/-- **An open game** `(X, S) ⇄ (Y, R)` (Section 6): a parametrised lens with parameter port
`(Ω, Ω')` and a selection relation on the strategy profiles `Ω`, with outcomes `Ω'`. The forward
map is the **play** function. The first component of the backward map is the **intrinsic
utility**. The second is the **coplay** function. -/
structure OpenGame (Ω Ω' X S Y R : Type u) where
  /-- The selection relation: which strategy profiles the agents accept. -/
  sel : SelRel Ω Ω'
  /-- The play, utility and coplay functions, as a parametrised lens. -/
  lens : ParaLens Ω Ω' X S Y R

namespace OpenGame

variable {Ω Ω' X S Y R : Type u}

/-- **The context of a game** (Section 6): given a history `h` and a continuation `k`, the
utility a strategy profile `ω` earns is the first component of the backward pass at the value
the game plays. -/
def context (G : OpenGame Ω Ω' X S Y R) (h : X) (k : Y → R) : Ω → Ω' :=
  fun ω ↦ (G.lens.put ω h (k (G.lens.get ω h))).1

/-- **The equilibria** (Section 6): `E(h, k) = {ω | ε(ω, K_{h,k})}`, the strategy profiles the
selection relation accepts in the context of the game. -/
def equilibria (G : OpenGame Ω Ω' X S Y R) (h : X) (k : Y → R) : Set Ω :=
  {ω | (ω, G.context h k) ∈ G.sel}

/-- **Reparametrise a game** along a lens of strategy profiles. The old selection relation is
discarded and replaced by `ε` on the new profiles. -/
def reparam (G : OpenGame Ω Ω' X S Y R) {Q Q' : Type u} (r : Lens Q Q' Ω Ω')
    (ε : SelRel Q Q') : OpenGame Q Q' X S Y R := ⟨ε, G.lens.reparam r⟩

/-- Replace the selection relation of a game. -/
def withSel (G : OpenGame Ω Ω' X S Y R) (ε : SelRel Ω Ω') : OpenGame Ω Ω' X S Y R :=
  ⟨ε, G.lens⟩

/-- **Pulling back and pushing forward** (Section 6, modified Prisoner's Dilemma). The game
reparametrised along `r` with the relation `ε` has equilibria `E`. The original game with the
relation `ε` pushed forward along `r` has exactly the image of `E` under `r.get`. The two games
are equivalent but not the same, because `r.get` need not be injective. -/
theorem equilibria_withSel_map (G : OpenGame Ω Ω' X S Y R) {Q Q' : Type u} (r : Lens Q Q' Ω Ω')
    (ε : SelRel Q Q') (h : X) (k : Y → R) :
    (G.withSel (SelRel.map r ε)).equilibria h k = r.get '' (G.reparam r ε).equilibria h k := by
  ext ω
  simp only [equilibria, reparam, SelRel.map, Set.mem_ofPred_eq,
    Set.mem_image, ParaLens.reparam]
  constructor
  · rintro ⟨q, hq, hmem⟩
    exact ⟨q, hmem, hq⟩
  · rintro ⟨q, hmem, hq⟩
    exact ⟨q, hq, hmem⟩

end OpenGame

/-- **A decision** (Section 6): a player observes `x : X`, chooses `y : Y`, and receives a real
payoff. The parameters are the strategies `X → Y`. The play function applies the strategy. The
utility is the payoff received, the projection. The selection relation is `argmax`. -/
def decision (X Y : Type) : OpenGame (X → Y) ℝ X Unit Y ℝ :=
  ⟨SelRel.argmax, ⟨fun f x ↦ f x, fun _ _ r ↦ (r, ())⟩⟩

/-- **The equilibria of a decision** are the strategies that maximise the payoff: `f` is an
equilibrium after history `h` in the context `k` exactly when `k (f h) ≥ k (f' h)` for every
strategy `f'`. -/
theorem decision_equilibria {X Y : Type} (h : X) (k : Y → ℝ) (f : X → Y) :
    f ∈ (decision X Y).equilibria h k ↔ ∀ f' : X → Y, k (f' h) ≤ k (f h) := by
  exact Iff.rfl

end LeanInterp.CategoricalCybernetics
