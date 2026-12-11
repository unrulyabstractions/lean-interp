import LeanInterp.CompositionalRL.GlueOptimal

/-!
# Zig-zag diagrams and learning by parts (Section 3.2, Theorem 25)

Paper: Bakirtzis, Savvas, Topcu, arXiv 2208.13687, equations (23) and following, Theorem 25.

A **zig-zag diagram** is a chain of MDPs and subprocesses
`M₀ ← N₀ → M₁ ← N₁ → M₂ ⋯ Mₙ`. Each `Nᵢ` is the set of states where the `i`-th goal has been
reached. The **composite** `Cₙ` glues the pieces in order: `C₀ = M₀` and `Cᵢ = Cᵢ₋₁ ∪_{Nᵢ₋₁} Mᵢ`.
We build the same colimit from the other end, `C[i,n] = Mᵢ ∪_{Nᵢ} C[i+1,n]`, which is the
truncated composite the paper uses in the proof of Theorem 25.

The diagram is **forward-moving** when each `Nᵢ` is a full subprocess of `Mᵢ`: an agent in `Nᵢ`
cannot step back out into `Mᵢ`.

The paper's question `⟨?⟩` asks when optimal policies of the parts give an optimal policy of the
composite. Theorem 25 says: when the diagram is forward-moving and the optimal value of the
composite is monotonic. The paper's monotonicity condition is not stated in a form that can be
checked. We read it as: the policy of each part is optimal for the part, **with the values that the
continuation gives to the exit states as boundary values**. With this reading the theorem is
`ZigZag.Assembled.solved`. Without it the theorem fails (see `ExamplesZigZag.lean`).

Main declarations:

* `ZigZag`: the diagram, as a chain of spans.
* `ZigZag.composite`, `ZigZag.incl`: the composite MDP and the inclusion of the first piece.
* `ZigZag.IsForwardMoving`: each `Nᵢ` is full in `Mᵢ` and a subprocess of `Mᵢ₊₁`.
* `ZigZag.Assembled`: a value and a policy of the composite assembled from optimal components.
* `ZigZag.Assembled.solved`: **Theorem 25.** An assembled pair of a forward-moving zig-zag is an
  optimal value with a greedy, hence optimal, policy of the composite.
-/

open CategoryTheory

universe u

namespace LeanInterp.CompositionalRL

/-- **A zig-zag diagram** with first piece `M`: a last piece, or a span `M ← N → M'` followed by
a zig-zag with first piece `M'`. -/
inductive ZigZag : CMDP.{u} → Type (u + 1)
  /-- A diagram with a single MDP `Mₙ`. -/
  | last (M : CMDP.{u}) : ZigZag M
  /-- The span `M ← N → M'` followed by the rest of the diagram. -/
  | cons {N M M' : CMDP.{u}} (m₁ : N ⟶ M) (m₂ : N ⟶ M') (rest : ZigZag M') : ZigZag M

namespace ZigZag

/-- The composite MDP together with the inclusion of the first piece. For a single piece the
composite is the piece. For `M ← N → M'` followed by `rest`, it is the glued MDP
`M ∪_N rest.composite`, where `N` maps into the composite of `rest` through `M'`. -/
noncomputable def build : {M : CMDP.{u}} → ZigZag M → (C : CMDP.{u}) × (M ⟶ C)
  | M, .last _ => ⟨M, 𝟙 M⟩
  | _, .cons m₁ m₂ rest =>
      ⟨CMDP.glue m₁ (m₂ ≫ (build rest).2), CMDP.glueInl m₁ (m₂ ≫ (build rest).2)⟩

variable {M : CMDP.{u}}

/-- **The composite MDP** `C[0,n]` of a zig-zag diagram: the colimit of the diagram. -/
noncomputable def composite (z : ZigZag M) : CMDP.{u} := (build z).1

/-- The inclusion of the first piece into the composite. -/
noncomputable def incl (z : ZigZag M) : M ⟶ z.composite := (build z).2

/-- **Forward-moving** (Section 3.2): each `Nᵢ` is a full subprocess of `Mᵢ`, and a subprocess
of `Mᵢ₊₁`. -/
def IsForwardMoving : {M : CMDP.{u}} → ZigZag M → Prop
  | _, .last _ => True
  | _, .cons m₁ m₂ rest => CMDP.IsFull m₁ ∧ CMDP.IsSubprocess m₂ ∧ IsForwardMoving rest

/-- In a forward-moving zig-zag, the inclusion of the first piece into the composite is a
subprocess. -/
theorem IsForwardMoving.incl_isSubprocess :
    ∀ {M : CMDP.{u}} {z : ZigZag M}, z.IsForwardMoving → CMDP.IsSubprocess z.incl
  | _, .last _, _ => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | _, .cons m₁ m₂ rest, hz => by
    obtain ⟨_, h₂, hr⟩ : CMDP.IsFull m₁ ∧ CMDP.IsSubprocess m₂ ∧ rest.IsForwardMoving := hz
    have hi := hr.incl_isSubprocess
    exact CMDP.glueInl_isSubprocess (m₁ := m₁) (m₂ := m₂ ≫ rest.incl)
      ⟨hi.1.comp h₂.1, hi.2.comp h₂.2⟩

/-- **A value and a policy assembled from optimal components.** For a single piece, the pair is
optimal for that piece (`Solved`). For `M ← N → M'` followed by `rest`, the pair is built from

* a pair `(v', σ')` assembled for `rest`;
* a value `w` on `M` that agrees with `v'` on the exit states `N` and is optimal on `M`
  outside `N`, with a policy `σM` greedy for `w` outside `N`.

The value of the composite is `v' ∪ w` glued along `N`. Its policy follows `σ'` on `rest` and
`σM` on `M` outside `N`. This is "following the optimal policy `πᵢ` on each component `Mᵢ`" of
Theorem 25, with the exit values of each component taken from the continuation. -/
def Assembled (γ : ℝ) : {M : CMDP.{u}} → (z : ZigZag M) →
    (z.composite.S → ℝ) → (z.composite.S → z.composite.A) → Prop
  | M, .last _, v, σ => M.Solved γ v σ
  | M, .cons m₁ m₂ rest, v, σ =>
      ∃ (v' : rest.composite.S → ℝ) (σ' : rest.composite.S → rest.composite.A)
        (w : M.S → ℝ) (σM : M.S → M.A)
        (h : ∀ l, w (m₁.onState l) = v' ((m₂ ≫ rest.incl).onState l)),
        rest.Assembled γ v' σ' ∧ M.IsOptimalOff γ (Set.range m₁.onState) w ∧
        (∀ s, s ∉ Set.range m₁.onState → M.qVal γ w (σM s) = w s) ∧
        v = CMDP.descV (m₁ := m₁) (m₂ := m₂ ≫ rest.incl) w v' h ∧
        (CMDP.glue m₁ (m₂ ≫ rest.incl)).IsPolicy σ ∧
        (∀ s', σ ((CMDP.glueInr m₁ (m₂ ≫ rest.incl)).onState s')
          = (CMDP.glueInr m₁ (m₂ ≫ rest.incl)).onAction (σ' s')) ∧
        ∀ s, s ∉ Set.range m₁.onState →
          σ ((CMDP.glueInl m₁ (m₂ ≫ rest.incl)).onState s)
            = (CMDP.glueInl m₁ (m₂ ≫ rest.incl)).onAction (σM s)

/-- **Theorem 25 (learning by parts).** Let a zig-zag diagram be forward-moving. If a value and a
policy of the composite are assembled from components that are optimal in the sense above, then
the value is optimal for the composite and the policy is greedy for it. So following the optimal
policy of each component gives an optimal policy of the composite.

The proof is the paper's reverse induction. For the last piece there is nothing to show. For
`M ← N → M'` followed by `rest`, the composite of `rest` is a full subprocess of the composite
of the whole diagram (`CMDP.glueInr_isFull`), so its optimal value does not change. Then
`CMDP.glue_solved` extends optimality over `M`. -/
theorem Assembled.solved {γ : ℝ} :
    ∀ {M : CMDP.{u}} {z : ZigZag M}, z.IsForwardMoving → ∀ {v σ}, z.Assembled γ v σ →
      z.composite.Solved γ v σ
  | _, .last _, _, _, _, h => h
  | M, .cons m₁ m₂ rest, hz, v, σ, h => by
    obtain ⟨h₁, h₂, hr⟩ : CMDP.IsFull m₁ ∧ CMDP.IsSubprocess m₂ ∧ rest.IsForwardMoving := hz
    obtain ⟨v', σ', w, σM, hagree, hrest, hw, hσM, rfl, hpol, hσ'C, hσC⟩ := h
    have hsolved := Assembled.solved hr hrest
    have hi := hr.incl_isSubprocess
    exact CMDP.glue_solved (m₁ := m₁) (m₂ := m₂ ≫ rest.incl) h₁ ⟨hi.1.comp h₂.1, hi.2.comp h₂.2⟩
      hagree hsolved.1 hw hsolved.2.2 hσM hpol hσ'C hσC

end ZigZag

end LeanInterp.CompositionalRL
