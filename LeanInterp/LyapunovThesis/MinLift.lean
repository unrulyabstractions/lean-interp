import LeanInterp.LyapunovThesis.Conservativeness

/-!
# The min-lift

Mattenet, Chapter 9, Theorem 9.0.2 (second bullet), Corollary 9.1.7 and Example 9.3.1.

The **min-lift** of a graph `H` has one node for every nonempty set `S` of nodes of `H`. There
is an edge `S₁ —i→ S₂` when every `v ∈ S₁` has an edge `v —i→ w` with `w ∈ S₂`. Its idea: a node
`S` stands for the function `min_{v ∈ S} V v`, and the edges are exactly those that must hold for
such minima. If the template is closed under minimum, a solution of `H` extends to the min-lift.

The thesis writes the powerset of the nodes, which includes the empty set. We use nonempty sets.
With the empty set as a node the statement is false (`minLiftPowerset_not_extremal`).

Main declarations: `LGraph.minLift`, `GHom.singleton`, `GHom.minLift`,
`Solvable.minLift`, `ghom_minLift_iff_conservativeLE`.
-/

namespace LyapunovThesis

variable {L : Type} {N M : Type}

/-- The **min-lift** of a graph (Chapter 9, after Corollary 9.1.7; Debauche, Jungers and
Philippe 2022, Definition 9): nodes are the nonempty sets of nodes. -/
def LGraph.minLift (H : LGraph L M) : LGraph L {S : Set M // S.Nonempty} where
  edge S₁ i S₂ := ∀ v ∈ S₁.val, ∃ w ∈ S₂.val, H.edge v i w

/-- **The inclusion morphism** `H → Lmin H`, `v ↦ {v}` (Chapter 9, proof of Corollary 9.1.7). -/
def GHom.singleton (H : LGraph L M) : GHom H H.minLift where
  toFun v := ⟨{v}, Set.singleton_nonempty v⟩
  map_edge v i w h := by
    rintro u (rfl : u = v)
    exact ⟨w, rfl, h⟩

/-- **Functoriality of the min-lift on morphisms** (Chapter 9, proof of Corollary 9.1.7): a graph
morphism `φ` sends a set `S` to its image. -/
def GHom.minLift {G : LGraph L N} {H : LGraph L M} (φ : GHom G H) :
    GHom G.minLift H.minLift where
  toFun S := ⟨φ.toFun '' S.val, S.property.image _⟩
  map_edge S₁ i S₂ h := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hvw⟩ := h v hv
    exact ⟨φ.toFun w, ⟨w, hw, rfl⟩, φ.map_edge v i w hvw⟩

/-- A template is **closed under minimum** when the pointwise minimum of two members is a
member. -/
def MinClosed {X : Type} (T : Set (X → ℝ)) : Prop :=
  ∀ V ∈ T, ∀ W ∈ T, (fun x => min (V x) (W x)) ∈ T

/-- The class of problems whose template is closed under minimum. -/
def minClosedProblems : Set (Problem L) := {p | MinClosed p.cand}

/-- A min-closed template contains the pointwise minimum of any finite nonempty family. -/
theorem MinClosed.finset_inf' {X ι : Type} {T : Set (X → ℝ)} (hT : MinClosed T)
    (V : ι → X → ℝ) (hV : ∀ i, V i ∈ T) (s : Finset ι) (hs : s.Nonempty) :
    (fun x => s.inf' hs fun i => V i x) ∈ T := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hV a
  | cons a s ha hs ih =>
    have := hT _ (hV a) _ ih
    convert this using 2 with x
    simp [Finset.inf'_insert hs]

/-- The minimum of `V v x` over the members `v` of a nonempty set `S` of a finite type. -/
noncomputable def minOn [Finite M] {X : Type} (S : Set M) (hS : S.Nonempty) (V : M → X → ℝ)
    (x : X) : ℝ :=
  S.toFinite.toFinset.inf' (by simpa using hS) fun v => V v x

/-- The minimum over `S` is at most the value at any member of `S`. -/
theorem minOn_le [Finite M] {X : Type} {S : Set M} (hS : S.Nonempty) (V : M → X → ℝ) (x : X)
    {v : M} (hv : v ∈ S) : minOn S hS V x ≤ V v x :=
  Finset.inf'_le _ (by simpa using hv)

/-- The minimum over `S` is attained at some member of `S`. -/
theorem exists_minOn_eq [Finite M] {X : Type} {S : Set M} (hS : S.Nonempty) (V : M → X → ℝ)
    (x : X) : ∃ v ∈ S, minOn S hS V x = V v x := by
  obtain ⟨v, hv, h⟩ := Finset.exists_mem_eq_inf' (by simpa using hS : S.toFinite.toFinset.Nonempty)
    fun v => V v x
  exact ⟨v, by simpa using hv, h⟩

/-- A min-closed template contains the minimum over any nonempty set of its members. -/
theorem minOn_mem [Finite M] {X : Type} {T : Set (X → ℝ)} (hT : MinClosed T) {S : Set M}
    (hS : S.Nonempty) (V : M → X → ℝ) (hV : ∀ v, V v ∈ T) : minOn S hS V ∈ T :=
  hT.finset_inf' V hV _ _

/-- **A solution of `H` extends to the min-lift** when the template is closed under minimum and
`H` has finitely many nodes (Chapter 9, Example 9.2.7 and Example 9.3.1): the node `S` receives
the function `min_{v ∈ S} V v`. -/
theorem Solvable.minLift [Finite M] {H : LGraph L M} {p : Problem L}
    (hp : MinClosed p.cand) (h : Solvable H p) : Solvable H.minLift p := by
  obtain ⟨φ⟩ := h
  refine ⟨⟨fun S => ⟨minOn S.val S.property fun v => (φ.toFun v).val,
    minOn_mem hp _ _ fun v => (φ.toFun v).property⟩, ?_⟩⟩
  intro S₁ i S₂ hedge x
  obtain ⟨v, hv, hmin⟩ := exists_minOn_eq S₁.property (fun v => (φ.toFun v).val) x
  obtain ⟨w, hw, hvw⟩ := hedge v hv
  exact (minOn_le S₂.property _ _ hw).trans ((φ.map_edge v i w hvw x).trans hmin.ge)

/-- The minimum over a singleton is the value at its member. -/
theorem minOn_singleton [Finite M] {X : Type} (a : M) (V : M → X → ℝ) (x : X) :
    minOn {a} (Set.singleton_nonempty a) V x = V a x := by
  obtain ⟨v, hv, h⟩ := exists_minOn_eq (Set.singleton_nonempty a) V x
  rw [h, show v = a from hv]

/-- The minimum of two `minOn` functions is the `minOn` of the union. -/
theorem min_minOn [Finite M] {X : Type} {S T : Set M} (hS : S.Nonempty) (hT : T.Nonempty)
    (V : M → X → ℝ) (x : X) :
    min (minOn S hS V x) (minOn T hT V x) = minOn (S ∪ T) (hS.mono Set.subset_union_left) V x := by
  apply le_antisymm
  · obtain ⟨v, hv, h⟩ := exists_minOn_eq (hS.mono Set.subset_union_left : (S ∪ T).Nonempty) V x
    rw [h]
    rcases hv with hv | hv
    · exact (min_le_left _ _).trans (minOn_le hS V x hv)
    · exact (min_le_right _ _).trans (minOn_le hT V x hv)
  · refine le_min ?_ ?_
    · obtain ⟨v, hv, h⟩ := exists_minOn_eq hS V x
      rw [h]; exact minOn_le _ V x (Or.inl hv)
    · obtain ⟨v, hv, h⟩ := exists_minOn_eq hT V x
      rw [h]; exact minOn_le _ V x (Or.inr hv)

section Free

variable [Finite M]

/-- The **free min-closed problem** of a graph `H`: the dynamics of `freeProblem H`, with the
template of all minima of coordinate functions over nonempty sets of coordinates. -/
noncomputable def freeMinProblem (H : LGraph L M) : Problem L where
  X := M → ℝ
  dyn := (freeProblem H).dyn
  cand := {V | ∃ (S : Set M) (hS : S.Nonempty), V = minOn S hS fun a x => x a}

/-- The template of `freeMinProblem` is closed under minimum. -/
theorem freeMinProblem_minClosed (H : LGraph L M) : freeMinProblem H ∈ minClosedProblems := by
  rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  exact ⟨S ∪ T, hS.mono Set.subset_union_left, funext fun x => min_minOn hS hT _ x⟩

/-- `H` solves its free min-closed problem. -/
theorem solvable_freeMinProblem (H : LGraph L M) : Solvable H (freeMinProblem H) := by
  refine ⟨⟨fun a => ⟨fun x => x a, {a}, Set.singleton_nonempty a, funext fun x => ?_⟩, ?_⟩⟩
  · exact (minOn_singleton a (fun a x => x a) x).symm
  · intro a i b h x
    exact freeProblem_dyn_le h x

/-- **Theorem 9.0.2, second bullet, for the class of problems with a min-closed template.** A graph
`G` maps to the min-lift of a finite graph `H` exactly when every min-closed problem solved by `H`
is solved by `G`. The thesis states this for linear systems with finite templates closed under
minimum (Debauche, Jungers and Philippe 2022; Debauche 2024, Theorem 8.5). Here the systems are
arbitrary, and the template of the free problem is finite. -/
theorem ghom_minLift_iff_conservativeLE (G : LGraph L N) (H : LGraph L M) :
    Nonempty (GHom G H.minLift) ↔ ConservativeLE minClosedProblems H G := by
  constructor
  · rintro ⟨φ⟩ p hp hH
    exact Solvable.of_ghom φ (hH.minLift hp)
  · intro hle
    obtain ⟨ψ⟩ := hle _ (freeMinProblem_minClosed H) (solvable_freeMinProblem H)
    choose S hS hψ using fun g => (ψ.toFun g).property
    refine ⟨⟨fun g => ⟨S g, hS g⟩, fun g i g' hgg' v hv => ?_⟩⟩
    by_contra hnot
    push Not at hnot
    have hx := ψ.map_edge g i g' hgg' (testVector v)
    rw [hψ g, hψ g'] at hx
    have hle1 : minOn (S g) (hS g) (fun a x => x a) (testVector v) ≤ -1 := by
      refine (minOn_le (hS g) _ _ hv).trans ?_
      simp [testVector]
    obtain ⟨w, hw, hmin⟩ := exists_minOn_eq (hS g') (fun a x => x a)
      ((freeProblem H).dyn i (testVector v))
    have hnn := freeProblem_dyn_testVector_nonneg H (a := v) (b := w) (i := i) (hnot w hw)
    change minOn (S g') (hS g') (fun a x => x a) ((freeProblem H).dyn i (testVector v)) ≤
      minOn (S g) (hS g) (fun a x => x a) (testVector v) at hx
    linarith

end Free

/-! ### The powerset reading of the min-lift fails -/

/-- The min-lift on the full powerset, as the thesis writes it: the empty set is a node too. -/
def LGraph.minLiftPowerset (H : LGraph L M) : LGraph L (Set M) where
  edge S₁ i S₂ := ∀ v ∈ S₁, ∃ w ∈ S₂, H.edge v i w

/-- The one-node graph with a loop. -/
def loopGraph : LGraph Unit Unit where
  edge _ _ _ := True

/-- The one-node graph with no edge. -/
def bareGraph : LGraph Unit Unit where
  edge _ _ _ := False

/-- The problem on `ℝ` with dynamics `x ↦ 2x` and the template `{|x|}`. It is linear, has a
finite template, and the template is closed under minimum. -/
def doublingProblem : Problem Unit where
  X := ℝ
  dyn _ x := 2 * x
  cand := {fun x => |x|}

theorem doublingProblem_minClosed : doublingProblem ∈ minClosedProblems := by
  rintro V (rfl : V = _) W (rfl : W = _)
  ext x
  exact min_self _

theorem bareGraph_solvable : Solvable bareGraph doublingProblem :=
  ⟨⟨fun _ => ⟨fun x => |x|, rfl⟩, fun _ _ _ h => h.elim⟩⟩

theorem loopGraph_not_solvable : ¬ Solvable loopGraph doublingProblem := by
  rintro ⟨φ⟩
  have h := φ.map_edge () () () trivial (1 : ℝ)
  have hφ : (φ.toFun ()).val = fun x : ℝ => |x| := (φ.toFun ()).property
  change (φ.toFun ()).val (2 * (1 : ℝ)) ≤ (φ.toFun ()).val (1 : ℝ) at h
  rw [hφ] at h
  change |(2 * 1 : ℝ)| ≤ |(1 : ℝ)| at h
  norm_num at h

/-- **The powerset reading of the min-lift is not an extremal lift** (counterexample to the
thesis's Corollary 9.1.7 read literally, with the empty set a node). The loop graph maps to the
powerset min-lift of the bare graph, by sending its node to the empty set. If the min-lift were
extremal for the min-closed class, the bare graph would be no more conservative than the loop
graph. But the bare graph solves the linear problem `x ↦ 2x` with template `{|x|}`, and the loop
graph does not. The nonempty min-lift `LGraph.minLift` avoids this. -/
theorem minLiftPowerset_not_extremal :
    Nonempty (GHom loopGraph bareGraph.minLiftPowerset) ∧
      ¬ ConservativeLE minClosedProblems bareGraph loopGraph := by
  refine ⟨⟨⟨fun _ => ∅, fun _ _ _ _ v hv => hv.elim⟩⟩, fun h => ?_⟩
  exact loopGraph_not_solvable (h _ doublingProblem_minClosed bareGraph_solvable)

end LyapunovThesis
