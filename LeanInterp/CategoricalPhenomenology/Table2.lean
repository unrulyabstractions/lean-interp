import Mathlib

/-!
# The motif table of the toy model (Prentner, Table 2)

Table 2 lists, at the thresholds `0.98`, `0.84` and `0.74`, the number of maximal cliques, their
average size and a number of triangles. Below the table the paper lists the maximal cliques
themselves (`11`, `32` and `32` of them, each list complete). We enter the lists as printed and
check the table against them.

* The counts `11`, `32`, `32` and the averages `2.27`, `3.00`, `3.97` match the lists.
* Each list is an antichain, and every maximal clique at a higher threshold lies in one at the
  next lower threshold, as the filtration requires.
* The column "# Triangles" (`1`, `16`, `9`) counts the maximal cliques of size `3`. It does not
  count the triangles of the graph. At `0.98` the listed `4`-clique `{17, 6, 1, 31}` alone holds
  four triangles, so the graph has at least `5`. At `0.84` the `6`-clique
  `{1, 32, 6, 17, 31, 20}` holds `20` triangles, more than the `16` printed.

## Main declarations

* `cliques098`, `cliques084`, `cliques074`: the printed maximal cliques.
* `table2_counts`, `table2_averages`, `table2_triangle_column`: the table against the lists.
* `table2_antichains`, `table2_nested`: the lists are consistent with a filtration.
* `choose_card_le_card_triangles`: a clique of size `k` holds `C(k, 3)` triangles.
* `triangles098_ge_five`, `triangles084_ge_twenty`: the graphs have more triangles than printed.
* `graph098_triangles`, `graph084Six_triangles`: graphs that meet these hypotheses.
-/

namespace LeanInterp.CategoricalPhenomenology

/-- The maximal cliques at threshold `0.98`, as printed below Table 2. -/
def cliques098 : List (List ℕ) :=
  [[3, 37], [5, 44], [9, 40], [12, 35], [14, 40], [14, 48], [16, 33], [17, 20], [17, 6, 32],
    [17, 6, 1, 31], [30, 34]]

/-- The maximal cliques at threshold `0.84`, as printed below Table 2. -/
def cliques084 : List (List ℕ) :=
  [[1, 32, 6, 17, 31, 20], [1, 32, 6, 17, 31, 38], [2, 16, 33], [2, 3, 37], [3, 8, 13],
    [3, 8, 37], [4, 24], [4, 44, 5], [5, 43, 44], [7, 41, 46], [8, 15, 9], [8, 15, 13, 39],
    [9, 40, 48, 14], [9, 40, 15], [10, 34, 30, 23], [10, 11], [11, 45, 47], [11, 29],
    [12, 46, 41], [12, 46, 35], [18, 21, 42], [18, 21, 19], [22, 26], [22, 28],
    [23, 49, 34, 30], [25, 43], [25, 27], [26, 48], [27, 39], [28, 34, 30], [29, 36],
    [43, 45, 47]]

/-- The maximal cliques at threshold `0.74`, as printed below Table 2. -/
def cliques074 : List (List ℕ) :=
  [[0, 22, 49], [0, 22, 26], [1, 20, 32, 38, 17, 6, 31], [1, 20, 19, 21], [2, 37, 8, 3],
    [2, 37, 33, 16], [4, 24, 44, 5], [4, 13], [5, 44, 43, 25], [5, 44, 43, 47],
    [6, 32, 7, 17, 20], [7, 41, 12, 46], [10, 11, 29], [10, 23, 49, 34, 30], [10, 23, 29],
    [11, 43, 45, 47], [12, 35, 41, 46], [12, 35, 45], [15, 8, 40, 9], [15, 8, 3, 9, 37],
    [15, 8, 3, 13, 37], [15, 8, 3, 13, 39], [15, 27, 13, 39], [15, 14, 40, 9], [18, 42, 19, 21],
    [22, 28, 49], [23, 28, 49, 34, 30], [25, 27, 36], [25, 27, 13, 39], [25, 29, 36],
    [26, 48, 14], [42, 40, 48, 9, 14]]

/-- The total size of a list of cliques. -/
def totalSize (L : List (List ℕ)) : ℕ := (L.map List.length).sum

/-- The number of cliques of size `3` in a list. -/
def countSizeThree (L : List (List ℕ)) : ℕ := L.countP fun c => c.length = 3

/-- **Table 2, maximal clique counts.** The lists have `11`, `32` and `32` cliques, with total
sizes `25`, `96` and `127`. -/
theorem table2_counts :
    cliques098.length = 11 ∧ cliques084.length = 32 ∧ cliques074.length = 32 ∧
      totalSize cliques098 = 25 ∧ totalSize cliques084 = 96 ∧ totalSize cliques074 = 127 := by
  decide

/-- **Table 2, average clique sizes.** `25/11`, `96/32` and `127/32` round to the printed
`2.27`, `3.00` and `3.97`. -/
theorem table2_averages :
    |(25 / 11 : ℝ) - 2.27| < 0.005 ∧ (96 / 32 : ℝ) = 3 ∧ |(127 / 32 : ℝ) - 3.97| < 0.005 := by
  norm_num [abs_lt]

/-- **Table 2, the column "# Triangles".** The printed `1`, `16` and `9` are the numbers of
maximal cliques of size `3` in the lists. -/
theorem table2_triangle_column :
    countSizeThree cliques098 = 1 ∧ countSizeThree cliques084 = 16 ∧
      countSizeThree cliques074 = 9 := by
  decide

/-- No listed clique is contained in another listed clique of the same threshold. The name
avoids Mathlib's `IsAntichain`, which is stated for sets. -/
def IsListAntichain (L : List (List ℕ)) : Prop :=
  ∀ c ∈ L, ∀ d ∈ L, c ⊆ d → c = d

/-- Whether a list of cliques is an antichain can be decided by checking every pair. -/
instance (L : List (List ℕ)) : Decidable (IsListAntichain L) := by
  unfold IsListAntichain
  infer_instance

/-- Each list is an antichain under inclusion, as lists of maximal cliques must be. -/
theorem table2_antichains :
    IsListAntichain cliques098 ∧ IsListAntichain cliques084 ∧ IsListAntichain cliques074 := by
  decide

/-- **The lists are consistent with the filtration.** Every maximal clique at `0.98` lies in a
maximal clique at `0.84`, and every one at `0.84` lies in one at `0.74`. Lowering the threshold
only adds edges, so this must hold. -/
theorem table2_nested :
    (∀ c ∈ cliques098, ∃ d ∈ cliques084, c ⊆ d) ∧ (∀ c ∈ cliques084, ∃ d ∈ cliques074, c ⊆ d) := by
  decide

open Finset in
/-- **A clique of size `k` holds `C(k, 3)` triangles.** Every three vertices of a clique form a
triangle of the graph. -/
theorem choose_card_le_card_triangles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} (hs : G.IsClique (s : Set V)) :
    s.card.choose 3 ≤ (G.cliqueFinset 3).card := by
  rw [← card_powersetCard]
  refine card_le_card fun t ht => ?_
  obtain ⟨hts, htc⟩ := mem_powersetCard.mp ht
  exact SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hs.subset (coe_subset.mpr hts), htc⟩

/-- **Finding: Table 2 undercounts triangles at `0.98`.** In any graph on the `50` states where
the printed cliques `{17, 6, 32}` and `{17, 6, 1, 31}` are cliques, there are at least `5`
triangles: the first clique and the four triples of the second. The table prints `1`. -/
theorem triangles098_ge_five (G : SimpleGraph (Fin 50)) [DecidableRel G.Adj]
    (h₁ : G.IsClique (({17, 6, 32} : Finset (Fin 50)) : Set (Fin 50)))
    (h₂ : G.IsClique (({17, 6, 1, 31} : Finset (Fin 50)) : Set (Fin 50))) :
    5 ≤ (G.cliqueFinset 3).card := by
  have hsub : insert {17, 6, 32} (Finset.powersetCard 3 {17, 6, 1, 31}) ⊆ G.cliqueFinset 3 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact SimpleGraph.mem_cliqueFinset_iff.mpr ⟨h₁, by decide⟩
    · obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
      exact SimpleGraph.mem_cliqueFinset_iff.mpr ⟨h₂.subset (Finset.coe_subset.mpr hts), htc⟩
  exact le_of_eq_of_le (by decide) (Finset.card_le_card hsub)

/-- **Finding: Table 2 undercounts triangles at `0.84`.** The printed `6`-clique
`{1, 32, 6, 17, 31, 20}` alone holds `C(6, 3) = 20` triangles. The table prints `16`. -/
theorem triangles084_ge_twenty (G : SimpleGraph (Fin 50)) [DecidableRel G.Adj]
    (h : G.IsClique (({1, 32, 6, 17, 31, 20} : Finset (Fin 50)) : Set (Fin 50))) :
    20 ≤ (G.cliqueFinset 3).card :=
  le_of_eq_of_le (by decide) (choose_card_le_card_triangles h)

/-- The edges inside the printed maximal cliques at `0.98`. -/
def edges098 : List (Fin 50 × Fin 50) :=
  [(3, 37), (5, 44), (9, 40), (12, 35), (14, 40), (14, 48), (16, 33), (17, 20), (17, 6),
    (17, 32), (6, 32), (17, 1), (17, 31), (6, 1), (6, 31), (1, 31), (30, 34)]

/-- The graph at `0.98` whose edges are exactly those inside the printed maximal cliques. -/
def graph098 : SimpleGraph (Fin 50) := SimpleGraph.fromRel fun a b => (a, b) ∈ edges098

/-- Adjacency in `graph098` is decidable: look the pair up in the finite edge list. -/
instance : DecidableRel graph098.Adj := fun a b => by
  rw [graph098, SimpleGraph.fromRel_adj]
  infer_instance

/-- The hypotheses of `triangles098_ge_five` hold in `graph098`, the graph with exactly the
printed edges at `0.98`. So that graph has at least `5` triangles. -/
theorem graph098_hypotheses :
    graph098.IsClique (({17, 6, 32} : Finset (Fin 50)) : Set (Fin 50)) ∧
      graph098.IsClique (({17, 6, 1, 31} : Finset (Fin 50)) : Set (Fin 50)) := by
  simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe]
  decide

/-- The graph with exactly the printed edges at `0.98` has at least `5` triangles. -/
theorem graph098_triangles : 5 ≤ (graph098.cliqueFinset 3).card :=
  triangles098_ge_five graph098 graph098_hypotheses.1 graph098_hypotheses.2

/-- The graph on the `50` states whose only edges join the vertices `1, 32, 6, 17, 31, 20` of the
printed `6`-clique at `0.84`. -/
def graph084Six : SimpleGraph (Fin 50) :=
  SimpleGraph.fromRel fun a b => a ∈ ({1, 32, 6, 17, 31, 20} : Finset (Fin 50)) ∧
    b ∈ ({1, 32, 6, 17, 31, 20} : Finset (Fin 50))

/-- Adjacency in `graph084Six` is decidable: check that both ends lie in the six vertices. -/
instance : DecidableRel graph084Six.Adj := fun a b => by
  rw [graph084Six, SimpleGraph.fromRel_adj]
  infer_instance

/-- The hypothesis of `triangles084_ge_twenty` holds in `graph084Six`, which has `20` triangles
or more. -/
theorem graph084Six_triangles : 20 ≤ (graph084Six.cliqueFinset 3).card := by
  refine triangles084_ge_twenty graph084Six ?_
  simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe]
  decide

end LeanInterp.CategoricalPhenomenology
