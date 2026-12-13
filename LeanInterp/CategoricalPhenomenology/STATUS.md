# Status: Prentner, "Categorical AI phenomenology: A first-person approach"

This folder formalizes R. Prentner, *Categorical AI phenomenology: A first-person approach*
(arXiv 2608.20420v1, August 2026; Journal of Artificial Intelligence and Consciousness,
doi 10.1142/S2705078526500013). The paper models first-person structure by Q-networks, kernels
`Q : X × X → R` on a set of potential experiential states, and derives categories from them. We
formalize the finite combinatorics of deterministic kernels (Section 2.2, Table 1), the categorical
statements (Eqs. 2.3, 2.4, Fig. 2, Fig. 11), and the toy model's similarity graphs, inclusion
category of cliques, threshold functors, colimits, components, nerve and motif table (Section 3.2,
Table 2, Appendix A). The phenomenological readings are heuristic in the paper itself (its
footnote 9) and are listed below as not formalized.

Every file builds with no placeholder proofs, no added axioms and no warnings. All names are in
the namespace `LeanInterp.CategoricalPhenomenology`.

Status words: **defined**, **proved** (a complete Lean proof), **finding** (a Lean proof that a
printed statement is wrong or needs a correction, on an instance meeting the paper's hypotheses),
**open** (a named `Prop`, not proved), **not formalized** (heuristic or data-specific). Findings 6
and 8 depend on how a sentence is read; each reading has its own Lean proof.

## How to read this formalization

* `QNetwork.lean`: Q-networks, deterministic kernels as `0/1` matrices, the four two-state
  kernels, the monoid of kernels, action-indexed kernels.
* `Invertible.lean`: invertible kernels are the permutations; the three-state example.
* `CycleTable.lean`: Table 1, every cell, its rows and its caption.
* `WeightedComposition.lean`: Eqs. 2.3 and 2.4, and the two composition rules of Fig. 2.
* `Similarity.lean`: Eq. 3.1, the similarity graph `G_sim(τ)` and its number of components `β₀`.
* `CliqueCategory.lean`: the inclusion category, `F_inc` and `F_res` of Eq. 3.2, colimits and
  filteredness.
* `Components.lean`: the inclusion category has `β₀` components; relabeling invariance.
* `Nerve.lean`: Appendix A, the nerve of the inclusion category against the clique complex.
* `Examples.lean`: three vectors in the plane that witness the findings of Section 3.2.
* `TotalCategory.lean`: the total category of all thresholds, and the readings of "filtered
  category" and "the colimit".
* `Table2.lean`: Table 2 against its printed lists of maximal cliques.
* `StringDiagram.lean`: Fig. 11, the parallel form of a sequential composite.

## Items

| Paper | Lean name | File | Status |
|---|---|---|---|
| Eq. 2.1: a Q-network, a kernel `Q : X × X → R` | `QNetwork`, `QNetwork.ofKernel` | `QNetwork.lean` | defined; `Q i j` weighs the step from `x_j` to `x_i`, the convention of the printed matrices and figures |
| Section 2.2: deterministic kernels as `0/1` matrices | `kernelMatrix`, `boolMatrix`, `ColumnDeterministic`, `RowDeterministic`, `boolMatrix_columnDeterministic`, `rowDeterministic_iff_transpose` | `QNetwork.lean` | defined |
| Section 2.2: "there are `n^n` (deterministic) kernels" | `deterministicEquiv`, `successor`, `successor_spec`, `card_columnDeterministic` | `QNetwork.lean` | proved |
| Eq. 2.2 and the four kernels `{id, 0, not, 1}` with their printed matrices | `idKernel`, `zeroKernel`, `notKernel`, `oneKernel`, `printed_twoState_matrices`, `twoState_kernels`, `card_twoState_kernels` | `QNetwork.lean` | proved |
| Section 2.2, condition (i): "each row contains exactly one 1" | `zeroKernel_not_rowDeterministic`, `oneKernel_not_rowDeterministic`, `printed_constant_columnDeterministic` | `QNetwork.lean` | finding 1 |
| Section 2.2: the monoid of the four kernels acting on states | `kernelMatrix_id`, `kernelMatrix_comp`, `kernelMatrixHom`, `not_comp_zero`, `zero_comp_not`, `not_comp_not`, `twoState_noncomm` | `QNetwork.lean` | proved; the monoid is not commutative |
| Section 2.2: action-indexed families of kernels | `actionHom`, `actionHom_pair`, `actionHom_order_matters` | `QNetwork.lean` | defined; word order matters |
| Section 2.2: "exactly `n!` are invertible, corresponding to the permutations" | `det_kernelMatrix_eq_zero`, `isUnit_kernelMatrix_iff`, `bijectiveEquivPerm`, `card_bijective`, `twoState_invertibility` | `Invertible.lean` | proved over any nontrivial commutative ring |
| Section 2.2: the three-state example `Q₀₁ = Q₁₀ = Q₂₂ = 1`, "one loop and one singleton" | `swap01`, `swap01_cycleType`, `swap01_matrix` | `Invertible.lean` | proved |
| Section 2.2: the example written `Q = not ⊗ 1` | `swap01_eq_blockSum`, `kronecker_not_card` | `Invertible.lean` | finding 2 |
| Table 1: every cell, `n = 3, 4, 5`, and the totals `3!`, `4!`, `5!` | `cycleTypeCount`, `table1_n3`, `table1_n4`, `table1_n5`, `table1_formulas` | `CycleTable.lean` | proved |
| Table 1: the listed cycle types are all of them; the rows | `card_filter_cycleType_eq_sum`, `types4`, `types5`, `types4_complete`, `types5_complete`, `longestCycle`, `table1_rows_n4`, `table1_rows_n5` | `CycleTable.lean` | proved: row `k` counts the permutations whose longest cycle is `k` |
| Table 1 caption: "with at least one cycle of size `k`" | `caption_reading_n5`, `exists_fixed_iff_sum_lt` | `CycleTable.lean` | finding 3 |
| Def. 2.1: category | Mathlib's `CategoryTheory.Category` | | used as is |
| Eq. 2.3 and 2.4: a functor carries `A → B` to `F A → F B` | `functor_preserves_hom`, `functor_not_reflects_hom` | `WeightedComposition.lean` | proved; the converse fails |
| Fig. 2: composite weight is the sum (`3`) or the maximum (`2`) | `MaxWeight`, `MaxWeight.of`, `MaxWeight.of_mul_of`, `weightFunctor`, `weightFunctor_comp`, `Fig2`, `Fig2Arrow`, `fig2Weight`, `fig2Path`, `fig2_sum`, `fig2_max` | `WeightedComposition.lean` | proved: a composition rule is a monoid of weights, and weights extend to a functor from the free path category; arrows as drawn, `A → B → C` (gap 5) |
| Fig. 3: colimit | Mathlib's `HasColimit`; used in `hasColimit_id_iff_exists_top` | `CliqueCategory.lean` | used as is |
| Eq. 3.1: cosine similarity, values in `[-1, 1]` | `cosineSim`, `cosineSim_comm`, `cosineSim_mem_Icc`, `cosineSim_self` | `Similarity.lean` | proved |
| Section 3.2.2 (1): the similarity graph `G_sim(τ)` | `simGraph`, `simGraph_adj`, `simGraph_anti`, `simGraph_eq_top`, `simGraph_eq_bot` | `Similarity.lean` | proved: lowering `τ` adds edges; complete at `τ ≤ -1`, empty at `τ > 1` |
| Section 3.2.2 (2): the temporal adjacency graph | | | not formalized: data of the toy run, no claim about it |
| Section 3.2.3: cliques, the clique complex, the inclusion category | `Clique`, `Clique.verts`, `Clique.le_iff`, `Clique.adj_of_mem`, `Clique.singleton`, `Clique.pair`, `Clique.map`, `isClique_of_subset` | `CliqueCategory.lean` | defined; faces of cliques are cliques |
| Section 3.2.3: "Parameterized by the similarity threshold, this yields a filtered category" | `inclusionFunctor_id`, `inclusionFunctor_comp` (a filtration); `isFiltered_iff_eq_top`, `pathGraph_not_filtered` (one category per threshold); `ThresholdClique`, `ThresholdClique.whole`, `ThresholdClique.isTerminalWhole`, `ThresholdClique.isFiltered`, `plane_total_filtered` (the total category) | `CliqueCategory.lean`, `Examples.lean`, `TotalCategory.lean` | finding 6, depends on the reading |
| Section 3.2.3: `β₀` counts connected components; "as the threshold decreases, `β₀` declines" | `betti0`, `betti0_anti`, `betti0_simGraph_antitone`, `betti0_simGraph_eq_one` | `Similarity.lean` | proved: `β₀` never rises as `τ` falls, and is `1` at `τ ≤ -1` |
| Section 3.2.3: `β₀` read on the inclusion category | `Clique.component`, `Clique.component_eq_of_mem`, `Clique.component_eq_of_le`, `Clique.component_eq_of_zigzag`, `Clique.zigzag_singleton_of_adj`, `Clique.zigzag_singleton_of_reachable`, `Clique.zigzag_singleton_of_mem`, `Clique.zigzag_iff_component_eq`, `componentsEquiv`, `card_components_eq_betti0`, `isConnected_iff_connected` | `Components.lean` | proved: the inclusion category has exactly `β₀` connected components, and is connected exactly when `β₀ = 1` |
| Section 3.2.3, robustness check (i): invariance under relabeling | `simGraph_comp_equiv`, `betti0_simGraph_relabel`, `Clique.relabel` | `Similarity.lean`, `Components.lean` | proved: `β₀` is invariant, and the inclusion category is isomorphic |
| Section 3.2.3: the rise and fall of `β₁`, Fig. 9, robustness checks (ii) and (iii), `β₂` and `β₃` | | | not formalized: properties of the synthetic run; homology beyond `β₀` is not formalized |
| Eq. 3.2: `F_inc : C_high ↪ C_low` | `inclusionFunctor`, `inclusionFunctor_obj_verts`, `inclusionFunctor_obj_injective`, the `Full` and `Faithful` instances | `CliqueCategory.lean` | proved |
| Eq. 3.2: `F_res : C_low → C_high`, "restricting to the subcategory" | `no_restriction_functor`, `plane_no_restriction_functor` | `CliqueCategory.lean`, `Examples.lean` | finding 7 |
| Fig. 10: maximal cliques under the inclusion functor | `isMax_singleton`, `not_isMax_singleton`, `plane_maximal_not_preserved` | `CliqueCategory.lean`, `Examples.lean` | proved: `F_inc` need not keep a clique maximal |
| Section 3.2.4 and Fig. 9: the colimit, marked by `β₀` reaching `1` | `exists_top_iff_eq_top`, `hasColimit_id_iff_exists_top`, `hasColimit_id_iff_eq_top`, `pathGraph_connected`, `pathGraph_betti0`, `pathGraph_ne_top`, `pathGraph_no_colimit` (inside the category at one threshold); `ThresholdClique.hasColimit_id`, `ThresholdClique.threshold_eq_neg_one_of_forall_le`, `ThresholdClique.colimit_threshold`, `plane_total_colimit` (the total category); `isConnected_iff_connected`, `pathGraph_inclusion_connected` (outside the category) | `CliqueCategory.lean`, `Examples.lean`, `TotalCategory.lean`, `Components.lean` | finding 8, depends on the reading |
| Section 3.2 witnesses: three vectors in the plane | `planeStates`, `norm_planeStates_one`, `norm_planeStates_zero_two`, `cosineSim_planeStates_01`, `cosineSim_planeStates_12`, `cosineSim_planeStates_02`, `planeGraph`, `planeGraph_half_adj01`, `planeGraph_adj12`, `planeGraph_not_adj02`, `planeGraph_seventenths_not_adj01`, `planeGraph_le`, `planeGraph_seventenths_isolated` | `Examples.lean` | proved |
| Table 2: counts and average sizes of maximal cliques | `cliques098`, `cliques084`, `cliques074`, `totalSize`, `table2_counts`, `table2_averages` | `Table2.lean` | proved: `11`, `32`, `32` and `2.27`, `3.00`, `3.97` match the printed lists |
| Table 2: the printed lists are consistent with a filtration | `IsListAntichain`, `table2_antichains`, `table2_nested` | `Table2.lean` | proved |
| Table 2: column "# Triangles" | `countSizeThree`, `table2_triangle_column`, `choose_card_le_card_triangles`, `triangles098_ge_five`, `triangles084_ge_twenty`, `edges098`, `graph098`, `graph098_hypotheses`, `graph098_triangles`, `graph084Six`, `graph084Six_triangles` | `Table2.lean` | finding 4 |
| Appendix A (2): the clique complex replaces each `k`-clique by a `(k-1)`-simplex | `cliqueFaces` | `Nerve.lean` | defined |
| Appendix A (3): the filtration `K₀ ⊂ K₁ ⊂ …` | `simGraph_anti`, `inclusionFunctor_comp` | `Similarity.lean`, `CliqueCategory.lean` | proved |
| Appendix A: "the nerve of the inclusion-category is (isomorphic to) the clique complex" | `nerve_vertices_eq`, `singleton_injective`, `card_vertices_lt_card_cliques`, `nerve_vertices_gt`, `nerve_vertices_single_edge`, `cliqueChains`, `single_edge_faces_chains` | `Nerve.lean` | finding 5 |
| Appendix A: the nerve and the clique complex have the same Euler characteristic | `eulerClique`, `eulerNerve`, `EulerCharacteristicSubdivision`, `triangle_euler`, `single_edge_faces_chains` | `Nerve.lean` | open; holds for an edge and a filled triangle |
| Fig. 11: `g ∘ f = m ∘ (f ⊗ gᵀ ⊗ 1) ∘ p` | `capMatrix`, `cupMatrix`, `capOnRight`, `parallelForm`, `cup_mul_apply`, `mul_capOnRight_apply`, `parallelForm_eq` | `StringDiagram.lean` | proved in finite matrices over a commutative semiring; see gap 3 |
| Section 4.3: process unity ("cannot be written in an equivalent but disconnected way") | | | not formalized: the paper does not define "disconnected" |
| Sections 4.1, 4.2 and 5: reflection as a 2-category, `n`-selves, retention and protention as indexed functors, Fig. 12 | | | not formalized: heuristic proposals with no mathematical statement |
| Figs. 1, 4 to 8: the hierarchy diagram, the synthetic data, the embedding and the Hasse diagrams | | | not formalized: illustrations and data of one run |

## Errors and gaps in the paper

Each finding was checked against the paper's own definitions and standing assumptions.

1. **Rows and columns are swapped in condition (i)** (Section 2.2). The text says "each row
   contains exactly one 1". The printed matrices of `0` and `1`, `[[1,1],[0,0]]` and `[[0,0],[1,1]]`,
   have rows with two `1`s and with none (`zeroKernel_not_rowDeterministic`,
   `oneKernel_not_rowDeterministic`). The figures and these matrices use columns: `Q i j` weighs the
   step from `x_j` to `x_i`, and each column has exactly one `1`
   (`printed_constant_columnDeterministic`). Condition (ii) then follows from (i). A misprint.
2. **`not ⊗ 1` is not the three-state example** (Section 2.2). The Kronecker product of the
   `2 × 2` matrix of `not` with a `1 × 1` matrix is `2 × 2`, and with the `2 × 2` kernel the paper
   calls `1` it is `4 × 4` (`kronecker_not_card`). The example is the block sum `not ⊕ 1`
   (`swap01_eq_blockSum`). The symbol `1` also names two different things: the constant kernel and
   the identity on one state. A notational error.
3. **The caption of Table 1 misnames the rows.** Every number of the table is right
   (`table1_n3`, `table1_n4`, `table1_n5`). The rows group the permutations by their longest cycle
   (`table1_rows_n4`, `table1_rows_n5`). Under the caption's reading, "at least one cycle of size
   `k`", the rows would differ: on five states `45` permutations have a `2`-cycle (row: `25`) and
   `76` have a fixed point (row: `1`) (`caption_reading_n5`). Since `76 + 45 > 120`, these rows
   would overlap and could not sum to `5!`.
4. **Table 2's "# Triangles" counts maximal cliques of size 3, not triangles.** The printed `1`,
   `16`, `9` are the numbers of listed maximal cliques of size `3` (`table2_triangle_column`). The
   graphs have more triangles: at `0.98` the listed cliques `{17, 6, 32}` and `{17, 6, 1, 31}` give
   at least `5` (`triangles098_ge_five`; met by `graph098`, the graph of exactly the printed
   edges), and at `0.84` the listed `6`-clique alone gives `20` (`triangles084_ge_twenty`). A
   mislabeled column. The other columns match the printed lists.
5. **The nerve of the inclusion category is not the clique complex** (Appendix A, also
   Section 3.2.3). The nerve has one vertex per nonempty clique, the clique complex one per graph
   vertex. With one edge the nerve has more vertices (`nerve_vertices_gt`): for a single edge, `3`
   vertices and `5` simplices against `2` and `3` (`nerve_vertices_single_edge`,
   `single_edge_faces_chains`). The nerve is the barycentric subdivision of the clique complex. The
   two are homeomorphic, so the Betti numbers agree and the computed results stand. We prove this
   for `β₀` (`card_components_eq_betti0`); the Euler characteristic is open below.
6. **"Filtered category" depends on the reading** (Section 3.2.3). The sentence is "parameterized
   by the similarity threshold, this yields a filtered category", with `τ ∈ [-1, 1]`.
   * Read as one category per threshold, in the sense of the nLab page the paper cites, the
     inclusion category is filtered exactly when the graph is complete (`isFiltered_iff_eq_top`).
     At `τ = 1/2` in our example it is not (`pathGraph_not_filtered`).
   * Read as the total category, with pairs `(τ, clique)` as objects, it is filtered for every
     embedding (`ThresholdClique.isFiltered`). The clique of all states at `τ = -1` lies above
     every object, so the property holds whatever the data and says nothing about them.
   * The family of categories is a filtration: a functor from thresholds to categories, with
     `F_inc` as its maps (`inclusionFunctor_id`, `inclusionFunctor_comp`).

   So the sentence is true under the total reading and false under the per-threshold one. The
   paper does not say which it means.
7. **`F_res` of Eq. 3.2 is not defined, and no restriction functor exists.** The paper describes
   `F_res : C_low → C_high` as "the functor obtained by restricting to the subcategory". Restricting
   `C_low` to the subcategory `C_high` gives `F_inc` again. A functor in the other direction that
   fixes the cliques of `C_high` does not exist once the lower threshold joins two vertices that the
   higher one keeps apart (`no_restriction_functor`; for the thresholds `7/10` and `1/2` on three
   vectors in the plane, `plane_no_restriction_functor`).
8. **Whether `β₀ = 1` marks the colimit depends on where the colimit is taken** (Section 3.2.4,
   Fig. 9). The paper calls the colimit "the minimal unifying object through which all
   clique-inclusions factor" and locates it where `β₀` falls to `1`, "the moment when all
   inclusions factor through a single connected object".
   * Inside the inclusion category at one threshold, the colimit exists exactly when one clique
     contains all vertices, that is, when the graph is complete (`hasColimit_id_iff_eq_top`). On
     three vectors in the plane at `τ = 1/2` the graph is connected, `β₀ = 1`, and there is no
     colimit (`pathGraph_betti0`, `pathGraph_no_colimit`). The marker fails.
   * Inside the total category, "the colimit of the filtered category" of Fig. 9, the colimit
     always exists and always sits at `τ = -1` (`ThresholdClique.colimit_threshold`;
     `plane_total_colimit`). It does not depend on where `β₀` reaches `1`. The marker fails.
   * Outside the category, in a cocomplete category such as topological spaces, the cliques glue
     to the clique complex at every threshold. It is connected exactly when the inclusion
     category is connected, which is exactly `β₀ = 1` (`isConnected_iff_connected`,
     `pathGraph_inclusion_connected`). The marker is right, read as the moment the colimit becomes
     connected. The step from a connected diagram of simplices to a connected space is standard
     and not formalized.

   So the marker is right under the ambient reading and wrong under both literal ones. Footnote 9
   calls the coincidence of Betti crossings with regime shifts a heuristic, while Section 3.2.4 and
   the caption of Fig. 9 state the marker as fact.

Gaps that are not errors:

1. **Zero embeddings.** Eq. 3.1 divides by `‖φ(sᵢ)‖ ‖φ(sⱼ)‖`, which is `0` for a zero embedding.
   Lean's convention `x / 0 = 0` gives similarity `0`. The results above hold for every embedding.
2. **Maximal cliques under `F_inc`** (Fig. 10). The heatmap counts maximal cliques "under the
   inclusion functor". `F_inc` does not keep cliques maximal (`plane_maximal_not_preserved`), so the
   count must be taken in the target category.
3. **Fig. 11 needs a compact closed category.** The caption names a strict monoidal category. The
   transpose `gᵀ`, the cap `p` and the cup `m` need duals, which a strict monoidal category need not
   have. In finite matrices, which are compact closed, the equation holds (`parallelForm_eq`).
4. **Process unity is not a mathematical definition.** "Cannot be written in an equivalent but
   disconnected way" needs a notion of disconnected diagram, which the paper does not give.
5. **Fig. 2 and its caption disagree.** The caption says "from `A` to `B` via `C`". The figure
   draws `A → B` (`0 → 2`, weight `1`), `B → C` (`2 → 1`, weight `2`) and the composite `A → C`
   (`0 → 1`, weights `3` and `2`), so the path runs from `A` to `C` via `B`. The figure also labels
   the loops at both `A` and `B` `Id₀`, though `B` is state `2`. We follow the figure
   (`fig2Path`). The weights `3` and `2` are the same under either reading.

## Hypotheses added

* States are finite, as in the paper's footnote 5. Matrices use the column convention of the
  printed matrices (finding 1).
* The objects of the inclusion category are the **nonempty** cliques. The paper does not say
  whether the empty clique counts. With it the category gains an initial object; findings 6 to 8
  are unchanged, since the empty clique lies below everything and above nothing.
* The total category of finding 6 takes thresholds in `[-1, 1]`, the range of Section 3.2.2, and
  orders `(τ, s) ≤ (τ', t)` when `τ' ≤ τ` and `s ⊆ t`.
* `β₀` is the number of connected components of the graph. For a clique complex this is its
  zeroth Betti number; we also prove it is the number of components of the inclusion category.
* Cosine similarity of a zero vector is `0` (gap 1).
* Fig. 11 is read in finite matrices over a commutative semiring, a compact closed category.

## Open

* `EulerCharacteristicSubdivision`: for every finite graph, the clique complex and the nerve of
  its inclusion category have the same Euler characteristic. It is a consequence of the classical
  fact that the nerve is the barycentric subdivision. Proved for a single edge and a filled
  triangle (`single_edge_faces_chains`, `triangle_euler`).
* Betti numbers above `β₀`, and the homeomorphism between the nerve and the clique complex, are
  not formalized. Mathlib has no homology of abstract simplicial complexes at our revision.
