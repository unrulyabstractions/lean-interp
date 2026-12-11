# Status: Ghani, approximate game theory (arXiv:2509.20932)

This folder formalizes Neil Ghani, *A Category Theoretic Approach to Compositional Approximation in
Game Theory* (ACT 2024, EPTCS 429, pp. 190 to 202) in Lean 4 with Mathlib. No `sorry`, no new
axiom, no `native_decide`. Names live in `ApproximateGames` (bridges in `Bridges.ApproximateGames*`).
Status words: **proved**, **counterexample**, **sanity check**, **open**.

## Hypotheses we change

* Utilities live in a pseudo-extended metric space (an extended metric space where the paper uses
  one for `T₀ G = G`). The error `ε` is in `[0, ∞]`.
* Closeness `k' ∼ε k` is `∀ x, edist (k' x) (k x) ≤ ε`, which is the paper's `sup`-metric bound.
* The paper's decidable-equality hypotheses (Lemmas 3.2, 3.10, 3.11, 4.6) are dropped. We use
  classical logic to build the perturbed utility function. This is a strengthening.
* Maps of selection functions and of open games always carry short lenses, as in `Sel_s` and the
  restricted `Op`. The paper first defines the maps without shortness and then restricts. The
  unrestricted version is not formalized, but `expanding_back_not_approximable` shows why the
  restriction is needed.
* The Nash tensor of open games is not defined in the paper (it cites Ghani et al. 2018). We use
  the standard definition (`OpenGame.tensor`).
* The paper gives no definition of an `ε`-optimal policy. The bridge defines its own.

## Selection functions

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 2.3, sup metric `d(k', k) ≤ ε` | `Close`, `close_iff_iSup_edist_le`, `Close.trans` | `Basic.lean` | defined, proved |
| Sel(X, V), `T_ε` (Section 3) | `SelFun`, `SelFun.approx` | `Basic.lean` | defined |
| Ex. 2.6, `argmax` | `argmax` | `Basic.lean` | defined |
| Def. 2.4, lenses; Def. 3.3, short lens maps | `ShortLens`, `ShortLens.id`, `ShortLens.comp` | `SelectionMap.lean` | defined |
| Def. 2.7, maps of selection functions (short lenses) | `SelMap`, `SelMap.id`, `SelMap.comp` | `SelectionMap.lean` | defined |
| Def. 2.8, Nash product; `Nash = argmax ⊗ argmax` | `nash`, `nash_argmax_eq` | `Nash.lean` | defined, proved |
| Lemma 3.1, `T_ε argmax ⊆ 2ε-argmax` | `approx_argmax_subset` | `Basic.lean` | proved |
| Lemma 3.2, `ε-argmax ⊆ T_ε argmax` | `epsArgmax_subset_approx_argmax_paper` | `Basic.lean` | proved, no decidable equality |
| Sharper than the paper: `T_ε argmax = 2ε-argmax` on `ℝ` | `approx_argmax_eq_epsArgmax` | `Basic.lean` | proved |
| Lemma 3.4, short lenses preserve closeness | `ShortLens.close_pull` | `SelectionMap.lean` | proved |
| Lemma 3.5, `T_ε` is a functor on `Sel_s` | `SelMap.approx`, `SelMap.approx_id`, `SelMap.approx_comp` | `SelectionMap.lean` | proved |
| Lemma 3.6, `T₀ G = G` | `SelFun.approx_zero` | `Basic.lean` | proved |
| Lemma 3.6, monotone in `ε` | `SelFun.approx_mono`, `SelFun.subset_approx` | `Basic.lean` | proved |
| Lemma 3.6, `T_ε (T_δ G) ⊆ T_{ε+δ} G` | `SelFun.approx_approx_le` | `Basic.lean` | proved |
| Lemma 3.7 | `close_fst`, `close_snd` | `Nash.lean` | proved |
| Lemma 3.8, `T_ε (G ⊗ H) ⊆ T_ε G ⊗ T_ε H` | `approx_nash_subset` | `Nash.lean` | proved |
| Lemma 3.9, `T_ε` is lax monoidal (structure maps) | `laxNash`, `oplaxNash` | `Nash.lean` | proved for the structure maps; coherence (associativity, unit) not formalized |
| Lemma 3.10, perturbing two components at once | `exists_close_of_close` | `Nash.lean` | proved |
| Lemma 3.11, `T_ε G ⊗ T_ε H ⊆ T_ε (G ⊗ H)` | `nash_approx_subset`, `approx_nash_eq` | `Nash.lean` | proved |
| Corollary: `T_ε Nash = 2ε`-Nash on `ℝ` | `approx_nash_argmax_eq`, `epsNash` | `Nash.lean` | proved |
| Shortness is needed for functoriality | `expanding_back_not_approximable` | `SelectionMap.lean` | counterexample (not a paper error) |

Sanity instances: `example_argmax` (three moves, `ε` from `0` to `3/2`), `argmaxHalf_approx` (a
map of selection functions and its approximation), `prisonersDilemma_example` (mutual cooperation
lies in `T_{1/2}` Nash, not in `T_{1/4}` Nash, and equals the product of the approximations).

## Open games

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 4.1 (with Lemma 4.2's predicate form), Def. 4.3 | `OpenGame`, `OpenGame.approx` | `OpenGame.lean` | defined |
| Lemma 3.6 for open games | `OpenGame.approx_mono`, `OpenGame.approx_approx_le` | `OpenGame.lean` | proved |
| Def. 4.4, category `Op` (identity, composition) | `OpenGame.Hom`, `Hom.id`, `Hom.comp` | `OpenGame.lean` | defined |
| Lemma 4.5, `T_ε` is a functor | `OpenGame.Hom.approx`, `Hom.approx_id`, `Hom.approx_comp` | `OpenGame.lean` | proved |
| Nash tensor of open games (cited, not defined) | `OpenGame.tensor` | `OpenGame.lean` | defined |
| Lemma 4.6, `T_ε` lax monoidal, monoidal on decidable moves | `approx_tensor_equil_iff`, `laxTensor` | `OpenGame.lean` | proved for the structure map and the equivalence, no decidability; coherence not formalized |
| Def. 4.7, sequential composition | `OpenGame.seq` | `OpenGame.lean` | defined |
| Lemma 4.8, `T_ε (H ∘ G) ⊆ T_ε H ∘ T_ε G` | `OpenGame.seq_equil_of_approx_seq` | `OpenGame.lean` | proved |
| The reverse of Lemma 4.8 (the paper says "unlikely") | `seq_approx_converse_fails` | `OpenGame.lean` | counterexample |

Sanity instance: `twoMoveGame_example`, a two-player sequential game with `argmax` players (the
second observes the first). The strategy "first plays `false`, second copies" is not an
equilibrium, is a `1/2`-equilibrium, is an equilibrium of `T_{1/2} H ∘ T_{1/2} G`, and is not a
`1/4`-equilibrium.

## Metric game theory

| Paper | Lean name | File | Status |
|---|---|---|---|
| Def. 5.1, `d(s, s') = inf { ε ∣ s ⊆ T_ε s' ∧ s' ⊆ T_ε s }` | `Within`, `selDist` | `Metric.lean` | defined |
| It is a pseudometric (stated, not proved) | `selDist_self`, `selDist_comm`, `selDist_triangle` | `Metric.lean` | proved |
| Lemma 5.2, `d(s, T_ε s) ≤ ε` | `selDist_approx_le` | `Metric.lean` | proved, no decidability |
| Lemma 5.2, `d(s, s') ≤ ε`, `d(t, t') ≤ ε` ⇒ `d(s ⊗ t, s' ⊗ t') ≤ ε` | `selDist_nash_le` | `Metric.lean` | proved |
| The infimum need not be attained | `not_within_of_selDist_le` | `Metric.lean` | counterexample (a gap in the paper's proof) |

Sanity instance: `metric_example`.

## Findings on the paper

* **Not an error, but a gap in a proof.** The proof of the second item of Lemma 5.2 uses
  `s ⊆ T_ε s'` from `d(s, s') ≤ ε`. The infimum need not be attained
  (`not_within_of_selDist_le`: `s k = {k ≥ 1/2}`, `s' k = {k > 1}` on one move are at distance
  at most `1/2`, and `s ⊄ T_{1/2} s'`). The lemma is true and we prove it by working at every `ε' > ε`.
* **A sharper statement.** On `ℝ`, `T_ε argmax = 2ε-argmax` exactly. Lemmas 3.1 and 3.2 give two
  inclusions that differ by a factor of two.
* **Decidable equality is not needed** for Lemmas 3.2, 3.10, 3.11 and 4.6 once classical logic is
  allowed.
* The reverse of Lemma 4.8 fails (`seq_approx_converse_fails`). The paper only says it is
  unlikely. As a consequence `T_ε` is lax but not strong monoidal for the sequential product, and
  the distance bound of Lemma 5.2 does not extend to sequential composition by the same argument.

## Open or not formalized

* Coherence of the lax monoidal structure of `T_ε` (associator and unit) in Lemmas 3.9 and 4.6. We
  prove the structure maps only.
* Section 5's remarks that the Nash-product distance bound holds for open games and that the
  sequential composition distance is bounded "in a bounded way". The paper gives no proof or
  statement; we formalize neither.
* The paper's Section 6 suggestions (probabilistic open games, MDPs, optics). The MDP idea is
  examined in the bridge below. The monad structure of selection functions (Escardó–Oliva product)
  is not in the paper and is not formalized.

## Shared code and bridges

* `Bridges/ApproximateGamesMDP.lean`: an `ε`-selected policy (every played action lies in
  `T_ε argmax Q^π(s, ·)`) is `2ε / (1 − γ)`-optimal (`isEpsOptimal_of_approxSelected`). The converse
  fails (`epsOptimal_not_approxSelected`). `Common/MDPDiscounted.lean` defines no `ε`-optimal
  policy, so the bridge uses `Common/MDP.lean`.
* `Bridges/ApproximateGamesCausal.lean`: for the exact-match score of Geiger et al. (Equation 6),
  the losses `1 − score` add along a chain of abstractions (`approximationScore_comp_ge`). This is
  the analogue of `T_ε (T_δ G) ⊆ T_{ε+δ} G`. No common statement of the two is proved.
