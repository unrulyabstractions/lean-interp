# Adversarial review: Ames et al. (categorical Lyapunov I and II) and Bradley and Vigneaux

Reviewer: independent agent, 2026-12-11. Branch `reviews` at `dec345a`. The modules
`LeanInterp/CategoricalLyapunov` and `LeanInterp/TextMagnitude` are identical between `dec345a`
and `b396285` (`git diff --stat` is empty), so the axiom check below covers the reviewed code.

Sources read in full or in the relevant sections:

* Paper I: Ames, Moeller, Tabuada, arXiv:2502.15276v2 (latest version, fetched from arXiv).
* Paper II: Ames, Mattenet, Moeller, arXiv:2505.22968v1 (latest version, fetched from arXiv).
* BV: Bradley, Vigneaux, arXiv:2501.06662v2 (latest version, `papers/2501.06662.txt`).

## Summary

| # | Claim | Verdict | Severity |
|---|---|---|---|
| L1 | Paper I: Definition 8 is not "positive definite in the usual sense" | CONFIRMED | Low |
| L2 | Paper I Prop. 2 fails with only `V >= 0`, `V = 0` iff `x = x*` | CONFIRMED UNDER A READING (the printed conditions, read literally) | Medium |
| L3 | `eps`-`delta` stability is not equivalent to Definition 11 | CONFIRMED, and stronger than the repo says | Medium |
| L4 | Paper II Example 4.8: the order on `P(R>=0)` is not a partial order | CONFIRMED | Low |
| B1 | BV: the `t -> 0` limit for the uniform model is `1`, not negative | CONFIRMED | Low |
| B2 | BV: not every size function on `[0, inf]` is `e^{-tx}` | CONFIRMED UNDER A READING (no regularity assumed) | Negligible |
| B3 | BV Section 3.15 conjecture (`H_{k,l} = 0` for `k >= 2`) is proved | CONFIRMED (the Lean proof is faithful and the conjecture is true) | Positive result |

## Axiom check

File `/private/tmp/claude-501/s/247277772623/scratchpad/review-ames-bv/Axioms.lean`, run with
`lake env lean` in `worktree/paranoid` (commit `b396285`). It ran with no errors. Every theorem
below depends on `[propext, Classical.choice, Quot.sound]` and nothing else:

`Errata.bounded_not_posDef`, `Errata.boundedV_usual`, `Errata.weak_lyapunov_not_stable`,
`Errata.eps_delta_not_stable`, `Errata.powerset_order_not_refl`,
`TypeSetting.discreteStable_iff_exists_lyapunov`, `TypeSetting.discrete_isStable_iff`,
`LanguageModel.limit_uniform_zero_eq_one`, `LanguageModel.tendsto_magnitudeFunction_uniform_zero`,
`exists_size_ne_exp`, `LanguageModel.subsingleton_homology_of_two_le`,
`LanguageModel.finrank_homology_of_two_le`, `LanguageModel.boundary_homotopy_add_homotopy_boundary`,
`LanguageModel.boundary_comp_boundary`, `LanguageModel.finrank_homology_one`.

## Shared encoding (Lyapunov)

Paper I Section 4.1 (continuous) and 4.2 (discrete) use `C = Set`, `R = R>=0` with the pointwise
order, and `d(x, y) = ||x - y||`. Definition 7 asks a class K morphism to be order preserving with
an order preserving inverse and to fix `0`. The paper itself says: "class K morphisms in this
setting are class K-infinity functions as traditionally defined." In Lean, `ClassK` has exactly
these fields, and `classKToOrderIso` reads one as an order isomorphism of `R>=0`. `DiscreteStable F x`
is `F x = x` and an order isomorphism `alpha` with `nnDist (F^[k] y) x <= alpha (nnDist y x)` for
all `k, y`. `discrete_isStable_iff` proves that this equals categorical Definition 11 for the flow
`F^k`. The encoding is faithful. Lean's `E` is any metric space; every counterexample uses
`E = R`, which is an allowed `E ⊂ R^n`.

## L1. Definition 8 versus "positive definite in the usual sense"

**Printed (Paper I, Section 4.1, "Positive Definite Functions").** "Per Definition 8,
`V : E -> R>=0` is positive definite if there exists class K maps `alpha, alpha-bar` such that
`alpha(||x||x*) <= V(x) <= alpha-bar(||x||x*)`. It is well-known that this is equivalent to `V`
being positive definite in the usual sense." The "usual sense" is given in Equation (6):
"Positive Definite: `V(x) >= 0`, `V(x) = 0` iff `x = x*`".

**Lean.** `boundedV y = y^2 / (1 + y^2)`. `boundedV_usual` proves `V y = 0 <-> y = 0`.
`bounded_not_posDef` proves that for every base point `x*` there is no `PosDef` witness. The proof
takes `r` with `alpha(r) = 1` (class K is onto) and evaluates at `x* + r`, where `V < 1`. Correct.

**Is there a reading where the paper is right?** Yes, a local one. Khalil's Lemma 4.3 says a
*continuous* positive definite `V` on a ball `B_r` has class K (not K-infinity) bounds on `B_r`,
and K-infinity bounds on all of `R^n` need radial unboundedness. The paper's bounds are global and
its class K maps are K-infinity by its own statement, so the local fact does not apply. There is
also a second failure the repo does not mention: the upper bound needs continuity at `x*`.
`V = 1` off `x*`, `V(x*) = 0` is positive definite in the usual sense and has no class K upper bound.

**Verdict: CONFIRMED.** Severity low on its own: it is one sentence of commentary. Its importance is
that it licenses L2.

## L2. Proposition 2 with the weak conditions

**Printed (Paper I, Section 4.2).** "Proposition 2. For the discrete-time dynamical system
`x_{k+1} = F(x_k)` with `x_k ∈ E ⊂ R^n`, and equilibrium point `x*`, i.e., a fixed point
`F(x*) = x*` is stable if and only if there exists a function `V : E -> R>=0` satisfying:
(i) `V` is positive definite: `V(x) >= 0` and `V(x) = 0` iff `x = x*`.
(ii) `∇V(x)` is negative semi-definite: `∇V(x) = V(F(x)) - V(x) <= 0`."
"Stable" here is Definition 11 (the section says "x* is stable if `||F^k(x)||x* <= alpha(||x||x*)`").

**Lean.** `weak_lyapunov_not_stable`: `F x = 2x`, `V 0 = 0`, `V x = 1/(1 + x^2)` otherwise. It
proves (i), (ii) and `¬ DiscreteStable doubleMap 0`. The failure goes through `eps_delta_of_stable`,
so `0` is not even `eps`-`delta` stable. The counterexample meets every printed hypothesis. Section
4.2 is in `Set`, so `V` is any function and no continuity is asked.

**Is the weak reading a strawman?** No. It is the literal text of (i). The colon after "positive
definite" reads as a definition, and the paper says in Section 4.1 that this gloss is equivalent to
Definition 8. Definition 13 prints the same gloss next to the class K diagram. A reader who trusts
L1 will read Prop. 2 weakly.

**Reading under which the paper is right.** Read "positive definite" in (i) as Definition 8, with
the colon text as informal shorthand. Then Prop. 2 is true, and the repo proves it
(`discreteStable_iff_exists_lyapunov`, standard axioms only). The error is therefore the same root
as L1, propagated into a numbered proposition.

**Robustness, checked by hand, not in Lean.** A natural objection is that a classical Lyapunov
function is continuous. Continuity rescues the `F = 2x` case, but not the proposition. Take
`F = clampMap` from Erratum 3 (continuous, odd, `F x = x/2` on `[-1, 1]`, fixed point `3/2`,
`F x > x` for `x > 3/2`) and `V(x) = |x|` for `|x| <= 3/2`, `V(x) = (9/4)/|x|` for `|x| >= 3/2`.
`V` is continuous, zero only at `0`, and `V(F x) <= V(x)` on each piece. The orbit of `2` is
unbounded, so `0` is not stable in the sense of Definition 11. With continuous `V` and the
`eps`-`delta` notion of stability, the weak conditions do imply stability (the classical theorem).

**Paper II Theorem 1.1.** The repo says it "states the same conditions in continuous time". The
conditions are the same, but Theorem 1.1 writes `∂V/∂x`, so `V` is differentiable and the Lean
counterexample does not transfer. If "stable" there means Paper II Definition 2.6 (global
`alpha`), the "if" direction still fails, by hand: `f(x) = x(x^2 - 1)/(1 + x^2)` and
`V(x) = x^2/(1 + x^4)` give `V' f = -2x^2 (1 - x^2)^2 (1 + x^2) / ((1 + x^4)^2 (1 + x^2)) <= 0`, yet
the solution from `2` is unbounded. If "stable" means the classical notion (the theorem is titled
"Classical Lyapunov theorem"), the "if" direction is true. I did not check the "only if"
direction for mere stability; I believe a continuous time-invariant `V` need not exist there, but
this is UNVERIFIED.

**Verdict: CONFIRMED UNDER A READING** (the literal printed conditions (i) and (ii)). Severity
medium: a reader applying Prop. 2 as printed gets a false stability test. Theorems 1 and 2 of
Paper I are unaffected.

## L3. `eps`-`delta` stability versus Definition 11

**Printed.**

* Paper I, Introduction, after Eq. (3) (continuous time): "Stability can be equivalently
  reformulated in a modern form: an equilibrium point `x*` is stable if `||c(t)||x* <= alpha(||c(0)||x*)`."
* Paper I, footnote 2 to Lemma 4 (continuous time): "These are actually equivalent, but we only
  provide the proof for the direction stated above."
* Paper II, Example 2.10 (continuous time): "Note that this agrees with the 'classical' notion of
  stability: for all `eps > 0`, there exists a `delta > 0` ...".
* **Paper II, Section 4, after Example 4.7 (discrete time, page 15):** "This equilibrium point is
  stable if `||c(k)||x* <= alpha(||c(0)||x*)`. This is equivalent to: for all `eps > 0`, there
  exists a `delta > 0` such that: `||c(0) - x*|| < delta` implies `||c(k) = F^k(x) - x*|| < eps`
  for all `k ∈ N`."

**Lean.** `eps_delta_not_stable`: `clampMap x = x/2 + (3/2)(x - clamp x)`. Orbits in `[-1, 1]`
shrink, so `0` is `eps`-`delta` stable with `delta = min eps 1`. The orbit of `2` grows at least
like `2 + k/2`, so no `alpha` bounds it. The proof is sound.

**Correction to the repo.** STATUS.md and `Errata.lean` say the Lean result refutes only a
"discrete-time analogue" of a continuous-time footnote. That understates it. Paper II prints the
discrete-time equivalence verbatim (quoted above), so `eps_delta_not_stable` refutes a printed
statement directly. The continuous-time claims are also false, by hand:
`f(x) = x(x^2 - 1)/(1 + x^2) = x - 2x/(1 + x^2)` is smooth and globally Lipschitz (`|f'| <= 2`),
so it has a global flow on `R`. For `|x| < 1`, `x f(x) < 0`, so `0` is `eps`-`delta` stable. For
`x >= 2`, `f(x) >= x - 1 >= 1`, so the solution from `2` is unbounded and no `alpha` exists.

**Reading under which the paper is right.** The local reading: `eps`-`delta` stability is
equivalent to a class K bound on some ball `||x||x* < c` (Khalil, Lemma 4.5). Definition 11 and
Paper II Definition 2.6 are global, so this reading does not match the definitions. Definition 11
is in fact "global stability" (every orbit bounded by a function of its start), a strictly stronger
property than Lyapunov stability.

**Verdict: CONFIRMED**, in both continuous and discrete time, with the discrete case formalized.
Severity medium: the framework's central notion of stability is presented as the classical one, and
it is not. The categorical theorems remain correct for the notion they define.

## L4. Paper II Example 4.8, the order on `P(R>=0)`

**Printed.** "D3: (posetal structure) Give `P(R>=0)` the partial order given by `U <= V` iff
`u <= v` for all `u ∈ U` and `v ∈ V`." Axiom D3 of Definition 4.1 says "`FR` is a posetal object",
and Paper I Definition 3 asks each hom-set `C(X, R)` to carry a partial order.

**Lean.** `setOrder U V := ∀ u ∈ U, ∀ v ∈ V, u <= v`. `powerset_order_not_refl` shows
`¬ setOrder {0, 1} {0, 1}`. That matches the printed relation. The constant map at `{0, 1}` is in
every hom-set into `P(R>=0)`, so the hom-set relation is not reflexive either. Antisymmetry also
fails: `∅ <= {1}` and `{1} <= ∅` both hold.

**Reading under which the paper is right.** The example only compares singletons, where the
relation is the usual order. Any genuine partial order that agrees on singletons (for example,
`U <= V` iff `U = V` or both are singletons `{u}, {v}` with `u <= v`) repairs D3 without changing
the conclusions. Examples 4.9 to 4.11 use the same pattern with the preorder `<=_2`, which is also
not antisymmetric; the repo does not check them, and neither did I in Lean.

**Verdict: CONFIRMED.** Severity low: an axiom is stated wrongly, the use is harmless, and the
fix is local.

## B1. The `t -> 0` limit for the uniform model

**Printed (BV, Introduction).** "For instance, for a maximally random LM, we have
`lim_{t->0} Mag(tM) = (1 - n) · #(ob(M) \ T(⊥)) + #(T(⊥))`, which is negative (since `n > 1`,
unless `†` is the only token besides `⊥`)."

**What `n` is.** The paper says `n` is "the size of the token set". The uniform `p_x` lives on
`A ∪ {†}`, and `H_t(p_x) = (n^{1-t} - 1)/(1 - t)` holds only for `n = #A + 1`. The parenthetical
"unless `†` is the only token besides `⊥`" also forces `n = #A + 1` (then `A = ∅` gives `n = 1`).
So `n = #A + 1`, which is the repo's reading.

**Check by hand.** Write `m = #A`. Non-terminal texts are `⊥a` with `|a| <= N - 2`, so
`K = sum_{i=0}^{N-2} m^i`. `#ob(L) = sum_{i=0}^{N-1} m^i + sum_{i=0}^{N-2} m^i`, so
`#T(⊥) = sum_{i=0}^{N-1} m^i`. Then `(1 - n) K + #T(⊥) = -sum_{i=1}^{N-1} m^i + sum_{i=0}^{N-1} m^i = 1`.
This is the paper's own Example 3.4 computation (`#ob(L) - K(#A + 1) = Mag(L) = 1`). It also has a
clear meaning: as `t -> 0`, `π^t -> 1` on comparable pairs, so `ζ_t -> ζ_L`, whose magnitude is 1.

**Lean.** `limit_uniform_zero_eq_one` states exactly this identity for all `A` and `N >= 1`;
`tendsto_magnitudeFunction_uniform_zero` proves the limit. `Text`, `terminatingStates` and
`nonterminal` match Definition 2.7 and the object set of Section 2.1.

**Numeric check.** Python, `/private/tmp/claude-501/s/247277772623/scratchpad/review-ames-bv/py/check.py`,
inverting `ζ_t` at `t = 1e-6` for the uniform model with `#A ∈ {1, 2, 3}` and `N ∈ {1, 2, 3, 4}`:
every value is `1.0000` to within `1e-4`.

**Is there a reading where the paper is right?** With `n = #A + 2` (counting `⊥`) the value would
be `1 - K`, which is negative for `K >= 2`. But that reading contradicts the paper's own entropy
formula and its parenthetical. I found no reading that makes "negative" true.

**Verdict: CONFIRMED.** Severity low: it is a side remark in the Introduction. The remark that
follows ("this limit might take any value") is built on it and is misleading here.

## B2. Size functions on `[0, inf]`

**Printed (BV, Section 3.1).** Definition: a size is "a multiplicative function `||-|| : ob(V) -> R`
... invariant under isomorphisms. So `||v|| = ||w||` whenever `v ≅ w` in `V`, and `||1|| = 1` and
`||v ⊗ w|| = ||v|| ||w||`." Then: "For `V = [0, inf]`, every size function is of the form
`||x||_t = e^{-tx}` for some `t ∈ R ∪ {inf}`."

**Lean.** `SizeFunction` is a monoid hom `V ->* R` with isomorphism invariance. That is the printed
definition. `exists_size_ne_exp` builds `e^{-g(x)}` (and `0` at `inf`) from a `Q`-linear
`g : R -> R` with `g 1 = 0`, `g √2 = 1`. Equality with `e^{-tx}` at `x = 1` forces `t = 0`, and
then `x = √2` fails. It also differs from the `t = inf` function. The construction uses choice
through a `Q`-linear extension, which is standard. Sound.

**Reading under which the paper is right.** With `R = R` and any regularity (measurable,
monotone, or continuous), Cauchy's equation gives `e^{-tx}`, and the claim holds. The paper cites
Leinster, where this regularity is implicit. Without it, the literal claim is false; with
`R = C` it fails even for continuous sizes (`e^{-(t + is)x}`).

**Verdict: CONFIRMED UNDER A READING** (no regularity assumed, as printed). Severity negligible:
nothing in the paper depends on it.

## B3. The Section 3.15 conjecture

**Printed (BV, Section 3.13).** "`MC_{k,l}(M) := Z[G_{k,l}]` where
`G_{k,l} = {(y_0, ..., y_k) ∈ M^{k+1} | sum_{i=0}^{k-1} d(y_i, y_{i+1}) = l and for all i, y_i ≠ y_{i+1}}`",
for `l ∈ [0, inf)`. "The differential `∂_k = sum_{i=0}^{k} (-1)^i ∂_k^i` where for each `0 < i < k`,
`∂_k^i (y_0, ..., y_k) = (y_0, ..., y_{i-1}, y_{i+1}, ..., y_k)` if
`d(y_{i-1}, y_i) + d(y_i, y_{i+1}) = d(y_{i-1}, y_{i+1})`, `0` otherwise, and `∂_k^0 = ∂_k^k = 0`."
Section 3.15 describes `H_0` and `H_1`, then: "We conjecture that higher homology groups vanish. If
this is the case, Equation (14) would also follow Proposition 3.14." Since `H_0` and `H_1` were just
described and Eq. (14) uses only them, "higher" means `k >= 2`. `M` is the `[0, inf]`-category of
Section 2.17 with `d(x, y) = -ln π(y | x)`.

**Lean definitions, checked against the paper.**

* `IsGenerator k l y`: consecutive entries differ and `sum_{i<k} dist (y i) (y (i+1)) = l`, with
  `l : R>=0` and `dist` in `[0, inf]`. A finite sum forces every step finite. Matches `G_{k,l}`.
* `dist x y = negLog (prob y x)`, and `prob` is Definition 2.8 (product of next-symbol
  probabilities, with the `†` factor for finished targets, `0` off the prefix order, `1` on the
  diagonal). The order is the prefix order on `⊥ body [†]` strings (`Text.le_def`). Matches.
* `Chains = Generator ->₀ Z`: the free abelian group on `G_{k,l}`. Coefficients `Z`, as printed.
* `face`: deletes entry `i` iff `IsInnerIndex i` (`0 < i < k`) and the printed triangle equality
  holds, else `0`. `boundaryOfTuple` sums `(-1)^i` faces over all `i`. Matches `∂_k`.
* `cycles k = ker ∂_k` (all chains when `k = 0`), `boundaries k = im ∂_{k+1}`,
  `Homology = cycles / boundaries`. Matches. The grading is per fixed `l`.
* The statement `subsingleton_homology_of_two_le : 2 <= k -> ∀ l, Subsingleton (p.Homology N k l)`
  holds for every model `p`, every cutoff `N` and every `l`. `finrank_homology_of_two_le` gives
  rank `0`. Both use only standard axioms.
* `HomologyExamples.chains_two_nontrivial_homology_two_zero` shows `MC_2 ≠ 0` with `H_2 = 0`, so
  the statement is not vacuous.

**Independent argument.** By Eq. (6), distances add along any prefix chain, so every inner face is
allowed and `l = d(y_0, y_k)` is fixed by the ends. For fixed ends `x < y`, the complex is the
augmented simplicial chain complex of the open interval `(x, y)`, shifted by 2. In a tree that
interval is a chain, so its order complex is a simplex, which is acyclic when nonempty. Hence
`H_k = 0` for `k >= 2`, and `H_1` is free on covering pairs, as the paper says. The Lean proof uses
the same cone (insert the first step from `y_0` toward `y_k`).

**Numeric check.** Python (same script): exact rational ranks of the paper's complex for a random
model on two tokens, cutoff `N = 4`, with some zero probabilities. All eight nonempty `(k, l)`
groups with `k >= 2` (including one at `k = 3`) have rank `0`.

**Verdict: CONFIRMED.** The Lean definitions encode the paper's complex faithfully, the grading and
coefficients match, "k >= 2" is what "higher" means, and the conjecture is true. The result is
elementary once Eq. (6) is noted. That lowers its novelty, not its correctness.

## Notes for the repo (not edits)

* STATUS.md row L3 should say that Paper II prints the discrete-time equivalence (Section 4, after
  Example 4.7), so the Lean counterexample refutes a printed claim directly.
* STATUS.md row L2 says Paper II Theorem 1.1 "states the same conditions". Theorem 1.1 asks a
  differentiable `V`, so the Lean counterexample does not apply; it fails only under the global
  notion of stability.
* L1 has a second failure mode the errata do not mention: a positive definite `V` discontinuous at
  `x*` has no class K upper bound.

## Verification log entries

* Axiom check file run with `lake env lean` in `worktree/paranoid`: output read, 15 theorems,
  standard axioms only. VERIFIED.
* Paper texts: all quotes above taken from the PDFs' extracted text (Paper I v2, Paper II v1, BV v2).
  VERIFIED.
* Python numeric checks: output read (limit near 1 in 12 cases, 8 higher-homology groups of rank 0).
  VERIFIED for those cases only.
* Hand counterexamples for continuous-time L2 and L3 and continuous `V` in L2: checked by hand and
  by a numeric spot check (Euler solution of `f` from `2` exceeds `7e8` by `t = 20`;
  `max V(F x) - V(x) < 0` over 200000 random `x ∈ [-50, 50]` for `clampMap`). Not formalized.
  UNVERIFIED in Lean.
