# Adversarial review: Lorenz and Tull, and Geiger et al.

Reviewer task: try to break each claimed error. For each claim we read the printed statement and
every definition it uses, read the Lean statement and the counterexample, checked that the Lean
encodes the paper, and looked for a reading under which the paper is right.

Sources. Paper text from `papers/2602.16612.txt` and `papers/2301.04709.txt` in the main
checkout. Figures and formulas that the text extraction garbled (Geiger Figure 2 weights, the
Section 2.7 mechanisms) were read from the PDF pages rendered as images. Lean code read in the
`reviews` worktree at `dec345a`. Axioms checked in the `paranoid` worktree at `b396285`; the
files involved are identical between the two commits (`git diff --stat b396285 dec345a` touches
only `LearningInTheLimit/Diamond.lean`, `VERIFICATION_LOG.md`, `docs/FINDINGS.md` and
`Bridges/STATUS.md`).

Geiger items 2, 4, 5, 8, 9, 13 and 14 were reviewed by a second agent with the same brief. Its
findings are reported in their own section and marked as such. Every other item was checked by
the author of this file directly.

## Summary

| Paper | Claim | Verdict | Severity |
|---|---|---|---|
| L-T | 6. Prop 67 and Thm 51 fail in `CD(S)` | CONFIRMED | Headline result, one of its three cases |
| L-T | 1. Prop 18 needs query injectivity | CONFIRMED (hand argument; Lean has only the fixed version) | Secondary result, degenerate cases only |
| L-T | 2. Cor 30 proof names the wrong chosen input | CONFIRMED | Alternative proof only |
| L-T | 7. Example 27 range `[1, 33]` | CONFIRMED | Example (typo) |
| Geiger | 1. Def 8 uniqueness fails for infinite acyclic models | CONFIRMED | Secondary (claim inside a definition) |
| Geiger | 2. Hard interventions collapse on one-valued variables | CONFIRMED under the functional reading of Φ | Secondary, edge case |
| Geiger | 3. Thm 21 needs the identity | CONFIRMED as printed; true under the monoid reading the proof uses | Secondary, wording |
| Geiger | 4. Lemma 19 normal form | Not a claimed error; encoding faithful | None |
| Geiger | 5. Cell maps on total settings | Not a claimed error; encoding faithful | None |
| Geiger | 6. Sec 2.6 network does not compute its closed form | CONFIRMED | Example (the running example) |
| Geiger | 7. Example 4 value merge is not constructive | CONFIRMED | Example |
| Geiger | 8. Example 5 ranges and distribution | CONFIRMED; printed 4.5 survives a natural reading | Example |
| Geiger | 9. Ablation needs the ablation to change the component | CONFIRMED | Secondary |
| Geiger | 10. SAE is not a bijective translation | CONFIRMED UNDER A READING (features are `k` real variables) | Remark in methods survey |
| Geiger | 11. Sec 2.7 printed model is cyclic and stalls | CONFIRMED | Example |
| Geiger | 12. Fig 5b recursion compares only neighbours | CONFIRMED | Example |
| Geiger | 13. Def 33 in full needs finite cells | CONFIRMED UNDER A READING (ω onto all of Φ_H) | Secondary; reaches Sec 2.7 |
| Geiger | 14. Remark 53 is not an equivalence | CONFIRMED | Secondary |

No claim was refuted. All checked Lean theorems use only `propext`, `Classical.choice` and
`Quot.sound` (some use a subset). No `sorryAx`.

## Lorenz and Tull, "Causal and Compositional Abstraction" (arXiv 2602.16612)

### Item 6. Proposition 67 and Theorem 51 in `CD(S)`

**What the paper prints.**

* Definition 49: `α(X) := {Z ∈ V_L | ∃ a directed path Z → π(X) in G_L which does not pass
  through π(Pa(X))}`. "full if for all Y ∈ π(Pa(X) \ V_H^in) there exists a directed path
  Y → π(X) in G_L."
* Definition 50: π is structurally well-behaved when it is "extra-simple and full, when using the
  free cd-category S = CD(S)".
* Section 3.1 and footnote 12: the diagram of a query is the **normalised** network diagram,
  "given by wiring together the mechanisms of every variable X with a path to O in G". So `|Q|`
  contains only boxes that reach the outputs `O`.
* Section 3.2.3: `Do(V)` has "a query Do(S) : V_in ⊗ S → O for each pair of subsets
  S ⊆ V_in^⊥, O ⊆ V_out". Output sets are arbitrary.
* Definition 46: a component-level abstraction requires `π^S(|Q|_H) = |π(Q)|_L` in `S_L` "for
  each such Q". Section 6.2 names the constructive case mechanism-level.
* Proposition 67 proof, cd case, sufficiency: "every diagram π^S(c_X) involves no discarding,
  since it normalised and fullness ensures that every input to the diagram has a path to an
  output."
* Theorem 51: (1) mechanism-level, (2) constructive with π structurally well-behaved, and (3) are
  equivalent, for each structure type. The proof of (2) ⇒ (1) cites Proposition 67.

**The counterexample, checked by hand.** High level: `I → X → Z`, `Pa(X') = {X, Z}`. Low level:
`i → w → z → x'`. Cells are singletons. `α(X) = {w}`, `α(Z) = {z}`, `α(X') = {x'}`, `α(I) = {i}`,
so π is extra-simple. Fullness: for `X'`, `w → z → x'` and `z → x'` are paths in `G_L`; for `Z`,
`w → z`. So π is full. The box image `π^S(c_X') : (w, z) → x'` must be a normalised network
diagram, and `x'` reads only `z`, so it discards the input `w`. This is forced, not a choice.
Take the query `Q = (X' | V_in, Do(Z))`. `|Q|_H` contains `c_X` and `c_X'`, since `X` reaches the
output `X'`. Then `π^S(|Q|_H)` contains `c_w` whose only use is discarded inside `π^S(c_X')`. But
`|π(Q)|_L = (x' | i, Do(z))` is normalised and contains only `c_x'`. In a free cd-category the
axioms (comonoid laws, discard on `A ⊗ B` and on `I`) never delete a generator box. So the box
count is an invariant of morphisms, and the two diagrams differ. The proof's step fails because
fullness gives a path in the whole graph `G_L`, here through `z`, which is an input of
`π^S(c_X')`, not a path inside the box image.

**Lean.** `Examples/FullNotEnough.lean`. `IsFull` matches the printed definition (per non-input
parent `Y`, every `v ∈ π(Y)` reaches `π(X)` by `ReflTransGen L.Edge`). `IsExtraSimple` and
`alpha` match Definition 49. `SquareCD` asks for an isomorphism of term graphs for every Do-query
`(T, O)` with `T` non-inputs and `O` outputs. `OpenSignature.doDiagram` and `Partition.lowDo`
are `Diagram.net`, the normalised network diagram. `not_squareCD_any` uses only that an
isomorphism is a bijection on boxes: `π^S(|Q|_H)` has two distinct boxes (from `c_X'` and
`c_X`), `|π(Q)|_L` has one. That argument is sound for any faithful presentation of free
cd-categories, since box count is invariant. `not_theorem51_cd` adds the models
(`X = f(I)`, `Z = g(X)`, `X' = h(Z)` ignoring its parent `X`; low level the same chain), `τ` the
identity on each singleton cell, surjective `τ`, every high non-input an output, nonempty input
values, constructive, extra-simple and full, and proves no box map makes it mechanism-level.
`IsMechanismLevel` contains `Square .cd` as a conjunct, and the paper's Definition 46 requires
that square, so refuting the square refutes the paper's notion regardless of the other conjuncts.
The same example is mechanism-level in `Markov(S)` (`mechanismLevel_markov`), as the paper says.

**Reading that saves the paper?** Only a stronger fullness: a path from each `v ∈ π(Y)` into
`π(X)` avoiding the other parents' cells. The printed text does not say this. Definition 49
writes "which does not pass through π(Pa(X))" for `α` two lines above, so the authors had the
avoiding clause available and did not use it for fullness. The repo's box-fullness is the exact
condition (`square_cd_iff`, `theorem51_cd`); strong fullness is sufficient.

**Verdict.** CONFIRMED. **Severity.** Headline. Theorem 51 is the paper's "main result
characterising mechanism-level causal abstraction". The error is confined to the cd case. The
Cartesian and Markov cases stand, and the paper itself calls the Markov choice "perhaps more
natural".

### Item 1. Proposition 18 needs injectivity on queries

**Printed.** "Let be (L, Q_L) → (H, Q_H) a downward abstraction, where Q_H is of the above form,
with surjective τ. We obtain an upward abstraction (L, Q_L^Sh) ⇄ (H, Q_H^Sh) via
ω(π(Q), s) ↦ (Q, τ ∘ s) with Z_π(Q) := π(Z_Q)." Proof: "Surjectivity holds by construction".
Definition 16 asks for "a partial surjective mapping ω".

**Check.** A downward abstraction is a functor `π` on queries (Definition 15). Nothing makes it
injective. Take `Q ≠ Q'` of the same type with the same semantics, `π(Q) = π(Q')`, `τ` the
identity. Then the formula assigns `(π(Q), s)` both `(Q, s)` and `(Q', s)`. So it is not a
function. Picking one value loses surjectivity: with a bijective `τ`, each high query `(Q, t)`
has only `(π(Q), t)` as a candidate preimage. Also `Z_π(Q) := π(Z_Q)` is ill-defined when
`Z_Q ≠ Z_Q'`.

**Lean.** `Abstraction/Sharp.lean`, `ParamDownwardAbstraction.toUpward`, takes `QueryInjective`
as a hypothesis. The repo does not formalize a counterexample to the unrestricted statement; the
argument above is by hand. The applications (`Constructive.queryInjective`, `incQueryInjective`,
`IsCounterfactual.queryInjective`) derive injectivity from non-empty cells. Note that the
paper's Definition 19 does not forbid an empty cell. An empty cell forces a one-valued `X`
(epic `τ_X : I → X`), and then `Do(S)` and `Do(S ∪ {X})` have the same image. So the gap reaches
the paper's corollaries only in that degenerate case.

**Reading that saves the paper?** Only by adding the hypothesis, or by reading "mapping" as a
relation. Definition 16 says mapping.

**Verdict.** CONFIRMED. **Severity.** Secondary result; harmless in the paper's applications
except for empty cells.

### Item 2. Corollary 30: wrong chosen input in the alternative proof

**Printed.** Section 3.2.4: `Inc(S_1, ..., S_n)` is a query "from n + 1 copies of V_in to O".
Proof of Corollary 30: "Alternatively, apply Proposition 18 with Q_H = Inc(V_H),
Q_L = Inc(V_L). For Q = Inc(S_1, . . . , S_n) we take Z_Q = S_1 ⊗ · · · ⊗ S_n."

**Check.** The inputs of `Inc(S_1, ..., S_n)` are copies of `V_in`. `S_1 ⊗ ... ⊗ S_n` is not
among them, so it cannot be a chosen input. The corollary's formula
`ω(Inc(π(S_j), x_j)) := Inc(S_j, τ ∘ x_j)` plugs sharp states `x_j` of `V_in` into the source
copies, so the chosen input is `V_in^{⊗n}`. The same sentence in Corollary 37 is correct there,
since the counterfactual query's inputs are the `S_j`. The first proof of Corollary 30 ("follows
immediately from (25)") is unaffected.

**Lean.** `Causal/Interchange.lean`, `toInterchangeUpward`, uses the source inputs. It also
needs non-empty cells, inherited from item 1.

**Reading that saves the paper?** "Z_Q = S_1 ⊗ ... ⊗ S_n" as loose shorthand for "the source
inputs feeding S_1, ..., S_n". That is the intended meaning, but not what is printed.

**Verdict.** CONFIRMED. **Severity.** Only an alternative proof sketch.

### Item 7. Example 27 range

**Printed.** "G1 is valued in [1, 33]", with `τ_G1 = Σ_{i=1}^{33} X_i` over binary `X_i`, and
Definition 19 requires each `τ_X` to be epic (surjective in FStoch).

**Check.** All 33 votes can be `0`, so `τ_G1` takes the value `0`, outside `[1, 33]`. As printed
`τ_G1` is not even a map into `Val_G1`. The fix is `[0, 33]`. Lean (`Examples/Petition.lean`)
takes values in `ℕ` and says so in its docstring.

**Verdict.** CONFIRMED. **Severity.** Example; a typo.

## Geiger et al., "Causal Abstraction: A Theoretical Foundation for Mechanistic Interpretability"

### Item 1. Definition 8: acyclic does not give a unique solution

**Printed.** Definition 2: "a fixed set of variables" (no finiteness). Remark 6: `Y ≺ X` when
changing `Y` alone can change `F_X`; "When ≺* is irreflexive, we say the causal model is
acyclic." Definition 8: "When M is acyclic, there is a single solution". Section 2.7 builds a
model with "(countably) infinite variables" and calls it "this acyclic model". So the paper
applies Definition 8 to infinite models.

**Check.** `copyChain`: variables `ℕ`, values `Bool`, `F_n(v) = v(n+1)`. The only parent of `n` is
`n + 1`, so `≺*` strictly increases the index and is irreflexive. All-true and all-false both
solve every equation. Two solutions. Lean's `IsParent` is Remark 6 verbatim and `IsAcyclic` is
irreflexivity of `TransGen IsParent`. The disjoint-values convention of Definition 3 is handled
by the dependent value type, which the paper's footnote 2 allows ("tag the shared values").

**Reading that saves the paper?** Restrict to finitely many variables, or read acyclic as
well-founded. Section 2.7 rules out the first. The second is not what Remark 6 defines. The repo
proves uniqueness for finite acyclic models and for all well-founded (recursive) models. The
corrected Section 2.7 model is row-by-row well-founded, so the paper's examples survive.

**Verdict.** CONFIRMED. **Severity.** Secondary: a claim inside a definition. No printed result
breaks, because the models that use it are well-founded once fixed.

### Item 3. Theorem 21 needs the identity

**Printed.** Theorem 21: "Let Ψ be the closure of Ψ0 under function composition. Then (Ψ, ◦) is
an intervention algebra." Definition 15: an intervention algebra is isomorphic to `(Φ, ◦)`, the
hard interventions. Definition 9: a hard intervention is a partial setting on a finite `I ⊆ V`,
so `I = ∅` gives the identity. Every `Φ` therefore has a two-sided identity.

**Check.** One Boolean variable, `Ψ0 = {always true, always false}`. Compositions satisfy
`a ◦ b = b` (left-annihilative), so the closure is the two atoms. Neither is a two-sided
identity: `c_true ◦ c_false = c_false ≠ c_true`. A magma without identity cannot be isomorphic
to any `Φ`. Lean `not_isInterventionAlgebra_without_one` uses `Subsemigroup.closure` and
`IsInterventionAlgebra := ∃ V Val, HardIntervention Val ≃* Λ`. The argument only needs that
`Φ` has an identity, which holds under both the syntactic and functional readings of `Φ`.

**Reading that saves the paper?** Yes. The proof says "consider the free algebra generated by
A = Ψ0", and `A*` contains the empty word. So the proof treats the closure as a monoid. Under that
reading the identity is in `Ψ`, and the theorem holds (`isInterventionAlgebra_constantAtoms`),
modulo one-valued variables (item 2).

**Verdict.** CONFIRMED as printed; the proof's own reading fixes it. **Severity.** Secondary
result; a wording fix.

### Item 6. The printed network of Section 2.6

**Printed.** Mechanisms `F_H(1,j)(n) = ReLU((n W1)_j)`, `F_H(2,j)(h1) = ReLU((h1 W2)_j)`,
`F_OTrue(h2) = ReLU((h3 W3)_1)`, `F_OFalse(h2) = ReLU((h2 W3)_2)`. Figure 2 (read from the
rendered PDF): `W1` and `W2` have only entries `0` and `1`. `W3` has rows `(1,0), (1,0),
(1−ε,0), (1−ε,0)` and four zero rows. Shape vectors `n_⬠ = [0.012, −0.301]`,
`n_□ = [−0.812, 0.456]`, `n_△ = [0.682, 0.333]`. Caption formula:
`W3 ReLU(W2 ReLU(W1 [a,b,c,d])) = [||a − b| − |c − d|| − (1 − ε)|a − b| − (1 − ε)|c − d|, 0]`.

**Check by hand.** `W1` is symmetric, so both conventions give the same first layer: `h1` is the
ReLU of `a + b` and `c + d` coordinatewise, each twice. It adds, it never subtracts. In the row
convention `h2 = [S, S, S_cd, S_ab, 0, 0, 0, 0]`, where `S_ab` is twice the sum of the ReLUs of
`a + b`. Then the first logit is `(3 − ε)(S_ab + S_cd)`, matching `firstLogit_eq`. For `ε ≤ 1`
every weight is nonnegative, so the network is monotone in its inputs. The closed form is not
monotone (for `ε = 0`, `c = 0`, `d = (1,0)`, `b = 0`, it is `0` at `a = 0` and `−2` at
`a = ±(1,0)`). On `(⬠, ⬠, △, □)`, whose label is False: `a + b = (0.024, −0.602)`,
`c + d = (−0.130, 0.789)`, so the first logit is positive and the second is `0`. The network
answers True for every `ε < 3`. The Lean `W1`, `W2`, `W3` match the rendered figure entry by
entry. The row convention is the only one under which `W3` (8 × 2) composes, and `h3` must be
`h2` since there is no third hidden layer.

**Reading that saves the paper?** None for the printed weights: the first layer cannot compute
`|a − b|` without negative weights, and any convention keeps all weights nonnegative for
`ε ≤ 1`. The companion notebook may use other weights; we did not check it. The printed closed
form also mislabels on its own: it ties at `0` when both pairs are equal (`printedClosedForm_ties`)
and is positive for an equal and an unequal pair when `ε > 0` (`printedClosedForm_pos`). This
holds under either tie rule.

**Verdict.** CONFIRMED. **Severity.** Example, but it is the paper's running worked example of
constructive abstraction, and Figure 3 is built on it.

### Item 7. Example 4: the value-merge step is not constructive

**Printed.** After marginalization and variable merge, `Y* = ReLU(x1 − x2, x2 − x1)` and
`Z = ½(y1* + y2* + x1 + x2)`. "Define δ_Y* : R² → {0, 1} where δ_Y*(y1, y2) = 1[y1 ≥ 0]". The
merged model has `F_Y* = 1[x1 ≥ x2]` and `F_Z = y*·x1 + (1 − y*)x2`. The paper says "At each step
we give a model that is a constructive abstraction of the previous model". Definition 33:
constructive means exact transformation under `(τ^π, ω^π)`. Remark 32 defines `ω^π` on every
low-level hard intervention that fixes whole cells. Footnote 5 maps points outside the domain of
`τ` to `⊥`.

**Check by hand.** `X1, X2` default to `1`. The input `X1 := 1 + a` gives `Y* = (a, 0)`, for
`a = 0, 1, 2`. Equation (3) for these input interventions needs `τ(Solve)` to be a real setting,
so `δ_Y*` must be defined at `(0,0)`, `(1,0)`, `(2,0)`. With two bits, two of these points share
a bit. Fixing `Y*` to either point is in the domain of `ω^π` and maps to the same high-level
intervention. The low-level outputs are `Z = (a + 2)/2`, which differ, and `δ_Z` is the identity.
So Equation (3) fails for one of them, for every high-level model. Separately, the paper's `δ`
is `1` on every realized value (`y1 ≥ 0` always holds after ReLU), contradicting its own sentence
"in the other possible case where y = 0 and x1 < x2, then δ_Y*(h) = 0". Lean
`valueMerge_not_constructive` assumes only `|Val_H(Y*)| ≤ 2`, `δ` total on `X1`, and `δ_Z`
injective, all of which the paper's merge satisfies.

**Reading that saves the paper?** Partly. If only input interventions count (Remark 7's "prime
the model"), the merged model agrees with the low-level one when the bit is read as `1[y2 = 0]`
(`valueModel_agrees_on_inputs`). Definition 33 as printed includes interventions on `Y*`, so the
claim of constructive abstraction fails.

**Verdict.** CONFIRMED. **Severity.** Example. Proposition 40 (alignments decompose) is about
alignments and is unaffected; only the claim that the example's last model is an abstraction
fails.

### Item 10. Sparse autoencoders as bijective translations

**Printed.** Section 3.6.1: SAEs translate "an n-dimensional hidden vector H into a sparse,
k-dimensional feature space with k ≫ n", with decoder "typically parameterized by a single layer
feed-forward network". "Given a sparse autoencoder that perfectly reconstructs the activations
... we can view the encoder and decoder as the bijective translation
τ(v) = Proj_V\H(v) ∪ f_enc(Proj_H(v)); τ⁻¹(v) = Proj_V\H(v) ∪ f_dec(Proj_H(v))". Definition 28
requires `τ : Val_V → Val_V*` bijective.

**Check.** If `f_enc` were onto `ℝ^k` and `f_dec ∘ f_enc = id`, then `f_dec` would be injective.
A linear map `ℝ^k → ℝ^n` with `k > n` is never injective. So `τ` is not onto. Lean
`sae_encoder_not_surjective` proves this for a linear decoder, assuming reconstruction on all of
`ℝ^n`, which is stronger than the paper's zero loss on realized activations. An affine decoder
fails the same way (its linear part would be injective), but the Lean covers only linear.

**Reading that saves the paper?** Yes, a narrow one. If the feature block is one variable valued
in the range of `f_enc`, then `τ` is a bijection onto that range (`saeTranslation`). But the
point of SAE features is to intervene on single features, which needs `k` separate real variables
with product value space. Under that natural reading the claim is false. The paper's loss also
only constrains realized activations, so even injectivity on all of `ℝ^n` is not given.

**Verdict.** CONFIRMED UNDER A READING: features as `k` real-valued variables, linear or affine
decoder. **Severity.** A remark in the methods survey; no theorem depends on it.

### Item 11. Section 2.7 as printed is cyclic and stalls

**Printed (from the rendered PDF).** `F_{Y_i^j}(y_{i−1}^j, z_i^j, x_{i+1}^j)` is `x_{i+1}^j` if
`z_i^j = True`, `y_{i−1}^j` if False, `⊥` if `⊥`. `F_{Z_i^j}(y_i^j, x_{i+1}^j) = y_i^j < x_{i+1}^j`
when both are not `⊥`. Prose: "Z_1^1 is ... True if the value of X_1^1 is greater than X_2^1".
The paper calls this "this acyclic model".

**Check by hand.** `Z_i^j` reads `Y_i^j` and `Y_i^j` reads `Z_i^j`, and both dependencies are
real under Remark 6. So the model is cyclic. On input `[1, 2, 3]`: `Z_1^1 = False`, `Y_1^1 = 2`.
For `(Y_2^1, Z_2^1)`: True forces `Y = 3`, then `3 < 3` is False; False forces `Y = 2`, then
`2 < 3` is True. Only `⊥` is consistent, so `X_2^2 = ⊥` in every solution, while one pass of
bubble sort leaves `2` there. Lean `PrintedCore` encodes exactly these printed mechanisms and the
prose for the first column. The theorems hold for every model with them. The comparison
direction also disagrees: prose tests "greater", the formula "less". With either direction the
general `F_X` and `F_Y` disagree with the first-column rule about which element is carried.

**Reading that saves the paper?** An index slip, `F_{Z_i^j}(y_{i−1}^j, x_{i+1}^j)`, plus a fixed
direction. The repo's corrected model sorts every list (`solve_input_row_sorted`). The printed
model does not.

**Verdict.** CONFIRMED. **Severity.** Example.

### Item 12. The Figure 5b recursion

**Printed.** Base `F_{X_1^j} = Min(x_1^{j−1}, x_2^{j−1})`; recursive
`F_{X_i^j} = Min(x_{i+1}^{j−1}, Max(x_i^{j−1}, F_{X_{i−1}^j}(...)))`.

**Check by hand.** The base is at most `x_2`, and each recursive value is at most `x_{i+1}`. So
`F_{X_{i−1}^j} ≤ x_i`, the inner `Max` is `x_i`, and `F_{X_i^j} = Min(x_{i+1}, x_i)`. On
`[3, 1, 2]` this gives `1` at position 2, while one pass of bubble sort gives `[1, 2, 3]`. The
Lean `printedMarginalRow` is the printed recursion on rows without `⊥`. With `Max(x_1, ..., x_i)`
in place of the recursive call, the repo proves the marginal model is a constructive abstraction
(`marginalModel_abstracts`).

**Reading that saves the paper?** The intended term is the carried maximum (the marginalized
`Y`), not `F_{X_{i−1}^j}`. That is a correction, not a reading of the printed formula.

**Verdict.** CONFIRMED. **Severity.** Example.

### Items 2, 4, 5, 8, 9, 13, 14 (reviewed by a second agent)

These come from a second agent's report. Its quotes and checks are summarized here. I did not
re-derive them myself, except the axiom lines, which the agent ran and reported.

* **Item 2. CONFIRMED** under the functional reading. Definition 16 says "equality signifies the
  compositions are the very same functions from models to models". If `|Val_X| = 1`, fixing `X`
  is the identity on models (`hard_single_eq_one`). The agent adds a hand argument not in the
  repo: for `A = {a}`, `A*/≈` has two elements, while any `Φ` under the functional reading has
  either one element or at least three, so Theorem 20 fails for a singleton `∼`-class. Under the
  syntactic reading (Definition 9, and the proof of Theorem 20) the theorems are fine.
  Severity: secondary, edge case.
* **Item 4.** Not a claimed error. `interventionCon` is the congruence generated by Equation (1),
  and the order-free normal form carries the same information as `Sort ∘ Collapse`. Faithful.
* **Item 5.** Not a claimed error. Cell maps as functions on total settings that read only their
  cell (`map_local`) are in bijection with maps on cell settings when value types are nonempty.
  Faithful.
* **Item 8. CONFIRMED.** Example 5 says the addends take "values {0, 10, 20, ...}" but `τ` uses
  `x % 10`, and "uniform over hard interventions" on `ℕ²` does not exist. Under the natural
  reading (digits, uniform over 100 pairs) the printed `4.5` is correct (`example5_score`).
  Severity: example.
* **Item 9. CONFIRMED.** Section 3.5.1's `τ` sets `Z = 0` when the component equals its
  unablated value. If the ablation leaves the component unchanged on some input (zero ablation of
  a dead ReLU, mean ablation at the mean), Equation (3) fails even when the output is as
  expected. `collider_correspond_ablated_iff` is the exact condition. A reading that presumes the
  ablation always changes the component saves the claim; the paper does not state it.
  Severity: secondary.
* **Item 13. CONFIRMED UNDER A READING:** `ω^π` must be surjective onto all of `Φ_H`
  (Definition 25 says "partial surjective"). A hard intervention fixes finitely many variables
  (Definition 9), so an infinite cell is never fully fixed and its high-level variable is never
  hit (`cell_finite_of_omega_surjective`). The agent notes that Section 2.7's variable merge uses
  infinite cells `{X_i^j : j ≥ 2}`, so the paper's own example falls in the gap. If `Ψ*` is taken
  to be the range of `ω^π`, the issue disappears. Severity: secondary.
* **Item 14. CONFIRMED.** Remark 53 claims an equivalence between complete mediation and "X is not
  a child of Y" (read, per the figure, as no direct edge `X → Y`). A dead hidden unit `z = 0` with
  `y = z·x` mediates completely, yet `X` is a parent of `Y` (`converse_fails`). The agent gives a
  ReLU-only variant by hand, not in Lean: binary `x`, `z = 0·x`, `y = ReLU(x + z − 1)`. The
  forward direction holds. Severity: secondary.

## Axiom check

Command: `cd worktree/paranoid && lake env lean <scratch>/Axioms.lean`. Output, abridged to the
axiom sets:

| Theorem | Axioms |
|---|---|
| `FullNotEnough.not_theorem51_cd`, `not_squareCD_any`, `part_isFull`, `part_isExtraSimple`, `mechanismLevel_markov` | propext, Classical.choice, Quot.sound |
| `Partition.square_cd_iff`, `theorem51_cd`, `isFull_of_square_cd`, `isExtraSimple_of_square_cd` | propext, Classical.choice, Quot.sound |
| `ParamDownwardAbstraction.toUpward`, `VariableAlignment.toInterchangeUpward` | propext, Classical.choice, Quot.sound |
| `acyclic_infinite_two_solutions`, `CausalModel.IsAcyclic.existsUnique_solution` | propext, Classical.choice, Quot.sound |
| `not_isInterventionAlgebra_without_one`, `isInterventionAlgebra_constantAtoms` | propext, Classical.choice, Quot.sound |
| `PrintedNetwork.firstLogit_ne_closedForm_of_le_one`, `firstLogit_eq`, `firstLogit_ne_closedForm`, `outputTrue_ne_closedForm`, `printedNetwork_mislabels` | propext, Classical.choice, Quot.sound |
| `HierarchicalEquality.printedClosedForm_ties`, `printedClosedForm_pos` | propext, Classical.choice, Quot.sound |
| `Example4.valueMerge_not_constructive`, `valueModel_not_constructive`, `paper_readout_fails` | propext, Classical.choice, Quot.sound |
| `sae_encoder_not_surjective` | propext, Classical.choice, Quot.sound |
| `BubbleSort.printed_not_acyclic`, `printed_stalls_on_sorted_input` | propext, Classical.choice |
| `BubbleSort.printedMarginalRow_succ` | propext |
| `BubbleSort.solve_input_row_sorted`, `printedMarginalRow_wrong`, `marginalModel_abstracts` | propext, Classical.choice, Quot.sound |
| Second agent: `hard_single_eq_one` | propext, Quot.sound |
| Second agent: `hard_injective`, `interventionCon_iff`, `collider_correspond_ablated_iff`, `cell_finite_of_omega_surjective`, `isFullConstructiveAbstraction_iff`, `converse_fails`, `remark53`, `example5_score` | propext, Classical.choice, Quot.sound |

## Limits of this review

* L-T item 1 has no Lean counterexample; the verdict rests on the hand argument above.
* Geiger item 6: we did not check the companion notebook, only the printed figure.
* Geiger item 10: the Lean covers a linear decoder, not an affine one; the affine case is by hand.
* The second agent's hand arguments (item 2 on Theorem 20, item 14's ReLU variant) are not in
  Lean and were not re-derived here.
