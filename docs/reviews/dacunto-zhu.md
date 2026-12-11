# Adversarial review: claimed errors in D'Acunto et al. and Zhu et al.

Reviewer: an independent agent, 2026-12-11. Branch `reviews` at `dec345a`. The Lean files under
review are byte-identical to the `paranoid` worktree at `b396285`: `diff` reported no difference
for the AbstractionNetworks files read and for the whole `ConstructiveAbstraction` folder. All
axiom checks ran there with `lake env lean` on scratch files.

Papers:

* D'Acunto, Di Lorenzo, Barbarossa, "Networks of Causal Abstractions", `papers/2509.25236.pdf`.
  Quotes come from `papers/2509.25236.txt`. Page 24 (Eqs. 32 to 38) was checked on the rendered PDF.
* Zhu, Garrido Mejia, Janzing, "Constructive Causal Abstraction and a Case Study in Mechanistic
  Interpretability", `papers/2611.31795v1.pdf` (title confirmed from the first page). Quotes come
  from a fresh `pdftotext -layout` extraction.

Verdicts: CONFIRMED, CONFIRMED UNDER A READING (the reading is named), REFUTED, UNVERIFIED.
Severity: headline result, secondary result, example, proof only, typo.

## Summary

| # | Claim | Verdict | Severity |
|---|---|---|---|
| D1 | Thm 16 proof, Eq. 61 cites Lemma 6 for a step it does not give | CONFIRMED | proof only |
| D2 | Thm 17 "⇐" needs the functoriality of Def. 7 | CONFIRMED (no error for the paper's CANs) | proof only |
| D3 | Thm 17 "⇒" proof covers only a path of length two | CONFIRMED (statement holds) | proof only |
| D4 | Lemma 18 fails at `λ_i = 1` | CONFIRMED | secondary result (boundary case) |
| D5 | Thm 19, `Fix ⊆ Γ`, fails | CONFIRMED | headline result of Sec. 6.5 |
| D6 | Thm 20, "⇒", fails (wedge) | CONFIRMED for the printed statement | headline result of Sec. 6.5 |
| D7 | Eq. 33 is wrong; Eq. 34 fails as printed | CONFIRMED | proof only (a formula inside Sec. 6.6) |
| D8a | Thm 25, Eqs. 36 and 91: the limit means are not in `ker L̃` | CONFIRMED | headline result (limit description) |
| D8b | Thm 25, Eq. 38: the limit covariances | CONFIRMED | headline result (limit description) |
| D9 | Example 5, Eq. 39 matrices are not Stiefel | CONFIRMED, but only as rounding | typo |
| Z1 | Thm 4 needs macro uniqueness | CONFIRMED UNDER A READING | proof only (hypothesis wording) |
| Z1' | Thm 2 needs macro uniqueness | CONFIRMED UNDER A READING; UNVERIFIED when `I − Ā` is invertible | proof only |
| Z2 | Thm 2 formula `s̄(ī) = (I − Ā)⁻¹` | CONFIRMED | headline result (statement notation) |
| Z3 | Prop. 1 proof reverses an inclusion | CONFIRMED | proof only |
| Z4 | Prop. 1 depends on the reading of Eq. 1 | CONFIRMED UNDER A READING | secondary result |
| Z5 | Def. 5 quantifies over any macro intervention | CONFIRMED UNDER A READING | secondary result |
| Z6 | Thm 3 assumptions and dimension count | CONFIRMED | proof only; headline under the block reading |
| Z7 | Least squares gives zero conditional mean | CONFIRMED for the general claim | example / discussion |
| Z8 | Conclusion versus Section 6 | CONFIRMED UNDER A READING | wording |
| Z9 | Broken references in App. C.5 | CONFIRMED | typo |
| Z10 | Missing "= 0" in the retail example | CONFIRMED | typo |

I examined D1 to D9 and Z1, Z1', Z2 and Z7 myself. A second reviewer agent examined Z3 to Z6 and
Z8 to Z10. It quoted the paper, read the Lean and ran the axiom check. I re-checked its quotes for
Z3, Z8, Z9 and Z10 against my own text extraction. I also checked its new Z6 counterexample with an
exact script. I did not re-read the Lean for Z3 to Z6 myself. Those entries rest on that reviewer's
report plus these spot checks.

## Axiom checks

D'Acunto (file `ax_dacunto.lean` in the scratch folder). Every theorem below printed exactly
`[propext, Classical.choice, Quot.sound]`:

`Chain.not_eq38`, `Chain.theorem25_covariance_sanity`, `Chain.u_not_fixed`, `Chain.u_not_mem`,
`TwoNodesCK.fixed_not_section`, `ChainCK.fixed_not_section`, `not_theorem19Converse`,
`not_theorem20Forward`, `TwoNodesCK.lemma18_fails_at_one`, `Examples.Diamond.composites_not_inverse`,
`Examples.Diamond.finrank_globalSections_eq_zero`, `CausalAbstractionNetwork.theorem17_forward`,
`Examples.Wedge.finrank_globalSections_eq_zero`, `Examples.Example5.finrank_globalSections`
(all in namespace `AbstractionNetworks`).

Zhu (file `ax_zhu.lean`). Every theorem below printed exactly `[propext, Classical.choice, Quot.sound]`:

`MacroUniquenessCounterexample.theorem4_needs_macro_uniqueness`,
`Linear.Theorem2Counterexample.theorem2_needs_macro_uniqueness`, `Linear.theorem2`,
`Linear.theorem2_shift`, `macroEffect_eq_macroSolution`,
`AuditEdit.LeastSquares.conditional_mean_counterexample`, `AuditEdit.LeastSquares.counterexample_fit`,
`AuditEdit.LeastSquares.conditional_mean_zero_of_two_values`, `AuditEdit.LeastSquares.normal_equations`
(all in namespace `ConstructiveAbstraction`). The second reviewer reports the same three axioms for
`Linear.noiseCoefficient_bijective`, `kernelCondition_iff_exists`, `kernelCondition_rows`,
`proposition1_needs_structural_reading`, `macroEquation_iff`, `kernelCondition_canonicalNoise`,
`macroEquation_onSolutions_not_unique`, `onSolutions_extra_term_ne_zero`,
`assumption4_implies_assumption3`, `theorem3_of_disjoint`, `theorem3`, `assumption4Weak_of_assumption4`,
`remark2` and `Examples.Retail.half_half_isImplementation`.

No `sorryAx` appeared anywhere.

---

# Part 1: D'Acunto et al., Networks of Causal Abstractions

## Definitions the claims depend on

* Eq. (7): "ccλ(P1, P2)(O) := λP1(O) + λ̄P2(O), with λ ∈ [0, 1] and λ̄ = 1 − λ".
* Eq. (19): "δ(χ⁰)|e := ccαe(ccwi P_{Xi}, ccwj P_{Vij(Xj)}) … for all e : i ∼ j in E, di > dj".
  The edge gives weight `α_e` to the fine CK and `1 − α_e` to the embedded coarse CK.
* Eq. (20): the dual coboundary. Node `i` takes `β_{i,e} P_{Xi|e}` from edges where it is the head
  (fine end) and `β_{i,e} P_{V⊤ij(Xj|e)}` from edges where it is the tail (coarse end).
* Parameters: "denote by αe ∈ [0, 1] an aggregation parameter … βi ∈ ∆^{|⋆(i)|} an assimilation
  parameter vector". Eq. (28): "χ(t + 1) = ccλ(χ(t), L(χ(t)))", with "λ ∈ [0, 1]^N".
* Eq. (27): a global section has "χi = P_{Vij(Xj)} … for all eij ∈ E".
* Section 6.4: "We say that G is consistent if the composition of the restriction maps along every
  oriented loop … commutes." Theorem 16 identifies this with Stiefel embeddings.
* Eq. (14): the degree block for a consistent CAN is `deg(i) I` (Eq. 25 shows `3 I_{d2}`).

Lean (`CK.lean`): `ckCoboundary` is `α • χ_fine + (1 − α) • (V)_# χ_coarse`. `ckLaplacian` gives
the fine end `β • δ(χ)_e` and the coarse end `β • (Vᵀ)_# δ(χ)_e`. `ckStep` is `λ χ + (1 − λ) L(χ)`.
`IsGlobalSection` is Eq. 27. `CKParams` allows `α, λ ∈ [0, 1]` and `β ≥ 0` summing to one over each
star. These match Eqs. 19, 20, 22, 27, 28 and the printed ranges. Eq. 22's abstraction term,
`ccαe(abstracted fine CK, V⊤V of own CK)`, is what `abstractPush` of the Eq. 19 mixture gives,
because a pushforward is linear in the measure.

## The hypothesis list in STATUS, checked against the paper

STATUS lists: consistency and connectivity; the poset of Eq. (11); CLCAs with all low-level
variables relevant; the functoriality of Definition 7; distinct dimensions "w.l.o.g.".

| Hypothesis | Paper text | Holds in the counterexamples? |
|---|---|---|
| consistency, connectivity | Thm 19: "Let G be a consistent CAN"; Thms 20, 25: "consistent and connected G" | yes: Stiefel embeddings proved in Lean; connectivity proved in Lean |
| Eq. (11) poset | "i ⩽ j ⇐⇒ MCMj is a CLCA of MCMi" | yes by hand: take fine CK whose means span the fine space, define the coarse CK by abstraction. For the wedge, `not_factor` shows the coarse nodes are incomparable |
| transitive reduction | "we consider the transitive reduction of ([N], ⩽), keeping only irreducible relations" | yes: two-node, chain (`a ⩽ c` is not an edge), wedge |
| relevance and partition | "(i) all low-level variables are relevant, (ii) B⊤ ∈ {0,1}^{h,ℓ} encodes a structural disjoint partitioning … (iii) V⊤ … whose nonzero entries are determined by ones in B⊤" | yes: every row of every embedding has exactly one non-zero entry |
| Def. 7 functoriality | "Each poset can be read as a category having at most one arrow between any two distinct objects" | yes: two-node, chain and wedge have one oriented path between any two nodes |
| distinct dimensions | "we will assume w.l.o.g. the MCMs having different dimensionalities" | yes: 2,1 / 3,2,1 / 3,2,1 |

The list is accurate. I would add three items it leaves implicit.

1. **Parameter ranges.** The paper allows the boundary values `α_e ∈ {0, 1}`, `β_{i,e} = 0` and
   `λ_i = 1`. Section 6.7 discusses them as features: "imposing αe = 1 can be exploited to preserve
   the CK of agent 2", "setting β2,i = 0 can be used to make the CK of agent 2 insensitive to that
   coming from the i-th edge". Eq. (12) reads `∆` as a set of nonnegative entries, so the simplex is
   closed. This matters for D4, D5 and D6.
2. **Degenerate measures.** The counterexamples use Dirac measures. These are degenerate Gaussians.
   The paper's own proof of Theorem 20 "⇐" builds CK supported on proper subspaces, and the paper
   says "the theory developed in this section is valid for general mixtures of probability
   distributions". So Diracs are in scope. For D5 I also give non-degenerate versions below.
3. **"Coarsest MCM_N".** Theorems 17 and 20 name a coarsest node. The paper does not require it to
   lie above every node: Theorem 17 lists reachability from it as a condition, and Example 5 has two
   maximal nodes of equal dimension. This matters for D6.

## D1. Theorem 16, the loop step (Eq. 61)

Paper: "Let V′ij and V′′ij be the Stiefel embeddings obtained by composition along two paths from j
to i … V′⊤ij = V′′⊤ij (by Lem. 6), V′⊤ij V′′ij = V′′⊤ij V′ij = Idj (by SEP)". Lemma 6: "Given two
CLCAs from MCMi to MCMj and from MCMj to MCMk, their composition is a valid CLCA."

Lemma 6 says nothing about two different paths. In `Examples.Diamond` every edge and both
composites are Stiefel, yet the composites are orthogonal (`composites_not_inverse`). The diamond
violates Def. 7 under the thin-poset reading, and under that reading functoriality gives the step.

Verdict: **CONFIRMED** as a wrong justification. The theorem itself is not refuted. Severity: proof only.

## D2. Theorem 17, "⇐"

Paper proof: "if every MCMi … is reachable from MCMN with an oriented path, compositionality of
Stiefel matrices allows writing xi = ViN xN". With several paths to `i` this needs the paths to
agree. Under Def. 7 on a thin category they agree, and then `x_i = V_iN x_N` is a global section,
because every coarse end `j` of an edge is also below `N`. In the diamond (outside Def. 7) every node
is reachable and `dim ker L = 0`.

Verdict: **CONFIRMED** exactly as STATUS words it: a proof gap that Def. 7 closes, not an error for
the paper's CANs. Severity: proof only.

## D3. Theorem 17, "⇒"

The proof handles "W.l.o.g., consider the path MCMu ∼ MCMm ∼ MCMN" and then appeals to Lemma 28.
It does not treat longer paths or several intermediate nodes. Lean proves the direction under the
paper's hypotheses (`theorem17_forward`, standard axioms).

Verdict: **CONFIRMED** as a proof gap. The statement holds. A charitable reader may accept "w.l.o.g."
as a sketch, so this is mild. Severity: proof only.

## D4. Lemma 18 at λ_i = 1

Paper: "Lemma 18 Let χ ∈ Fix(ccλ(id, L)), with λ ∈ [0, 1]^N. Then, χ = L(χ)." Proof: "Immediate
from the definition χi = ccλi(χi, L(χ)|i)".

With `λ_i = 1`, Eq. (7) gives `cc_1(χ_i, L(χ)_i) = χ_i`, so every cochain is fixed. Then
`χ = L(χ)` is a real restriction. `TwoNodesCK.lemma18_fails_at_one` exhibits `χ′ = (δ_y, δ_1)` that
is fixed at `λ = 1` with `L(χ′)` equal to `δ_0` at the coarse node (`α = 1` is used to compute L).
The Lean reading is faithful. The reading "λ ∈ [0, 1)" would save the lemma, but the paper prints
`[0, 1]` twice and Eq. (7) defines `ccλ` for `λ ∈ [0, 1]`.

A consequence STATUS does not state: at `λ ≡ 1` Theorem 19 fails too, since then Fix is the set of
all cochains. `χ′` itself is fixed and not a global section, because `δ_y ≠ (V)_# δ_1`.

Verdict: **CONFIRMED**. Severity: secondary result, at a boundary value.

## D5. Theorem 19, "Fix ⊆ Γ"

Paper: "Theorem 19 Let G be a consistent CAN … Then, Fix(ccλ(id, L)) = Γ(G; E), with λ ∈ [0, 1]^N."
Proof "⇒": "By Lem. 18, χi = L(χ)|i … Hence, starting from Eq. (22) … χi = ccwj P_{Vij(Xj)}
(embedding edges) and χk = ccwi P_{Vki(Xi)} (abstraction edges)" (Eq. 66).

**Two nodes, α = 1** (`TwoNodesCK.fixed_not_section`). Here `V = (3/5, 4/5)ᵀ`, the cochain is
`(δ_{(4/5,−3/5)}, δ_0)` and `Vᵀ(4/5, −3/5) = 0`. With `α = 1` the edge CK is the fine CK, so `L` keeps
the fine CK and gives the coarse node `Vᵀ_#` of it, which is `δ_0`. The cochain is fixed for every
`λ`. It is not a section, since `V_# δ_0 = δ_0 ≠ δ_{(4/5,−3/5)}`. I re-derived this by hand.

**Chain, every α and λ** (`ChainCK.fixed_not_section`, `not_theorem19Converse`). The middle node `b`
puts weight 1 on edge `ab` and 0 on edge `bc`. The cochain is `((V_ab)_# δ_y, δ_y, δ_0)`. I re-derived
each node by hand. At `a`, the edge mixes two copies of `(V_ab)_# δ_y`. At `b`, `V_abᵀ V_ab = I` returns
`δ_y`. At `c`, `V_bcᵀ y = 0` and `V_bcᵀ V_bc = I` give `δ_0`. So `L(χ) = χ`. The edge `bc` fails Eq. 27.

**Readings that might save the theorem.**

* "Gaussian CK must be non-degenerate." This does not help. At `α = 1` on two nodes, any
  non-degenerate Gaussian at the fine node with its abstraction at the coarse node is fixed. A
  section needs fine CK supported on `Im V`, a line. On the chain, take `χ_c = N(0, s²)`, `χ_b` any
  non-degenerate Gaussian with `V_bcᵀ Σ_b V_bc = s²`, and `χ_a = (V_ab)_# χ_b`. It is fixed for every
  `α, λ` and not a section. (These two variants are my hand arguments, not Lean.)
* "Parameters lie in the open ranges." The paper prints closed ranges, and Section 6.7 explicitly
  uses `α_e = 1` and `β_{i,e} = 0`. Under open ranges with every weight positive the question is
  open (`Theorem19ConversePositive`, stated, not proved). I found no counterexample there.
* "For some λ" versus "for all λ". Both counterexamples are fixed for every λ, so this reading
  changes nothing.

Verdict: **CONFIRMED** for every parameter value the paper prints and discusses. The proof step
Eq. (66) ignores edges with zero assimilation weight and the `α = 1` collapse. Severity: headline
result of Section 6.5. A repair restricted to interior parameters may hold; that is not established.

## D6. Theorem 20, "⇒"

Paper: "Theorem 20 Consider a consistent and connected G, and let h be the dimension of the coarsest
MCMN. Then, Fix(ccλ(id, L)) ≠ ∅ ⇐⇒ 0 < dim(ker L) ≤ h." Proof: "Since χ is a non-trivial global
section, there exists at least a point … hence K ≠ {0}".

In any consistent CAN the all-`δ_0` cochain is a global section (`isGlobalSection_dirac_zero`), hence
fixed by Theorem 19 "⇐" (proved: `isFixed_of_isGlobalSection`). So the left side always holds, and
the theorem claims `dim ker L > 0` for every consistent connected CAN. The wedge has `dim ker L = 0`
(`Examples.Wedge.finrank_globalSections_eq_zero`). I checked that `(2/3, 2/3, 1/3)` is a unit vector
outside the span of `e₁` and `(0, 3/5, 4/5)`, so the two images meet only at zero. The wedge meets
every listed hypothesis. `Theorem20Forward` encodes the printed statement faithfully.

**Readings that might save the theorem.**

* "MCM_N lies above every node." Then Def. 7 gives `dim ker L ≥ h > 0` and the direction is trivial.
  This reading conflicts with Theorem 17, which treats reachability from `MCM_N` as a condition, and
  with Example 5, which has two maximal nodes. I reject it, as STATUS does.
* "Fix contains a **non-trivial** element." The proof's wording suggests this reading. I checked the
  wedge under it by hand (not in Lean).
  - At `α_e = 1`, any fine CK `μ` with coarse CK `(V_L)ᵀ_# μ` and `(V_R)ᵀ_# μ` is fixed. So
    non-trivial fixed points exist while `dim ker L = 0`. The reading still fails at a parameter value
    the paper endorses.
  - With `0 < α < 1`, `λ < 1` and both fine weights positive, the fine CK must satisfy
    `μ = β_1 (P_L)_# μ + β_2 (P_R)_# μ`, where `P_L` and `P_R` are the projections onto the two
    images. Apply this to the bounded increasing function `arctan |x|`. It forces `P_L x = P_R x = x`
    almost surely, so `x ∈ Im V_L ∩ Im V_R = {0}`. The only fixed probability cochain is trivial, and
    the wedge does not refute this reading at interior parameters.

Verdict: **CONFIRMED** for the printed statement. Under the "non-trivial" reading it is still false at
`α_e = 1`, but the wedge does not refute it at interior parameters. Severity: headline result of
Section 6.5. A one-word repair plus interior parameters may rescue it. Its proof would then rest on
the open interior case of D5.

## D7. Equation (33)

Rendered page 24:

> aii = λi + (1 − λi)( Σ_{e∈⋆(i)⁻} βij αij + Σ_{e∈⋆i⁻} βij (1 − αji) ); bij = (1 − λi)βij(1 − αij);
> cij = (1 − λi)βij(1 − αji).

The second sum repeats `⋆i⁻`. After the index is fixed to `⋆(i)⁺`, the abstraction part of `a_ii` and
`c_ij` carry the same factor `β_ij(1 − α_ji)`. By Eqs. 19 and 22, the coarse node keeps `1 − α` of its
own CK and takes `α` of the abstracted fine CK. The two weights must sum to `β_ij`. Equal factors
can do that only when `α_ji = 1/2`. Section 6.7 writes `ᾱ12` for the coarse node's weight, so
`α_ji` might mean `1 − α_ij`. Under that convention `c_ij` becomes right and `a_ii` becomes wrong.
Either way one entry is wrong and Eq. (34) fails in general. The text also says C has "entries
bij"; it should say `c_ij`.

Verdict: **CONFIRMED**, independent of the index convention. Severity: proof only. The convergence
argument uses only row-stochasticity, which the correct shares satisfy.

## D8. Theorem 25: Eqs. (36), (91) and (38)

Paper: "Theorem 25 Consider a consistent and connected G and let Fix(ccλ(id, L)) ≠ ∅. Then, if aii ≠
0 for each i ∈ [N], Eq. (35) converges to a global section χ⋆ where: M⋆ has elements µ⋆i = u^i_i;
where u^i … is an eigenvector in the k-dimensional kernel of the normalized Laplacian ker L̃, i.e.
L̃ = D^{−1/2} L D^{−1/2}; S⋆ has elements Σ⋆n ∈ {Σ | Σ = ½(u^i_n u^{j⊤}_n + u^j_n u^{i⊤}_n); (i, j) ∈
[k] × [k] and i ≤ j}." Proof: "ui = D^{1/2} vi is an eigenvector of L̃ with null eigenvalue. As such,
for each i ∼ j ∈ E, it holds ui = Vij uj."

**Means (D8a).** On the chain (degrees 1, 2, 1), `u = D^{1/2} v` scales the middle node by `√2`, so
`u_b = √2 V_bc u_c ≠ V_bc u_c`. Lean proves `u ∈ ker L̃` (`normalizedLaplacian_u`), `u ∉ Γ`
(`u_not_mem`), and `M u ≠ u` for heat shares with `γ = 1/4` (`u_not_fixed`). I re-derived by hand
that `α = 1/2`, `β = 1` at the ends, `β = (1/2, 1/2)` in the middle, `λ = (1/2, 0, 1/2)` give these
shares from Eqs. 19, 20 and 28 (ends keep 3/4, the middle keeps 1/2, each edge share is 1/4). The
true limit lies in `ker L`. When degrees differ, a non-zero section is never in `ker L̃`. The garbled
index in "µ⋆i = u^i_i" is a further defect. The Lean reading, "the limit means form a vector of
`ker L̃`", is the only coherent one I found.

**Covariances (D8b).** On the chain, `N(0, s² v_n v_nᵀ)` at every node is a measure-level global
section, so the dynamics stays there for every choice of parameters (Theorem 19 "⇐"). Its limit
covariance is `s² v_n v_nᵀ`. With `k = 1`, Eq. 38 asks for one kernel vector `u` of `L̃` with
`Σ_n = u_n u_nᵀ` at every node. Since `u = c D^{1/2} v`, this needs `c² = s²` at `c` and `2c² = s²`
at `b`, so `s = 0`. `Chain.not_eq38` proves exactly this. `Eq38Holds` uses one common basis for all
nodes, which is how the paper's sentence reads ("supported on the same k-dimensional latent
subspace").

**Readings that might save Eq. 38.**

* *Span instead of membership* ("those u^{ij} form a basis for the eigenspace", as the proof says).
  With `k = 1` the span is `{c' u uᵀ}`, and positive `c'` is absorbed into `u`, so the Lean result
  covers this reading too.
* *A different basis at each node.* Then each node alone can be matched. This contradicts the
  shared-subspace reading, so I reject it.
* *`ker L` in place of `ker L̃`.* Then the chain example is fine. As a membership claim it still fails
  for `k ≥ 3`: a latent identity covariance gives `Σ_n = B_n B_nᵀ` of rank `k`, while
  `½(a bᵀ + b aᵀ)` has rank at most 2. The paper's own remark that the `i ≠ j` matrices "in general,
  have rank k" is wrong for the same reason. Only "span, with a basis of `ker L`" is correct, and that
  is not what is printed.

A side remark, not claimed by STATUS: Eq. (92) is exact for raw second moments. For mixture
covariances it omits the spread of the component means. It is exact only when the means agree, for
example centered CK. The chain counterexample is centered, so this does not affect D8b.

Verdict: **CONFIRMED** for both parts. Convergence itself holds (`meanDynamicsConverges`; the
Gerschgorin argument alone does not give it). The description of the limit is wrong. Severity:
headline result.

## D9. Example 5, Eq. (39)

The printed rows are `(0.83, 0, 0.56)` and `(0, 0.29, 0.96)`. Their squared norms are `1.0025` and
`1.0057`, so these are not exact Stiefel matrices. They read naturally as two-decimal roundings of
unit vectors. Example 5 also has `d2 = d3 = 2`, against the "w.l.o.g." assumption.

Verdict: **CONFIRMED** literally, but it is a rounding artifact. Severity: typo.

---

# Part 2: Zhu et al., Constructive Causal Abstraction

## Definitions the claims depend on

* "Assumption 1 (Unique solutions). For every n ∈ N, the equation x = f(x, n) has a unique solution.
  The same holds for all intervened structural equations considered in this paper."
* "Definition 3 (Implementation). … an implementation of īk̄ with respect to (p, q) is a micro-level
  intervention i_{υ⁻¹(k̄)} : X_{υ⁻¹(k̄)} → X_{υ⁻¹(k̄)} s.t.: 1. Macro-target: pk̄ ∘ i = īk̄ ∘ pk̄.
  2. Noise preservation: q(s^(i)(n), n) = q(s(n), n) for all n ∈ N."
* "Definition 5 … 2. For every implementation i of any macro-intervention ī: p ∘ s^(i)(n) =
  s̄^(ī)(q(s(n), n)) for all n."
* Eq. (4): "p ∘ f(x, n) = f̄(p(x), q(x, n)) for all (x, n)."

Lean (`SCM.lean`, `WellDefined.lean`): `SCM.intervene i` is `i ∘ f`. `IsImplementation` has the
macro target, noise preservation, and unique solvability of the intervened micro model (Assumption 1
for it). `MacroFactorization` is Eq. 4. `IsWellDefinedIntervention` is Def. 4. `solution` is chosen
by `Classical.epsilon`, which is meaningful only under uniqueness. The implementation acts on the
whole state; in both counterexamples there is a single macro variable whose block is every micro
variable, so this matches Def. 3.

## Z1. Theorem 4 needs uniqueness of the macro equation

Paper: "Theorem 4 … Suppose q satisfies equation 4 and Assumption 1 holds. Then for every
macro-intervention ī and all implementations i, i′ of ī … have the same effect". Proof: "This shows
p ∘ s^(i)(n) solves the intervened macro SCM with noise q(s(n), n); uniqueness (Assumption 1) gives
invariance over implementations."

Lean counterexample (`theorem4_needs_macro_uniqueness`):

* Micro state `Bool × ℤ`, no noise. The mechanism maps `(b, z)` to `(b, z + 1)` if `b`, else to
  `(b, −z)`, so the only solution is `(false, 0)`.
* The aggregation is `p = fst` and the macro noise is trivial. The macro model is `x̄ = x̄`, so Eq. 4
  holds.
* `id` and `flip : (b, z) ↦ (b, 1 − z)` both implement `ī = id`. Each intervened micro model has one
  solution, `(false, 0)` and `(true, 0)`. The macro effects differ.

I checked each step by hand. The types are `Bool`, `ℤ` and `Unit` rather than `ℝ^k`; a piecewise
real version looks routine, but I did not build it.

**The reading question.** The second sentence of Assumption 1 covers "all intervened structural
equations considered in this paper". The macro equation `x̄ = ī(f̄(x̄, n̄))` is a structural equation
the paper considers: Def. 5 and Thm 4 both write its solution `s̄^(ī)`, which presupposes
uniqueness. Under this broad reading the counterexample violates Assumption 1 (its unintervened
macro equation `x̄ = x̄` has two solutions), and Thm 4 with its proof is correct. Under the narrow
reading (Assumption 1 is about the micro `f` only, as its first sentence says) the theorem is false.

Verdict: **CONFIRMED UNDER A READING**: the narrow reading of Assumption 1. STATUS says the same.
Severity: proof only. The hypothesis needs explicit wording; the result is right once it is there.

## Z1′. Theorem 2 needs uniqueness of the macro equation

Paper: "Theorem 2 … every macro-intervention ī that has at least one implementation is well-defined.
For any implementation i of ī: p ∘ s^(i)(n) = s̄^(ī)(q(s(n), n)), with s̄^(ī) = (I − Ā)⁻¹". Proof:
"By Assumption 1, this solution is unique".

Lean counterexample (`theorem2_needs_macro_uniqueness`): `x₀ = x₁ + n₀`, `x₁ = n₁`, `P x = x₀`,
`Ā = I`. Then `q = (x₁ − x₀) + n₀` vanishes at every solution, and every `(x₀, x₁) ↦ (x₀, x₁ + c)` is an
implementation of `ī = id` with macro effect `n₀ + n₁ + c`. I re-derived this by hand. It uses `ℚ`,
which transfers to `ℝ` unchanged.

Here `I − Ā = 0`, and the statement's own formula `(I − Ā)⁻¹` presupposes invertibility. So this
instance lies outside an implicit hypothesis of Theorem 2, as STATUS concedes. With `I − Ā`
invertible, a non-shift `ī` can still make the macro equation non-unique. For example, `k̄ = 1`,
`Ā = 1/2`, `ī(y) = 2y` gives `x̄ = x̄ + 2n̄`. But then the macro noise `q(s(n), n) = ½ P s(n)` is not
identically zero, so no implementation exists and the theorem holds vacuously. I found no
counterexample with `I − Ā` invertible, and neither did STATUS or the second reviewer.

Verdict: **CONFIRMED UNDER A READING** (narrow Assumption 1, and `I − Ā` singular allowed).
**UNVERIFIED** when `I − Ā` is invertible. Severity: proof only.

## Z2. Theorem 2's formula

The printed equation is `p ∘ s^(i)(n) = s̄^(ī)(q(s(n), n))` with `s̄^(ī) = (I − Ā)⁻¹`, for every `ī`. A
hand check: `k = k̄ = 1`, `A = 0`, `P = 1`, `Ā = 0`, so `q(x, n) = n`. The shift `i(x) = x + c`
implements `ī(x̄) = x̄ + c`: the macro target holds, and `q(s^(i)(n), n) = n = q(s(n), n)`. Its effect
is `n + c`, while `(I − Ā)⁻¹ q = n`. They differ for `c ≠ 0`. Lean proves the correct shift formula
`(I − Ā) x̄ = q(s(n), n) + c̄` (`theorem2_shift`). The proof in C.2 clearly intends `s̄^(ī)` as the
solution map of the intervened macro model, so the intent is recoverable.

Verdict: **CONFIRMED**. The formula as printed is false for every non-zero shift. Severity: headline
theorem, but a notational error with obvious intent.

## Z3. The proof of Proposition 1

Paper C.1, headed "Proof of Theorem 1": "The kernel condition implies that the rows of (qx qn) lie in
the row space of (P 0) and P(A I). … Comparing the noise block gives qn = CP; since P is full-rank, C
must be invertible." `Ker M ⊆ Ker N` puts the rows of `N = P(A I)` in the row space of `M`, so the
printed inclusion is reversed. `C = 0`, `q_n = 0` satisfies `q_n = CP`. Lean proves the correct
direction (`kernelCondition_iff_exists`) and that `C` is bijective (`noiseCoefficient_bijective`).
The heading should say Proposition 1.

Verdict: **CONFIRMED**. Severity: proof only.

## Z4. Proposition 1 and the reading of Equation (1)

If Eq. (1) is required only at micro solutions, `q + cP(x − Ax − n)` with `c ≠ 0, 1` also satisfies
Eq. (2) and Eq. (1) (`proposition1_needs_structural_reading`). Under the structural reading, which
the words "structural equation Ā" and Eq. (4) support, Eq. (1) alone forces Eq. (3)
(`macroEquation_iff`). The second reviewer adds that the two noises differ off the solution set,
and noise preservation evaluates `q` exactly there.

Verdict: **CONFIRMED UNDER A READING** (Eq. 1 at solutions only). Under the authors' likely
structural reading, Prop. 1 is right and Eq. (2) is redundant. Severity: secondary result.

## Z5. Definition 5 and "any macro-intervention"

Criterion 2 uses `s̄^(ī)` for every `ī`. This is ill-defined when the intervened macro equation has
several solutions. Remark 2 is proved only for shifts. This is the same issue as Z1, at the level
of the definition.

Verdict: **CONFIRMED UNDER A READING** (narrow Assumption 1). Severity: secondary result.

## Z6. Theorem 3

C.3: "Under Assumption 3, k ≥ 2k̄, and Assumption 4 ensures the 2k̄ constraints are independent.
Hence the system has a solution space of dimension k − 2k̄ > 0." At `k = 2k̄` the dimension is `0`
(one point), so "`> 0`" is wrong but existence survives. The literal Assumption 4 implies Assumption
3 (`assumption4_implies_assumption3`). A weaker disjointness assumption suffices
(`theorem3_of_disjoint`).

**New counterexample under the block reading of Def. 3** (found by the second reviewer, not in Lean).
Take `k = 4`, `k̄ = 2`, blocks `{x0, x1}` and `{x2, x3}`, `P = [[1,1,0,0],[0,0,1,1]]`, `Ā = 0`, and
acyclic `A` with `x1 = 2x0`, `x2 = x0 + 3x1`, `x3 = 5x0 + x1 + 2x2`. I recomputed this with an exact
integer script:

* `M = PA(I − A)⁻¹ = [[2,0,0,0],[28,10,2,0]]`, and `det [P; M] = −4`, so Assumptions 1 to 4 hold.
* An implementation of `c̄ = (1, 0)` on block 1 alone adds `e = (d0, d1, 0, 0)` with `d0 + d1 = 1`.
  Noise preservation needs `M e = (2d0, 28d0 + 10d1) = 0`, so `d0 = d1 = 0`, a contradiction.

The whole-space shift `δ = (0, 1, −5, 5)` exists. Theorem 3 therefore holds when implementations may
act on every micro variable, as its proof assumes, and fails when they must act on one block, as
Def. 3 says.

Verdict: **CONFIRMED**. Severity: proof only for the count and the redundant assumption. Under the
block reading of Def. 3, the existence theorem itself fails, which is a headline-level problem.

## Z7. Least squares and zero conditional mean

Paper, Section 5 end: "Least-squares-fitting-with-intercept learns a macro model such that residuals
qaudit have zero conditional mean under the fitting distribution (Section 7.1)". Section 7.3:
"Requiring q to have zero mean given the macro cause".

The data `x̄ = (−1, 0, 1)`, `y = (1, 0, 1)` give the unique fit slope `0`, intercept `2/3`, and
residuals `(1/3, −2/3, 1/3)`; I recomputed this exactly. The residual given `x̄ = 0` is `−2/3`.
`conditional_mean_counterexample` proves that every least-squares fit has residual `−2/3` there, and
`counterexample_fit` shows a fit exists. `IsLeastSquaresFit` is the plain sum-of-squares minimizer
with intercept, one output coordinate at a time. That is faithful, since the 28-logit fit separates
by coordinate.

**Readings that might save the claim.** A correctly specified linear conditional mean would make
the claim true, but nothing assumes it. A two-valued macro variable would also make it true
(`conditional_mean_zero_of_two_values`). The case study writes "G = 0 is male and G = 1 female" and
`ī(g) = 1 − g`, but `G(h)` is the output of a learned probe and may be continuous. Whether the case
study is affected is **UNVERIFIED**.

Verdict: **CONFIRMED** for the general claim. Severity: example / discussion. No theorem depends on
it.

## Z8. The conclusion versus Section 6

Section 6: "While a unique form for q is generally unavailable, the well-definedness result extends".
Conclusion: "In the linear case, q admits a unique form and … the well-definedness of causal effects.
In the nonlinear case, the same uniqueness holds". If "the same uniqueness" means a unique `q`, it
contradicts Section 6. If it means unique intervention effects, there is no conflict. The second
reading is at least as natural, since "well-definedness of causal effects" comes right before.

Verdict: **CONFIRMED UNDER A READING** (unique form of `q`). Severity: wording.

## Z9. Broken references in Appendix C.5

Verbatim: "Under Appendix 6, sT is the intervened solution map", "By Appendix 6, n = n′", and
"Suppose the conditions of Appendix 5 hold". The appendices are lettered. These mean Assumption 6
and Theorem 5.

Verdict: **CONFIRMED**. Severity: typo.

## Z10. The missing "= 0"

Verbatim: "must satisfy 1. Σk δk = δ̄, and 2. Σk (αk − β)δk." Condition 2 has no relation. Holding
`q = Σ(αk − β)Xk + N_Y` fixed needs `Σ(αk − β)δk = 0`.

Verdict: **CONFIRMED**. Severity: typo.

---

## What I did not verify

* That Dirac and Gaussian CK on the counterexample networks come from mixtures satisfying Eq. (11)
  is a hand argument, as STATUS says. Lean networks do not carry CK.
* The non-degenerate versions in D5, the "non-trivial" analysis in D6, the rank remark and the
  Eq. (92) remark in D8b, the hand example in Z2, and the `ī(y) = 2y` example in Z1′ are my hand
  arguments, not Lean.
* The Z6 block counterexample is checked by script and by hand, not in Lean.
* For Z3 to Z6 and Z8 to Z10 I did not re-read the Lean myself. I rely on the second reviewer's report
  plus the spot checks listed in the summary.
