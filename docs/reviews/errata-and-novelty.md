# Errata and novelty check

Checked on 2026-12-11. This note asks two things before anyone writes to authors. (A) Is each error in
`docs/FINDINGS.md` still printed in the latest version of its paper? (B) Are the new results already in
the literature? Mattenet's thesis is out of scope and was not searched for.

## How the check was done

We downloaded the latest arXiv version of every paper into a scratch folder and extracted its text. We
compared each download with the copy in `papers/`. Every local copy that exists is byte-identical to the
latest arXiv version. Three papers have no local copy (2509.04664, 2502.15276, 2505.22968); we read
their latest arXiv versions directly. We then opened each passage named in `docs/FINDINGS.md` and the
`STATUS.md` files and quoted it below. Where a journal or conference version was reachable, we opened
it too. We queried Crossref for correction notices on every DOI we found. None was registered.

Quotes come from `pdftotext` output. Some symbols are normalised (for example `⊗` and `ε`), and
displayed formulas are flattened onto one line.

## Versions

| Paper | Latest arXiv | Local copy | Journal or conference version | Erratum |
|---|---|---|---|---|
| Geiger et al., Causal abstraction | 2301.04709v4, 8 May 2025 | v4, identical | JMLR 26(83):1-64, 2025. Opened; text matches v4 apart from layout | none found |
| Lorenz and Tull | 2602.16612v1, 18 Feb 2026 | v1, identical | ACT 2026 extended abstract only. Opened; it does not restate Theorem 51 | none found |
| Zhu et al., Constructive causal abstraction | 2611.31795v1, 24 Nov 2026 | v1, identical | none found | none found |
| D'Acunto et al. | 2509.25236v3, 28 Apr 2026 | v3, identical | none found | none found |
| Bradley and Vigneaux | 2501.06662v2, 24 Nov 2025 | v2, identical | TAC 44(37):1256-1281, 2025. Opened; passages identical | none found |
| Bradley, Terilla and Vlassopoulos | 2106.07890v2, 18 Nov 2021 | v2, identical | La Matematica 1(2):551-580, 2022, doi 10.1007/s44007-022-00021-2. Paywalled; **not opened** | none on Crossref |
| Kalai et al. | 2509.04664v1, 4 Sep 2025 | none | No venue confirmed. OpenAI's PDF (3 Sep 2025) opened; same text | none found |
| Skalse et al. | 2209.13085v2, 5 Mar 2025 | v2, identical | NeurIPS 2022 proceedings PDF. Opened; statements identical | none found |
| Karwowski et al. | 2310.09144v1, 13 Oct 2023 | v1, identical | ICLR 2024 proceedings PDF. Opened; Theorem 1 identical | none found |
| Bakirtzis, Savvas and Topcu | 2208.13687v3, 7 Sep 2025 | v3, identical | JMLR 26(130):1-37, 2025. Opened; passages identical | none found |
| Cruttwell et al. | 2103.01931v2, 13 Jul 2021 | v2, identical | ESOP 2022, LNCS 13240:1-28 (author copy at UCL Discovery). Opened; same error as Example 6 | none on Crossref |
| Fong, Spivak and Tuyéras | 1711.10455v3, 1 May 2019 | v3, identical | LICS 2019, doi 10.1109/LICS.2019.8785665. IEEE copy **not opened**; arXiv v3 is marked as the LICS version | none on Crossref |
| Hedges and Rodríguez Sakamoto | 2206.04547v2, 31 Jul 2023 | v2, identical | EPTCS 380:417-432 (arXiv v2 is the EPTCS version) | none on Crossref |
| Ames, Moeller and Tabuada (Paper I) | 2502.15276v2, 30 Jul 2025 | none | Applied Categorical Structures 34:60, 22 Oct 2026, doi 10.1007/s10485-026-09881-z, open access. Opened; passages identical | none on Crossref |
| Ames, Mattenet and Moeller (Paper II) | 2505.22968v1, 29 May 2025 | none | none found | none found |
| Ghani | 2509.20932v1, 25 Sep 2025 | PDF only, identical | EPTCS 429:190-202 (arXiv v1 is the EPTCS version) | none on Crossref |

## (A) Errata: is each error still printed?

Every finding below is still printed in the latest version. No paper has changed a flagged passage, and
no published erratum was found. The one journal version we could not open is the La Matematica
version of Bradley, Terilla and Vlassopoulos.

### Geiger et al. (2301.04709v4 and JMLR 2025)

1. **Definition 8 and infinitely many variables. Still present.** "When M is acyclic, there is a
   single solution and we use Solve(M) to refer interchangeably to a singleton set of solutions and its
   sole member". Definition 2 does not ask the variable set to be finite: "We use V to denote a fixed
   set of variables". Section 2.7 uses a "(countably) infinite" model.
2. **Example 4, value merge. Still present.** "Define δY∗ : R2 → {0, 1} where δY∗ (y1 , y2 ) =
   1[y1 ≥ 0] ... After value merge with δ, the mechanism of Y∗ is FY∗ (x1 , x2 ) = 1[x1 ≥ x2 ] and the
   mechanism of Z is FZ (x1 , x2 , y∗ ) = y∗ · x1 + (1 − y∗ )x2."
3. **Theorem 21 and the identity. Still present.** "Suppose Ψ0 is a set of atomic soft interventions
   with signature Σ. Let Ψ be the closure of Ψ0 under function composition. Then (Ψ, ◦) is an
   intervention algebra."
4. **Section 2.6 network and its closed form. Still present.** Figure 2 still prints
   "W3 ReLU(W2 ReLU(W1 [a, b, c, d])) = [||a − b| − |c − d|| − (1 − ε)|a − b| − (1 − ε)|c − d|, 0]"
   with the same weights. The mechanism line "FOTrue (h2 ) = ReLU((h3 W3 )1 )" also still has `h3`.
5. **Example 5. Still present.** It still says "X1∗ and X2∗ that take on values {0, 10, 20, . . . }",
   computes with "x1 %10", takes "P ... uniform over hard interventions targeting exactly X1 and X2"
   over all naturals, and ends with "= 4.5".
6. **Section 3.5 ablation. Still present.** τ still "simply sets Z to be 0 exactly when the low-level
   input determines the value of the model component H", with no condition that the ablation changes H.
7. **Sparse autoencoders. Still present.** "Given a sparse autoencoder that perfectly reconstructs the
   activations, i.e., one with a reconstruction loss of zero, we can view the encoder and decoder as the
   bijective translation". The text still has "k ≫ n" features.

### Lorenz and Tull (2602.16612v1)

1. **Proposition 67 and Theorem 51 in CD(S). Still present.** Definition 50 still asks for
   "extra-simple and full, when using the free cd-category S = CD(S)". The proof of Proposition 67
   still says "note that every diagram π^S(c_X) involves no discarding, since it normalised and fullness
   ensures that every input to the diagram has a path to an output." Theorem 51 still states the
   equivalence with "being simple, extra-simple, or extra-simple and full, depending on the choice of
   structure type."
2. **Proposition 18 and injectivity. Still present.** The proof still opens "Surjectivity holds by
   construction and consistency directly from naturality of the downward abstraction".
3. **Corollary 30, chosen input. Still present.** "Alternatively, apply Proposition 18 with
   QH = Inc(VH), QL = Inc(VL). For Q = Inc(S1 , . . . , Sn ) we take ZQ = S1 ⊗ · · · ⊗ Sn ."
4. **Example 27 range. Still present.** "G1 is valued in [1, 33]".

### Zhu et al. (2611.31795v1)

1. **Theorems 2 and 4 need macro uniqueness. Still present, with a caveat.** The proof of Theorem 4
   still ends "uniqueness (Assumption 1) gives invariance over implementations." Assumption 1 reads
   "For every n ∈ N , the equation x = f (x, n) has a unique solution. The same holds for all intervened
   structural equations considered in this paper." The second sentence could be read to cover the
   intervened macro equations. The repo's STATUS says so too. Authors may answer that this reading was
   intended, so the finding is best raised as an unclear hypothesis.
2. **Theorem 2 formula. Still present.** "p ◦ s(i) (n) = s̄(ī) (q(s(n), n)), with s̄(ī) = (I − Ā)−1".
3. **Theorem 3 dimension count. Still present.** "Under Assumption 3, k ≥ 2k̄, and Assumption 4 ensures
   the 2k̄ constraints are independent. Hence the system has a solution space of dimension k − 2k̄ > 0."
4. **Least squares and zero conditional mean. Still present.** "Least-squares-fitting-with-intercept
   learns a macro model such that residuals qaudit have zero conditional mean under the fitting
   distribution (Section 7.1)."

### D'Acunto et al. (2509.25236v3)

Version 3 is a major revision ("added convergence proof for CK diffusion dynamics"). The repo's
equation numbers match v3.

1. **Lemma 18 at λ = 1. Still present.** "Let χ ∈ Fix (ccλ (id, L)), with λ ∈ [0, 1]^N . Then,
   χ = L(χ)."
2. **Theorem 19. Still present.** "Fix (ccλ (id, L)) = Γ (G; E) , with λ ∈ [0, 1]^N . (29)"
3. **Theorem 20. Still present.** "Fix (ccλ (id, L)) ≠ ∅ ⇐⇒ 0 < dim (ker L) ≤ h . (30)"
4. **Eq. (33). Still present.** The `a_ii` formula still sums over `⋆(i)−` twice, and
   "cij = (1 − λi )βij (1 − αji )". The text after Eq. (35) still says C has "entries bij".
5. **Theorem 25, Eq. (38). Still present.** "Σ⋆n ∈ {Σ ∈ R^{dn×dn} | Σ = ½(uin ujnᵀ + ujn uinᵀ);
   (i, j) ∈ [k] × [k] and i ≤ j} . (38)"
6. **Example 5 matrices. Still present.** Eq. (39) still prints the rows "0.83 0 0.56" and
   "0 0.29 0.96".

### Bradley and Vigneaux (2501.06662v2 and TAC 2025)

1. **The t → 0 limit. Still present.** "for a maximally random LM, we have limt→0 Mag(tM) =
   (1 − n) · #(ob(M) \ T (⊥)) + #(T (⊥)), which is negative (since n > 1, unless † is the only token
   besides ⊥)." Same sentence in TAC.
2. **Size functions. Still present.** "For V = [0, ∞], every size function is of the form
   ∥x∥t = e−tx for some t ∈ R ∪ {∞}." Same sentence in TAC.
3. **Conjecture of Section 3.15. Still open in the paper.** "We conjecture that higher homology groups
   vanish. If this is the case, Equation (14) would also follow Proposition 3.14." Same in TAC.

### Bradley, Terilla and Vlassopoulos (2106.07890v2)

1. **Section 4.4, enriched Cartesian closure. Still present in arXiv v2.** "The equality
   L̂(h_c, [f, g]) = L̂(h_c × f, g) for all representables h_c implies equality for all copresheaves h:
   L̂(h × f, g) = L̂(h, [f, g]). That is, [f, g] serves as an internal-hom for L̂ making it enriched
   Cartesian closed."
2. **Equation (8) and Section 5. Still present in arXiv v2.** "(8) π(z|y)π(y|x) = π(z|x) for all texts
   x, y, z and so satisfies the required inequalities (3) and (4) with equalities." And for M: "As was
   the case in L, both inequalities in M are in fact equalities."

The La Matematica version (2022) postdates arXiv v2 and is paywalled. We did not open it. Its status
is **unverified**.

### Kalai et al. (2509.04664v1)

1. **"t = 0.75 (penalty 2)". Still present.** "There are several natural values of t including t = 0.5
   (penalty 1), t = 0.75 (penalty 2), and t = 0.9 (penalty 9)." The formula two lines above is
   "mistakes are penalized t/(1 − t) points".
2. **Behavioral calibration. Still present.** The behavior optimal for all targets is "outputting IDK
   among examples where its correctness probability is greater than the target."

A seminar listing calls this work "Nature, 2026". We found no Nature article or DOI, so no journal
version was checked.

### Skalse et al. (2209.13085v2 and NeurIPS 2022)

1. **Theorem 2. Still present.** "For any MDP \ R, any finite set of policies Π̂ containing at least two
   π, π′ such that F(π) ≠ F(π′), and any reward function R1, there is a non-trivial reward function R2
   such that R1 and R2 are unhackable but not equivalent."
2. **Corollary 3. Still present.** "For any finite set of policies Π̂, any environment, and any reward
   function R, if |Π̂| ≥ 2 and J(π) ≠ J(π′) for all π, π′ ∈ Π̂, then there is a non-trivial
   simplification of R." Its proof still says "This means that dim(F(Π̂)) ≥ 2."
3. **Theorem 3. Still present.** "there is a non-trivial simplification of R iff dim(Z1 ∪ · · · ∪ Zm) ≤
   dim(F(Π̂)) − 2, where dim(S) is the number of linearly independent vectors in S."

Version 2 only fixed a typo in Figure 1, a code link and the abstract. A third party has published the
Theorem 2 correction (see B3).

### Karwowski et al. (2310.09144v1 and ICLR 2024)

1. **Theorem 1 for θ > π/2. Still present.** "Let R1 be any reward function, let θ ∈ [0, π] be any
   angle, and let πA , πB be any two policies. Then there exists a reward function R0 with
   arg(R0 , R1 ) ≤ θ and JR0 (πA ) > JR0 (πB ) iff (JR1 (πB ) − JR1 (πA )) / ||η^πB − η^πA|| <
   sin(θ)||Mτ R1||". The ICLR proceedings PDF prints the same statement.

### Bakirtzis, Savvas and Topcu (2208.13687v3 and JMLR 2025)

1. **Proposition 24 as a pushout. Still present.** "which is simultaneously a pullback and pushout
   diagram in MDP; that is, M◦12 = M◦1 ×M M◦2 and M = M◦1 ∪M◦12 M◦2." The proof still ends "The
   reasoning for the pushout is analogous."
2. **Theorem 25. Passage unchanged.** "Suppose that a zig-zag diagram is forward-moving and the optimal
   value function of Cn is monotonic as above. Then, following the optimal policy πi on each component
   Mi gives an optimal policy on the composite MDP Cn." This finding concerns the reading of "the
   optimal policy πi". The repo shows the standalone reading fails and the continuation reading holds.

### Cruttwell et al. (2103.01931v2 and ESOP 2022)

1. **Example 3.4 sign. Still present in both.** arXiv v2: "R[e](bt, bp, α) = α · (bp − bt, bt − bp)."
   The ESOP version prints the same formula in its Example 6: "R[e](bt , bp , α) = α · (bp − bt ,
   bt − bp )".

### Fong, Spivak and Tuyéras (1711.10455v3)

1. **Quotient by differentiable bijections. Still present, and already known.** "We call two such pairs
   (P, I), (P′ , I′ ) equivalent if there exists a differentiable bijection f : P → P′ such that for all
   p ∈ P and a ∈ A we have I′ ( f (p), a) = I(p, a)." Cruttwell et al. (2103.01931v2, Section 7) already
   say: "We also correct a small issue in Theorem III.2 of [Fong et al. 2017]. There, the morphisms of
   Learn were defined up to an equivalence ... but, unfortunately, the functor defined in Theorem III.2
   does not respect this equivalence relation." The repo's contribution is a formal proof, not the
   observation.

### Hedges and Rodríguez Sakamoto (2206.04547v2 = EPTCS 380)

1. **Example 5 and Figure 1. Still present.** "a value improvement step would leave the policy unchanged
   while updating V to π # λ # V , which differs with V only at (0, 1) ↦ β." Section 2.4 still says
   "the transition function prevents the agent from moving outside the boundary" and gives no terminal
   state.

### Ames, Moeller and Tabuada, Paper I (2502.15276v2 and ACS 2026)

All three passages are identical in the journal version.

1. **"Positive definite in the usual sense". Still present.** "Per Definition 8, V : E → R≥0 is
   positive definite if there exists class K maps α, ᾱ such that: α(∥x∥x∗ ) ≤ V (x) ≤ ᾱ(∥x∥x∗ ). It is
   well-known that this is equivalent to V being positive definite in the usual sense."
2. **Proposition 2. Still present.** "x∗ ... is stable if and only if there exists a function
   V : E → R≥0 satisfying: (i) V is positive definite: V (x) ≥ 0 and V (x) = 0 iff x = x∗. (ii) ...
   V (F (x)) − V (x) ≤ 0."
3. **Footnote 2. Still present.** "These are actually equivalent, but we only provide the proof for the
   direction stated above." The footnote is about continuous time. The repo refutes only the
   discrete-time analogue.

### Ames, Mattenet and Moeller, Paper II (2505.22968v1)

1. **Example 4.8 order. Still present.** "D3: (posetal structure) Give P(R≥0 ) the partial order given
   by U ≤ V iff u ≤ v for all u ∈ U and v ∈ V ."

### Ghani (2509.20932v1 = EPTCS 429)

None of these is a false statement in the paper.

1. **Lemma 5.2 proof. Gap still present.** "For the second, note s ⊆ Tε s′ and t ⊆ Tε t′ ." Definition
   5.1 is an infimum: "d(s, s′ ) = (inf ε : R) (s ⊆ Tε s′ ∧ s′ ⊆ Tε s)".
2. **Lemmas 3.1 and 3.2. Unchanged.** "Tε (argmax) ⊆ 2ε−argmax" and "ε−argmax ⊆ Tε (argmax)". The repo
   sharpens these. It does not correct them.
3. **Reverse of Lemma 4.8. Unchanged.** "it is unlikely we can prove the reverse direction". The repo
   settles this open remark.

## (B) Novelty

### B1. Vanishing of H_{k,ℓ} for k ≥ 2 (Bradley and Vigneaux, Section 3.15)

**Verdict: PARTIALLY KNOWN.** No paper states, proves or refutes the conjecture for these categories.
For most language models, though, it follows at once from a published general theorem.

- Asao and Wakatsuki, "Minimal projective resolution and magnitude homology of geodetic metric
  spaces", arXiv:2408.12147 (2024), Theorem 5.11 (= Theorem 1.1). For a geodetic quasi metric space,
  ℓ > 0 and n > 0, MH^ℓ_n is free on tuples that satisfy, among other conditions,
  "¬(x_{i−1} ≤ x_i ≤ x_{i+1}) for 1 ≤ i ≤ n − 1". Here `x ≤ y ≤ z` means
  `d(x, y) + d(y, z) = d(x, z)`. We opened the paper and read the theorem and the definitions.
- **Why it applies.** In the category of texts, a distance is finite only from a prefix to an
  extension, and it adds up along prefix chains. So every tuple of finite length is a prefix chain,
  and every interior point lies between its neighbours. The basis is then empty for n ≥ 2. Each
  interval `I(a, b)` is a chain of prefixes, so the space is geodetic.
- **Limits.** Their quasi metric needs `d(x, y) = 0` only when `x = y`, and they take ℓ > 0. So the
  theorem covers models whose next-token probabilities are all below 1. It does not cover models with
  probability-1 steps, such as the deterministic model of Example 2.3, and it does not treat ℓ = 0.
  The repo's contracting homotopy covers all cases.
- **Related results (found by a delegated search; we did not re-read them).** Kaneta and Yoshinaga,
  arXiv:1803.04247 (Bull. LMS 2021), Theorem 4.4 and Corollary 4.6 identify the magnitude complex
  between fixed endpoints with the order complex of their interval, stated for metric spaces.
  Leinster and Shulman, arXiv:1711.00802, Theorem 4.24 treats degree 2 for metric spaces. Huntsman,
  arXiv:2607.23357 (2026), Theorem 7 treats unweighted layered DAGs.
- **Searched.** The Semantic Scholar citations of 2501.06662 (8 papers; none addresses the conjecture).
  arXiv search for "magnitude homology", newest 80. Web searches on the conjecture, on 2501.06662, and on
  magnitude homology of posets, DAGs and order complexes. MathOverflow had no hit. Google Scholar's
  cited-by list was blocked and was not checked. One undated emergentmind.com page lists the conjecture
  as open.

### B2. Corrected Theorem 51 of Lorenz and Tull ("box-full")

**Verdict: NOT FOUND.** arXiv still has only v1. No erratum was found. The ACT 2026 extended abstract
does not restate Theorem 51. Semantic Scholar lists two citing papers (2605.08934 and 2611.29302). The
delegated search grepped both for "Theorem 51", "Proposition 67", "full", "box-full" and
"mechanism-level". Neither corrects the paper. Web searches for an erratum, a correction, or Theorem 51
with "extra-simple" and "full" found nothing relevant.

### B3. Skalse et al.: non-collinear Theorem 2, and the off-by-one in Theorem 3

**Theorem 2: KNOWN.** Bhamidipaty, Whitammer, Abel, Kochenderfer and Ramamoorthy, "Imperfect World
Models are Exploitable", arXiv:2605.15960v3 (7 Nov 2026), NeurIPS 2026 poster. We opened the paper.
- Section 3.2.2: "we noticed that Theorem S2 requires an additional hypothesis that is not present in
  the original statement but implicitly used in the proof."
- Their Proposition 2: "On any policy set with collinear visit counts ... every non-trivial,
  non-equivalent pair of reward functions is hackable."
- Their Section 2.3 gives the corrected statement: "any finite set of policies Π whose visit counts are
  not collinear". Appendix C gives the same codimension-2 path argument as the repo.
- The repo's new parts are a concrete finite MDP and a Lean proof.

**Corollary 3 and the Theorem 3 off-by-one: NOT FOUND.** The paper above does not discuss Skalse's
Theorem 3 or Corollary 3. Its own "Corollary 3" is a different result. The delegated search filtered
334 citing papers by title. It grepped the full text of 2403.03185, 2309.15257, 2505.23445, 2510.13036,
2606.23597 and 2609.38526 for any mention of a flaw, and found none. Web searches found no thesis,
erratum or MathOverflow thread. OpenReview reviews were blocked and were not read. A LessWrong post on
the paper exists; its comments were not read.

### B4. Karwowski et al. Theorem 1 failing for θ > π/2

**Verdict: NOT FOUND.**
- The ICLR 2024 proceedings PDF keeps "θ ∈ [0, π]". We opened it.
- OpenReview (forum 5o9G4XF1LI) blocked automated access, so the reviews were not read.
- The delegated search read all 22 comments on the LessWrong / Alignment Forum post. None concerns
  θ > π/2. One comment raises a different issue about state-only occupancy measures.
- It also searched the text of the 50 citing papers that are on arXiv (57 in total). None discusses a
  flaw in Theorem 1.

### B5. Bias from dividing GRPO advantages by the group standard deviation

**Verdict: KNOWN.** We opened all three sources.
- Liu et al., "Understanding R1-Zero-Like Training: A Critical Perspective" (Dr. GRPO),
  arXiv:2503.20783, COLM 2025, Section 3.1.
  - Quote: "Question-level difficulty bias: This is caused by dividing the centered outcome reward by
    std({R(q, o1), . . . , R(q, oG)}). Questions with lower standard deviations ... are given higher
    weights during policy updates."
  - This is a weighting bias across questions.
  - Their Appendix A also notes that the mean-only advantage matches RLOO "up to a scaling factor".
- Vojnovic and Yun, "What is the Alignment Objective of GRPO?", arXiv:2502.18548, Section 2.1,
  "Groups of size two".
  - They derive "Ai = sign(ri − rj)" for G = 2.
  - They say the objective is "invariant to the absolute values of the rewards. This is due to ... in
    particular, normalisation by the standard deviation."
  - This matches the repo's G = 2 argument. They present it as GRPO optimising a pairwise preference
    objective. They do not give an explicit example where the expected gradient is not proportional
    to the true gradient.
- Bereket and Leskovec, "Uncalibrated Reasoning: GRPO Induces Overconfidence for Stochastic Outcomes",
  arXiv:2508.11800, Section 2.
  - They label std-normalised GRPO "Unbiased PG? No" and the variant without std "No (proportional)".
  - They write that GRPO "divides by the standard deviation, which is biased".

The repo's new part is an exact, machine-checked counterexample within one prompt. A delegated reviewer
noted one point we have not checked in Lean: with binary rewards and G = 2, sign(ri − rj) equals
ri − rj, so that case is only a rescaling. The counterexample needs at least three reward levels, and
the repo's own uses three responses.

## What was not checked

- The La Matematica version of Bradley, Terilla and Vlassopoulos (paywalled).
- The IEEE LICS 2019 copy of Fong, Spivak and Tuyéras. arXiv v3 is marked as the LICS version.
- OpenReview reviews for Skalse et al. and Karwowski et al. (blocked).
- Google Scholar cited-by lists (blocked).
- Any Nature 2026 version of Kalai et al. We found no record of one.
- We did not re-check the Lean proofs. This note checks only whether each printed passage is unchanged
  and whether the result is already published.
