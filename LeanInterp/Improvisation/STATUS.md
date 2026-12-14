# Status: improvisation, translation and local coherence

This folder formalizes the finite exact results of the improvisation design. The design reads
Pressing's model of improvisation (1987), Laplanche's theory of translation and Saketopoulou and
Pellegrini's Gender Without Identity (2023) through Fong and Spivak's Seven Sketches. The root
module `LeanInterp/Improvisation.lean` is imported from `LeanInterp.lean`.

Every file builds with no `sorry`, no new axiom and no `native_decide`. Everything is finite.
Every link from a theorem to the sources is our reading. No theorem is about any person.

## Summary

**Translation.** A narrative code `f : Σ → N` gives the adjunctions `f_! ⊣ f^* ⊣ f_*`. The round
trip `f^* f_!` is a closure that merges; `f^* f_*` is an interior that loses. The remainder of a
set is what the closure adds. It is empty exactly on unions of fibres. A code explains a behavior
when the behavior factors through it. A finer code leaves a smaller remainder on every set, and
single signals detect the order.

**Drive.** For a finite chain and a law `π` of full support, the driving information `D(f)` is
the average divergence between the law of the next meaning given the signal and given only the
meaning. It is nonnegative and vanishes exactly on strongly lumpable codes. Adequate partitions
(lumpable and finer than the behavior) are closed under joins, so a coarsest one exists. Its
class count is the closing capacity `m*`. A code with fewer than `m*` meanings fails to explain
the behavior or has positive drive. On the three-step cycle a binary behavior has `m* = 3`.

**Lenses.** If the played lens obeys PutGet, the played sequence is the world's orbit: the state
never enters it. So the laws belong to a description lens. A lens obeys all three laws exactly
when the state splits off a constant complement; then the state count is the cluster count times
one fibre's size. The surprise counter obeys PutGet and GetPut but not PutPut.

**Local coherence.** On a cycle, a translation family's global sections are the fixed points of
its holonomy, and a private relabeling conjugates the holonomy. The odd cycle of differences has
no global section, yet removing any one context leaves a family in which every local section
extends. The delayed ring of listeners stands still exactly at global sections. Once around, it
adds the total twist. Its seam (the set of broken contexts) moves one place per beat. Over
`ZMod 2` the number of broken contexts has the parity of the twist, so on the odd cycle of
differences the seam never vanishes. **Rigidity limit:** `Ring.lean` models exact deterministic
copying (a Johnson counter / pure shift with zero improvisation); once agents introduce genuine
stochastic improvisation, the moving seam and contextual fraction wash out (as noted in the
companion notes).

## Items

| Item | Statement | Lean name | File | Known or ours | Status |
|---|---|---|---|---|---|
| M1 | The image-preimage round trip is a closure operator | `translationClosure`, `translationClosure_apply` | `Translation.lean` | Known (Fong & Spivak 2019, `f_! ⊣ f^*`) | proved |
| M1 | The interior `f⁻¹(f_* A)` lies in `A`, with equality exactly on unions of fibres | `translationInterior_subset`, `subset_translationInterior_iff` | `Translation.lean` | Known (Fong & Spivak 2019, `f^* ⊣ f_*`) | proved |
| M1 | The image preserves unions (no generative effect) | `image_union_eq` | `Translation.lean` | Known (elementary set theory) | proved (Mathlib) |
| M1 | The remainder is empty exactly on unions of fibres | `remainder`, `remainder_eq_empty_iff` | `Translation.lean` | Elementary; remainder reading ours | proved |
| M1 | Singleton remainders are the kernel minus the diagonal | `mem_remainder_singleton_iff` | `Translation.lean` | Elementary | proved |
| M1 | `f` explains `g` iff `g` factors through `f` (with `M` nonempty) | `Explains`, `explains_iff_factors` | `Translation.lean` | Known (set-theoretic factorization) | proved |
| M1 | The driving pairs are empty iff `f` explains `g` | `drivingPairs`, `drivingPairs_eq_empty_iff` | `Translation.lean` | Elementary | proved |
| M1 | A finer code leaves a smaller remainder; the converse holds | `remainder_mono_of_refines`, `refines_iff_remainder_subset` | `Translation.lean` | Elementary | proved |
| A4 critique | A stack of `T` codes read at once is one code with kernel the meet and at most `k ^ T` meanings | `ker_sediment`, `card_range_sediment_le` | `Translation.lean` | Ours | proved |
| M2 | Gibbs' inequality when the second law may vanish where the first does | `klDiv_nonneg_of_absCont`, `klDiv_eq_zero_iff_of_absCont` | `Drive.lean` | Known (Gibbs' inequality) | proved |
| M2 | `D(f) ≥ 0` and `D(f) = 0` iff `f` is strongly lumpable (`π > 0`; `∑ π = 1` needed only to read `D` as an expectation) | `Chain.drivingInfo`, `Chain.drivingInfo_nonneg`, `Chain.drivingInfo_eq_zero_iff`, `Chain.drivingInfo_pos_of_not_lumpable` | `Drive.lean` | Known (Kemeny & Snell 1960, strong lumpability; informational-closure KL form of Bertschinger, Olbrich, Ay & Jost 2006; Pfante et al. 2014) | proved |
| M2 | `D(f) ≤ Rem(f)`; the meaning sequence can have memory | | | Ours | open (needs conditional mutual information) |
| M3 | Partition lumpability agrees with code lumpability on `ker f` | `isLumpablePartition_ker_iff` | `ClosingCapacity.lean` | Known (Kemeny & Snell 1960) | proved |
| M3 | Lumpable partitions are closed under arbitrary joins | `isLumpablePartition_sSup` | `ClosingCapacity.lean` | Known (partition lattice / lumpability) | proved |
| M3 | A coarsest adequate partition exists and every adequate one refines it | `coarsestAdequate`, `adequate_coarsestAdequate`, `le_coarsestAdequate` | `ClosingCapacity.lean` | Ours (lattice closure) | proved |
| M3 | An adequate code has at least `m*` meanings | `closingCapacity`, `closingCapacity_le_of_adequate` | `ClosingCapacity.lean` | Ours | proved |
| M3 | Below `m*`, a code fails to explain `g` or has `D > 0` | `drive_or_failure_below_capacity` | `ClosingCapacity.lean` | Ours | proved |
| M3 | Three-step cycle: `m* = 3` for a binary behavior | `cycle3_adequate_eq_bot`, `cycle3_binary_never_closes` | `ClosingCapacity.lean` | Ours (example) | proved |
| M4 | A history of narrations lowers the drive monotonically | | | Ours | open (needs conditional mutual information) |
| M5a | PutGet on the played lens makes the played sequence the world's orbit | `get_costate_of_putGet`, `get_iterate_costate_of_putGet` | `Lenses.lean` | Ours | proved |
| M5b | With PutGet on the description lens, the self describes the world's answer after each beat (direct unpacking of `PutGet`) | `Improviser`, `Improviser.describe_beat` | `Lenses.lean` | Ours (definitional from `PutGet`) | proved |
| M5c | A constant complement gives a very well-behaved lens; a very well-behaved lens has one | `ofComplement`, `veryWellBehaved_ofComplement`, `complementEquiv` | `Lenses.lean` | Known (Bancilhon & Spyratos 1981; Foster et al. 2007) | proved |
| M5c | State count = cluster count × one fibre's size | `card_eq_mul_of_veryWellBehaved` | `Lenses.lean` | Known (constant-complement product) | proved |
| M5d | The surprise lens obeys PutGet and GetPut; on 3 clusters mod 4 it fails PutPut | `surpriseLens`, `surpriseLens_putGet_getPut`, `surpriseLens_laws` | `Lenses.lean` | Ours | proved |
| M5 counts | Numbers of well-behaved lenses for small sizes | | | Ours | not formalized (enumeration) |
| M6 | Attention-blind learners follow the same path in two worlds; the worse error is at least half the target gap | `costate_eq_of_attention`, `iterate_costate_eq_of_attention`, `half_dist_le_max_dist`, `attention_gap` | `Attention.lean` | Elementary (triangle inequality) | proved |
| M6 | Full attention lets gradient learning close the gap | | | Known | not formalized |
| M7 | Enigma bound `D_r ≤ min(E, D_s)` | | | Ours | open (needs conditional mutual information) |
| M8 (coherence, odd cycle), M8b (cycle) | Local sections of a bijective family agree on overlaps; the odd cycle of differences has no global section; removing any one context, every local section extends (`1 ≤ m` ensures distinct endpoints via `sub_one_ne_self`) | `TranslationFamily.restrict_surjective`, `differCycle_no_globalSection`, `extends_off_one`, `differCycle_extends_off_one`, `sub_one_ne_self` | `CycleCover.lean` | Known (discrete flat bundle / holonomy on cycles); phrasing ours | proved for cycles |
| M8a | An incoherent family has a witness of two contexts sharing an aspect | | | Elementary | not formalized (bijective families on a cycle are always coherent) |
| M8b (general) | On any cover with contexts of size two, coherent families glue on forests | | | Known (tree cohomology) | open |
| M8c | Global sections are the fixed points of the holonomy | `TranslationFamily.holonomy`, `TranslationFamily.globalSectionEquivFixed`, `TranslationFamily.exists_globalSection_iff` | `CycleCover.lean` | Known (cycle holonomy) | proved for cycles |
| M8c | A gauge moves global sections to global sections and conjugates the holonomy | `TranslationFamily.gauge`, `TranslationFamily.isGlobalSection_gauge`, `TranslationFamily.holonomy_gauge` | `CycleCover.lean` | Known (gauge equivalence) | proved for cycles |
| M8c | Additive families: holonomy adds `∑ s`; a global section exists iff `∑ s = 0` | `additive`, `holonomy_additive`, `exists_globalSection_additive_iff` | `CycleCover.lean` | Known (abelian cycle cohomology) | proved |
| M8c, M8d | `2^{b1}` gauge classes; a reader of `S` learns `b1(S)` bits | | | Known | not formalized |
| M9a | Mayer-Vietoris count of new obstructions under gluing | | | Known | open |
| M9b | Two delayed listeners: the tensor closed by the swap is the total beat `(a, b) ↦ (r₁ b, r₂ a)` | `delayedBeat_eq` | `Ring.lean` | Ours | proved |
| M9b | Instantaneous binary listening: 2 of 16 profiles have no simultaneous play, 2 have two | `simultaneousPlays`, `mealy_counts` | `Ring.lean` | Ours | proved (decide) |
| M10 | The delayed ring is the ring lens closed by the rotation wiring | `ringLens`, `rotate`, `twistedRing`, `twistedRing_apply` | `Ring.lean` | Ours | proved (definitional) |
| M10 | Fixed points are global sections | `twistedRing_eq_self_iff` | `Ring.lean` | Ours | proved |
| M10 | `T^j` formula; once around adds `∑ s` | `iterate_twistedRing`, `iterate_twistedRing_once_around` | `Ring.lean` | Ours (twisted shift / Johnson counter) | proved |
| M10 | A gauge conjugates the ring to the ring with the gauged twist, of equal total | `gaugedTwist`, `twistedRing_gauge`, `sum_gaugedTwist` | `Ring.lean` | Ours | proved |
| M10 | The out-of-tune set moves one place per beat; its total is `-∑ s` | `outOfTune`, `outOfTune_twistedRing`, `sum_outOfTune` | `Ring.lean` | Ours | proved |
| M10 | Odd binary twist: least period divides `2 (m + 1)` and not `m + 1` | `odd_twist_period` | `Ring.lean` | Known (Johnson counter period) | proved |
| M10 | Every signing is conjugate to rotation or the Johnson counter | | | Known | not stated separately (follows from `twistedRing_gauge` with a chosen gauge; the choice is not formalized) |
| M11 | Over `ZMod 2`, the number of broken contexts has the parity of `∑ s` | `broken`, `card_broken_cast` | `Ring.lean` | Known (frustration parity on a signed cycle) | proved |
| M11 | On the odd cycle of differences every assignment breaks an odd number of contexts | `differCycle_broken_odd` | `Ring.lean` | Known (odd frustrated cycle) | proved |
| M11 | Exactly `2n` assignments break one context, for `n = 3` and `n = 5` | `differCycle_single_seam_counts` | `Ring.lean` | Elementary | proved (decide) |
| M11 | Exactly `2n` assignments for every odd `n`; single flips connect them; frustration index | | | Elementary | not formalized |
| M12 | Contextual fraction `max(0, np − (n − 1))` | | | Known (Abramsky et al.) | not formalized (linear program) |
| M13a | Pushed forward along the code that merges both meanings, the odd cycle of differences glues while nothing lifts | `differCycle_coarse_glues` | `CycleCover.lean` | Ours (finite check) | weak: the gluing half holds for every family pushed along this code, which sends both meanings to one point, so the only content is `differCycle_no_globalSection`; we count M13a as a finite check |
| M13b, M13c | Composite-relation criterion; the four-meaning counterexample | | | Ours | not formalized |
| M14 | The round trip `Q Q†` is `p`-reversible and row-stochastic | `meaningMass`, `roundTrip`, `roundTrip_reversible`, `sum_roundTrip` | `SoftTranslation.lean` | Known (reversible Markov adjoint) | proved |
| M14 | A deterministic code gives an idempotent round trip (`p > 0`) | `codeChannel`, `roundTrip_codeChannel`, `roundTrip_idempotent_of_deterministic` | `SoftTranslation.lean` | Known (conditional expectation projection) | proved |
| M14 | The converse fails: equal non-deterministic rows also give an idempotent round trip | `uniformChannel_roundTrip_idempotent` | `SoftTranslation.lean` | Ours (counterexample) | proved |
| M14 | Spectrum in `[0, 1]`; `λ₂ = ρ_HGR²`; convergence of `K^t` | | | Known (Hirschfeld-Gebelein-Rényi) | open |
| M15 | Capacity drop cuts across the old code; local retranslation gets stuck | | | Ours | numerical only, not formalized |
| M16a | Coherence plus novelty is the entropy | | | Known | not formalized (holds by definition) |
| M16b | The Rescorla-Wagner update is a gradient step on `½ (s − a)² + λ c s` (with formalized derivative `HasDerivAt`/`deriv`) | `rescorlaWagnerLoss`, `hasDerivAt_rescorlaWagnerLoss`, `deriv_rescorlaWagnerLoss`, `gradientDescent_put_rescorlaWagner`, `gradientDescent_put_deriv_rescorlaWagner` | `Lenses.lean` | Known (Rescorla & Wagner 1972); lens form ours | proved |

## Sanity theorems

Each theorem with hypotheses has a non-degenerate instance.

* `parity_remainder_nonempty`: the parity code on three signals has a nonempty remainder.
* `cycle3_drivingInfo_pos`: a code with positive drive on the three-step cycle.
* `cycle3_binary_never_closes`: closing capacity `3` for a binary behavior.
* `contrast_improviser`: an improviser whose description lens obeys PutGet, whose played lens does
  not, and whose played sequence differs from the world's orbit.
* `attention_gap_sanity`: two different worlds that agree after attention.
* `triangle_differ`: the triangle of differences has no global section and glues off one edge.
* `triangle_ring_sanity`: the three-player ring of differences has odd twist.
* `uniformChannel_roundTrip_idempotent`: the converse of idempotence fails.

## Hypotheses beyond the design

* `Drive.lean`: `π` has full support (the design assumes it too); `∑ π = 1` is needed only when
  reading `D(f)` as an expectation rather than an unnormalized nonnegative weighted sum. `D(f)` is
  defined by its closed form; its identity with `I(f X' ; X | f X)` is the textbook formula, not a
  Lean theorem. `Chain.IsLumpableCode` is the real-matrix form of `DStoch.IsLumpable`; the two are
  not linked in Lean.
* `ClosingCapacity.lean`: lumpability of a partition is stated over every saturated set, which on
  a finite set is equivalent to the class-by-class form; only the code version is linked
  (`isLumpablePartition_ker_iff`).
* `CycleCover.lean` and `Ring.lean`: covers are cycles with `m + 1` vertices (`1 ≤ m` ensures
  distinct endpoints, `sub_one_ne_self`, so `m = 0` is a self-loop rather than a genuine cycle).
  General graphs, forests and gluing along interfaces are not formalized.
* `Lenses.lean`: the lens laws are stated for lenses `(X, X) ⇄ (Y, Y)`, as in the design;
  `Improviser.describe_beat` is a direct unpacking of `PutGet` on the description lens.
* `SoftTranslation.lean`: row sums need every meaning to have positive mass; idempotence needs
  `p > 0`.

## Where the reading stops

Pressing's "unconscious" means unattended processing, so a forgotten feature in `Attention.lean`
is unattended, not repressed. A fibre of a code stands in for Laplanche's remainder and does not
depict it: enigma is contentless, while our signals have values for the theorist. A global
section is our image of a core gender identity fixed before every context; the cover is our
choice and contextuality has no valence. The moving-seam theorems of `Ring.lean` hold in the
deterministic copy limit (a Johnson counter with zero improvisation); once agents introduce
genuine stochastic improvisation, the moving seam and contextual fraction vanish, so the ring
theorems should not be read as properties of improvising agents. No quantity here is the erotic in
Lorde's sense, which is felt knowledge. Nothing here licenses perturbing a person.

## Shared code and bridges

* Reuses `CategoricalCybernetics.Lens` (`Lens.costate`, `Lens.tensor`) and `gradientDescent`.
* Reuses `LeanInterp.klDiv` and `LeanInterp.klDiv_self` from `Common/Information.lean`.
* Bridge `Bridges/BehaviorCategoryImprovisation.lean`: a morphism of behavior characterizations
  explains its target, and pulling back along a map is explained by the map.
