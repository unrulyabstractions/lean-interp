import LeanInterp.BooleanCircuits.Coherence

/-!
# Upward-closed perfectness: identifiability from removable neurons

We abstract away from networks. Take a finite set of neurons and any predicate `P` on masks that
says which masks are perfect. Assume `P` is **upward closed**: a superset of a perfect mask is
perfect. A **proper** mask is one other than the full mask. Call neuron `i` **removable** when
the full mask without `i` is perfect. Three exact criteria follow. None of them assumes that the
full mask is perfect. Under upward closure, any perfect mask makes the full mask perfect anyway.

* (a) No proper mask is perfect iff no neuron is removable (`noProperPerfect_iff`).
* (b) Exactly one proper mask is perfect iff exactly one neuron is removable
  (`existsUnique_properPerfect_iff`).
* (c) The minimal perfect mask is unique iff the set of non-removable neurons is perfect, and
  then the minimal perfect mask is that set (`existsUnique_minimalPerfect_iff`,
  `minimalPerfect_eq_essential`).

When the full network is perfect, criterion (a) says that it is node identifiable exactly when no
neuron is removable (`OneLayerNet.nodeIdentifiable_iff_no_removable`). Criterion (c) is a test for
`UniqueMinimalPerfect` (`OneLayerNet.uniqueMinimalPerfect_iff_essential`).

The key step is the same in all three. If a perfect mask `M` misses a neuron `k`, then `M` lies
inside the full mask without `k`, so upward closure makes `k` removable. So every perfect mask
contains every non-removable neuron (`essential_subset_of_perfect`).

A neuron is **sign coherent** for `g` when its contribution vector lies in the closed orthant of
`g` (`InClosedOrthant`, in `Coherence.lean`). For one-hidden-layer networks, sign coherence of every
neuron gives upward closure (`OneLayerNet.perfect_mono`), so the three criteria apply
(`OneLayerNet.upwardClosed_of_coherent`). Without upward closure criteria (a) and (c) fail.
`cancelNet` has four neurons, and two of them (`±10 relu(x₀)`) cancel. It has no removable
neuron, yet the proper mask `{0, 1}` is perfect. Its essential set is the full mask. The full
mask is not minimal perfect (`cancelNet_criteria_fail`). Criterion (b) fails there too, since
`{0, 1}` is the only perfect proper mask; we checked this by listing all sixteen masks, not in
Lean.

## Main declarations

* `UpwardClosed`, `Removable`, `essential`, `essential_subset_of_perfect`.
* `noProperPerfect_iff`, `existsUnique_properPerfect_iff`, `existsUnique_minimalPerfect_iff`,
  `minimalPerfect_eq_essential`.
* `OneLayerNet.upwardClosed_of_coherent`, `OneLayerNet.nodeIdentifiable_iff_no_removable`,
  `OneLayerNet.uniqueMinimalPerfect_iff_essential`, `cancelNet_criteria_fail`.
-/

namespace BooleanCircuits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A predicate on masks is **upward closed** when every superset of a mask that satisfies it
also satisfies it. -/
def UpwardClosed (P : Finset ι → Prop) : Prop := ∀ ⦃M M'⦄, M ⊆ M' → P M → P M'

/-- Neuron `i` is **removable** when the full mask without `i` is perfect. -/
def Removable (P : Finset ι → Prop) (i : ι) : Prop := P (Finset.univ.erase i)

/-- The **essential** neurons: those that are not removable. `P` is an arbitrary proposition, so
we filter with classical decidability. -/
noncomputable def essential (P : Finset ι → Prop) : Finset ι :=
  @Finset.filter _ (fun i ↦ ¬ Removable P i) (Classical.decPred _) Finset.univ

/-- A neuron is essential exactly when it is not removable. -/
theorem mem_essential {P : Finset ι → Prop} {i : ι} : i ∈ essential P ↔ ¬ Removable P i := by
  simp [essential]

/-- A mask is **minimal** for `P` when it satisfies `P` and no strictly smaller mask does. -/
def IsMinimalFor (P : Finset ι → Prop) (M : Finset ι) : Prop := P M ∧ ∀ M' ⊂ M, ¬ P M'

/-- A mask that misses `k` lies inside the full mask without `k`. -/
theorem subset_erase_of_notMem {M : Finset ι} {k : ι} (hk : k ∉ M) : M ⊆ Finset.univ.erase k :=
  fun i hi ↦ Finset.mem_erase.2 ⟨fun hik ↦ hk (hik ▸ hi), Finset.mem_univ i⟩

omit [DecidableEq ι] in
/-- A proper mask misses some neuron. -/
theorem exists_notMem_of_ne_univ {M : Finset ι} (hM : M ≠ Finset.univ) : ∃ k, k ∉ M := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hM (Finset.eq_univ_of_forall h)

/-- The full mask without `i` is proper. -/
theorem erase_ne_univ (i : ι) : Finset.univ.erase i ≠ Finset.univ := by
  intro h
  have hmem : i ∈ Finset.univ.erase i := by
    rw [h]
    exact Finset.mem_univ i
  exact Finset.notMem_erase i Finset.univ hmem

/-- **A perfect mask that misses a neuron makes it removable**, by upward closure. -/
theorem removable_of_notMem {P : Finset ι → Prop} (hP : UpwardClosed P) {M : Finset ι}
    (hM : P M) {k : ι} (hk : k ∉ M) : Removable P k :=
  hP (subset_erase_of_notMem hk) hM

/-- **Every perfect mask contains every essential neuron.** -/
theorem essential_subset_of_perfect {P : Finset ι → Prop} (hP : UpwardClosed P) {M : Finset ι}
    (hM : P M) : essential P ⊆ M := by
  intro i hi
  by_contra hiM
  exact mem_essential.1 hi (removable_of_notMem hP hM hiM)

/-- **Criterion (a).** For an upward-closed `P`, no proper mask is perfect iff no neuron is
removable. -/
theorem noProperPerfect_iff {P : Finset ι → Prop} (hP : UpwardClosed P) :
    (∀ M, M ≠ Finset.univ → ¬ P M) ↔ ∀ i, ¬ Removable P i := by
  refine ⟨fun h i ↦ h _ (erase_ne_univ i), fun h M hM hPM ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_notMem_of_ne_univ hM
  exact h k (removable_of_notMem hP hPM hk)

/-- Removing two different neurons gives two different masks. -/
theorem erase_injective {i j : ι} (h : Finset.univ.erase i = Finset.univ.erase j) : i = j := by
  by_contra hij
  have : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩
  rw [← h] at this
  exact Finset.notMem_erase i Finset.univ this

/-- **Criterion (b).** For an upward-closed `P`, exactly one proper mask is perfect iff exactly one
neuron is removable. The perfect proper mask is then the full mask without that neuron. -/
theorem existsUnique_properPerfect_iff {P : Finset ι → Prop} (hP : UpwardClosed P) :
    (∃! M, M ≠ Finset.univ ∧ P M) ↔ ∃! i, Removable P i := by
  constructor
  · rintro ⟨M₀, ⟨hM₀, hPM₀⟩, huniq⟩
    obtain ⟨k, hk⟩ := exists_notMem_of_ne_univ hM₀
    refine ⟨k, removable_of_notMem hP hPM₀ hk, fun j hj ↦ erase_injective ?_⟩
    rw [huniq _ ⟨erase_ne_univ j, hj⟩,
      huniq _ ⟨erase_ne_univ k, removable_of_notMem hP hPM₀ hk⟩]
  · rintro ⟨i, hi, huniq⟩
    refine ⟨Finset.univ.erase i, ⟨erase_ne_univ i, hi⟩, fun M ⟨hM, hPM⟩ ↦ ?_⟩
    -- `M` misses some `k`, which is then removable, so `k = i`. Any other neuron outside `M`
    -- would also be removable, so `M` is the full mask without `i`.
    obtain ⟨k, hk⟩ := exists_notMem_of_ne_univ hM
    have hki : k = i := huniq k (removable_of_notMem hP hPM hk)
    subst hki
    refine Finset.Subset.antisymm (subset_erase_of_notMem hk) fun j hj ↦ ?_
    by_contra hjM
    exact (Finset.mem_erase.1 hj).1 (huniq j (removable_of_notMem hP hPM hjM))

omit [Fintype ι] [DecidableEq ι] in
/-- Below every perfect mask lies a minimal perfect mask, since masks are finite. -/
theorem exists_minimal_subset {P : Finset ι → Prop} {S : Finset ι} (hS : P S) :
    ∃ M ⊆ S, IsMinimalFor P M := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hmin : ∀ M' ⊂ S, ¬ P M'
    · exact ⟨S, subset_rfl, hS, hmin⟩
    · simp only [not_forall, not_not] at hmin
      obtain ⟨M', hM'S, hPM'⟩ := hmin
      obtain ⟨M, hMM', hM⟩ := ih M' hM'S hPM'
      exact ⟨M, hMM'.trans hM'S.subset, hM⟩

/-- If the essential set is perfect, every minimal perfect mask equals it: the mask contains the
essential set, and it has no smaller perfect subset. -/
theorem eq_essential_of_minimal {P : Finset ι → Prop} (hP : UpwardClosed P)
    (hE : P (essential P)) {M : Finset ι} (hM : IsMinimalFor P M) : M = essential P := by
  by_contra hne
  exact hM.2 _ ((essential_subset_of_perfect hP hM.1).ssubset_of_ne (Ne.symm hne)) hE

/-- **Criterion (c).** For an upward-closed `P`, the minimal perfect mask is unique iff the set of
essential neurons is perfect. -/
theorem existsUnique_minimalPerfect_iff {P : Finset ι → Prop} (hP : UpwardClosed P) :
    (∃! M, IsMinimalFor P M) ↔ P (essential P) := by
  constructor
  · rintro ⟨M₀, hM₀, huniq⟩
    -- If `i ∈ M₀` were removable, the minimal mask below `univ.erase i` would be `M₀`, which
    -- would then miss `i`. So `M₀` holds only essential neurons.
    refine hP (fun i hi ↦ ?_) hM₀.1
    refine mem_essential.2 fun hrem ↦ ?_
    obtain ⟨M, hMsub, hM⟩ := exists_minimal_subset hrem
    rw [huniq M hM] at hMsub
    exact Finset.notMem_erase i Finset.univ (hMsub hi)
  · intro hE
    refine ⟨essential P, ⟨hE, fun M' hM' hPM' ↦ ?_⟩, fun M hM ↦ eq_essential_of_minimal hP hE hM⟩
    exact not_subset_of_ssubset hM' (essential_subset_of_perfect hP hPM')

/-- When the minimal perfect mask is unique, it is the set of essential neurons. -/
theorem minimalPerfect_eq_essential {P : Finset ι → Prop} (hP : UpwardClosed P)
    {M : Finset ι} (hM : IsMinimalFor P M) (huniq : ∀ M', IsMinimalFor P M' → M' = M) :
    M = essential P :=
  eq_essential_of_minimal hP ((existsUnique_minimalPerfect_iff hP).1 ⟨M, hM, huniq⟩) hM

/-! ## Networks with one hidden layer -/

open Identifiability (relu)

/-- **Sign coherence gives upward closure.** If every neuron is sign coherent for `g`, the perfect
node masks of a one-hidden-layer network are upward closed, so criteria (a) to (c) apply. -/
theorem OneLayerNet.upwardClosed_of_coherent {w : ℕ} {σ : ℝ → ℝ} (N : OneLayerNet w) {g : Gate}
    (hcoh : ∀ i, InClosedOrthant g (N.contribution σ i)) :
    UpwardClosed fun M ↦ N.Perfect σ M g :=
  fun _ _ hsub hM ↦ N.perfect_mono hM hsub fun i _ _ ↦ hcoh i

/-- `MinimalPerfect` is `IsMinimalFor` applied to the predicate "is perfect for `g`". -/
theorem OneLayerNet.minimalPerfect_iff_isMinimalFor {w : ℕ} {σ : ℝ → ℝ} (N : OneLayerNet w)
    {g : Gate} {M : Finset (Fin w)} :
    N.MinimalPerfect σ M g ↔ IsMinimalFor (fun M ↦ N.Perfect σ M g) M :=
  Iff.rfl

/-- **Criterion (a) for networks.** If the perfect masks are upward closed and the full mask is
perfect, the network is node identifiable exactly when no neuron is removable. -/
theorem OneLayerNet.nodeIdentifiable_iff_no_removable {w : ℕ} {σ : ℝ → ℝ} (N : OneLayerNet w)
    {g : Gate} (hP : UpwardClosed fun M ↦ N.Perfect σ M g) (h : N.Perfect σ Finset.univ g) :
    N.NodeIdentifiable σ g ↔ ∀ i, ¬ Removable (fun M ↦ N.Perfect σ M g) i := by
  rw [N.nodeIdentifiable_iff_of_perfect_univ σ h, ← noProperPerfect_iff hP]
  refine ⟨fun hall M hM hp ↦ hM (hall M hp), fun hno M hp ↦ ?_⟩
  by_contra hM
  exact hno M hM hp

/-- **Criterion (c) for networks.** If the perfect masks are upward closed, the minimal perfect
mask is unique exactly when the set of essential neurons is perfect. -/
theorem OneLayerNet.uniqueMinimalPerfect_iff_essential {w : ℕ} {σ : ℝ → ℝ} (N : OneLayerNet w)
    {g : Gate} (hP : UpwardClosed fun M ↦ N.Perfect σ M g) :
    N.UniqueMinimalPerfect σ g ↔ N.Perfect σ (essential fun M ↦ N.Perfect σ M g) g :=
  existsUnique_minimalPerfect_iff hP

/-- **Sanity check: the hypotheses hold.** `cohDupNet` is `relu(x₀ - x₁) + relu(x₁ - x₀)` with the
second neuron duplicated. Its perfect masks are upward closed and include the full mask. Neuron
`2` is removable, so by criterion (a) some proper mask is perfect. -/
theorem cohDupNet_upwardClosed :
    UpwardClosed (fun M ↦ cohDupNet.Perfect relu M xorGate) ∧
      cohDupNet.Perfect relu Finset.univ xorGate ∧
      Removable (fun M ↦ cohDupNet.Perfect relu M xorGate) 2 :=
  ⟨cohDupNet.upwardClosed_of_coherent cohDupNet_hypotheses.1, cohDupNet_hypotheses.2.1,
    cohDupNet_hypotheses.2.2.1⟩

/-- **Without upward closure criteria (a) and (c) fail.** `cancelNet` has four neurons, two of which
(`±10 relu(x₀)`) cancel. No neuron is removable, yet the
proper mask `{0, 1}` is perfect, against criterion (a). The essential set is the full mask, which
is not minimal perfect, against criterion (c). -/
theorem cancelNet_criteria_fail :
    (∀ i, ¬ Removable (fun M ↦ cancelNet.Perfect relu M xorGate) i) ∧
      cancelNet.Perfect relu {0, 1} xorGate ∧
      essential (fun M ↦ cancelNet.Perfect relu M xorGate) = Finset.univ ∧
      ¬ IsMinimalFor (fun M ↦ cancelNet.Perfect relu M xorGate) Finset.univ := by
  refine ⟨cancelNet_single_deletions, cancelNet_perfect_01, ?_, ?_⟩
  · exact Finset.eq_univ_of_forall fun i ↦ mem_essential.2 (cancelNet_single_deletions i)
  · exact fun h ↦ h.2 {0, 1} (by decide) cancelNet_perfect_01

end BooleanCircuits
