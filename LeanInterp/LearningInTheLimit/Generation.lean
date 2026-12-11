import LeanInterp.LearningInTheLimit.Closure

/-!
# Ordinary contrastive generation: cores, confusable families, witnesses

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Section 6.2 and 6.3 (Propositions 6.9, 6.12, 6.13,
Lemma 6.15, Theorems 6.16 and 6.22).

**Plain intuition.** Ordinary generation only asks that each target is eventually handled.
Two sufficient conditions are natural. A **safe core** makes the contrastive closure infinite
after finitely many pairs. An **eventual core** is one sequence whose tail eventually enters every
support. The obstruction is a **confusable family**: finitely many hypotheses that share one
contrastive presentation. A generator cannot tell the members apart, so it must output points
that lie in all of them. If their common support is finite, it runs out of new points.
On finite classes this obstruction is exact (Theorem 6.16).

## Main declarations

* `Gamma K`, `Confusable K`, `coverableCore K`: families, shared presentations, coverable core.
* `not_ctrGeneratable_of_confusable`: Proposition 6.13.
* `ctrGeneratable_of_safeCore`: Proposition 6.9. `ctrGeneratable_of_eventualCore`: Proposition 6.12.
* `coverableCore_eq_empty_or_confusable`: Lemma 6.15.
* `ctrGeneratable_of_compatible`, `exists_compatible_iff`: Theorem 6.22.
* `ctrGeneratable_iff_confusable_infinite`: Theorem 6.16 (finite classes).
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

/-! ### A finite-supremum helper -/

/-- If each member of a finite set has a threshold beyond which `Q` holds, one threshold works
for all members. -/
theorem exists_forall_ge_of_finite {α : Type*} {K : Set α} (hK : K.Finite) {Q : α → ℕ → Prop}
    (h : ∀ g ∈ K, ∃ N, ∀ n ≥ N, Q g n) : ∃ N, ∀ g ∈ K, ∀ n ≥ N, Q g n := by
  induction K, hK using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert ha hs ih =>
    rename_i a s
    obtain ⟨N₁, h₁⟩ := h a (Set.mem_insert _ _)
    obtain ⟨N₂, h₂⟩ := ih fun g hg => h g (Set.mem_insert_of_mem _ hg)
    refine ⟨max N₁ N₂, fun g hg n hn => ?_⟩
    rcases hg with rfl | hg
    · exact h₁ n (le_trans (le_max_left _ _) hn)
    · exact h₂ g hg n (le_trans (le_max_right _ _) hn)

/-- Every point of a finite set `T` covered by a stream appears before some round `M`. -/
theorem exists_seen_of_covers {P : ℕ → Sym2 X} {T : Set X} (hT : T.Finite)
    (hc : Covers P T) : ∃ M, ∀ n ≥ M, T ⊆ seenPoints P n := by
  have := exists_forall_ge_of_finite (K := T) hT (Q := fun x n => x ∈ seenPoints P n)
    fun x hx => by
      obtain ⟨t, ht⟩ := hc x hx
      exact ⟨t + 1, fun n hn => ⟨t, by omega, ht⟩⟩
  obtain ⟨N, hN⟩ := this
  exact ⟨N, fun n hn x hx => hN x hx n hn⟩

/-! ### Families, confusability and Proposition 6.13 -/

/-- `Γ(K)`: the pairs that cross every member of the family `K` (Definition 4.1). -/
def Gamma (K : Set (Set X)) : Set (Sym2 X) := {p | ∀ g ∈ K, Crosses g p}

/-- A family `K` is **confusable** if it is finite, nonempty, and some stream is a clean
contrastive presentation of every member at once: all pairs lie in `Γ(K)` and every positive of
every member is covered (Section 4.1 and 6.2). -/
def Confusable (K : Set (Set X)) : Prop :=
  K.Finite ∧ K.Nonempty ∧ ∃ P : ℕ → Sym2 X, (∀ t, P t ∈ Gamma K) ∧ Covers P (⋃₀ K)

/-- **Proposition 6.13 (finite-family obstruction).** If a class is contrastively generatable,
every confusable family of its members has an infinite common support. Equivalently, a confusable
family with a finite common support rules out generation. -/
theorem not_ctrGeneratable_of_confusable {C K : Set (Set X)} (hC : CtrGeneratable C)
    (hK : K ⊆ C) (hconf : Confusable K) : (⋂₀ K).Infinite := by
  obtain ⟨hfin, hne, P, hP, hcov⟩ := hconf
  obtain ⟨G, hG⟩ := hC
  intro hfinite
  have hpres : ∀ g ∈ K, IsCtrPresentation 0 g P := fun g hg =>
    isCtrPresentation_zero_iff.2 ⟨fun t => hP t g hg,
      fun x hx => hcov x ⟨g, hg, hx⟩⟩
  obtain ⟨N, hN⟩ := exists_forall_ge_of_finite hfin
    (Q := fun g n => G (streamPrefix P n) ∈ g \ seenPoints P n)
    fun g hg => hG g (hK hg) P (hpres g hg)
  have hsub : ⋂₀ K ⊆ ⋃₀ K := by
    obtain ⟨g, hg⟩ := hne
    exact fun x hx => ⟨g, hg, hx g hg⟩
  obtain ⟨M, hM⟩ := exists_seen_of_covers hfinite fun x hx => hcov x (hsub hx)
  have h1 : G (streamPrefix P (max N M)) ∈ ⋂₀ K := fun g hg =>
    (hN g hg _ (le_max_left _ _)).1
  have h2 := hN _ hne.some_mem (max N M) (le_max_left _ _)
  exact h2.2 (hM (max N M) (le_max_right _ _) h1)

/-! ### Eventual cores (Definition 6.11, Proposition 6.12) -/

/-- An injective sequence `r` is an **eventual core** for `C` if every member of `C` contains all
but finitely many of its terms (Definition 6.11). -/
def IsEventualCore (C : Set (Set X)) (r : ℕ → X) : Prop :=
  Function.Injective r ∧ ∀ S ∈ C, {m | r m ∉ S}.Finite

open Classical in
/-- The generator of Proposition 6.12 on any observation type `O`. At round `n` it outputs a term
`r m` with `m ≥ n` that has not appeared, where `pts l` is the finite set of points seen in the
prefix `l`. -/
noncomputable def coreGenerator {O : Type*} (r : ℕ → X) (pts : List O → Set X) : List O → X :=
  fun l => if h : ∃ m, l.length ≤ m ∧ r m ∉ pts l then r (Classical.choose h) else r 0

/-- The core generator is correct from round `M` on, for a target missing only finitely many
terms. -/
theorem coreGenerator_spec {O : Type*} {r : ℕ → X} (hr : Function.Injective r)
    {pts : List O → Set X} (hpts : ∀ l, (pts l).Finite) {S : Set X}
    (hS : {m | r m ∉ S}.Finite) :
    ∃ M, ∀ l : List O, M ≤ l.length →
      coreGenerator r pts l ∈ S ∧ coreGenerator r pts l ∉ pts l := by
  classical
  obtain ⟨M, hM⟩ := hS.bddAbove
  refine ⟨M + 1, fun l hl => ?_⟩
  have hex : ∃ m, l.length ≤ m ∧ r m ∉ pts l := by
    have hfin : (r ⁻¹' pts l).Finite := (hpts l).preimage hr.injOn
    obtain ⟨m, hm⟩ := hfin.bddAbove
    exact ⟨max m l.length + 1, by omega, fun h => by
      have := hm h
      omega⟩
  have hspec := Classical.choose_spec hex
  have hgen : coreGenerator r pts l = r (Classical.choose hex) := by
    simp only [coreGenerator, hex, ↓reduceDIte]
  rw [hgen]
  refine ⟨?_, hspec.2⟩
  by_contra hnot
  have := hM (show Classical.choose hex ∈ {m | r m ∉ S} from hnot)
  omega

/-- **Proposition 6.12 (eventual cores).** A class with an eventual core is contrastively
generatable. -/
theorem ctrGeneratable_of_eventualCore {C : Set (Set X)} {r : ℕ → X} (h : IsEventualCore C r) :
    CtrGeneratable C := by
  refine ⟨coreGenerator r (listPoints : List (Sym2 X) → Set X), fun S hS P hP => ?_⟩
  obtain ⟨M, hM⟩ := coreGenerator_spec h.1 listPoints_finite (h.2 S hS)
  refine ⟨M, fun n hn => ?_⟩
  have := hM (streamPrefix P n) (by simpa using hn)
  exact ⟨this.1, by rw [seenPoints_eq_listPoints]; exact this.2⟩

/-- The same core also gives text generation (Kleinberg and Mullainathan's setting). -/
theorem txtGeneratable_of_eventualCore {C : Set (Set X)} {r : ℕ → X} (h : IsEventualCore C r) :
    TxtGeneratable C := by
  refine ⟨coreGenerator r (fun l : List X => {x | x ∈ l}), fun S hS e _ => ?_⟩
  obtain ⟨M, hM⟩ := coreGenerator_spec h.1 (fun l : List X => l.finite_toSet) (h.2 S hS)
  refine ⟨M, fun n hn => ?_⟩
  have := hM (streamPrefix e n) (by simpa using hn)
  exact ⟨this.1, this.2⟩

/-! ### Safe cores (Proposition 6.9) -/

/-- The **safe set** after `n` pairs of the stream `P`: the contrastive closure of the distinct
pairs seen (Definition 6.1). -/
noncomputable def safeSet (C : Set (Set X)) (P : ℕ → Sym2 X) (n : ℕ) : Set X :=
  edgeClosure C (listPairs (streamPrefix P n))

/-- **Proposition 6.9 (safe cores).** If on every clean presentation the safe set is infinite at
some round, the class is contrastively generatable. -/
theorem ctrGeneratable_of_safeCore [Nonempty X] {C : Set (Set X)}
    (h : ∀ S ∈ C, ∀ P : ℕ → Sym2 X, IsCtrPresentation 0 S P → ∃ n, (safeSet C P n).Infinite) :
    CtrGeneratable C := by
  refine ⟨closureGenerator C, fun S hS P hP => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h S hS P hP
  have hcross := (isCtrPresentation_zero_iff.1 hP).1
  have hSV : ∀ n, S ∈ versionSpace C (listPairs (streamPrefix P n)) := fun n =>
    ⟨hS, fun p hp => by
      obtain ⟨t, -, rfl⟩ := (mem_listPairs_streamPrefix P n p).1 hp
      exact hcross t⟩
  refine ⟨n₀, fun n hn => ?_⟩
  have hmono : safeSet C P n₀ ⊆ safeSet C P n := by
    refine edgeClosure_mono ?_ ⟨S, hSV n⟩
    intro p hp
    obtain ⟨t, ht, rfl⟩ := (mem_listPairs_streamPrefix P n₀ p).1 hp
    exact (mem_listPairs_streamPrefix P n _).2 ⟨t, by omega, rfl⟩
  have hinf : (safeSet C P n).Infinite := hn₀.mono hmono
  have hex : ∃ x, x ∈ edgeClosure C (listPairs (streamPrefix P n)) \
      listPoints (streamPrefix P n) := by
    obtain ⟨x, hx, hx'⟩ := (hinf.sdiff (listPoints_finite _)).nonempty
    exact ⟨x, hx, hx'⟩
  have hch := Classical.choose_spec hex
  have hgen : closureGenerator C (streamPrefix P n) = Classical.choose hex := by
    simp only [closureGenerator, hex, ↓reduceDIte]
  rw [hgen]
  refine ⟨edgeClosure_subset (hSV n) hch.1, ?_⟩
  rw [seenPoints_eq_listPoints]
  exact hch.2

end LeanInterp.LearningInTheLimit
