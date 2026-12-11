import LeanInterp.HallucinationRates.KMCountable

/-!
# Proof of the Kleinberg-Mullainathan theorem for countable collections

Kleinberg and Mullainathan, "Language generation in the limit" (NeurIPS 2024), as used in
Panigrahi, Wei and Zhang (arXiv 2607.23361), Section 1.

**Plain intuition.** List the countable collection as `L₀, L₁, L₂, …`. In the code the listing is
`f : ℕ → Set U`, so `f i` is `Lᵢ`, and the listing may repeat a language. After `t` examples, `Lᵢ`
is **consistent** if it contains every example. It is **critical** if it is consistent and a
subset of every consistent `Lⱼ` with `j < i`. The generator finds the last critical language among
the first `t + 1` and names an unseen string of it. For a target `L_z`, every earlier language
that is not a superset of the target is eventually inconsistent. Once `t ≥ z` and these languages
are gone, every consistent `Lⱼ` with `j < z` contains `L_z`, so `L_z` is critical. Any later
critical language is a subset of `L_z`, so the output lies in the target.

## Main declarations

* `Consistent`, `Critical`: the two notions above.
* `kmGenerator`: the generator.
* `generatableFiniteError_of_countable`: every countable collection of infinite languages over an
  infinite universe is generatable with finite error.
* `kmCountable`: `KMCountable` holds.
-/

namespace LeanInterp.HallucinationRates

variable {U : Type*}

/-- The language `f i` is **consistent** with the examples `l`: it contains all of them. -/
def Consistent (f : ℕ → Set U) (l : List U) (i : ℕ) : Prop := ∀ x ∈ l, x ∈ f i

/-- The language `f i` is **critical** for the examples `l`: it is consistent, and it is a subset
of every consistent language with a smaller index. -/
def Critical (f : ℕ → Set U) (l : List U) (i : ℕ) : Prop :=
  Consistent f l i ∧ ∀ j < i, Consistent f l j → f i ⊆ f j

open Classical in
/-- **The Kleinberg-Mullainathan generator.** Take the last critical language among the first
`|l| + 1` and name a string of it that is not an example. If none is critical, name any string
that is not an example. -/
noncomputable def kmGenerator [Infinite U] (f : ℕ → Set U) (hinf : ∀ i, (f i).Infinite) :
    Generator U where
  out l :=
    if hc : Critical f l (Nat.findGreatest (Critical f l) l.length) then
      Classical.choose ((hinf (Nat.findGreatest (Critical f l) l.length)).exists_notMem_finset
        l.toFinset)
    else Classical.choose (Infinite.exists_notMem_finset l.toFinset)
  out_notMem l := by
    by_cases hc : Critical f l (Nat.findGreatest (Critical f l) l.length)
    · simpa [hc] using (Classical.choose_spec
        ((hinf (Nat.findGreatest (Critical f l) l.length)).exists_notMem_finset l.toFinset)).2
    · simpa [hc] using Classical.choose_spec (Infinite.exists_notMem_finset l.toFinset)

open Classical in
/-- The output of the generator lies in the last critical language when one exists. -/
theorem kmGenerator_out_mem [Infinite U] {f : ℕ → Set U} {hinf : ∀ i, (f i).Infinite}
    {l : List U} (hc : Critical f l (Nat.findGreatest (Critical f l) l.length)) :
    (kmGenerator f hinf).out l ∈ f (Nat.findGreatest (Critical f l) l.length) := by
  simp only [kmGenerator, hc, dite_true]
  exact (Classical.choose_spec
    ((hinf (Nat.findGreatest (Critical f l) l.length)).exists_notMem_finset l.toFinset)).1

open Classical in
/-- **The target is eventually critical.** If `f z = K`, then on an enumeration of `K`, from some
time on the generator's output is in `K`. -/
theorem kmGenerator_finiteError [Infinite U] {f : ℕ → Set U} (hinf : ∀ i, (f i).Infinite)
    {z : ℕ} {K : Set U} (hz : f z = K) : (kmGenerator f hinf).FiniteError K := by
  intro e he
  have hmemK : ∀ n, e n ∈ K := fun n => he.range_eq ▸ Set.mem_range_self n
  -- each earlier language that misses part of `K` is eventually inconsistent
  have hev : ∀ j ∈ Finset.range z, ∀ᶠ t in Filter.atTop,
      ¬ K ⊆ f j → ¬ Consistent f (prefixList e t) j := by
    intro j _
    by_cases hj : K ⊆ f j
    · exact Filter.Eventually.of_forall fun t h => absurd hj h
    · obtain ⟨x, hxK, hxj⟩ := Set.not_subset.1 hj
      obtain ⟨n, rfl⟩ : x ∈ Set.range e := he.range_eq ▸ hxK
      refine Filter.eventually_atTop.2 ⟨n + 1, fun t ht _ hcons => hxj ?_⟩
      exact hcons _ (mem_prefixList.2 ⟨n, by simpa using ht, rfl⟩)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Filter.eventually_all_finset _).2 hev)
  refine ⟨max N z, fun t ht => ?_⟩
  have htN : N ≤ t := le_trans (le_max_left _ _) ht
  have htz : z ≤ t := le_trans (le_max_right _ _) ht
  set l := prefixList e t with hl
  have hlen : l.length = t := by simp [hl, prefixList]
  have hzcons : Consistent f l z := fun x hx => by
    rw [hz]
    obtain ⟨i, _, rfl⟩ := (mem_prefixList.1 hx : x ∈ e '' {i | i < t})
    exact hmemK i
  have hzcrit : Critical f l z := by
    refine ⟨hzcons, fun j hj hjc => ?_⟩
    have := hN t htN j (Finset.mem_range.2 hj)
    rw [hz]
    by_contra hnot
    exact this hnot hjc
  have hzle : z ≤ l.length := by rw [hlen]; exact htz
  have hcrit := Nat.findGreatest_spec (P := Critical f l) hzle hzcrit
  have hge : z ≤ Nat.findGreatest (Critical f l) l.length := Nat.le_findGreatest hzle hzcrit
  have hout := kmGenerator_out_mem (hinf := hinf) hcrit
  refine ⟨?_, ?_⟩
  · have hsub : f (Nat.findGreatest (Critical f l) l.length) ⊆ K := by
      rcases hge.eq_or_lt with h | h
      · rw [← h, hz]
      · rw [← hz]; exact hcrit.2 z h hzcons
    exact hsub hout
  · exact fun h => (kmGenerator f hinf).out_notMem l (mem_prefixList.2 h)

/-- **Kleinberg and Mullainathan.** Every countable collection of infinite languages over an
infinite universe is generatable with finite error. -/
theorem generatableFiniteError_of_countable [Infinite U] {C : Set (Set U)} (hC : C.Countable)
    (hinf : ∀ K ∈ C, K.Infinite) : GeneratableFiniteError C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⟨fun l => Classical.choose (Infinite.exists_notMem_finset l.toFinset), fun l => by
      simpa using Classical.choose_spec (Infinite.exists_notMem_finset l.toFinset)⟩,
      fun K hK => absurd hK (Set.notMem_empty K)⟩
  · obtain ⟨f, hf⟩ := hC.exists_eq_range hne
    have hfinf : ∀ i, (f i).Infinite := fun i => hinf _ (hf ▸ Set.mem_range_self i)
    refine ⟨kmGenerator f hfinf, fun K hK => ?_⟩
    rw [hf] at hK
    obtain ⟨z, hz⟩ := hK
    exact kmGenerator_finiteError hfinf hz

/-- The statement `KMCountable`, over the universe `ℕ`, is a special case of
`generatableFiniteError_of_countable`. -/
theorem kmCountable : KMCountable := fun _ hC hinf =>
  generatableFiniteError_of_countable hC hinf

end LeanInterp.HallucinationRates
