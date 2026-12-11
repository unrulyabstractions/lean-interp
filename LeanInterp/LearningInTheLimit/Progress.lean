import LeanInterp.LearningInTheLimit.Robust
import LeanInterp.LearningInTheLimit.Charging

/-!
# Progress beats corruption: classes with small disjoint holes

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Lemma 4.9, Proposition 7.11, Corollary 7.5,
Example 7.6.

**Plain intuition.** The **hole** of a hypothesis is the set of points outside its support. Suppose
the holes of the members are pairwise disjoint and small. An honest pair for the target `h` joins a
positive `p` of `h` to a point `q` of the hole of `h`. Every other member `g` has `q` as a positive,
because holes are disjoint, so `g` rejects the pair exactly when `p` is also positive for `g`. Since
`g` misses only `c` positives of `h`, each new positive that `h` shows through an honest pair costs
`g` one violation, up to `c` free ones. The **least-violation rule** names the hypothesis with the
fewest rejected pairs. It succeeds once honest progress outpaces the target's own violations.

## Main declarations

* `violList g l`: the number of pairs of `l` that are not valid for `g`.
* `viol_ge_card_of_disjoint_holes`: Lemma 4.9.
* `leastViolation f`: the least-violation rule over an enumeration `f` of the class.
* `leastViolation_eventually`: Proposition 7.11.
* `finCtrIdentifiable_of_small_disjoint_holes`: classes with small disjoint holes and infinite
  supports lie in `Fin`-`CtrId` (Corollary 7.5(a), sufficiency under a bounded hole size; Example
  7.6).
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

open Classical in
/-- The **violation count** of `g` on a list of pairs: how many pairs are not valid for `g`. -/
noncomputable def violList (g : Set X) (l : List (Sym2 X)) : ℕ :=
  l.countP fun p => decide (¬ Crosses g p)

open Classical in
/-- The list version of the violation count agrees with `viol` on stream prefixes. -/
theorem violList_streamPrefix (g : Set X) (P : ℕ → Sym2 X) (n : ℕ) :
    violList g (streamPrefix P n) = viol g P n := by
  induction n with
  | zero => simp [violList, viol, streamPrefix]
  | succ n ih =>
    have h : streamPrefix P (n + 1) = streamPrefix P n ++ [P n] := by
      rw [streamPrefix, List.ofFn_succ']
      simp [streamPrefix]
    rw [h, violList, List.countP_append, ← violList, ih]
    simp only [viol, Finset.range_add_one, Finset.filter_insert]
    by_cases hx : Crosses g (P n) <;> simp [hx]

/-- The positives of `h` that lie in an honest pair among the first `n` pairs of `P`. -/
def honestPositives (h : Set X) (P : ℕ → Sym2 X) (n : ℕ) : Set X :=
  {x | x ∈ h ∧ ∃ t < n, Crosses h (P t) ∧ x ∈ P t}

/-- The honest positives among the first `n` pairs form a finite set. -/
theorem honestPositives_finite (h : Set X) (P : ℕ → Sym2 X) (n : ℕ) :
    (honestPositives h P n).Finite := by
  refine ((Set.finite_Iio n).biUnion fun t _ => finite_mem_sym2 (P t)).subset ?_
  rintro x ⟨_, t, ht, _, hx⟩
  exact Set.mem_biUnion ht hx

/-- **Lemma 4.9 for honest positives.** If the holes of `h` and `g` are disjoint, the violation
count of `g` is at least the number of positives of `h` that `g` also accepts and that appear in an
honest pair. This restates `charging_disjoint_holes` for the set `honestPositives`. -/
theorem viol_ge_card_of_disjoint_holes {h g : Set X} (hd : Disjoint hᶜ gᶜ) (P : ℕ → Sym2 X)
    (n : ℕ) : (honestPositives h P n ∩ g).ncard ≤ viol g P n := by
  have hfin : (honestPositives h P n ∩ g).Finite :=
    (honestPositives_finite h P n).subset Set.inter_subset_left
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact charging_disjoint_holes hd P n _ fun x hx =>
    ⟨(Set.Finite.mem_toFinset hfin).1 hx |>.1.1, (Set.Finite.mem_toFinset hfin).1 hx |>.2,
      (Set.Finite.mem_toFinset hfin).1 hx |>.1.2⟩

open Classical in
/-- The smallest violation count among the hypotheses `f 0, f 1, …` on the pairs `l`. -/
noncomputable def minViol (f : ℕ → Set X) (l : List (Sym2 X)) : ℕ :=
  sInf (Set.range fun i => violList (f i) l)

/-- Some hypothesis attains the smallest violation count. -/
theorem exists_minViol_index (f : ℕ → Set X) (l : List (Sym2 X)) :
    ∃ i, violList (f i) l = minViol f l :=
  Nat.sInf_mem (Set.range_nonempty fun i => violList (f i) l)

open Classical in
/-- The **least-violation rule** (Theorem 5.2 for `k = Fin`, Remark 5.8, Proposition 7.11): among
the enumerated hypotheses `f 0, f 1, …`, output the one of least index whose violation count is
smallest. -/
noncomputable def leastViolation (f : ℕ → Set X) (l : List (Sym2 X)) : Set X :=
  f (Nat.find (exists_minViol_index f l))

/-- **Proposition 7.11 (progress beats corruption).** Let the holes of the enumerated hypotheses be
pairwise disjoint (for distinct sets) and have at most `c` points each. Let `h = f i₀`. If, for all
large `n`, the number of honest positives of `h` among the first `n` pairs exceeds the target's own
violations by more than `c`, then the least-violation rule outputs `h` from some round on. No
assumption is made on the rate of corruption or on the stream beyond this. -/
theorem leastViolation_eventually {f : ℕ → Set X} {c : ℕ}
    (hdisj : ∀ i j, f i ≠ f j → Disjoint (f i)ᶜ (f j)ᶜ) (hsize : ∀ i, (f i)ᶜ.encard ≤ c)
    (i₀ : ℕ) (P : ℕ → Sym2 X)
    (hprog : ∀ᶠ n in Filter.atTop,
      violList (f i₀) (streamPrefix P n) + c < (honestPositives (f i₀) P n).ncard) :
    ∀ᶠ n in Filter.atTop, leastViolation f (streamPrefix P n) = f i₀ := by
  filter_upwards [hprog] with n hn
  set l := streamPrefix P n
  have hother : ∀ j, f j ≠ f i₀ → violList (f i₀) l < violList (f j) l := by
    intro j hj
    have hd : Disjoint (f i₀)ᶜ (f j)ᶜ := hdisj i₀ j (Ne.symm hj)
    have h1 : (honestPositives (f i₀) P n ∩ f j).ncard ≤ violList (f j) l := by
      rw [show l = streamPrefix P n from rfl, violList_streamPrefix]
      exact viol_ge_card_of_disjoint_holes hd P n
    have hfinP := honestPositives_finite (f i₀) P n
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (honestPositives (f i₀) P n) (f j)
      hfinP
    have hcfin : (f j)ᶜ.Finite := Set.finite_of_encard_le_coe (hsize j)
    have hcle : (f j)ᶜ.ncard ≤ c := by
      rw [Set.ncard_def]
      exact ENat.toNat_le_of_le_natCast (hsize j)
    have hdiff : (honestPositives (f i₀) P n \ f j).ncard ≤ c :=
      (Set.ncard_le_ncard (t := (f j)ᶜ)
        (fun x (hx : x ∈ honestPositives (f i₀) P n \ f j) => hx.2) hcfin).trans hcle
    omega
  have hmin : minViol f l ≤ violList (f i₀) l := Nat.sInf_le ⟨i₀, rfl⟩
  have hspec := Nat.find_spec (exists_minViol_index f l)
  by_contra hne
  have hne' : f (Nat.find (exists_minViol_index f l)) ≠ f i₀ := hne
  have := hother _ hne'
  omega

/-- The points that lie in a corrupt pair of a `k`-corrupted presentation form a finite set. -/
theorem finite_corruptPoints {k : ℕ} {S : Set X} {P : ℕ → Sym2 X} (hP : IsCtrPresentation k S P) :
    {x | ∃ t ∈ corruptTimes S P, x ∈ P t}.Finite := by
  have hcor : (corruptTimes S P).Finite := Set.finite_of_encard_le_coe hP.corrupt_le
  have : {x | ∃ t ∈ corruptTimes S P, x ∈ P t} = ⋃ t ∈ corruptTimes S P, {x | x ∈ P t} := by
    ext x; simp
  rw [this]
  exact hcor.biUnion fun t _ => finite_mem_sym2 _

open Classical in
/-- The target's violation count never exceeds the number of corrupt pairs. -/
theorem viol_le_of_isCtrPresentation {k : ℕ} {S : Set X} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k S P) (n : ℕ) : violList S (streamPrefix P n) ≤ k := by
  rw [violList_streamPrefix]
  have hsub : (↑((Finset.range n).filter fun t => ¬ Crosses S (P t)) : Set ℕ) ⊆
      corruptTimes S P := fun t ht => (Finset.mem_filter.1 ht).2
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this.trans hP.corrupt_le

/-- On a `k`-corrupted presentation of a hypothesis with infinite support, the number of honest
positives grows without bound. -/
theorem honestPositives_unbounded {k : ℕ} {S : Set X} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k S P) (hS : S.Infinite) (M : ℕ) :
    ∃ N, ∀ n ≥ N, M ≤ (honestPositives S P n).ncard := by
  have hfinB := finite_corruptPoints hP
  obtain ⟨V, hVsub, hVcard⟩ := (hS.sdiff hfinB).exists_subset_card_eq M
  have hhon : ∀ x ∈ (V : Set X), ∃ t, Crosses S (P t) ∧ x ∈ P t := by
    intro x hx
    obtain ⟨hxS, hxB⟩ := hVsub hx
    obtain ⟨t, ht⟩ := hP.covers x hxS
    refine ⟨t, ?_, ht⟩
    by_contra hc
    exact hxB ⟨t, hc, ht⟩
  choose! τ hτ using hhon
  refine ⟨V.sup τ + 1, fun n hn => ?_⟩
  have hsub : (V : Set X) ⊆ honestPositives S P n := fun x hx =>
    ⟨(hVsub hx).1, τ x, by have := Finset.le_sup (f := τ) hx; omega, (hτ x hx).1, (hτ x hx).2⟩
  have := Set.ncard_le_ncard hsub (honestPositives_finite S P n)
  rwa [Set.ncard_coe_finset, hVcard] at this

/-- **Corollary 7.5(a), sufficiency with bounded holes; Example 7.6.** A countable class of
hypotheses with infinite supports, pairwise disjoint holes and holes of at most `c` points lies in
`Fin`-`CtrId`. The least-violation rule needs no knowledge of the corruption budget. -/
theorem finCtrIdentifiable_of_small_disjoint_holes {C : Set (Set X)} {c : ℕ} (hC : C.Countable)
    (hdisj : ∀ g ∈ C, ∀ g' ∈ C, g ≠ g' → Disjoint gᶜ g'ᶜ) (hsize : ∀ g ∈ C, gᶜ.encard ≤ c)
    (hinf : ∀ g ∈ C, g.Infinite) : FinCtrIdentifiable C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp⟩
  obtain ⟨f, hf⟩ := hC.exists_eq_range hne
  have hfC : ∀ i, f i ∈ C := fun i => hf ▸ Set.mem_range_self i
  refine ⟨fun l => leastViolation f l, ?_⟩
  intro S hS P ⟨k, hP⟩
  rw [hf] at hS
  obtain ⟨i₀, rfl⟩ := hS
  have hprog : ∀ᶠ n in Filter.atTop,
      violList (f i₀) (streamPrefix P n) + c < (honestPositives (f i₀) P n).ncard := by
    obtain ⟨N, hN⟩ := honestPositives_unbounded hP (hinf _ (hfC i₀)) (k + c + 1)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have := viol_le_of_isCtrPresentation hP n
    have := hN n hn
    omega
  have hev := leastViolation_eventually (fun i j hij => hdisj _ (hfC i) _ (hfC j) hij)
    (fun i => hsize _ (hfC i)) i₀ P hprog
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  exact ⟨N, hN⟩

/-- The hole of the `i`-th member of the concrete co-`r` class over `ℕ`: the `r` numbers
`r i, …, r i + r - 1`. -/
def holeBlock (r i : ℕ) : Set ℕ := (fun j => r * i + j) '' Set.Iio r

/-- The concrete **co-`r` class** over `ℕ` (Example 7.6): the complements of the blocks
`holeBlock r i`. For `r = 1` this is the co-singleton class. -/
def coBlockClass (r : ℕ) : Set (Set ℕ) := Set.range fun i => (holeBlock r i)ᶜ

/-- Each block has `r` points. -/
theorem encard_holeBlock (r i : ℕ) : (holeBlock r i).encard = r := by
  rw [holeBlock, (add_right_injective (r * i)).encard_image, ← Finset.coe_range,
    Set.encard_coe_eq_coe_finsetCard]
  simp

/-- Distinct blocks are disjoint. -/
theorem disjoint_holeBlock {r : ℕ} (hr : 0 < r) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (holeBlock r i) (holeBlock r j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have ha' : a < r := ha
  have hb' : b < r := hb
  simp only at hab
  have h2 := congrArg (· / r) hab
  simp only [Nat.mul_add_div hr, Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb', add_zero] at h2
  exact hij h2.symm

/-- **Example 7.6 (co-`r` classes).** The co-`r` class over `ℕ` is in `Fin`-`CtrId`, by the
least-violation rule, and not in `r`-`TxtId`, for every `r ≥ 1`. The case `r = 1` is the
co-singleton class of Theorems 7.2 and 7.3. -/
theorem coBlockClass_example {r : ℕ} (hr : 1 ≤ r) :
    FinCtrIdentifiable (coBlockClass r) ∧ ¬ TxtIdentifiable r (coBlockClass r) := by
  have hpos : 0 < r := hr
  constructor
  · refine finCtrIdentifiable_of_small_disjoint_holes (c := r) (Set.countable_range _) ?_ ?_ ?_
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      rw [compl_compl, compl_compl]
      exact disjoint_holeBlock hpos hij
    · rintro _ ⟨i, rfl⟩
      rw [compl_compl, encard_holeBlock]
    · rintro _ ⟨i, rfl⟩
      exact (Set.Finite.image _ (Set.finite_Iio r) : (holeBlock r i).Finite).infinite_compl
  · have h0 : (holeBlock r 0).Nonempty := ⟨0, 0, Set.mem_Iio.2 hpos, by simp⟩
    have h1 : (holeBlock r 1).Nonempty := ⟨r * 1 + 0, 0, Set.mem_Iio.2 hpos, rfl⟩
    refine not_txtIdentifiable_of_small_holes (r := r) (S := (holeBlock r 0)ᶜ)
      (T := (holeBlock r 1)ᶜ) ⟨0, rfl⟩ ⟨1, rfl⟩ ?_ ?_ ?_
    · intro h
      have h' := compl_injective h
      obtain ⟨x, hx⟩ := h0
      have := (Set.disjoint_left.1 (disjoint_holeBlock hpos (zero_ne_one : (0 : ℕ) ≠ 1))) hx
      exact this (h' ▸ hx)
    · rw [compl_compl, encard_holeBlock]
    · rw [compl_compl, encard_holeBlock]

/-- **Corollary 7.5(a), open.** For a countable class of proper nontrivial hypotheses with at least
two members, `Fin`-`CtrId` holds exactly when the holes are pairwise disjoint and the union of any
two holes misses infinitely many points. The paper derives it from Theorem 5.2 for `k = Fin`.
Sufficiency with bounded holes is `finCtrIdentifiable_of_small_disjoint_holes`; the general
statement, and necessity, are not formalized here. -/
def DisjointHolesCharacterization (X : Type*) : Prop :=
  ∀ C : Set (Set X), C.Countable → (∀ g ∈ C, g.Nonempty ∧ g ≠ Set.univ) →
    (∃ g ∈ C, ∃ g' ∈ C, g ≠ g') →
      (FinCtrIdentifiable C ↔
        (∀ g ∈ C, ∀ g' ∈ C, g ≠ g' → Disjoint gᶜ g'ᶜ ∧ (gᶜ ∪ g'ᶜ)ᶜ.Infinite))

end LeanInterp.LearningInTheLimit
