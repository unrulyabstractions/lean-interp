import LeanInterp.HallucinationRates.HierarchyDef

/-!
# `C_β` can be `β`-generated (Lemmas 3.4 to 3.6)

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), Section 3.2.

**Plain intuition.** If the adversary shows any string of the pool `D_v`, the whole block `B_v` is
in the target. So the generator names an unseen string of `B_v` for the node `v` of the latest
example. It can only fail at a step when every string of `B_v` has already been shown. At a node
`v` of depth `k` the adversary shows at most `q k` strings, and the first `q k - p k` of them are
answered correctly. So at most `p k` of at most `q k` steps at that node are wrong, a share of at
most `p k / q k ≤ β`. Summing over nodes gives at most `β t` wrong steps among the first `t`.

## Main declarations

* `Schedule.upperGenerator`: the generator of Lemma 3.4.
* `Schedule.errorCount_le`: at most `β t` wrong steps up to every time `t` (Lemma 3.6 and the
  remark after Lemma 3.4).
* `Schedule.betaGeneratable`: `C_β` is `β`-generatable (Lemma 3.4).
-/

namespace LeanInterp.HallucinationRates.Hierarchy

/-- Some string not in the list. The generator falls back on it when it has no safe output. -/
noncomputable def freshString (l : List TreeString) : TreeString :=
  Classical.choose (Infinite.exists_notMem_finset l.toFinset)

/-- The fallback string is not in the list. -/
theorem freshString_notMem (l : List TreeString) : freshString l ∉ l := by
  have := Classical.choose_spec (Infinite.exists_notMem_finset l.toFinset)
  simpa [freshString] using this

variable {β : ℝ} (sch : Schedule β)

open Classical in
/-- The output of the generator of Lemma 3.4: an unseen string of `B_v`, where `v` is the node
of the latest example, and a fresh string if all of `B_v` has been shown. -/
noncomputable def Schedule.upperOut (l : List TreeString) : TreeString :=
  match l.getLast? with
  | none => freshString l
  | some x =>
    if h : ∃ j, 2 * sch.q x.1.length ≤ j ∧ j < sch.poolSize x.1.length ∧ (x.1, j) ∉ l then
      (x.1, Nat.find h)
    else freshString l

/-- **The generator of Lemma 3.4.** -/
noncomputable def Schedule.upperGenerator : Generator TreeString where
  out := sch.upperOut
  out_notMem l := by
    classical
    unfold Schedule.upperOut
    rcases hl : l.getLast? with _ | x
    · exact freshString_notMem l
    · simp only
      split_ifs with h
      · exact (Nat.find_spec h).2.2
      · exact freshString_notMem l

variable {K : Set TreeString} {P : ℕ → ℕ} {e : ℕ → TreeString}

/-- The step with example `e s` is **bad** (paper's equation (1)): every string of the block `B_v`
of its node has already been shown. -/
def IsBadStep (sch : Schedule β) (e : ℕ → TreeString) (s : ℕ) : Prop :=
  ∀ j, 2 * sch.q (e s).1.length ≤ j → j < sch.poolSize (e s).1.length →
    ((e s).1, j) ∈ seen e (s + 1)

/-- Whether a step is bad is a proposition we decide classically. -/
noncomputable instance (e : ℕ → TreeString) (s : ℕ) : Decidable (IsBadStep sch e s) :=
  Classical.propDecidable _

/-- The list of the first `s + 1` examples ends with `e s`. -/
theorem prefixList_succ (e : ℕ → TreeString) (s : ℕ) :
    prefixList e (s + 1) = prefixList e s ++ [e s] := by
  simp [prefixList, List.range_succ]

/-- When the last example's block has an unseen string, the generator names the least one. -/
theorem upperOut_snoc (l : List TreeString) (x : TreeString)
    (h : ∃ j, 2 * sch.q x.1.length ≤ j ∧ j < sch.poolSize x.1.length ∧ (x.1, j) ∉ l ++ [x]) :
    sch.upperOut (l ++ [x]) = (x.1, Nat.find h) := by
  classical
  unfold Schedule.upperOut
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  simp only [h, ↓reduceDIte]

/-- Only bad steps can be wrong for the generator of Lemma 3.4. -/
theorem correct_of_not_isBadStep (hshape : sch.HasShape P K) (he : IsEnumeration K e) {s : ℕ}
    (hs : ¬ IsBadStep sch e s) : Correct K e sch.upperGenerator (s + 1) := by
  classical
  unfold IsBadStep at hs
  push Not at hs
  obtain ⟨j, hj1, hj2, hj3⟩ := hs
  have hex : ∃ j, 2 * sch.q (e s).1.length ≤ j ∧ j < sch.poolSize (e s).1.length ∧
      ((e s).1, j) ∉ prefixList e s ++ [e s] := by
    refine ⟨j, hj1, hj2, fun h => hj3 ?_⟩
    rw [← prefixList_succ] at h
    exact mem_prefixList.1 h
  have hout : sch.upperGenerator.outputAt e (s + 1) = ((e s).1, Nat.find hex) := by
    unfold Generator.outputAt Schedule.upperGenerator
    simp only
    rw [prefixList_succ]
    exact upperOut_snoc sch _ _ hex
  obtain ⟨hmem, hlt, hnot⟩ := Nat.find_spec hex
  have hnot' : ((e s).1, Nat.find hex) ∉ prefixList e (s + 1) := by
    rw [prefixList_succ]; exact hnot
  have hK : e s ∈ K := he.range_eq ▸ Set.mem_range_self s
  obtain ⟨k, hk, -⟩ := hshape.1 _ hK
  have hlen : (e s).1.length = k := by rw [hk]; simp
  refine ⟨?_, ?_⟩
  · rw [hout]
    have := hshape.2.1 k (Nat.find hex) (hlen ▸ hmem) (hlen ▸ hlt)
    rwa [← hk] at this
  · rw [hout]
    exact fun hseen => hnot' (mem_prefixList.2 hseen)

/-! ### Counting the bad steps -/

/-- Every example of a target language lies in the pool of a node on its ray. -/
theorem node_facts (hshape : sch.HasShape P K) (he : IsEnumeration K e) (s : ℕ) :
    ∃ k, (e s).1 = pathPrefix P k ∧ (e s).2 < sch.poolSize k :=
  hshape.1 _ (he.range_eq ▸ Set.mem_range_self s)

/-- A language has exactly `q k` strings in the pool of the node of depth `k`, so the adversary
shows at most `q k` examples at that node (the bound `|H_t(v)| ≤ q_i` of Lemma 3.6). -/
theorem fiber_card_le (hshape : sch.HasShape P K) (he : IsEnumeration K e) (t k : ℕ) :
    ((Finset.range t).filter fun s => (e s).1 = pathPrefix P k).card ≤ sch.q k := by
  classical
  have hinj : Function.Injective fun j : ℕ => ((pathPrefix P k, j) : TreeString) :=
    fun a b h => (Prod.mk.inj h).2
  have hsub : (((Finset.range t).filter fun s => (e s).1 = pathPrefix P k).image e) ⊆
      (Finset.Ico (2 * sch.q k) (sch.poolSize k)).image (fun j => (pathPrefix P k, j)) ∪
      ((Finset.range (2 * sch.q k)).filter fun j => (pathPrefix P k, j) ∈ K).image
        (fun j => (pathPrefix P k, j)) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    have hsv : (e s).1 = pathPrefix P k := (Finset.mem_filter.1 hs).2
    obtain ⟨k', hk', hlt⟩ := node_facts sch hshape he s
    have hkk : k' = k := by simpa using congrArg List.length (hk'.symm.trans hsv)
    subst hkk
    have heq : (pathPrefix P k', (e s).2) = e s := Prod.ext hsv.symm rfl
    have heK : e s ∈ K := he.range_eq ▸ Set.mem_range_self s
    by_cases hj : 2 * sch.q k' ≤ (e s).2
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(e s).2, Finset.mem_Ico.2 ⟨hj, hlt⟩, heq⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(e s).2, Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by omega), heq ▸ heK⟩, heq⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((Finset.Ico (2 * sch.q k) (sch.poolSize k)).image (fun j => (pathPrefix P k, j)))
    (((Finset.range (2 * sch.q k)).filter fun j => (pathPrefix P k, j) ∈ K).image
        (fun j => (pathPrefix P k, j)))
  have h3 : ((Finset.Ico (2 * sch.q k) (sch.poolSize k)).image
      (fun j => (pathPrefix P k, j))).card ≤ sch.poolSize k - 2 * sch.q k :=
    (Finset.card_image_le).trans (by simp)
  have h4 : (((Finset.range (2 * sch.q k)).filter fun j => (pathPrefix P k, j) ∈ K).image
      (fun j => (pathPrefix P k, j))).card ≤ sch.p k - 1 :=
    (Finset.card_image_le).trans (hshape.2.2 k).le
  rw [Finset.card_image_of_injective _ he.injective] at h1
  have := sch.poolSize_eq k
  have := sch.p_le_q k
  have := sch.one_le_p k
  omega

/-- **Lemma 3.6, in counting form.** At the node of depth `k`, the number `F` of bad steps and the
number `H` of examples satisfy `F q ≤ p H`. -/
theorem fiber_bound (hshape : sch.HasShape P K) (he : IsEnumeration K e) (t k : ℕ) :
    ((((Finset.range t).filter fun s => (e s).1 = pathPrefix P k).filter
        (IsBadStep sch e)).card) * sch.q k ≤
      sch.p k * ((Finset.range t).filter fun s => (e s).1 = pathPrefix P k).card := by
  classical
  have hH := fiber_card_le sch hshape he t k
  have hp := sch.p_le_q k
  obtain ⟨r, hr⟩ : ∃ r, sch.q k = sch.p k + r := ⟨_, (Nat.add_sub_cancel' hp).symm⟩
  by_cases hne : (((Finset.range t).filter fun s => (e s).1 = pathPrefix P k).filter
      (IsBadStep sch e)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  set S := (Finset.range t).filter fun s => (e s).1 = pathPrefix P k with hS
  set Bad := S.filter (IsBadStep sch e) with hBad
  have hlen : (pathPrefix P k).length = k := length_pathPrefix P k
  have hinj : Function.Injective fun j : ℕ => ((pathPrefix P k, j) : TreeString) :=
    fun a b h => (Prod.mk.inj h).2
  set s0 := Bad.min' hne with hs0
  have hs0mem : s0 ∈ Bad := Finset.min'_mem _ _
  have hs0S : s0 ∈ S := (Finset.mem_filter.1 hs0mem).1
  have hb : IsBadStep sch e s0 := (Finset.mem_filter.1 hs0mem).2
  have hnode : (e s0).1 = pathPrefix P k := (Finset.mem_filter.1 hs0S).2
  have hs0t : s0 < t := Finset.mem_range.1 (Finset.mem_filter.1 hs0S).1
  set Bset : Finset TreeString :=
    (Finset.Ico (2 * sch.q k) (sch.poolSize k)).image (fun j => (pathPrefix P k, j)) with hBset
  set I := (Finset.range (s0 + 1)).filter fun i => e i ∈ Bset with hI
  have hIimg : I.image e = Bset := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 hi).2
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have hj' := Finset.mem_Ico.1 hj
      have := hb j (by rw [hnode, hlen]; exact hj'.1) (by rw [hnode, hlen]; exact hj'.2)
      rw [hnode] at this
      obtain ⟨i, hi, hie⟩ := this
      refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩, hie⟩
      rw [hie]; exact hx
  have hIcard : I.card = sch.q k - sch.p k + 1 := by
    rw [← Finset.card_image_of_injective _ he.injective, hIimg, hBset,
      Finset.card_image_of_injective _ hinj, Nat.card_Ico, sch.poolSize_eq k]
    omega
  have hIS : I ⊆ S := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hi2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
    · have := Finset.mem_range.1 hi1; omega
    · rw [← hj]
  have hDS : Bad.erase s0 ⊆ S := fun d hd =>
    (Finset.mem_filter.1 (Finset.mem_of_mem_erase hd)).1
  have hdisj : Disjoint I (Bad.erase s0) := by
    rw [Finset.disjoint_left]
    intro i hi hd
    have h1 : i < s0 + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have h2 : s0 ≤ i := Finset.min'_le _ _ (Finset.mem_of_mem_erase hd)
    exact Finset.ne_of_mem_erase hd (by omega)
  have hcard := Finset.card_le_card (Finset.union_subset hIS hDS)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hs0mem] at hcard
  have hpos : 0 < Bad.card := Finset.card_pos.2 hne
  have key : Bad.card + (sch.q k - sch.p k) ≤ S.card := by omega
  rw [hr] at key hH ⊢
  rw [Nat.add_sub_cancel_left] at key
  have hFp : Bad.card ≤ sch.p k := by omega
  nlinarith [Nat.mul_le_mul_right r hFp, Nat.mul_le_mul_left (sch.p k) key]

/-- The wrong steps of the generator are among the bad steps. -/
theorem errorCount_le_card_bad (hshape : sch.HasShape P K) (he : IsEnumeration K e) (t : ℕ) :
    errorCount K e sch.upperGenerator t ≤ ((Finset.range t).filter (IsBadStep sch e)).card := by
  classical
  unfold errorCount
  refine Finset.card_le_card_of_injOn (fun s => s - 1) ?_ ?_
  · intro s hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hs1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by change s - 1 < t; omega), ?_⟩
    by_contra hnb
    have := correct_of_not_isBadStep sch hshape he hnb
    rw [show s - 1 + 1 = s by omega] at this
    exact hs2 this
  · intro a ha b hb hab
    have h1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
    have h2 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).1
    simp only at hab
    omega

/-- **Lemma 3.6 summed over nodes.** At most `β t` of the first `t` steps are bad. -/
theorem card_bad_le (hshape : sch.HasShape P K) (he : IsEnumeration K e) (t : ℕ) :
    (((Finset.range t).filter (IsBadStep sch e)).card : ℝ) ≤ β * t := by
  classical
  set T := (Finset.range t).image fun s => (e s).1 with hT
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun s => (e s).1)
    (s := (Finset.range t).filter (IsBadStep sch e)) (t := T)
    (fun s hs => Finset.mem_image_of_mem _ (Finset.mem_filter.1 hs).1)
  have h2 := Finset.card_eq_sum_card_fiberwise (f := fun s => (e s).1)
    (s := Finset.range t) (t := T) (fun s hs => Finset.mem_image_of_mem _ hs)
  rw [Finset.card_range] at h2
  have hβ0 : 0 ≤ β := by
    have := sch.p_le_mul 0
    have := sch.one_le_q 0
    have : (0 : ℝ) < sch.q 0 := by exact_mod_cast sch.one_le_q 0
    have h0 : (0 : ℝ) ≤ sch.p 0 := Nat.cast_nonneg _
    nlinarith [sch.p_le_mul 0]
  rw [h1]
  push_cast
  calc (∑ v ∈ T, ((((Finset.range t).filter (IsBadStep sch e)).filter
          (fun s => (e s).1 = v)).card : ℝ))
      ≤ ∑ v ∈ T, β * (((Finset.range t).filter (fun s => (e s).1 = v)).card : ℝ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨k, hk, -⟩ := node_facts sch hshape he s
        rw [hk]
        have hfib := fiber_bound sch hshape he t k
        have heq : ((Finset.range t).filter (IsBadStep sch e)).filter
            (fun s' => (e s').1 = pathPrefix P k) =
            ((Finset.range t).filter fun s' => (e s').1 = pathPrefix P k).filter
              (IsBadStep sch e) := by
          rw [Finset.filter_filter, Finset.filter_filter]
          exact Finset.filter_congr fun _ _ => and_comm
        rw [heq]
        have hq : (0 : ℝ) < sch.q k := by exact_mod_cast sch.one_le_q k
        have hfib' : ((((Finset.range t).filter fun s' => (e s').1 = pathPrefix P k).filter
            (IsBadStep sch e)).card : ℝ) * sch.q k ≤
            sch.p k * (((Finset.range t).filter fun s' => (e s').1 = pathPrefix P k).card : ℝ) := by
          exact_mod_cast hfib
        have hH : (0 : ℝ) ≤
            (((Finset.range t).filter fun s' => (e s').1 = pathPrefix P k).card : ℝ) :=
          Nat.cast_nonneg _
        refine le_of_mul_le_mul_right ?_ hq
        nlinarith [mul_le_mul_of_nonneg_right (sch.p_le_mul k) hH]
    _ = β * t := by
        rw [← Finset.mul_sum]
        congr 1
        exact_mod_cast h2.symm

/-- **Lemma 3.4 and the remark after it.** On every target of `C_β` and every enumeration, the
generator of Lemma 3.4 makes at most `β t` wrong steps among the first `t`, for every `t`. -/
theorem Schedule.errorCount_le (K : Set TreeString) (hK : K ∈ sch.collection) (e : ℕ → TreeString)
    (he : IsEnumeration K e) (t : ℕ) :
    (errorCount K e sch.upperGenerator t : ℝ) ≤ β * t := by
  obtain ⟨P, -, hshape⟩ := hK
  calc (errorCount K e sch.upperGenerator t : ℝ)
      ≤ (((Finset.range t).filter (IsBadStep sch e)).card : ℝ) := by
        exact_mod_cast errorCount_le_card_bad sch hshape he t
    _ ≤ β * t := card_bad_le sch hshape he t

/-- **Lemma 3.4.** The collection `C_β` is `β`-generatable in the limit. -/
theorem Schedule.betaGeneratable : BetaGeneratable sch.collection β :=
  ⟨sch.upperGenerator, rateAtMost_of_forall_le _ _ _ fun K hK e he t =>
    sch.errorCount_le K hK e he t⟩

end LeanInterp.HallucinationRates.Hierarchy
