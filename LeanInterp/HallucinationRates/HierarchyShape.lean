import LeanInterp.HallucinationRates.HierarchyAdversary

/-!
# The adversary's target language belongs to `C_β` (Lemma 3.7)

Paper: Panigrahi, Wei and Zhang (arXiv 2607.23361), proof of Lemma 3.7.

**Plain intuition.** The adversary's examples are distinct. They follow the ray `ray`, and at the
node of depth `k` they are all of `B` and exactly `p k - 1` strings of `A`. So the set of examples
is a language of `C_β`, and the examples form an enumeration of it.

## Main declarations

* `advEnum_injective`: the adversary never repeats a string.
* `advLanguage`: the adversary's target language.
* `advLanguage_mem`: it belongs to `C_β` (the claim `K ∈ C_β` in the proof of Lemma 3.7).
* `advEnum_isEnumeration`: `advEnum` enumerates it.
-/

namespace LeanInterp.HallucinationRates.Hierarchy

variable {β : ℝ} (sch : Schedule β) (G : Generator TreeString)

/-- The examples of stage `j` lie at the node `pathPrefix (ray) j`. -/
theorem advEnum_fst (j m : ℕ) (hm : m < sch.q j) :
    (advEnum sch G (sch.cumul j + m)).1 = pathPrefix (ray sch G) j := by
  rw [advEnum_stage sch G j m hm, nextExample_fst, node_eq_pathPrefix]

/-- The example at step `m` of stage `j` has an index below the pool size. -/
theorem advEnum_snd_lt (j m : ℕ) (hm : m < sch.q j) :
    (advEnum sch G (sch.cumul j + m)).2 < sch.poolSize j := by
  have hq : sch.q (node sch G j).length = sch.q j := by rw [length_node]
  have hp : sch.p (node sch G j).length = sch.p j := by rw [length_node]
  have hpool := sch.poolSize_eq j
  have hpq := sch.p_le_q j
  rw [advEnum_stage sch G j m hm]
  by_cases hb : m < sch.q j - sch.p j + 1
  · rw [nextExample_block sch G _ _ (by rw [length_node]; exact hb), hq]
    simp only
    omega
  · have := (nextExample_pick sch G (hist sch G j) (node sch G j) (m := m)
      (by rw [length_node]; omega) (by rw [length_node]; exact hm)).1
    rw [hq] at this
    omega

/-- The `B` examples of stage `j`: the string of `B` with index `2 q j + m` at step `m`. -/
theorem advEnum_block (j m : ℕ) (hm : m < sch.q j - sch.p j + 1) :
    advEnum sch G (sch.cumul j + m) = (pathPrefix (ray sch G) j, 2 * sch.q j + m) := by
  have hpq := sch.p_le_q j
  have hp := sch.one_le_p j
  rw [advEnum_stage sch G j m (by omega),
    nextExample_block sch G _ _ (by rw [length_node]; exact hm), node_eq_pathPrefix,
    length_pathPrefix]

/-- Within a stage, an earlier example is among the later ones. -/
theorem mem_stageAux_of_lt (hist : List TreeString) (v : List ℕ) {m₁ m₂ : ℕ} (h : m₁ < m₂) :
    nextExample sch G hist (stageAux sch G hist v m₁) v ∈ stageAux sch G hist v m₂ := by
  have hpre := take_stageAux sch G hist v (show m₁ + 1 ≤ m₂ by omega)
  have hmem : nextExample sch G hist (stageAux sch G hist v m₁) v ∈
      (stageAux sch G hist v m₂).take (m₁ + 1) := by
    rw [hpre, stageAux]
    simp
  exact List.mem_of_mem_take hmem

/-- Two different steps of one stage show different strings. -/
theorem advEnum_stage_ne (j : ℕ) {m₁ m₂ : ℕ} (h : m₁ < m₂) (hm₂ : m₂ < sch.q j) :
    advEnum sch G (sch.cumul j + m₁) ≠ advEnum sch G (sch.cumul j + m₂) := by
  rw [advEnum_stage sch G j m₁ (by omega), advEnum_stage sch G j m₂ hm₂]
  intro heq
  have := mem_stageAux_of_lt sch G (hist sch G j) (node sch G j) h
  rw [heq] at this
  exact nextExample_notMem sch G (hist sch G j) (node sch G j) (by rw [length_node]; exact hm₂)
    this

/-- **The adversary never repeats a string** (the adversary of Section 2 shows a new string at
every step). -/
theorem advEnum_injective : Function.Injective (advEnum sch G) := by
  intro s₁ s₂ heq
  obtain ⟨j₁, m₁, hm₁, rfl⟩ := sch.exists_stage s₁
  obtain ⟨j₂, m₂, hm₂, rfl⟩ := sch.exists_stage s₂
  have hf := congrArg Prod.fst heq
  rw [advEnum_fst sch G j₁ m₁ hm₁, advEnum_fst sch G j₂ m₂ hm₂] at hf
  have hj : j₁ = j₂ := by simpa using congrArg List.length hf
  subst hj
  rcases lt_trichotomy m₁ m₂ with h | h | h
  · exact absurd heq (advEnum_stage_ne sch G j₁ h hm₂)
  · rw [h]
  · exact absurd heq.symm (advEnum_stage_ne sch G j₁ h hm₁)

/-- **The adversary's target language**: the set of its examples. -/
noncomputable def advLanguage : Set TreeString := Set.range (advEnum sch G)

/-- The adversary's examples enumerate its target language. -/
theorem advEnum_isEnumeration : IsEnumeration (advLanguage sch G) (advEnum sch G) :=
  ⟨advEnum_injective sch G, rfl⟩

/-- The adversary's target has the shape of its ray. -/
theorem advLanguage_hasShape : sch.HasShape (ray sch G) (advLanguage sch G) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨s, rfl⟩
    obtain ⟨j, m, hm, rfl⟩ := sch.exists_stage s
    exact ⟨j, advEnum_fst sch G j m hm, advEnum_snd_lt sch G j m hm⟩
  · intro k j hj1 hj2
    have hpool := sch.poolSize_eq k
    have hpq := sch.p_le_q k
    refine ⟨sch.cumul k + (j - 2 * sch.q k), ?_⟩
    rw [advEnum_block sch G k _ (by omega)]
    congr 1
    omega
  · intro k
    have hpq := sch.p_le_q k
    have hp := sch.one_le_p k
    have hset : ((Finset.range (2 * sch.q k)).filter
        fun j => (pathPrefix (ray sch G) k, j) ∈ advLanguage sch G) =
        (Finset.Ico (sch.q k - sch.p k + 1) (sch.q k)).image
          (fun m => (advEnum sch G (sch.cumul k + m)).2) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨hj, s, hs⟩
        obtain ⟨j', m, hm, rfl⟩ := sch.exists_stage s
        have hf := congrArg Prod.fst hs
        rw [advEnum_fst sch G j' m hm] at hf
        have hjk : j' = k := by simpa using congrArg List.length hf
        subst hjk
        have hsnd := congrArg Prod.snd hs
        refine ⟨m, ⟨?_, hm⟩, hsnd⟩
        by_contra hlt
        have hlt' : m < sch.q j' - sch.p j' + 1 := by omega
        rw [advEnum_block sch G j' m hlt'] at hsnd
        simp only at hsnd
        omega
      · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
        have hpick := (nextExample_pick sch G (hist sch G k) (node sch G k) (m := m)
          (by rw [length_node]; omega) (by rw [length_node]; exact hm2)).1
        rw [length_node] at hpick
        refine ⟨?_, sch.cumul k + m, ?_⟩
        · rw [advEnum_stage sch G k m hm2]; exact hpick
        · exact Prod.ext (advEnum_fst sch G k m hm2) rfl
    rw [hset, Finset.card_image_of_injOn, Nat.card_Ico]
    · omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.coe_Ico, Set.mem_Ico] at hm₁ hm₂
      have hfst : advEnum sch G (sch.cumul k + m₁) = advEnum sch G (sch.cumul k + m₂) :=
        Prod.ext ((advEnum_fst sch G k m₁ hm₁.2).trans (advEnum_fst sch G k m₂ hm₂.2).symm) h
      have := advEnum_injective sch G hfst
      omega

/-- **The target language of Lemma 3.7 belongs to `C_β`.** -/
theorem advLanguage_mem : advLanguage sch G ∈ sch.collection :=
  ⟨ray sch G, isRay_ray sch G, advLanguage_hasShape sch G⟩

end LeanInterp.HallucinationRates.Hierarchy
