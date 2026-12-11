import LeanInterp.LearningInTheLimit.GenerationCountable

/-!
# The adversary for Theorem 6.19

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Theorem 6.19 and Appendix C.

**Plain intuition.** Fix any contrastive generator `G`. The adversary builds one infinite stream
of pairs phase by phase. Phase `m` shows the pair `{c_m, z}` with `z` in the leftover set `N`,
and then shows pairs `{α, β'}` and `{β, α'}` with `α ∈ A₁`, `β' ∈ B₂`, `β ∈ B₁`, `α' ∈ A₂`.
Every such pair crosses `a`, `b` and `s_{m+1}` at once. If a phase never ended, the stream would
be a clean presentation of `s_{m+1}`, so `G` would have to output a point of `A₁ ∪ B₁` after
finitely many rounds. So every phase ends, at a prefix after which `G` outputs a point of
`A₁ ∪ B₁`. The limit stream is a clean presentation of both `a` and `b`, and `G` outputs points of
`A₁ ∪ B₁` at arbitrarily late times. A point of `A₁` is not in `b`, and a point of `B₁` is not
in `a`, so `G` fails on `a` or on `b`.

The stream is coded by the list `ks` of phase lengths (rounds per phase), so no recursion on
streams is needed beyond the choice of each phase length.

## Main declarations

* `exists_phase_end`: the phase lemma, for any generator that generates every `s_m`.
* `not_ctrGeneratable_class619`: the class of Theorem 6.19 is not contrastively generatable.
* `theorem619NotGeneratable`: the open statement `Theorem619NotGeneratable`, now proved.
-/

namespace LeanInterp.LearningInTheLimit

/-- The pair `{c_i, z}` with `z = (5, 0)` in the leftover set `N`. -/
def cpair (i : ℕ) : Sym2 Dom619 := s(((0 : Fin 6), i), ((5 : Fin 6), 0))

/-- The pair `{α_j, β'_j}` with `α_j ∈ A₁` and `β'_j ∈ B₂`. -/
def kpair1 (j : ℕ) : Sym2 Dom619 := s(((1 : Fin 6), j), ((4 : Fin 6), j))

/-- The pair `{β_j, α'_j}` with `β_j ∈ B₁` and `α'_j ∈ A₂`. -/
def kpair2 (j : ℕ) : Sym2 Dom619 := s(((3 : Fin 6), j), ((2 : Fin 6), j))

/-- The adversary's pairs below the bound `B`: a pair `{c_i, z}` with `i < B`, or a round pair. -/
def IsAdv (B : ℕ) (p : Sym2 Dom619) : Prop :=
  (∃ i < B, p = cpair i) ∨ (∃ j, p = kpair1 j) ∨ (∃ j, p = kpair2 j)

/-- Allowing more phases keeps a pair admissible. -/
theorem IsAdv.mono {B B' : ℕ} {p : Sym2 Dom619} (h : IsAdv B p) (hB : B ≤ B') : IsAdv B' p := by
  rcases h with ⟨i, hi, rfl⟩ | h | h
  · exact Or.inl ⟨i, lt_of_lt_of_le hi hB, rfl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Every adversary pair crosses `a`. -/
theorem IsAdv.crosses_a {B : ℕ} {p : Sym2 Dom619} (h : IsAdv B p) : Crosses set619a p := by
  rcases h with ⟨i, _, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [cpair, kpair1, kpair2, set619a, Set.mem_ofPred_eq]

/-- Every adversary pair crosses `b`. -/
theorem IsAdv.crosses_b {B : ℕ} {p : Sym2 Dom619} (h : IsAdv B p) : Crosses set619b p := by
  rcases h with ⟨i, _, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [cpair, kpair1, kpair2, set619b, Set.mem_ofPred_eq]

/-- An adversary pair below the bound `B` crosses `s_M` for every `M ≥ B`. -/
theorem IsAdv.crosses_s {B M : ℕ} {p : Sym2 Dom619} (h : IsAdv B p) (hM : B ≤ M) :
    Crosses (set619s M) p := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [cpair, set619s, Set.mem_ofPred_eq]; omega
  · simp [kpair1, set619s, Set.mem_ofPred_eq]
  · simp [kpair2, set619s, Set.mem_ofPred_eq]

/-- The infinite stream of phase `m` that never ends, with rounds starting at index `j`: the
pair `{c_m, z}`, then `kpair1 j, kpair2 j, kpair1 (j+1), …`. -/
def phaseStream (m j t : ℕ) : Sym2 Dom619 :=
  if t = 0 then cpair m
  else if (t - 1) % 2 = 0 then kpair1 (j + (t - 1) / 2) else kpair2 (j + (t - 1) / 2)

/-- Every pair of phase `m` is admissible once `m + 1` phases are allowed. -/
theorem isAdv_phaseStream (m j t : ℕ) : IsAdv (m + 1) (phaseStream m j t) := by
  unfold phaseStream
  split_ifs
  · exact Or.inl ⟨m, Nat.lt_succ_self m, rfl⟩
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- Phase `m` opens with the pair `{c_m, z}`. -/
theorem phaseStream_zero (m j : ℕ) : phaseStream m j 0 = cpair m := by simp [phaseStream]

/-- The odd positions of a phase show the pairs `{α, β′}`, in order. -/
theorem phaseStream_one (m j r : ℕ) : phaseStream m j (1 + 2 * r) = kpair1 (j + r) := by
  have h0 : ¬ (1 + 2 * r = 0) := by omega
  have h1 : (1 + 2 * r - 1) % 2 = 0 := by omega
  have h2 : (1 + 2 * r - 1) / 2 = r := by omega
  simp only [phaseStream, h0, h1, h2, ↓reduceIte]

/-- The even positions of a phase show the pairs `{β, α′}`, in order. -/
theorem phaseStream_two (m j r : ℕ) : phaseStream m j (2 + 2 * r) = kpair2 (j + r) := by
  have h0 : ¬ (2 + 2 * r = 0) := by omega
  have h1 : ¬ ((2 + 2 * r - 1) % 2 = 0) := by omega
  have h2 : (2 + 2 * r - 1) / 2 = r := by omega
  simp only [phaseStream, h0, h1, h2, ↓reduceIte]

/-- The `i`-th entry of a stream prefix is the `i`-th entry of the stream. -/
theorem streamPrefix_getElem {α : Type*} (e : ℕ → α) (n i : ℕ) (h : i < (streamPrefix e n).length) :
    (streamPrefix e n)[i] = e i := by
  simp [streamPrefix]

/-- Phase `m` with `k` rounds, rounds starting at index `j`: a finite block of pairs. -/
def block (m j k : ℕ) : List (Sym2 Dom619) := streamPrefix (phaseStream m j) (1 + 2 * k)

/-- A block of `k` rounds has `1 + 2k` pairs. -/
@[simp] theorem length_block (m j k : ℕ) : (block m j k).length = 1 + 2 * k := by
  simp [block]

/-- The finite stream of the phases with lengths `ks`, starting at phase `m` and round `j`. -/
def build : ℕ → ℕ → List ℕ → List (Sym2 Dom619)
  | _, _, [] => []
  | m, j, k :: ks => block m j k ++ build (m + 1) (j + k) ks

/-- Appending one more phase to the list of phase lengths appends its block to the stream. -/
theorem build_snoc (m j : ℕ) (ks : List ℕ) (k : ℕ) :
    build m j (ks ++ [k]) = build m j ks ++ block (m + ks.length) (j + ks.sum) k := by
  induction ks generalizing m j with
  | nil => simp [build]
  | cons a ks ih =>
    simp only [List.cons_append, build, ih, List.append_assoc, List.length_cons, List.sum_cons]
    congr 3 <;> omega

/-- Every pair in `build m j ks` is an adversary pair below `m + ks.length`. -/
theorem isAdv_of_mem_build {m j : ℕ} {ks : List ℕ} {p : Sym2 Dom619} (h : p ∈ build m j ks) :
    IsAdv (m + ks.length) p := by
  induction ks generalizing m j with
  | nil => simp [build] at h
  | cons k ks ih =>
    simp only [build, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, _, rfl⟩ := (mem_seenAt_iff _ _ _).1 (show p ∈ seenAt _ _ from h)
      exact (isAdv_phaseStream m j i).mono (by simp)
    · have := ih h
      refine this.mono ?_
      simp only [List.length_cons]
      omega

/-- The opening pair `{c_i, z}` of every built phase `i`, with `m ≤ i < m + ks.length`, appears. -/
theorem cpair_mem_build {m j : ℕ} {ks : List ℕ} {i : ℕ} (h1 : m ≤ i) (h2 : i < m + ks.length) :
    cpair i ∈ build m j ks := by
  induction ks generalizing m j with
  | nil => simp at h2; omega
  | cons k ks ih =>
    simp only [build, List.mem_append]
    by_cases hi : i = m
    · subst hi
      left
      refine (mem_seenAt_iff _ _ _).2 ⟨0, by simp, ?_⟩
      exact phaseStream_zero _ _
    · right
      exact ih (by omega) (by simp at h2; omega)

/-- The pair `{α_i, β′_i}` appears for every round index `i` with `j ≤ i < j + ks.sum`. -/
theorem kpair1_mem_build {m j : ℕ} {ks : List ℕ} {i : ℕ} (h1 : j ≤ i) (h2 : i < j + ks.sum) :
    kpair1 i ∈ build m j ks := by
  induction ks generalizing m j with
  | nil => simp at h2; omega
  | cons k ks ih =>
    simp only [build, List.mem_append]
    by_cases hi : i < j + k
    · left
      refine (mem_seenAt_iff _ _ _).2 ⟨1 + 2 * (i - j), by omega, ?_⟩
      rw [phaseStream_one]
      congr 1
      omega
    · right
      exact ih (by omega) (by simp at h2; omega)

/-- The pair `{β_i, α′_i}` appears for every round index `i` with `j ≤ i < j + ks.sum`. -/
theorem kpair2_mem_build {m j : ℕ} {ks : List ℕ} {i : ℕ} (h1 : j ≤ i) (h2 : i < j + ks.sum) :
    kpair2 i ∈ build m j ks := by
  induction ks generalizing m j with
  | nil => simp at h2; omega
  | cons k ks ih =>
    simp only [build, List.mem_append]
    by_cases hi : i < j + k
    · left
      refine (mem_seenAt_iff _ _ _).2 ⟨2 + 2 * (i - j), by omega, ?_⟩
      rw [phaseStream_two]
      congr 1
      omega
    · right
      exact ih (by omega) (by simp at h2; omega)

/-! ### Gluing a finite list to an infinite stream -/

/-- The stream that lists `L` first and then continues with `f`. -/
def glueStream (L : List (Sym2 Dom619)) (f : ℕ → Sym2 Dom619) (n : ℕ) : Sym2 Dom619 :=
  if h : n < L.length then L[n] else f (n - L.length)

/-- Inside the finite prefix, the glued stream reads the prefix. -/
theorem glueStream_of_lt {L : List (Sym2 Dom619)} {f : ℕ → Sym2 Dom619} {n : ℕ}
    (h : n < L.length) : glueStream L f n = L[n] := by
  simp [glueStream, h]

/-- After the finite prefix, the glued stream reads the tail stream. -/
theorem glueStream_add {L : List (Sym2 Dom619)} {f : ℕ → Sym2 Dom619} (t : ℕ) :
    glueStream L f (L.length + t) = f t := by
  simp [glueStream]

/-- The prefix of the glued stream of length `|L| + k` is `L` followed by the prefix of `f`. -/
theorem streamPrefix_glueStream (L : List (Sym2 Dom619)) (f : ℕ → Sym2 Dom619) (k : ℕ) :
    streamPrefix (glueStream L f) (L.length + k) = L ++ streamPrefix f k := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [streamPrefix_getElem]
    by_cases hi : i < L.length
    · rw [List.getElem_append_left hi, glueStream_of_lt hi]
    · rw [List.getElem_append_right (by omega), streamPrefix_getElem]
      have : i = L.length + (i - L.length) := by omega
      conv_lhs => rw [this]
      exact glueStream_add _

/-- A point of a pair in the listed part is covered by the glued stream. -/
theorem exists_mem_glueStream {L : List (Sym2 Dom619)} {f : ℕ → Sym2 Dom619}
    {p : Sym2 Dom619} (hp : p ∈ L) : ∃ t < L.length, glueStream L f t = p := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hp
  exact ⟨t, ht, glueStream_of_lt ht⟩

/-! ### The phase lemma -/

/-- **The phase lemma.** If `G` generates every `s_M` (`M ≥ 1`), then after any finite history
`build 0 0 ks` of earlier phases, the next phase ends: for some number `k ≥ 1` of rounds, `G`
outputs a point of `A₁` or of `B₁` after the history followed by phase `|ks|` with `k` rounds.
Otherwise the history followed by the never-ending phase would be a clean presentation of
`s_{|ks|+1}` on which `G` never outputs a new positive. -/
theorem exists_phase_end (G : CtrGenerator Dom619)
    (hG : ∀ M, 1 ≤ M → G.Generates (set619s M)) (ks : List ℕ) :
    ∃ k, 1 ≤ k ∧ ((G (build 0 0 ks ++ block ks.length ks.sum k)).1 = 1 ∨
      (G (build 0 0 ks ++ block ks.length ks.sum k)).1 = 3) := by
  by_contra hcon
  push Not at hcon
  have hLlen : ∀ {p}, p ∈ build 0 0 ks → IsAdv (ks.length + 1) p := fun h =>
    (isAdv_of_mem_build h).mono (by omega)
  set L := build 0 0 ks with hL
  set P := glueStream L (phaseStream ks.length ks.sum) with hPdef
  -- a pair of `L` appears in `P` at a position below `|L|`
  have hmemL : ∀ {p : Sym2 Dom619} {x : Dom619}, p ∈ L → x ∈ p → ∃ t < L.length, x ∈ P t := by
    intro p x hp hx
    obtain ⟨t, ht, he⟩ := exists_mem_glueStream (f := phaseStream ks.length ks.sum) hp
    exact ⟨t, ht, by change x ∈ glueStream _ _ t; rw [he]; exact hx⟩
  have hseen : ∀ i, i ≤ ks.length → ∃ t < L.length + 1, ((0 : Fin 6), i) ∈ P t := by
    intro i hi
    by_cases hlt : i < ks.length
    · obtain ⟨t, ht, hx⟩ :=
        hmemL (cpair_mem_build (m := 0) (j := 0) (ks := ks) (i := i) (by omega) (by omega))
          (Sym2.mem_mk_left _ _)
      exact ⟨t, by omega, hx⟩
    · have hi' : i = ks.length := by omega
      refine ⟨L.length, Nat.lt_succ_self _, ?_⟩
      have h0 := glueStream_add (L := L) (f := phaseStream ks.length ks.sum) 0
      rw [Nat.add_zero, phaseStream_zero] at h0
      change _ ∈ glueStream _ _ _
      rw [h0, hi']
      exact Sym2.mem_mk_left _ _
  have hP : IsCtrPresentation 0 (set619s (ks.length + 1)) P := by
    rw [isCtrPresentation_zero_iff]
    refine ⟨fun t => ?_, ?_⟩
    · have : IsAdv (ks.length + 1) (P t) := by
        by_cases ht : t < L.length
        · rw [hPdef, glueStream_of_lt ht]
          exact hLlen (List.getElem_mem ht)
        · rw [hPdef]
          simp only [glueStream, ht, ↓reduceDIte]
          exact isAdv_phaseStream _ _ _
      exact this.crosses_s le_rfl
    · rintro ⟨a, b⟩ hx
      rcases hx with ⟨ha, hb⟩ | ha | ha
      · obtain ⟨t, -, hx⟩ := hseen b (by simp only at hb; omega)
        have : a = 0 := ha
        subst this
        exact ⟨t, hx⟩
      · have ha' : a = 1 := ha
        subst ha'
        by_cases hb : b < ks.sum
        · obtain ⟨t, -, hx⟩ := hmemL (kpair1_mem_build (m := 0) (j := 0) (ks := ks) (i := b)
            (by omega) (by omega))
            (Sym2.mem_mk_left _ _)
          exact ⟨t, hx⟩
        · refine ⟨L.length + (1 + 2 * (b - ks.sum)), ?_⟩
          rw [hPdef, glueStream_add, phaseStream_one]
          have : ks.sum + (b - ks.sum) = b := by omega
          rw [this]
          exact Sym2.mem_mk_left _ _
      · have ha' : a = 3 := ha
        subst ha'
        by_cases hb : b < ks.sum
        · obtain ⟨t, -, hx⟩ := hmemL (kpair2_mem_build (m := 0) (j := 0) (ks := ks) (i := b)
            (by omega) (by omega))
            (Sym2.mem_mk_left _ _)
          exact ⟨t, hx⟩
        · refine ⟨L.length + (2 + 2 * (b - ks.sum)), ?_⟩
          rw [hPdef, glueStream_add, phaseStream_two]
          have : ks.sum + (b - ks.sum) = b := by omega
          rw [this]
          exact Sym2.mem_mk_left _ _
  obtain ⟨N, hN⟩ := hG (ks.length + 1) (by omega) P hP
  set k := N + 1 with hk
  have hn := hN (L.length + (1 + 2 * k)) (by omega)
  have hpre : streamPrefix P (L.length + (1 + 2 * k)) = L ++ block ks.length ks.sum k := by
    rw [hPdef, streamPrefix_glueStream]
    rfl
  rw [hpre] at hn
  obtain ⟨⟨hxs, hxn⟩⟩ := (⟨hn⟩ : Nonempty _)
  obtain ⟨h1, h3⟩ := hcon k (by omega)
  rcases hxs with ⟨hx0, hx2⟩ | hx | hx
  · apply hxn
    obtain ⟨t, ht, hx⟩ := hseen _ (by omega : (G (L ++ block ks.length ks.sum k)).2 ≤ ks.length)
    refine ⟨t, by omega, ?_⟩
    have : G (L ++ block ks.length ks.sum k) = (0, (G (L ++ block ks.length ks.sum k)).2) :=
      Prod.ext hx0 rfl
    rw [this]
    exact hx
  · exact h1 hx
  · exact h3 hx

/-! ### The limit stream -/

/-- **Theorem 6.19, second half.** The class `{a, b, s₁, s₂, …}` is not contrastively
generatable. -/
theorem not_ctrGeneratable_class619 : ¬ CtrGeneratable class619 := by
  rintro ⟨G, hG⟩
  have hGs : ∀ M, 1 ≤ M → G.Generates (set619s M) := fun M hM => hG _ (set619s_mem hM)
  choose kk hkk1 hkk2 using exists_phase_end G hGs
  -- the phase lengths chosen by the adversary
  let KS : ℕ → List ℕ := fun m => Nat.rec [] (fun _ ks => ks ++ [kk ks]) m
  have hKSs : ∀ m, KS (m + 1) = KS m ++ [kk (KS m)] := fun _ => rfl
  have hlen : ∀ m, (KS m).length = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [hKSs, List.length_append, ih]; rfl
  have hsum : ∀ m, m ≤ (KS m).sum := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [hKSs, List.sum_append]
      have := hkk1 (KS m)
      simp only [List.sum_cons, List.sum_nil]
      omega
  let T : ℕ → List (Sym2 Dom619) := fun m => build 0 0 (KS m)
  have hT : ∀ m, T (m + 1) = T m ++ block (KS m).length (KS m).sum (kk (KS m)) := by
    intro m
    change build 0 0 (KS (m + 1)) = _
    rw [hKSs, build_snoc]
    simp [T]
  have hTpre : ∀ m M, m ≤ M → T m <+: T M := by
    intro m M hmM
    induction M, hmM using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ M _ ih => exact ih.trans (by rw [hT]; exact List.prefix_append _ _)
  have hTlen : ∀ m, m ≤ (T m).length := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => rw [hT, List.length_append, length_block]; omega
  -- the limit stream
  let P : ℕ → Sym2 Dom619 := fun n => (T (n + 1)).getD n (cpair 0)
  have hP : ∀ m n (h : n < (T m).length), P n = (T m)[n] := by
    intro m n h
    have h1 : n < (T (n + 1)).length := by have := hTlen (n + 1); omega
    have e1 := (hTpre (n + 1) (max m (n + 1)) (le_max_right _ _)).getElem h1
    have e2 := (hTpre m (max m (n + 1)) (le_max_left _ _)).getElem h
    change (T (n + 1)).getD n (cpair 0) = _
    rw [List.getD_eq_getElem _ _ h1, e1, ← e2]
  have hpref : ∀ m, streamPrefix P (T m).length = T m := by
    intro m
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [streamPrefix_getElem, hP m i h2]
  have hcov : ∀ {p : Sym2 Dom619} {x : Dom619} {m : ℕ}, p ∈ T m → x ∈ p → ∃ t, x ∈ P t := by
    intro p x m hp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hp
    exact ⟨t, by rw [hP m t ht]; exact hx⟩
  have hcross : ∀ n, IsAdv (n + 1) (P n) := by
    intro n
    have h1 : n < (T (n + 1)).length := by have := hTlen (n + 1); omega
    rw [hP (n + 1) n h1]
    have := isAdv_of_mem_build (List.getElem_mem h1)
    simpa [hlen] using this
  have hPa : IsCtrPresentation 0 set619a P := by
    rw [isCtrPresentation_zero_iff]
    refine ⟨fun n => (hcross n).crosses_a, ?_⟩
    rintro ⟨a, b⟩ hx
    rcases hx with h | h | h
    · have : a = 0 := h
      subst this
      exact hcov (m := b + 1) (cpair_mem_build (m := 0) (j := 0) (by omega)
        (by simp [hlen])) (Sym2.mem_mk_left _ _)
    · have : a = 1 := h
      subst this
      exact hcov (m := b + 1) (kpair1_mem_build (m := 0) (j := 0) (by omega)
        (by have := hsum (b + 1); omega)) (Sym2.mem_mk_left _ _)
    · have : a = 2 := h
      subst this
      exact hcov (m := b + 1) (kpair2_mem_build (m := 0) (j := 0) (i := b) (by omega)
        (by have := hsum (b + 1); omega)) (Sym2.mem_mk_right _ _)
  have hPb : IsCtrPresentation 0 set619b P := by
    rw [isCtrPresentation_zero_iff]
    refine ⟨fun n => (hcross n).crosses_b, ?_⟩
    rintro ⟨a, b⟩ hx
    rcases hx with h | h | h
    · have : a = 0 := h
      subst this
      exact hcov (m := b + 1) (cpair_mem_build (m := 0) (j := 0) (by omega)
        (by simp [hlen])) (Sym2.mem_mk_left _ _)
    · have : a = 3 := h
      subst this
      exact hcov (m := b + 1) (kpair2_mem_build (m := 0) (j := 0) (i := b) (by omega)
        (by have := hsum (b + 1); omega)) (Sym2.mem_mk_left _ _)
    · have : a = 4 := h
      subst this
      exact hcov (m := b + 1) (kpair1_mem_build (m := 0) (j := 0) (i := b) (by omega)
        (by have := hsum (b + 1); omega)) (Sym2.mem_mk_right _ _)
  obtain ⟨Na, hNa⟩ := hG set619a (Or.inl (Or.inl rfl)) P hPa
  obtain ⟨Nb, hNb⟩ := hG set619b (Or.inl (Or.inr rfl)) P hPb
  set N := max Na Nb with hN
  have hn : N ≤ (T (N + 1)).length := by have := hTlen (N + 1); omega
  have ha := (hNa _ (le_trans (le_max_left _ _) hn)).1
  have hb := (hNb _ (le_trans (le_max_right _ _) hn)).1
  rw [hpref (N + 1), hT N] at ha hb
  have h13 := hkk2 (KS N)
  generalize G (build 0 0 (KS N) ++ block (KS N).length (KS N).sum (kk (KS N))) = x at *
  obtain ⟨i, k⟩ := x
  have key : ∀ i : Fin 6, (i = 0 ∨ i = 1 ∨ i = 2) → (i = 0 ∨ i = 3 ∨ i = 4) →
      (i = 1 ∨ i = 3) → False := by decide
  exact key i ha hb h13

/-- **Theorem 6.19, second half, as the open statement of `GenerationCountable.lean`.** -/
theorem theorem619NotGeneratable : Theorem619NotGeneratable := not_ctrGeneratable_class619

end LeanInterp.LearningInTheLimit
