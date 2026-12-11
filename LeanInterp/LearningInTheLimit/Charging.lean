import LeanInterp.LearningInTheLimit.Defects

/-!
# Violation counts and charging

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Section 4.4 (Lemmas 4.8 and 4.9).

**Plain intuition.** The **violation count** of a hypothesis `g` on a stream is the number of
rounds so far in which the pair shown does not cross `g`. If the target `h` has defect points
against `g`, then every presentation of `h` must cover each such point with a pair that `g`
rejects. Corruption can hide at most `k` of these rejections. So the violation count of `g`
grows with the number of defect points seen, minus `k`. This charging bound drives every robust
learner in the paper.

## Main declarations

* `viol g P n`: the number of violations of `g` among the first `n` pairs of `P`.
* `charging`: Lemma 4.8 for a finite set `W` of defect points.
* `exists_forall_le_viol`: the "consequently" part of Lemma 4.8.
* `charging_disjoint_holes`: Lemma 4.9.
-/

namespace LeanInterp.LearningInTheLimit

variable {X : Type*}

open Classical in
/-- The **violation count** `viol_g(p₁, …, pₙ)` of `g` on the first `n` pairs of the stream `P`:
the number of rounds `t < n` whose pair does not cross `g` (Section 3). -/
noncomputable def viol (g : Set X) (P : ℕ → Sym2 X) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun t => ¬ Crosses g (P t)).card

/-- The violation count never decreases. -/
theorem viol_mono (g : Set X) (P : ℕ → Sym2 X) {m n : ℕ} (h : m ≤ n) : viol g P m ≤ viol g P n := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- Two points of the defect of `h` against `g` carry the same `g`-label, when `h` is not the
whole domain. This is "the joint defect lies inside one cell" (Proposition 4.6). -/
theorem defect_same_label {h g : Set X} (h1 : h ≠ Set.univ) {x y : X} (hx : x ∈ defect h g)
    (hy : y ∈ defect h g) : x ∈ g ↔ y ∈ g := by
  have key : ∀ z ∈ defect h g, (z ∈ g ↔ h ∪ g = Set.univ) := by
    intro z hz
    rcases (mem_defect_iff h g z).1 hz with ⟨_, a, c⟩ | ⟨_, a, c⟩
    · exact ⟨fun _ => c, fun _ => a⟩
    · refine ⟨fun b => absurd b a, fun hc => (h1 ?_).elim⟩
      exact Set.eq_univ_of_forall fun w => (Set.eq_univ_iff_forall.1 hc w).elim id fun hw => c hw
  rw [key x hx, key y hy]

/-- A positive of `h` that lies in no common crossing of `h` and `g` is covered, in any pair of
`P` that contains it, by a pair that `h` or `g` rejects. -/
theorem not_crosses_of_mem_defect {h g : Set X} {x : X} (hx : x ∈ defect h g) {p : Sym2 X}
    (hxp : x ∈ p) (hp : Crosses h p) : ¬ Crosses g p := fun hg =>
  hx.2 ⟨p, ⟨hp, hg⟩, hxp⟩

/-- A pair has at most two points, so a finite set of points of the pair has at most two
elements. -/
theorem card_le_two_of_forall_mem (p : Sym2 X) (F : Finset X) (hF : ∀ x ∈ F, x ∈ p) :
    F.card ≤ 2 := by
  classical
  induction p using Sym2.ind with
  | _ u v =>
    have : F ⊆ {u, v} := fun x hx => by simpa [Sym2.mem_iff] using hF x hx
    exact (Finset.card_le_card this).trans Finset.card_le_two

/-- A pair that crosses `h` has at most one point of `h`. -/
theorem card_le_one_of_crosses {h : Set X} {p : Sym2 X} (hc : Crosses h p) (F : Finset X)
    (hF : ∀ x ∈ F, x ∈ p ∧ x ∈ h) : F.card ≤ 1 := by
  induction p using Sym2.ind with
  | _ u v =>
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [crosses_mk] at hc
    obtain ⟨hap, hah⟩ := hF a ha
    obtain ⟨hbp, hbh⟩ := hF b hb
    rcases Sym2.mem_iff.1 hap with rfl | rfl <;> rcases Sym2.mem_iff.1 hbp with rfl | rfl
    · rfl
    · exact absurd hbh (hc.1 hah)
    · exact absurd hah (hc.1 hbh)
    · rfl

open Classical in
/-- The first index at which the point `x` appears in the stream `P`, or `0` if it never does. -/
noncomputable def firstIndex (P : ℕ → Sym2 X) (x : X) : ℕ :=
  if hx : ∃ t, x ∈ P t then Nat.find hx else 0

/-- A point that appears in `P` appears at its first index. -/
theorem mem_firstIndex {P : ℕ → Sym2 X} {x : X} (hx : ∃ t, x ∈ P t) :
    x ∈ P (firstIndex P x) := by
  classical
  unfold firstIndex
  split_ifs
  exact Nat.find_spec hx

/-- A point seen among the first `n` pairs has its first index below `n`. -/
theorem firstIndex_lt {P : ℕ → Sym2 X} {x : X} {n : ℕ} (hx : x ∈ seenPoints P n) :
    firstIndex P x < n := by
  classical
  obtain ⟨t, ht, hxt⟩ := hx
  have hex : ∃ t, x ∈ P t := ⟨t, hxt⟩
  unfold firstIndex
  split_ifs
  exact lt_of_le_of_lt (Nat.find_min' hex hxt) ht

/-- **Charging, abstract form.** Let `P` be a `k`-corrupted contrastive presentation of `h` and
`W` a finite set of points seen among the first `n` pairs. Suppose that
* an honest pair contains at most one point of `W` (`hone`),
* `g` rejects every honest pair that contains a point of `W` (`hrej`),
* `g` rejects every pair made of two distinct points of `W` (`htwo`).
Then `|W| ≤ viol_g + k`. Lemma 4.8 and the "rival above the target" step of Theorem 5.2 are
instances. -/
theorem charging_core {h g : Set X} {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k h P) {n : ℕ} (W : Finset X)
    (hseen : (W : Set X) ⊆ seenPoints P n)
    (hone : ∀ p, Crosses h p → ∀ x ∈ W, ∀ y ∈ W, x ∈ p → y ∈ p → x = y)
    (hrej : ∀ p, Crosses h p → ∀ x ∈ W, x ∈ p → ¬ Crosses g p)
    (htwo : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ Crosses g s(x, y)) :
    W.card ≤ viol g P n + k := by
  classical
  set V := (Finset.range n).filter fun t => ¬ Crosses g (P t) with hV
  set C := (Finset.range n).filter fun t => ¬ Crosses h (P t) with hC
  have hCk : C.card ≤ k := by
    have : (C : Set ℕ) ⊆ corruptTimes h P := fun t ht => (Finset.mem_filter.1 ht).2
    have h2 := (Set.encard_le_encard this).trans hP.corrupt_le
    rw [Set.encard_coe_eq_coe_finsetCard] at h2
    exact_mod_cast h2
  have hf : ∀ x ∈ W, firstIndex P x ∈ Finset.range n := fun x hx =>
    Finset.mem_range.2 (firstIndex_lt (hseen hx))
  have hmem : ∀ x ∈ W, x ∈ P (firstIndex P x) := fun x hx => by
    obtain ⟨t, _, ht⟩ := hseen hx
    exact mem_firstIndex ⟨t, ht⟩
  have hfib : ∀ t ∈ Finset.range n, (W.filter fun x => firstIndex P x = t).card ≤
      (if t ∈ V then 1 else 0) + (if t ∈ C then 1 else 0) := by
    intro t ht
    set F := W.filter fun x => firstIndex P x = t with hF
    have hFp : ∀ x ∈ F, x ∈ P t := fun x hx =>
      (Finset.mem_filter.1 hx).2 ▸ hmem x (Finset.mem_filter.1 hx).1
    have h2 : F.card ≤ 2 := card_le_two_of_forall_mem (P t) F hFp
    by_cases hc : Crosses h (P t)
    · have h1' : F.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
        hone _ hc a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 (hFp a ha) (hFp b hb)
      have htC : t ∉ C := fun h => (Finset.mem_filter.1 h).2 hc
      simp only [htC, ite_false, add_zero]
      rcases Finset.eq_empty_or_nonempty F with h0 | ⟨x, hx⟩
      · simp [h0]
      · have htV : t ∈ V := Finset.mem_filter.2 ⟨ht, hrej _ hc x (Finset.mem_filter.1 hx).1
          (hFp x hx)⟩
        simp only [htV, ite_true]
        exact h1'
    · have htC : t ∈ C := Finset.mem_filter.2 ⟨ht, hc⟩
      simp only [htC, ite_true]
      by_cases h1' : F.card ≤ 1
      · exact h1'.trans (by split_ifs <;> omega)
      · have htV : t ∈ V := by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 h1')
          refine Finset.mem_filter.2 ⟨ht, ?_⟩
          have hpt : P t = s(a, b) :=
            Sym2.eq_of_ne_mem hab (hFp a ha) (hFp b hb) (Sym2.mem_mk_left a b)
              (Sym2.mem_mk_right a b)
          rw [hpt]
          exact htwo a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
        simp only [htV, ite_true]
        omega
  have hsum := Finset.card_eq_sum_card_fiberwise hf
  have hbound := Finset.sum_le_sum hfib
  rw [Finset.sum_add_distrib] at hbound
  have hVs : ∑ t ∈ Finset.range n, (if t ∈ V then 1 else 0) = V.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  have hCs : ∑ t ∈ Finset.range n, (if t ∈ C then 1 else 0) = C.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rfl
  rw [hVs, hCs] at hbound
  have : viol g P n = V.card := rfl
  omega

/-- **Lemma 4.8 (charging).** Let `P` be a `k`-corrupted contrastive presentation of `h`, and let
`W` be a finite set of defect points of `h` against `g` that appear among the first `n` pairs.
Then `g` has at least `|W| - k` violations among those pairs. We state it as
`|W| ≤ viol_g + k`. The hypothesis `h ≠ univ` is the paper's "proper". -/
theorem charging {h g : Set X} (h1 : h ≠ Set.univ) {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k h P) {n : ℕ} (W : Finset X) (hW : (W : Set X) ⊆ defect h g)
    (hseen : (W : Set X) ⊆ seenPoints P n) : W.card ≤ viol g P n + k := by
  classical
  refine charging_core hP W hseen (fun p hp x hx y hy hxp hyp => ?_)
    (fun p hp x hx hxp => not_crosses_of_mem_defect (hW hx) hxp hp)
    (fun x hx y hy hxy => ?_)
  · have := card_le_one_of_crosses hp {x, y} (fun z hz => by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨hxp, (hW hx).1⟩
      · rw [Finset.mem_singleton.1 hz]
        exact ⟨hyp, (hW hy).1⟩)
    by_contra hne
    rw [Finset.card_pair hne] at this
    omega
  · have := defect_same_label (g := g) h1 (hW hx) (hW hy)
    simp only [crosses_mk]
    tauto

/-- **Lemma 4.8, consequences.** On a `k`-corrupted presentation of `h`, if the defect of `h`
against `g` has at least `m + k` points, then `g` eventually has at least `m` violations.
Taking `m = k + 1` and `2k + 1` defect points gives "`κ(h → g) ≥ 2k + 1` implies
`viol_g ≥ k + 1` for all large `n`"; an infinite defect gives `viol_g → ∞`. -/
theorem exists_forall_le_viol {h g : Set X} (h1 : h ≠ Set.univ) {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k h P) (m : ℕ) (hm : ((m + k : ℕ) : ℕ∞) ≤ (defect h g).encard) :
    ∃ N, ∀ n ≥ N, m ≤ viol g P n := by
  obtain ⟨W', hW', hcard⟩ := Set.exists_subset_encard_eq hm
  have hfin : W'.Finite := Set.finite_of_encard_eq_coe hcard
  set W := hfin.toFinset with hWdef
  have hWc : W.card = m + k := by
    have := Set.ncard_eq_toFinset_card W' hfin
    rw [Set.ncard_def, hcard] at this
    rw [hWdef, ← this]
    norm_cast
  refine ⟨W.sup fun x => firstIndex P x + 1, fun n hn => ?_⟩
  have hseen : (W : Set X) ⊆ seenPoints P n := by
    intro x hx
    have hxh : x ∈ h := (hW' (hfin.mem_toFinset.1 hx)).1
    obtain ⟨t, ht⟩ := hP.covers x hxh
    refine ⟨firstIndex P x, ?_, mem_firstIndex ⟨t, ht⟩⟩
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (Finset.le_sup (f := fun x =>
      firstIndex P x + 1) hx) hn)
  have := charging h1 hP W (fun x hx => hW' (hfin.mem_toFinset.1 hx)) hseen
  omega

/-- If `x` lies in a pair that crosses `h` and `x ∈ h`, the other point of the pair is a
negative of `h`. -/
theorem exists_partner_of_crosses {h : Set X} {p : Sym2 X} {x : X} (hc : Crosses h p) (hx : x ∈ p)
    (hxh : x ∈ h) : ∃ q, p = s(x, q) ∧ q ∉ h := by
  obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hx
  exact ⟨q, rfl, (crosses_mk h x q).1 hc |>.1 hxh⟩

/-- **Lemma 4.9 (charging with disjoint holes).** Suppose the holes of `h` and `g` are
disjoint. Then every positive of `h` that is also a positive of `g` and lies in an honest pair
among the first `n` costs `g` its own violation. We state this for a finite set `W` of such
points: `|W| ≤ viol_g(P, n)`. -/
theorem charging_disjoint_holes {h g : Set X} (hd : Disjoint hᶜ gᶜ) (P : ℕ → Sym2 X) (n : ℕ)
    (W : Finset X) (hW : ∀ x ∈ W, x ∈ h ∧ x ∈ g ∧ ∃ t < n, Crosses h (P t) ∧ x ∈ P t) :
    W.card ≤ viol g P n := by
  classical
  choose! t ht using fun x (hx : x ∈ W) => (hW x hx).2.2
  refine Finset.card_le_card_of_injOn t (fun x hx => ?_) (fun a ha b hb hab => ?_)
  · have hx' := hW x hx
    obtain ⟨q, hq, hqh⟩ := exists_partner_of_crosses (ht x hx).2.1 (ht x hx).2.2 hx'.1
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (ht x hx).1, ?_⟩)
    have hqg : q ∈ g := by
      by_contra hqg
      exact Set.disjoint_left.1 hd hqh hqg
    rw [hq, crosses_mk]
    intro hh
    exact hh.1 hx'.2.1 hqg
  · have hcard := card_le_one_of_crosses (h := h) (p := P (t a)) (ht a ha).2.1 {a, b}
      (fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨(ht x ha).2.2, (hW x ha).1⟩
        · rw [Finset.mem_singleton.1 hx]
          exact ⟨hab ▸ (ht b hb).2.2, (hW b hb).1⟩)
    by_contra hne
    rw [Finset.card_pair hne] at hcard
    omega

/-- **Charging against a rival above the target.** Let `h ⊆ g`, let `P` be a `k`-corrupted
presentation of `h`, and let `W ⊆ g \ h` be seen among the first `n` pairs. Then
`|W| ≤ viol_g + k`. This is the step of Theorem 5.2's sufficiency proof for a rival `g` whose
tell-tale set has many points outside the target: the stream cannot show them all while `g` has
at most `k` violations. -/
theorem charging_above {h g : Set X} (hhg : h ⊆ g) {k : ℕ} {P : ℕ → Sym2 X}
    (hP : IsCtrPresentation k h P) {n : ℕ} (W : Finset X) (hW : (W : Set X) ⊆ g \ h)
    (hseen : (W : Set X) ⊆ seenPoints P n) : W.card ≤ viol g P n + k := by
  refine charging_core hP W hseen (fun p hp x hx y hy hxp hyp => ?_)
    (fun p hp x hx hxp => ?_) (fun x hx y hy hxy => ?_)
  · induction p using Sym2.ind with
    | _ u v =>
      simp only [crosses_mk] at hp
      have hxh := (hW hx).2
      have hyh := (hW hy).2
      rcases Sym2.mem_iff.1 hxp with rfl | rfl <;> rcases Sym2.mem_iff.1 hyp with rfl | rfl
      · rfl
      · exact absurd hyh (by tauto)
      · exact absurd hyh (by tauto)
      · rfl
  · obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hxp
    have hxh := (hW hx).2
    have hqh : q ∈ h := by
      simp only [crosses_mk] at hp
      by_contra hq
      exact hxh (hp.2 hq)
    simp only [crosses_mk]
    have := (hW hx).1
    have := hhg hqh
    tauto
  · have := (hW hx).1
    have := (hW hy).1
    simp only [crosses_mk]
    tauto

end LeanInterp.LearningInTheLimit
