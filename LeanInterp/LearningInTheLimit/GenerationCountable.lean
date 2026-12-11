import LeanInterp.LearningInTheLimit.Witnesses

/-!
# Finite subclasses do not decide generation (Theorem 6.19)

Paper: Li, Han, Jiang, Gao, arXiv 2605.06211, Theorem 6.19.

**Plain intuition.** On a finite class, generation succeeds exactly when every confusable family
has an infinite common support (Theorem 6.16). The paper gives a countable class where this
condition holds for every confusable family, so every finite subclass is generatable, but the
whole class is not.

The domain is `Fin 6 × ℕ`. The tag `0` marks the set `C = {c_1, c_2, …}`, the tags `1, 2` mark
`A₁, A₂`, the tags `3, 4` mark `B₁, B₂`, and the tag `5` marks the nonempty set `N`. The class is
`a = C ∪ A₁ ∪ A₂`, `b = C ∪ B₁ ∪ B₂` and `s_m = {c_1, …, c_m} ∪ A₁ ∪ B₁` for `m ≥ 1`.

## What is proved and what is open

* `finite_confusable_infinite`: every confusable family of the class has an infinite common
  support (the first half of the theorem), and so `finite_subclass_ctrGeneratable`: every finite
  subclass is contrastively generatable (by Theorem 6.16).
* `Theorem619NotGeneratable : Prop`: the second half, that the whole class is not generatable.
  The paper's proof is an adversary that builds an infinite stream phase by phase from the
  generator. We do **not** formalize it, so this half is listed as open.
-/

namespace LeanInterp.LearningInTheLimit

/-- The domain of the Theorem 6.19 class: six tagged copies of `ℕ`. -/
abbrev Dom619 := Fin 6 × ℕ

/-- The set `a = C ∪ A₁ ∪ A₂` (tags `0, 1, 2`). -/
def set619a : Set Dom619 := {x | x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2}

/-- The set `b = C ∪ B₁ ∪ B₂` (tags `0, 3, 4`). -/
def set619b : Set Dom619 := {x | x.1 = 0 ∨ x.1 = 3 ∨ x.1 = 4}

/-- The set `s_m = {c_1, …, c_m} ∪ A₁ ∪ B₁`; the point `c_i` is `(0, i - 1)`. -/
def set619s (m : ℕ) : Set Dom619 := {x | (x.1 = 0 ∧ x.2 < m) ∨ x.1 = 1 ∨ x.1 = 3}

/-- The class of Theorem 6.19: `a`, `b`, and `s_m` for `m ≥ 1`. -/
def class619 : Set (Set Dom619) := {set619a, set619b} ∪ {S | ∃ m, 1 ≤ m ∧ S = set619s m}

/-- **Theorem 6.19, second half (open).** The class is not contrastively generatable. The paper's
proof is an adversary that, in phase `m`, presents `{c_m, z}` and then pairs
`{α, β'}`, `{β, α'}` with `α ∈ A₁`, `β' ∈ B₂`, `β ∈ B₁`, `α' ∈ A₂` until the generator outputs a
new point of `A₁ ∪ B₁`; in the limit the stream presents both `a` and `b`. -/
def Theorem619NotGeneratable : Prop := ¬ CtrGeneratable class619

/-- Every `set619s m` is a member of the class when `1 ≤ m`. -/
theorem set619s_mem {m : ℕ} (hm : 1 ≤ m) : set619s m ∈ class619 := Or.inr ⟨m, hm, rfl⟩

/-- Pull back an injection of `ℕ` into a tagged copy of `ℕ`. -/
theorem infinite_tag {S : Set Dom619} (i : Fin 6) (h : ∀ n, (i, n) ∈ S) : S.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((i, n) : Dom619))
    (fun a b hab => by simpa using hab) h

/-- Members of the class are nonempty. -/
theorem class619_nonempty {S : Set Dom619} (hS : S ∈ class619) : S.Nonempty := by
  rcases hS with (rfl | rfl) | ⟨m, hm, rfl⟩
  · exact ⟨(0, 0), Or.inl rfl⟩
  · exact ⟨(0, 0), Or.inl rfl⟩
  · exact ⟨(1, 0), Or.inr (Or.inl rfl)⟩

/-- `s_m` and `s_{m'}` differ when `m ≠ m'`, so `m ↦ s_m` is injective. -/
theorem set619s_injective : Function.Injective set619s := by
  intro m m' h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : ((0 : Fin 6), m) ∈ set619s m' := Or.inl ⟨rfl, hlt⟩
    rw [← h] at this
    rcases this with ⟨_, h2⟩ | h2 | h2 <;> simp_all
  · have : ((0 : Fin 6), m') ∈ set619s m := Or.inl ⟨rfl, hlt⟩
    rw [h] at this
    rcases this with ⟨_, h2⟩ | h2 | h2 <;> simp_all

/-- A point `c_M` in `a ∩ b` outside `s_m` (for `m ≤ M`) has no partner crossing `a`, `b` and
`s_m` at once: its antipodal cell is empty. -/
theorem no_partner {K : Set (Set Dom619)} {M m : ℕ} {y : Dom619} (ha : set619a ∈ K)
    (hb : set619b ∈ K) (hmK : set619s m ∈ K) (hmM : m ≤ M)
    (hP : s(((0 : Fin 6), M), y) ∈ Gamma K) : False := by
  have h1 := hP _ ha
  have h2 := hP _ hb
  have h3 := hP _ hmK
  obtain ⟨i, k⟩ := y
  simp only [crosses_mk, set619a, set619b, set619s, Set.mem_ofPred_eq] at h1 h2 h3
  fin_cases i <;> first | (simp_all; done) | (simp_all; omega)

/-- **Theorem 6.19, first half.** Every confusable family of members of the class has an infinite
common support. -/
theorem finite_confusable_infinite {K : Set (Set Dom619)} (hK : K ⊆ class619)
    (hconf : Confusable K) : (⋂₀ K).Infinite := by
  have hAll : ∀ (i : Fin 6), (∀ S ∈ K, ∀ n, ((i, n) : Dom619) ∈ S) → (⋂₀ K).Infinite :=
    fun i h => infinite_tag i fun n S hS => h S hS n
  by_cases ha : set619a ∈ K
  · by_cases hb : set619b ∈ K
    · by_cases hs : ∃ m, 1 ≤ m ∧ set619s m ∈ K
      · exfalso
        obtain ⟨hfin, -, P, hP, hcov⟩ := hconf
        have hpre : {m | set619s m ∈ K}.Finite := hfin.preimage set619s_injective.injOn
        obtain ⟨M, hM⟩ := hpre.bddAbove
        have hx : ((0 : Fin 6), M) ∈ ⋃₀ K := ⟨set619a, ha, Or.inl rfl⟩
        obtain ⟨t, ht⟩ := hcov _ hx
        obtain ⟨m, hm1, hmK⟩ := hs
        have hmM : m ≤ M := hM hmK
        have hPt := hP t
        induction hP' : P t using Sym2.ind with
        | _ u v =>
          rw [hP'] at ht hPt
          rcases Sym2.mem_iff.1 ht with rfl | rfl
          · exact no_partner ha hb hmK hmM hPt
          · rw [Sym2.eq_swap] at hPt
            exact no_partner ha hb hmK hmM hPt
      · refine hAll 0 fun S hS n => ?_
        rcases hK hS with (rfl | rfl) | ⟨m, hm, rfl⟩
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact absurd ⟨m, hm, hS⟩ hs
    · refine hAll 1 fun S hS n => ?_
      rcases hK hS with (rfl | rfl) | ⟨m, hm, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact absurd hS hb
      · exact Or.inr (Or.inl rfl)
  · refine hAll 3 fun S hS n => ?_
    rcases hK hS with (rfl | rfl) | ⟨m, hm, rfl⟩
    · exact absurd hS ha
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- **Theorem 6.19, consequence of the first half.** Every finite subclass of the class is
contrastively generatable, by Theorem 6.16. -/
theorem finite_subclass_ctrGeneratable {D : Set (Set Dom619)} (hD : D ⊆ class619)
    (hfin : D.Finite) : CtrGeneratable D :=
  (ctrGeneratable_iff_confusable_infinite hfin fun _ hg => class619_nonempty (hD hg)).2
    fun _ hK hc => finite_confusable_infinite (hK.trans hD) hc

end LeanInterp.LearningInTheLimit
